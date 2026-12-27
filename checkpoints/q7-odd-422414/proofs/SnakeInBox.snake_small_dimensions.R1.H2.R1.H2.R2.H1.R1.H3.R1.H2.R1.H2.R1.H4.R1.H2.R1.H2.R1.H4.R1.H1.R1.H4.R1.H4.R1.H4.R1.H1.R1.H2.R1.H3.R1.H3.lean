import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2575404 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 88521357631641) (lf 136354877866086) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 958565)) (node (node (lf 1171471) (lf 102264782405656) (lf 1171471) (lf 1171471)) (lf 12416589993) (lf 14027399367) (lf 9298240007368016167116)) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 63228026216531) (lf 8121032761)) (node (node (lf 120409073885339) (lf 128655746220096) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 1558295504352788506) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1543626759) (lf 1543626759)) (lf 7084274890716363292816) (lf 1441187618644951072) (lf 127008761233574)) (node (node (lf 783705509597364358) (lf 95667980976156) (lf 783705509597364358) (lf 783705509597364358)) (lf 129204361732267) (lf 129206375243915) (lf 132506722107568)) (node (node (lf 47832447049751) (lf 11677491246) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833297) (lf 6241820755) (lf 139104597410012)) (node (node (lf 85837127663781805736280076) (lf 16107044931) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614182553) (lf 51133398229021) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 1482915) (lf 1859779) (lf 9150634525732254580904)) (node (node (lf 114909770817673) (lf 10940039198) (lf 114909770817673) (lf 114909770817673)) (lf 7315234829) (lf 14027432077) (lf 133605831098546)) (node (node (lf 84122774184073) (lf 14362001462) (lf 84122774184073) (lf 84122774184073)) (lf 133603213598867) (lf 5839151127) (lf 3547567)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 12550824091) (lf 123709890928797) (lf 3293509))) (node (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (lf 127004935774343) (lf 6912925767) (lf 1941613)) (node (node (lf 5570256915) (lf 136350046027806) (lf 5570256915) (lf 5570256915)) (lf 1360113478899384334) (lf 6510223377) (lf 9150688575524852891828)) (node (node (lf 32437673615379) (lf 123157785346106) (lf 32437673615379) (lf 32437673615379)) (lf 12685090997) (lf 16711868569) (lf 3522845)) (node (node (lf 18144022437905) (lf 133055940280416) (lf 18144022437905) (lf 18144022437905)) (lf 68723839311917) (lf 193520556802080) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 138554169589866) (lf 123705863954585) (lf 123705863954585)) (lf 1581243) (lf 2007269)) (node (node (lf 25840603766799) (lf 117657945423896) (lf 25840603766799) (lf 25840603766799)) (lf 15637881001) (lf 1712329) (lf 9298240007367613317292)) (node (node (lf 954862087250813074) (lf 15704809578) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416572945) (lf 133605092925651) (lf 16712114361)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 120960977617098) (lf 3359023))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (lf 352291) (lf 12953526449) (lf 66528037642313)) (node (node (lf 44533509398537) (lf 13087506460) (lf 44533509398537) (lf 44533509398537)) (lf 129204361715851) (lf 1053954476615417994) (lf 7852679251)) (node (node (lf 87421443301511) (lf 123156980039726) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607889) (lf 7852433429) (lf 1139544861982818492)) (node (node (lf 103914386186381) (lf 16643981379) (lf 103914386186381) (lf 103914386186381)) (lf 33539064487963) (lf 68725987057741) (lf 3522875))) (node (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (lf 1482925) (lf 1679555) (lf 1630362445917470794)) (node (node (lf 7674638247921714299016) (lf 105563719991326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218155) (lf 8707854109071898132620) (lf 68727597867061)) (node (node (lf 101715094446217) (lf 1876022) (lf 101715094446217) (lf 101715094446217)) (lf 1089973376418857106) (lf 14430134423) (lf 3457297)) (node (node (lf 1288047087694594062) (lf 15369715802) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1548349) (lf 139103053717661) (lf 3293511))) (node (node (node (lf 7453250302387237781643) (lf 15369109520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1384489) (lf 127008023060679) (lf 110016824868412175078228012)) (node (node (lf 14161191059) (lf 442403) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 132506252353741) (lf 991335)) (node (node (lf 50031738740763) (lf 128655343566906) (lf 50031738740763) (lf 50031738740763)) (lf 16443220149) (lf 16711950537) (lf 3473695)) (node (node (lf 53328528793617) (lf 15436914790) (lf 53328528793617) (lf 53328528793617)) (lf 106115557187741) (lf 15101304993) (lf 3473755)))) (node (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 123705863938201) (lf 136355683172466) (lf 123705863938201) (lf 123705863938201)) (lf 1532063) (lf 6913024071)) (node (node (lf 2080497675) (lf 126454038577176) (lf 2080497675) (lf 2080497675)) (lf 58827026571307) (lf 1646729) (lf 1657386792527921200)) (node (node (lf 17044108140551) (lf 16241680498) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849709) (lf 120410953375891) (lf 1711436585663037532)) (node (node (lf 8043618172539944263818) (lf 14631329882) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524816023577) (lf 990912328639266970) (lf 3506479))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10134610055) (lf 10134610055)) (lf 1400995) (lf 1597507) (lf 132506789404873)) (node (node (lf 97316511015053) (lf 10469810204) (lf 97316511015053) (lf 97316511015053)) (lf 8633913991695749628042) (lf 6241755149) (lf 7718199347)) (node (node (lf 118208171532423) (lf 131953073193006) (lf 118208171532423) (lf 118208171532423)) (lf 8855301943827363070096) (lf 14295916693) (lf 3227907)) (node (node (lf 121508719730837) (lf 119861129461846) (lf 121508719730837) (lf 121508719730837)) (lf 1414163272302936090) (lf 139103322218715) (lf 3408193))) (node (node (node (lf 5033287691) (lf 83572547584016) (lf 5033287691) (lf 5033287691)) (lf 1368103) (lf 1876169) (lf 130307900334283)) (node (node (lf 1204243) (lf 119857371365406) (lf 1204243) (lf 1204243)) (lf 12684992653) (lf 183623811121166) (lf 136905641320629)) (node (node (lf 12416393353) (lf 16241279030) (lf 12416393353) (lf 12416393353)) (lf 4094107701) (lf 15101255893) (lf 3375385)) (node (node (lf 10671579287) (lf 133055537627226) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 9298167940976811344028) (lf 3342667))) (node (node (node (lf 86321394720907) (lf 133050571571216) (lf 86321394720907) (lf 86321394720907)) (lf 3825606697) (lf 1035937878814244998) (lf 132507057873069)) (node (node (lf 12013756563) (lf 12885426211) (lf 12013756563) (lf 12013756563)) (lf 11745419407) (lf 123709085524113) (lf 942167)) (node (node (lf 87421711769747) (lf 138550948364346) (lf 87421711769747) (lf 87421711769747)) (lf 3825655847) (lf 1117015867253227720) (lf 3195173)) (node (node (lf 53328528777241) (lf 16241279077) (lf 53328528777241) (lf 53328528777241)) (lf 103916399599773) (lf 106994141352965631956762658) (lf 3375457)))) (node (node (node (node (lf 873787397950750854) (lf 3178861) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677861009) (lf 35738221944865) (lf 127558852821190)) (node (node (lf 87420906365067) (lf 136349643374616) (lf 87420906365067) (lf 87420906365067)) (lf 58827831861259) (lf 58829979607051) (lf 132506789224625)) (node (node (lf 30238650327059) (lf 16912769148) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607919) (lf 8043744303020015894674) (lf 139104664527069)) (node (node (lf 33537051025429) (lf 15435874371) (lf 33537051025429) (lf 33537051025429)) (lf 136901614280857) (lf 53332555817037) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3342711) (lf 13355901063) (lf 13355901063)) (lf 434217) (lf 811075) (lf 136905372803273)) (node (node (lf 114910844559503) (lf 133051376877596) (lf 114910844559503) (lf 114910844559503)) (lf 4094042157) (lf 15906480331) (lf 134156727894226)) (node (node (lf 31337759301653) (lf 12482723894) (lf 31337759301653) (lf 31337759301653)) (lf 63225878470707) (lf 16443482325) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 126458199326806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107355) (lf 139103053766861) (lf 3522881))) (node (node (node (lf 11476770955) (lf 9664118800) (lf 11476770955) (lf 11476770955)) (lf 56628540203047) (lf 1026937276964864194) (lf 1062978719843958954)) (node (node (lf 1812127763) (lf 126454441230366) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 6510223433) (lf 139104933028053)) (node (node (lf 50029859676187) (lf 12482797626) (lf 50029859676187) (lf 50029859676187)) (lf 12416622771) (lf 16711950551) (lf 3244315)) (node (node (lf 18144022470681) (lf 15369764960) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860061) (lf 1843297) (lf 3490127))) (node (node (node (lf 112710479126669) (lf 86871619387416) (lf 112710479126669) (lf 112710479126669)) (lf 11879653543) (lf 7047094345) (lf 139104396091597)) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (lf 62125695688749) (lf 1008921229187940496) (lf 712759)) (node (node (lf 102814874558611) (lf 119859653066816) (lf 102814874558611) (lf 102814874558611)) (lf 3691307031) (lf 51133398278219) (lf 3326245)) (node (node (lf 35736342700049) (lf 16913309820) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472885) (lf 8929278099347788546210) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 88521357631633) (lf 138553901154406) (lf 88521357631633) (lf 88521357631633)) (lf 139100905906333) (lf 1876195)) (node (node (lf 17043571204107) (lf 105563317338136) (lf 17043571204107) (lf 17043571204107)) (lf 11879653513) (lf 1646791) (lf 9298240007368016167084)) (node (node (lf 117108525670547) (lf 1876131) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688721) (lf 63228026183699) (lf 1693419988130267192)) (node (node (lf 120407194820755) (lf 131954281152576) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 121510733439179) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3408241) (lf 2617368583) (lf 2617368583)) (lf 8265006124671624773784) (lf 12953559225) (lf 1908841)) (node (node (lf 783713206178758790) (lf 10469425180) (lf 783713206178758790) (lf 783713206178758790)) (lf 129205167038635) (lf 129207314768011) (lf 1085497268139327664)) (node (node (lf 84023517546404981246148614) (lf 13087653934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 106114751733905) (lf 7852433491) (lf 139104597409980)) (node (node (lf 121506840682651) (lf 16107724912) (lf 121506840682651) (lf 121506840682651)) (lf 864792845361676440) (lf 68725718605853) (lf 3391803))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 1417385) (lf 696393) (lf 9150666052578913616040)) (node (node (lf 114910844690577) (lf 95668115193886) (lf 114910844690577) (lf 114910844690577)) (lf 11879686315) (lf 15906611405) (lf 2007157)) (node (node (lf 10268893333) (lf 14630469686) (lf 10268893333) (lf 10268893333)) (lf 837768498751226002) (lf 5839052823) (lf 3383707)) (node (node (lf 18144022454287) (lf 138552827412566) (lf 18144022454287) (lf 18144022454287)) (lf 12550758555) (lf 139103322218701) (lf 3342661))) (node (node (node (lf 11476885643) (lf 117657408552976) (lf 11476885643) (lf 11476885643)) (lf 127005338427527) (lf 5839052807) (lf 68727060930667)) (node (node (lf 5570453523) (lf 138549069316126) (lf 5570453523) (lf 5570453523)) (lf 1360112928808026126) (lf 7583965201) (lf 9298262528114529304756)) (node (node (lf 50029859659795) (lf 12483076154) (lf 50029859659795) (lf 50029859659795)) (lf 12416622741) (lf 16711950549) (lf 3359007)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 1585320401323032608) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 133057014022256) (lf 123705863954577) (lf 123705863954577)) (lf 1581231) (lf 1892455)) (node (node (lf 2080514063) (lf 119856968712216) (lf 2080514063) (lf 2080514063)) (lf 15637749897) (lf 15638077641) (lf 1974385)) (node (node (lf 954862087519248530) (lf 16107044899) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446953) (lf 118211795902611) (lf 16712016057)) (node (node (lf 120409073868939) (lf 14362001475) (lf 120409073868939) (lf 120409073868939)) (lf 66524816023605) (lf 990912328639266970) (lf 3408175))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (lf 417827) (lf 12953460897) (lf 66528037642281)) (node (node (lf 82209907429036952849072140) (lf 117658213859356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129205167022219) (lf 1053962173196812426) (lf 7852679219)) (node (node (lf 118208171548823) (lf 15369355310) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 1745107) (lf 3162371)) (node (node (lf 121508719730843) (lf 16644595832) (lf 121508719730843) (lf 121508719730843)) (lf 33539064422427) (lf 68725987057693) (lf 3277117))) (node (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (lf 1876141) (lf 1745091) (lf 1630362445917470762)) (node (node (lf 7674638256168252850316) (lf 10603749406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685025453) (lf 5436432399) (lf 112434528969722038816768052)) (node (node (lf 10268876937) (lf 15435874358) (lf 10268876937) (lf 10268876937)) (lf 1482805) (lf 14430036119) (lf 3490065)) (node (node (lf 1288047087694561294) (lf 126458467762266) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 35738222026805) (lf 139103053652125) (lf 3342663))) (node (node (node (lf 1155085) (lf 126453501706256) (lf 1155085) (lf 1155085)) (lf 3288670247) (lf 118210990497927) (lf 110016824881924623227781164)) (node (node (lf 10403111059) (lf 1335350) (lf 10403111059) (lf 10403111059)) (lf 97318524477583) (lf 123709085556881) (lf 991319)) (node (node (lf 50031738707987) (lf 131953878499386) (lf 50031738707987) (lf 50031738707987)) (lf 16443154581) (lf 15101141145) (lf 3490079)) (node (node (lf 53330676293663) (lf 15705350250) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472891) (lf 15101206689) (lf 3490139)))) (node (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 138554706460786) (lf 106113677893777) (lf 106113677893777)) (lf 1433759) (lf 6912794663)) (node (node (lf 25840603750407) (lf 128653061865496) (lf 25840603750407) (lf 25840603750407)) (lf 58827831877675) (lf 15638012041) (lf 1657386792527724592)) (node (node (lf 30238650343447) (lf 16643981347) (lf 30238650343447) (lf 30238650343447)) (lf 97318524493969) (lf 133605092909203) (lf 1711436585663037500)) (node (node (lf 8043618171440365453450) (lf 15033172035) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 581699) (lf 132506789404841)) (node (node (lf 114908697059469) (lf 126454307012636) (lf 114908697059469) (lf 114908697059469)) (lf 1417261) (lf 7315496973) (lf 134706483716307)) (node (node (lf 711652314142883974) (lf 133052584837166) (lf 711652314142883974) (lf 711652314142883974)) (lf 1466419) (lf 1810645) (lf 3260675)) (node (node (lf 121508719730829) (lf 123159664394326) (lf 121508719730829) (lf 121508719730829)) (lf 1414162721943142426) (lf 123709890977949) (lf 3440961))) (node (node (node (lf 2885902347) (lf 85771570872336) (lf 2885902347) (lf 2885902347)) (lf 30239724216359) (lf 1745101) (lf 130307900137643)) (node (node (lf 1812111379) (lf 123155906297886) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 183623408467982) (lf 139104664576213)) (node (node (lf 6789122479188201341064) (lf 16643981366) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639445) (lf 16711868629) (lf 3424537)) (node (node (lf 10671579279) (lf 136354072559706) (lf 10671579279) (lf 10671579279)) (lf 33539064504349) (lf 9298167940976811278492) (lf 3359055))) (node (node (node (lf 95117487743115) (lf 136349106503696) (lf 95117487743115) (lf 95117487743115)) (lf 3288670217) (lf 1646665) (lf 139104127639757)) (node (node (lf 14161240211) (lf 12886237248) (lf 14161240211) (lf 14161240211)) (lf 792729753094504590) (lf 132505178546321) (lf 942135)) (node (node (lf 87421711769739) (lf 12885450816) (lf 87421711769739) (lf 87421711769739)) (lf 3825655831) (lf 1008923978503880856) (lf 3227941)) (node (node (lf 35736342732817) (lf 16242221170) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021037) (lf 133606435250403) (lf 3408225)))) (node (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (lf 123705863905425) (lf 1441187618913452080) (lf 127558852821158)) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (lf 90067113590792198824411146) (lf 99740291233316286277107722) (lf 132506990739664)) (node (node (lf 47830836371475) (lf 11677384750) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849681) (lf 8929188018558074372242) (lf 139104664527037)) (node (node (lf 51131384569877) (lf 15436636262) (lf 51131384569877) (lf 51131384569877)) (lf 106115288604825) (lf 68725987057755) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 10773348927599370633250) (lf 1630403) (lf 136905372803241)) (node (node (lf 97316510998665) (lf 136349911810076) (lf 97316510998665) (lf 97316510998665)) (lf 3288702989) (lf 13758980237) (lf 134156727894194)) (node (node (lf 31337759285257) (lf 12885426230) (lf 31337759285257) (lf 31337759285257)) (lf 92487031301390908245950482) (lf 14832803989) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 128657222615126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399648939) (lf 121510733389981) (lf 3547567))) (node (node (node (lf 13624254603) (lf 102264245534736) (lf 13624254603) (lf 13624254603)) (lf 56628003266567) (lf 1630279) (lf 129758144315562)) (node (node (lf 3422740499) (lf 128653464518686) (lf 3422740499) (lf 3422740499)) (lf 26941189349391) (lf 7583965257) (lf 139104933028021)) (node (node (lf 32437539397651) (lf 13087752250) (lf 32437539397651) (lf 32437539397651)) (lf 12685058227) (lf 15101255833) (lf 3375389)) (node (node (lf 18144022470673) (lf 126458870415456) (lf 18144022470673) (lf 18144022470673)) (lf 35738221977629) (lf 53332555735073) (lf 3539279))) (node (node (node (lf 112711552966797) (lf 10939990040) (lf 112711552966797) (lf 112711552966797)) (lf 12416524455) (lf 5436416009) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 14630469667) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 1080987069898653840) (lf 13798705061769037660214)) (node (node (lf 120407060603027) (lf 123158187999296) (lf 120407060603027) (lf 120407060603027)) (lf 11437233557518980268054) (lf 1558296054712647754) (lf 3162407)) (node (node (lf 53328528744465) (lf 128658296356966) (lf 53328528744465) (lf 53328528744465)) (lf 106115557073053) (lf 827491) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3309923) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 123705863954589) (lf 131957099724906) (lf 123705863954589) (lf 123705863954589)) (lf 7084401006900703232156) (lf 1908965)) (node (node (lf 17043571204103) (lf 10201096216) (lf 17043571204103) (lf 17043571204103)) (lf 15637815465) (lf 15638012103) (lf 8855504637150434525356)) (node (node (lf 99516339658901) (lf 15436374118) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 102158438002440724053245970) (lf 16712114409)) (node (node (lf 120407194820747) (lf 133053792796736) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023607) (lf 121510733439131) (lf 3309867))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (lf 8265006124671624741008) (lf 12953559217) (lf 66528037642343)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (lf 129204227498123) (lf 1053962173263995074) (lf 1990771)) (node (node (lf 87421443301523) (lf 117659421818926) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 5704933397) (lf 139104597278908)) (node (node (lf 86322065875085) (lf 16241279043) (lf 86322065875085) (lf 86322065875085)) (lf 1116998273120764072) (lf 68725987057749) (lf 3473723))) (node (node (node (lf 900803498022609030) (lf 3391869) (lf 900803498022609030) (lf 900803498022609030)) (lf 1482921) (lf 11953940565911115726914) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 10603642910) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992683) (lf 14832738445) (lf 68727597867123)) (node (node (lf 101715094462601) (lf 15033172022) (lf 101715094462601) (lf 101715094462601)) (lf 1089973376486105250) (lf 1540278906820018198) (lf 3195149)) (node (node (lf 17044242358287) (lf 123159932829786) (lf 17044242358287) (lf 17044242358287)) (lf 102816351084699) (lf 123709890863261) (lf 3162439))) (node (node (node (lf 13624369291) (lf 119856431841296) (lf 13624369291) (lf 13624369291)) (lf 783718705347707014) (lf 6912794631) (lf 68726792478765)) (node (node (lf 10403094675) (lf 11677319203) (lf 10403094675) (lf 10403094675)) (lf 97318524510375) (lf 62128917192777) (lf 9298276040562678857908)) (node (node (lf 32437673615371) (lf 15369453626) (lf 32437673615371) (lf 32437673615371)) (lf 16443187381) (lf 15101239449) (lf 3408159)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 95509714816837451367415836) (lf 193520556703776) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 136355548954736) (lf 88521223381137) (lf 88521223381137)) (lf 1581215) (lf 7047274567)) (node (node (lf 3154255887) (lf 123155503644696) (lf 3154255887) (lf 3154255887)) (lf 8560118009301034123400) (lf 14027399305) (lf 62129722695761)) (node (node (lf 1237015) (lf 16107462768) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 133605361361107) (lf 136905574121656)) (node (node (lf 6862900449933387776138) (lf 14362894422) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 35737953443865) (lf 120960977617050) (lf 3440943))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (lf 811043) (lf 106115557171377) (lf 108807751456828358694338600)) (node (node (lf 82209907429036952849072136) (lf 119857237147676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 6862972516324592599178) (lf 1679437) (lf 7718330451)) (node (node (lf 118207768879239) (lf 126455514972206) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497320616) (lf 14832804051) (lf 3187075)) (node (node (lf 121506840682637) (lf 16912449603) (lf 121506840682637) (lf 121506840682637)) (lf 1414163272303001642) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 1812062219) (lf 3539325) (lf 1812062219) (lf 1812062219)) (lf 1876149) (lf 1679561) (lf 1630362445917274154)) (node (node (lf 7674638256168252850312) (lf 13087522846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 183623811153990) (lf 139104933028083)) (node (node (lf 12416393365) (lf 15704342582) (lf 12416393365) (lf 12416393365)) (lf 3825639475) (lf 118211661586583) (lf 3522833)) (node (node (lf 1288046537603203086) (lf 128657491050586) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738222026797) (lf 9298167940976811344076) (lf 3375433))) (node (node (node (lf 9887797121270329483274) (lf 128652524994576) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825541159) (lf 127008023044231) (lf 139104396091627)) (node (node (lf 12013723795) (lf 12482723875) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 132505178579089) (lf 991287)) (node (node (lf 50031738707979) (lf 133053390143546) (lf 50031738707979) (lf 50031738707979)) (lf 9002857885867424759956) (lf 16711950489) (lf 3522847)) (node (node (lf 18143888220177) (lf 16107044965) (lf 18143888220177) (lf 18143888220177)) (lf 103916399665309) (lf 123709823778976) (lf 3539291)))) (node (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 138555109113976) (lf 123705863938193) (lf 123705863938193)) (lf 105565599940766) (lf 128108608643271)) (node (node (lf 2080497671) (lf 131951596797976) (lf 2080497671) (lf 2080497671)) (lf 58827831894059) (lf 1663051) (lf 1657386792259289136)) (node (node (lf 47830836387863) (lf 16644333688) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 133605361344659) (lf 1711436585662906428)) (node (node (lf 8043618172539877081226) (lf 15033983072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 106115288703129) (lf 1810525) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 1859747) (lf 614467) (lf 136904835915977)) (node (node (lf 97316511015049) (lf 128653330300956) (lf 97316511015049) (lf 97316511015049)) (lf 3288703019) (lf 14027432139) (lf 134706483585203)) (node (node (lf 963857191810515078) (lf 136351119769646) (lf 963857191810515078) (lf 963857191810515078)) (lf 32439284441139) (lf 2007253) (lf 3293443)) (node (node (lf 6936696433977169445004) (lf 14362124374) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107379) (lf 139103053766869) (lf 3473729))) (node (node (node (lf 5033385995) (lf 86871082516496) (lf 5033385995) (lf 5033385995)) (lf 56628003282983) (lf 1876173) (lf 129758144512202)) (node (node (lf 3422724115) (lf 10604027934) (lf 3422724115) (lf 3422724115)) (lf 15906218125) (lf 1712209) (lf 139104664576181)) (node (node (lf 1269787) (lf 16912449590) (lf 1269787) (lf 1269787)) (lf 7852204085) (lf 14430150809) (lf 3490073)) (node (node (lf 720663361889681550) (lf 138553095848026) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723570860085) (lf 9298154428528259072156) (lf 3408207))) (node (node (node (lf 112710479093899) (lf 138548129792016) (lf 112710479093899) (lf 112710479093899)) (lf 3825541129) (lf 5436416071) (lf 139104127639725)) (node (node (lf 14161436819) (lf 1597603) (lf 14161436819) (lf 14161436819)) (lf 1450033) (lf 132506252353681) (lf 843863)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 3691405351) (lf 1117015867118911640) (lf 3260709)) (node (node (lf 53328528777233) (lf 16643981413) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021021) (lf 8634112179769926238370) (lf 3440993)))) (node (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (lf 123708011454617) (lf 1441187618913452064) (lf 1044962122311188646)) (node (node (lf 96216999387271) (lf 86871887822876) (lf 96216999387271) (lf 96216999387271)) (lf 90068884478223274941366282) (lf 129207314784459) (lf 132506990739632)) (node (node (lf 30238650327047) (lf 102266258800686) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766673) (lf 8929206032956583854226) (lf 139104664395965)) (node (node (lf 85835946946058649289785356) (lf 15704342595) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136902151184553) (lf 53332555816989) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384611) (lf 1663171) (lf 9150666052579048063176)) (node (node (lf 114909770817677) (lf 138548935098396) (lf 114909770817677) (lf 114909770817677)) (lf 7315267629) (lf 14832771277) (lf 134156727763122)) (node (node (lf 10330428900450345598996) (lf 548918) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 133603213615283) (lf 1761367) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 131955757547606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399648923) (lf 139103053766813) (lf 3178821))) (node (node (node (lf 10403045515) (lf 105562780467216) (lf 10403045515) (lf 10403045515)) (lf 88859811120682653817520134) (lf 5839069255) (lf 1062978719843958954)) (node (node (lf 5570224147) (lf 131951999451166) (lf 5570224147) (lf 5570224147)) (lf 1360113478899417126) (lf 5436416017) (lf 139104664330421)) (node (node (lf 32437539397643) (lf 117660227125306) (lf 32437539397643) (lf 32437539397643)) (lf 12148170901) (lf 16711868617) (lf 3391773)) (node (node (lf 35736342749213) (lf 128657893703776) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311925) (lf 193520556802128) (lf 3277139))) (node (node (node (lf 918820095555379338) (lf 95667712540696) (lf 918820095555379338) (lf 918820095555379338)) (lf 11342766217) (lf 7047028745) (lf 132507057627309)) (node (node (lf 46731190542357) (lf 14631067738) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 1080987069898621072) (lf 2039929)) (node (node (lf 102814874558603) (lf 15369502784) (lf 102814874558603) (lf 102814874558603)) (lf 1515577) (lf 1558296054712647706) (lf 3211559)) (node (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 860261) (lf 3539297))))) (node (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 88521357598865) (lf 136355146301546) (lf 88521357598865) (lf 88521357598865)) (lf 9298023808194401697964) (lf 1941733)) (node (node (lf 1140973575) (lf 13087473688) (lf 1140973575) (lf 1140973575)) (lf 12416524425) (lf 13490512009) (lf 9298226494919463764140)) (node (node (lf 117108525703317) (lf 15704342563) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 120410953392339) (lf 136905641238713)) (node (node (lf 120409073901723) (lf 136352327729216) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 121510733373595) (lf 3326251))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (lf 319523) (lf 12953559201) (lf 62129454243913)) (node (node (lf 44532435656719) (lf 105563585773596) (lf 44532435656719) (lf 44532435656719)) (lf 129205167055019) (lf 981896882577490058) (lf 7852679267)) (node (node (lf 118207768879251) (lf 119858445107246) (lf 118207768879251) (lf 118207768879251)) (lf 132503030800529) (lf 6241820693) (lf 139104060407996)) (node (node (lf 103914386186389) (lf 16241942642) (lf 103914386186389) (lf 103914386186389)) (lf 1531963) (lf 53332555767837) (lf 3506491))) (node (node (node (lf 900812294652502150) (lf 3416479) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 1646787) (lf 59930564976683)) (node (node (lf 7674566190327676371080) (lf 102265185058846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611234445) (lf 15906480269) (lf 68727329415221)) (node (node (lf 12416393367) (lf 827446) (lf 12416393367) (lf 12416393367)) (lf 8929061900174174208146) (lf 14430134471) (lf 3293453)) (node (node (lf 1288047087694594070) (lf 14630559834) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 846779546229620890) (lf 139103322218653) (lf 3211591))) (node (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (lf 1035923583015338118) (lf 98531217821732469624815622) (lf 68727060930605)) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 62128917192721) (lf 991347)) (node (node (lf 50029859659787) (lf 126456320278586) (lf 50029859659787) (lf 50029859659787)) (lf 12685058197) (lf 16711852185) (lf 3440927)) (node (node (lf 35736342749201) (lf 15435874405) (lf 35736342749201) (lf 35736342749201)) (lf 95509714830349899516968988) (lf 15101305041) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 106113677893785) (lf 138554572243056) (lf 106113677893785) (lf 106113677893785)) (lf 1532079) (lf 7047274535)) (node (node (lf 25840603750411) (lf 15369175064) (lf 25840603750411) (lf 25840603750411)) (lf 1400875) (lf 1908937) (lf 1657386792527921232)) (node (node (lf 17044108140563) (lf 16241279011) (lf 17044108140563) (lf 17044108140563)) (lf 97318524526737) (lf 133605361377491) (lf 2072701)) (node (node (lf 8043618172539944263826) (lf 14630469699) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 66524816023593) (lf 120960977551514) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (lf 1368227) (lf 869298094524989600) (lf 136905372803303)) (node (node (lf 79724190736521) (lf 123155772080156) (lf 79724190736521) (lf 79724190736521)) (lf 8633859947400709554314) (lf 6241787981) (lf 7718330419)) (node (node (lf 118208171532435) (lf 128654538260526) (lf 118208171532435) (lf 118208171532435)) (lf 8855234388183685070992) (lf 16443416787) (lf 3195139)) (node (node (lf 103914386137229) (lf 16913031292) (lf 103914386137229) (lf 103914386137229)) (lf 1414163272303001626) (lf 123709890977997) (lf 3375425))) (node (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (lf 1026919682631073954) (lf 1745097) (lf 1630361895557480490)) (node (node (lf 7674638256168252833928) (lf 117658348077086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906250925) (lf 183623811153934) (lf 136905641320661)) (node (node (lf 10805780617) (lf 16107044918) (lf 10805780617) (lf 10805780617)) (lf 4094074931) (lf 118211594469526) (lf 3211543)) (node (node (lf 88521357582479) (lf 131956025983066) (lf 88521357582479) (lf 88521357582479)) (lf 35738222026781) (lf 8265136760400524181660) (lf 3162443))) (node (node (node (lf 9887797121271134789642) (lf 131951059927056) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7046766631) (lf 963880284776317062) (lf 132507057873101)) (node (node (lf 14161207443) (lf 12483584058) (lf 14161207443) (lf 14161207443)) (lf 11745452175) (lf 132506252353737) (lf 942183)) (node (node (lf 85231410240267290920763402) (lf 136351925076026) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 3825655859) (lf 16711753881) (lf 3178789)) (node (node (lf 35736342732825) (lf 16108003440) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 1859683) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (lf 123708011454621) (lf 1581121) (lf 128108608413863)) (node (node (lf 3154370575) (lf 133051108442136) (lf 3154370575) (lf 3154370575)) (lf 58827026554891) (lf 7181393995) (lf 132507057856689)) (node (node (lf 47832447000599) (lf 16912449571) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783057) (lf 8929206034056162730178) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 1876163) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 53332555817045) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (lf 368681) (lf 680003) (lf 136904835915945)) (node (node (lf 114908697059465) (lf 131951865233436) (lf 114908697059465) (lf 114908697059465)) (lf 4094009387) (lf 14832738507) (lf 133605898215603)) (node (node (lf 1253401) (lf 138550143057966) (lf 1253401) (lf 1253401)) (lf 32439284424723) (lf 1745045) (lf 3326211)) (node (node (lf 8117288054694580748428) (lf 15369683030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107371) (lf 121510733455517) (lf 3506497))) (node (node (node (lf 10403029131) (lf 95667175669776) (lf 10403029131) (lf 10403029131)) (lf 30239724199943) (lf 1876181) (lf 129758144512170)) (node (node (lf 5570207763) (lf 15369224222) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486540) (lf 6510223437) (lf 134706483601589)) (node (node (lf 32437673631771) (lf 105565599039546) (lf 32437673631771) (lf 32437673631771)) (lf 4094074901) (lf 15101255881) (lf 3522841)) (node (node (lf 1318945) (lf 15033213024) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 9298167940976408625308) (lf 3457359))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 7046897705) (lf 7047028807) (lf 130307900154029)) (node (node (lf 7748434236364146507923) (lf 14362001443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622125) (lf 1080987069898653896) (lf 843831)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 3691405335) (lf 1794139) (lf 3309861)) (node (node (lf 53330676293661) (lf 16644874360) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 8929260084949279064226) (lf 3473761)))) (node (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 123708011454609) (lf 1441187618913386528) (lf 127558852591782)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 90068884532266470469812234) (lf 120410282221707) (lf 132506990543024)) (node (node (lf 47830836371463) (lf 105564793733166) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607917) (lf 1744981) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 15705071722) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184537) (lf 51133398294557) (lf 3211577))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 1728707) (lf 8855486620552901755048)) (node (node (lf 114910844559501) (lf 10603487262) (lf 114910844559501) (lf 114910844559501)) (lf 7315365933) (lf 15906513101) (lf 1099011914909499570)) (node (node (lf 10330428900450345598984) (lf 1597494) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 133602810945683) (lf 5839151175) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 133055269191766) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12550824107) (lf 139103322218709) (lf 3195205))) (node (node (node (lf 11476787339) (lf 9664225296) (lf 11476787339) (lf 11476787339)) (lf 127005338443943) (lf 6912811079) (lf 129207784521898)) (node (node (lf 3422773267) (lf 133051511095326) (lf 3422773267) (lf 3422773267)) (lf 1360113478899417102) (lf 7584096337) (lf 9298276040563618513108)) (node (node (lf 50031738724379) (lf 119859250413626) (lf 50031738724379) (lf 50031738724379)) (lf 16443154611) (lf 14430052505) (lf 3490077)) (node (node (lf 53328528793629) (lf 131956428636256) (lf 53328528793629) (lf 53328528793629)) (lf 35738221912093) (lf 1585320401323032608) (lf 3342675))) (node (node (node (lf 918828891648401546) (lf 10200989720) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749927) (lf 12101532530700077023240) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 15033172003) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622097) (lf 1728595) (lf 8121131065)) (node (node (lf 120407060603019) (lf 126456722931776) (lf 120407060603019) (lf 120407060603019)) (lf 35737953558581) (lf 1558296054712582170) (lf 3309863)) (node (node (lf 53330676293649) (lf 133056342933606) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472861) (lf 893029) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a334c5ff0cd1 0x217250bc303061a 0x285e50b88570602 0x278c50cc4df0999) (w 0x122422c4a1b941a 0x287e04482de943b 0x1ebc3b1c84f0ec5 0x1eba511c1c71443)) (q (w 0x288420f4a25909e 0x28a60b481c6944f 0x10843dcc7410f71 0x108439f87b69457) (w 0x20f441d4a2d8ed6 0x28be0b489609077 0x1162518c5f30c31 0x213c3c44a338abe))) (q (q (w 0x28de0f585e4946b 0x72c51cc7630fe1 0x28f642787a09477 0x1e2251fc1ff0bc9) (w 0x9fc3214a41944a 0x291625a8a1c9487 0x1db2523c84f1041 0x1fec3a5476d8e82)) (q (w 0x292651a88208e97 0x22da525c3010841 0x1da2526c9cf0b3a 0x722527c78f104e) (w 0x294e0f58a5182d2 0x295649a86eb1249 0x295e37586f912a5 0x29664e086ed1281)))) (q (q (q (w 0x1bb44a54a5b94ae 0x1bdc5004a5d8dd2 0xb7a500ca5d12a6 0x79c4334a5d852a) (w 0xd0400c4a5f83d6 0x20fc3ca4a618466 0x8ec19d876f0f2b 0x29961e8841a94c7)) (q (w 0x11a533c3650dc9 0x44c0e54a69805a 0xd641a14a6b83ca 0x29be51e87ae94db) (w 0x7ac1e8841d075a 0x29ce336869a94e3 0x16342f6852b1489 0x1b3435e4a758b1e))) (q (q (w 0x107c51081ca94ef 0x211442387f294f3 0x103420588c294f7 0x263447c801894fb) (w 0x23241ff88e294ff 0x2a0e3fd87f89503 0x2a1e2f18a858f6e 0x209c3eb4a89883e)) (q (w 0x1f663fd87d88faf 0x2a362688a8b8f22 0x178a39dc73b0f35 0x211c3d8479b9472) (w 0x213c3f24a8f908a 0x1e9a549c7f11523 0x211c3d14a958e7e 0x1faa54cc765152f))))) (q (q (q (q (w 0x23f400c4a95952a 0x2a4442148fd9322 0x24644d780189537 0x25d44798018953b) (w 0x24044ca801891e7 0x256c47780189203 0x170c2df845891df 0x28ce2aa8a32953f)) (q (w 0x1e3a550ca85083d 0x1ed4170878f8e7a 0x182420287229547 0x2a96125824d0c0e) (w 0x1e263a1878905c1 0x63e0c8800f031d 0x64600980170319 0x240e22c89030031))) (q (q (w 0x2a9e21e843f0b11 0xeba3ccc84f0f31 0x18243904aa98666 0x213c3f04aab8c0e) (w 0x2ab607581348fc3 0x25dc557c6f91275 0x231437c88ce9563 0x24fc47580189567)) (q (w 0x1e4e3a0879291d7 0x25dc4a083851381 0x2ade37c8954956b 0x1fc255cc5b908b1) (w 0x211c42247e18fc2 0x1cfe39f876a9577 0x1dae4648a8911a5 0x25144bd838513c5)))) (q (q (q (w 0x26cc37589e2957b 0x26dc47c824e957f 0x2b063de844491f3 0x2b0e30386090e45) (w 0x24664fc8919049d 0x2b1646786eb11c1 0x156c563c56d14b5 0x231437688e09593)) (q (w 0x8ec39c87789597 0x180c30486ba8e73 0x2b3651a87f08ef3 0x153a567c4111271) (w 0x196a568c43b087e 0x1bb44c342a7854e 0x1bb44f14ad39276 0x1aea56bc94515ab))) (q (q (w 0x18c00c4ad98d9a 0x2b762f9865695b7 0x1f4a56fcaa3083d 0x2b8e3f88ae1909e) (w 0x283a572c8470fcd 0x1da2573c9370632 0x2bae2688ae98fae 0x2bb64de862f1371)) (q (w 0x187a577c6790d3d 0x42a578c25f0c66 0x42e1b3853b0362 0x2bce1e883cf1179) (w 0x6257aca2d0395 0x6da57bc8e71246 0x182435c4af98b76 0x293c0e54afb8c06)))))) (q (q (q (q (q (w 0x9fc3504afd85c2 0x122c3204aff84f2 0x1c32580c69f0d3a 0x1a82581c6050c12) (w 0x2092582c489091e 0x2c2634a8b078e7a 0x22bc4f285a31389 0xb14169865a9617)) (q (w 0x181c25f8688961b 0x2c46427880e961f 0x2c4e1ec82950761 0x108258ac2ff0841) (w 0x28944074aa39546 0xe9258bc41d101f 0x210a58cc2430492 0x181c3434b1b9622))) (q (q (w 0x2c7e53783ae963b 0x20fc3954b21883a 0x8ec002876f1647 0x2c9e1488297164b) (w 0xb8a594c2f50d3d 0x290420f4b2b852a 0x1cac0024b2d85be 0x2aec411472b8e5a)) (q (w 0x208e36187128e5b 0x1e2a597c1831201 0x1e8e3d18b31908e 0x2cce1c183851131) (w 0x24d2537ca6f0761 0x24e259ac96f052a 0x61c2c64b378706 0x1d063a087a89673)))) (q (q (q (w 0x17de11a86030bed 0x197a3d4ca3d1085 0x1c4a59dc06300ca 0x18432f4b3d8cc2) (w 0x19b432b4b3f80be 0x1f4e52387d29683 0x1cf6412873d0f69 0x2ae2412c66d0e41)) (q (w 0x2ae62c48a478b6a 0x16325a1c0171465 0x209c4094b458312 0x1c9c1b48720968f) (w 0x2d2e19c83ae9693 0x20425a6c2950c99 0x19843934b4f908e 0x18c434d4b518792))) (q (q (w 0x292652482de96a7 0x164a408cb311021 0x1f3a598c43d087e 0x1b6439247cf907e) (w 0x24c417f886e96ab 0x2d6616c830116af 0x1c5a5abca1716ad 0xe1c4c34b5b8cc6)) (q (w 0x2d762878592870f 0x11625afc6630d25 0xf644534b618b5e 0xdc01d854e96c7) (w 0x2d9e299845896cb 0x16325b4c4bd0912 0xa143204b6b896e 0x1162320c69b0d3e))))) (q (q (q (q (w 0x155c22c4b6d8a6a 0x8142f64b6f8aa2 0x2dce2b4845896e3 0x2ca25bac48308b1) (w 0xd6c2024b778cc2 0x16b62d68b6096f3 0x21ee443887b0031 0x1d0e3a188430e2d)) (q (w 0x11140028b230f79 0x1c741b486e49647 0x8f611e801896c3 0x1c32277c4ef08b1) (w 0x12242f64b7b8c46 0x2dfe29a872096fb 0x11ba2fac6030be9 0x2a842f04b818906))) (q (q (w 0x174422985d29707 0x174e27385e48ba3 0x163a5c2c7fb1051 0x1ae25c3c5b9093a) (w 0x14342c68b898a72 0x2e362d9858c9717 0x21625c7c4830a9d 0x3225c8c91b0112)) (q (w 0x17825c9c4bd098a 0x2e5e0e38b959472 0x71a5b5cb6b0b25 0x211c3b24b99822a) (w 0xebc54c81c89737 0x17b25cec3d103ce 0x1ae25cfc21f09d6 0x2a641d84ba18be6)))) (q (q (q (w 0x2e660ab8b991747 0x16342c480650951 0x2e9e1f1841c974b 0x1f92343c4c30d0d) (w 0x1a723a1c57b0e86 0x2b8c2ee4ba9864a 0x19225d5c4df099e 0x121c0234bad8cc6)) (q (w 0x18bc3504487805e 0x2ec65c881ca975f 0x28a43f3cb9b0fcd 0x11625cdc1690afe) (w 0x2dca5d9c56b0aca 0x13a42774b738ac6 0x125c0ac857e89df 0x1a6c1678686976b))) (q (q (w 0x209c3f446878d42 0x193c2bd88139026 0x19f422c4bb7892e 0x17925dccb050d3a) (w 0x2ef60e48bbb9472 0x71a5dfc08b09c2 0x76c43b4bc182ae 0xa40234bc390a2)) (q (w 0x15fa014c0cf0196 0x2a4c2f04bc58b36 0x19525e4c57d178f 0x2e143fc4bcb8ce6) (w 0x2e1618586908ff3 0x2e125e6c4df0d25 0x137c2f14b858c56 0x179457184cc979f))))))) (q (q (q (q (q (q (w 0x2f4e5dd81c697a3 0x24c25eac4df0d1d 0x1f0c2224bd789be 0x2f6601f81528f87) (w 0x1c5a5edc03b0c35 0x29f448f4bdd951e 0x247c1e8891c97bf 0x2f8e37a892c97c3)) (q (w 0xab25f2c2ab14c1 0x71a5f3c343001e 0x1ee45d34be99472 0x1eec3ce4beb8ffa) (w 0x2fb637b891a8f3b 0x10445f04bef925a 0xeba5f0c8c314fa 0x2f8c4924bf187b2))) (q (q (w 0x1a3c3fc85dc97c7 0x2fd61e282ac97e7 0x246a5fbc1d70bd9 0x1b3c5fcc9350dda) (w 0x2fee5f785f30d72 0x2fd25fec46f0c31 0x2f945f34bf580c6 0x18dc30c861b0076)) (q (w 0x197c1af824f0dca 0x2fbc2f986b90d82 0x116425c86730cee 0x248c49588e717f6) (w 0x2fee54985e297cf 0x11143ff883f0f79 0x116433b824e8f7b 0x197a5ffc52f0da2)))) (q (q (q (w 0x14ac22c4c01855a 0x215a602c6731807 0x178427381d7019e 0x211442387f30bba) (w 0x163a603c59b0e22 0x301c493851515b6 0x197c130827d04f2 0x130c25f84c70c36)) (q (w 0x116449b86370972 0x1b0c29786cd17fe 0x1984491892b11ce 0x2b6e5f785f317ce) (w 0x188c603c5470c31 0x248c28c84df17e6 0x2b6c35d80f50cc2 0x30265f38bef0be6))) (q (q (w 0x1fc4605c4df0bb9 0x303e3f2884f181b 0xb2432f84950af6 0x166c60484530d12) (w 0x2f9c27f892b0aee 0x1c3c4988bef0be6 0x197c5fa858e9813 0x116425c84c30cee)) (q (w 0x1aec49385f30a1a 0x2fbc2f98adb1812 0x2f9c60289371262 0x2b6e473892b1246) (w 0x146431b800917f9 0x17cc473852f17fe 0x2f9c2ac857717de 0x14625fac92b1246))))) (q (q (q (q (w 0x2fd435d80f50a56 0x15645f785f30aee 0x248c5f38adb1252 0x18c1e182ac95b7) (w 0x130c33b865f0b1e 0x249c28684590972 0x248c49588e715b6 0xf0e5f785f317ce)) (q (w 0x211c56dc7f31815 0xec2374845908a 0x18825fac6190c36 0x2f9a521c6191486) (w 0x17cc5218a550a8e 0xf0e1e18bef1256 0x188252ac4a71801 0x2954003846f04ca))) (q (q (w 0x2fd4319824f067a 0x142429786bb0be6 0x19c433784590a1a 0x248c49588e70786) (w 0xf0e5f785f317ce 0xecc52ac16917c1 0x1b343904be7875a 0xa3c24a865a97fb)) (q (w 0x30060b483b297ff 0x1622602c1ff10ad 0x15fa604c49d0b5e 0x1f042224c0b82d2) (w 0x304624e85888f83 0x1ae4360835f0dc9 0x305639e841e9827 0x2f7e0f281fd17bd)))) (q (q (q (w 0x305e2678ae30bc5 0x2f9c48e4c198116 0x2f9e199828f077e 0x164a60dc7fb0fd5) (w 0x28943f24c1d8316 0x16d439047e5883a 0x28965f585e08b6b 0x195c32a8067094d)) (q (w 0x307e2df872097d7 0x1c8449b4c218da6 0x17b2611c5950b36 0x2a7c3904c258a66) (w 0xeec16282ac984f 0x3c41e283429853 0x248c47384a70b1a 0xd7c229853900ce))) (q (q (w 0x2fd21e2c6b90d82 0x1c9c60985590e0a 0x24ac1e28459096e 0x19c61486b91246) (w 0x2b742f986c10caa 0x30ae47383c317de 0x1fac38a8a551789 0x1e9c42787fb1086)) (q (w 0xefc5f3891d0f42 0xf1456e47a18b36 0x2fbc1e185f30caa 0x1c9c3d08936878b) (w 0x116424e84b7124e 0x24ac6158929078a 0x125435c86c31246 0x1b0432a80671852)))))) (q (q (q (q (q (w 0xf0c5f78add0be6 0x18bc34d43c591ce 0x1fae04581c88f43 0x722427c3830841) (w 0x17da473c08b15d6 0x9f453445f78882 0x17d611a85f4923b 0x9921a3c233068d)) (q (w 0x8bc1334265845e 0x1b7e30486de84cf 0x1b8228cc43f0a31 0x182437146e18c12) (w 0x17e611a85f88dc7 0x1472237c43b08dd 0x8c4156451d887e 0xabe11882ae855b))) (q (q (w 0x145a253c43d094d 0x10fc28d4517887e 0xd2611983488a37 0xd12238c43b08e1) (w 0x8cc1a143458466 0x29563048a668687 0xac2372c6090dc9 0x181c34242b18462)) (q (w 0x12a621e84a88d0b 0x12aa252c43d0949 0x10f452244ab887a 0x18f6302863c948b) (w 0x190a31fc6050c7d 0x181c34446438c0a 0x1a0630386808d13 0x29b2341c6070d05)))) (q (q (q (w 0x105c5ab4a678466 0x29b621d8b8094d3 0x30a2575c53916c1 0x8a414e4b578466) (w 0x119e2198466853b 0xa7a24dc4350935 0x17f4316429f8452 0x1b2e30086ca8c5b)) (q (w 0x19aa19dc22b0675 0x10dc282466b8bfe 0xa6e114829a8a0b 0x17c212ec22704b9) (w 0x8ac53145f1845a 0x2c9e1148b2694c7 0x1239ac7350009 0x1cbc00247378e6e))) (q (q (w 0x1cc639880048e5f 0x8ea002c7330009 0x1dc411d47338ede 0x1dc63b9823a8edf) (w 0x8ea3b9c7750475 0x1efc222423b8eee 0x11fe3e6847e888b 0x1bea3bac8370df5)) (q (w 0x20e437d47779066 0x1d76423875c8df7 0x1d223a9c83d0ea5 0x1fec3aa4749904e) (w 0x1d7e3fd875e8eab 0x1d5a3a6c7bb0e99 0x1eec3b047578f76 0x1eee41f87fe8ec3))))) (q (q (q (q (w 0x1dea3dfc83f0f89 0x2104400477b907e 0x1d1642087448f8b 0x1dba397c8410e5d) (w 0x2104222476f9082 0x1f3641a8802888b 0x1dc2398c8350e61 0x207c0024771906a)) (q (w 0x1dce40f8772800b 0x1f223a3c7ef0e8d 0x1fbc39a47c98fde 0x1f063f787c08e6b) (w 0x1e1a3c0c7ad0f01 0x1eb439b47878f5a 0x8be11780188e6f 0x62120c2410031))) (q (q (w 0x8c400c4235846a 0x8ce11980188463 0x6211fc23f0031 0x241400c47ad9182) (w 0x1fee48880188fdf 0x623ffc90d0031 0x245400c4801913e 0x6648480189007)) (q (w 0x93a005c00b049d 0x5412740118022 0x93e47a824e802b 0x17c62fd84390be1) (w 0x17e240fc4410be9 0x182457545f98c06 0x8d62208234904f 0x1eb2127c997049d)))) (q (q (q (w 0x266c3f747ad919a 0x1fee4d387fa8fdf 0x20023ffc9a30ffd 0x26ac40148019152) (w 0x664cf80189007 0x2efa419c1d91731 0x9241a1483583d2 0x20de07a83bf055a)) (q (w 0x3d4119846d0a31 0x20f657287d49073 0x2fc241fca97075d 0x2c119484182be) (w 0x16542f648478022 0x230624b8580913f 0x1aea47ac3cf0839 0x1a7a482c51901ea))) (q (q (w 0x19e461349098986 0x244624b8b9a921b 0x1a4a48ac3ab0c99 0x7224cbc41f0e7a) (w 0x55c1d7499f8fce 0x20fe41f876495d7 0x1b025b0c52d1711 0x722297c6bb0a5e)) (q (w 0x2e262698b8195d2 0x2e6649286f91235 0x1a6c35082cf1639 0x2f9e3f38580977f) (w 0x2fc639282d30d09 0xf8439c4c1f983e 0x1c5c54d857e9853 0x30ae1ec85a302be)))))))) (q (q (q (q (q (q (q (w 0x1176231845d1645 0x2ed260ac3d11829 0x2c1c3494c2d8b46 0x30c62f78648985f) (w 0x1462619cbdd083d 0x17bc3604c3581de 0x13ac10a85ec986f 0x15645fc4c398b8a)) (q (w 0x30f60aa81ba9877 0x2bda61dcc3b1731 0x2bde00880150016 0xccc61fc4ff0d79) (w 0x2e065c084ce9883 0x240c94c438116 0x22c2718b808327 0xccc27f8c36988b))) (q (q (w 0x311e3178686986f 0x312633184971855 0x1a8433082f51865 0x1c9a619c62f0d36) (w 0x12e43934c4b87d6 0x31360aa83c90b1e 0x1c52627c46d0a9d 0x1ee420e4c519576)) (q (w 0x198c24b874298a7 0x24cc379891a8e87 0x3156330869e9267 0x1c9262bca210839) (w 0xb243444c5987ea 0x1a3a62ec65f18b7 0x1d044204c5f8cc6 0x1b645f8872098c3)))) (q (q (q (w 0x12540aa858e97e3 0x319624a858898c7 0x319e210873d0d29 0x31a60ac85a30af9) (w 0x1b82635c3690e4d 0x39408446e186d2 0x153a636c1bf0376 0x1b843934c6f806a)) (q (w 0x12dc32a46e18e42 0x13b4602841e98e3 0x301634e869b05ea 0x28fa618c6611861) (w 0x13b43db88571506 0x2bda51fc69b180a 0x135451f4af79256 0x247c57b86330d36))) (q (q (w 0x1b541e483ff0806 0x165433c8c230e4e 0x2e0a51fc59d1142 0x942334c0583ee) (w 0x31d604a8b2298e7 0x116263bca830bb9 0x15ea63cc5c90b96 0x17cc27f8655092a)) (q (w 0x1ee43ed4c7b878a 0x207639c881c98fb 0x2dfa63fc28f15b9 0x2c5c3244b7f8a66) (w 0x32060fe841c962f 0x1862641cabb0e21 0x321e2348c858c62 0x1862644c4ff0af9))))) (q (q (q (q (w 0x11345f54c8b88d2 0x323e2f98c86991b 0x324624284810d35 0x324e34f848b0d39) (w 0x31ce2678c730999 0x304a64ac3290d41 0x110c6394c978be6 0x1cbc3ee87c70a0a)) (q (w 0x13401280e1000a 0x1334267857f0af6 0x17743f88ae11522 0x32662f986548887) (w 0x326e36985090d71 0x1cda64ec4690c3d 0x134426680510042 0x327e251858e8043))) (q (q (w 0x127432a4ca182fe 0x14424d4ca38cde 0x31a652c4d1099a 0xca42174ca78976) (w 0x203639c880c9953 0x1782655c7190d35 0x32be38a8cad94f6 0x1074658ca850bc1)) (q (w 0x32d616282ac9967 0x133a65bc17f16b9 0x1b0c35d4cb9892a 0x1884242861a9977) (w 0x32fe1dc8726997b 0x1b92660c3cf1809 0x12dc5f54cc386d2 0x153a5f5c5f31932)))) (q (q (q (w 0x331e22d8cc5821a 0x71a1dec3bd0e4d 0x123c5394cc98f36 0x3cc28d4ccb8912) (w 0x13bc2f64ccd8b1e 0x129c0078518999f 0x334e2a88cce99a3 0x33562268631177d)) (q (w 0x1b8266bc4950b1d 0x17bc65d4cd98cf2 0x20c639c88309977 0xeb266dc37d0839) (w 0x16dc22c4cdd851e 0x130c62d45b78b76 0x1c3262dc6550cbe 0x1c541be8cdf8d86))) (q (q (w 0x1fcc3dc8abb083a 0x30cc26a85e30ffa 0x1dc43c1829c9867 0x30ce3178c3299c3) (w 0xf642f18a7b0e2d 0xec1324a7b8b56 0x339633c872099c7 0x338e30d8ce30c31)) (q (w 0x1162673c37d0841 0x154c22c4ce98c72 0x18d46454ceb8aba 0x18642418bf49917) (w 0x339e3dc8ce699db 0x33be2b7856708b1 0x1a6a63ac09118e9 0x33342c44cf18cde)))))) (q (q (q (q (q (w 0x19d45868726999b 0x33d61e8841c99e7 0x107a67bc17b0b19 0x31945e84cf987a2) (w 0x2f2a632c45b0a8e 0xfbc3924bcb893a 0x19cc65f4cfb8db6 0x188c30c4cbf970e)) (q (w 0x33fe201872699fb 0xb0c1954d018cea 0x305660a86949a07 0x3416200840315ed) (w 0x1c92683c3d11705 0x16542ce88a11a0a 0x342626a86a09a0b 0x24c2678c4ef19e1))) (q (q (w 0xf0c3178c7b181e 0x123c2cd8c0f97de 0x1bd464c892c98f7 0x249c287849d124a) (w 0xf0c295845918f6 0x24ac491848f078a 0x33b42a383c498f7 0x248c51885f30906)) (q (w 0x2fe463d83c597de 0x14543604bef9266 0x24a45f7893698f7 0xf0c6118c0e97df) (w 0x24a436683c5091e 0x303e5238bfc878b 0xf0e49589230786 0x123c2ae8a3117c5)))) (q (q (q (w 0xf1449383c30906 0xf0e5fc893317de 0x24b4221862f17ad 0x2fca1e2c8e51242) (w 0xf125ebc4df0cc6 0x24cc352853d17da 0x2fe4497859b092e 0x2fbc3178be297df)) (q (w 0x2fe43118bd71262 0x1c325f1c59b125e 0x178436887fd19ce 0xc8419381fd15ee) (w 0x3254350891f05ea 0x137c270893110ae 0x2394490844309aa 0x110e5fc89330d4a))) (q (q (w 0x2fe42b0887d17da 0x239624b859b0a7a 0x1a8a3f2c3d10fc9 0x24ba5f7c67d0642) (w 0x30ca472cbe311ca 0x122466a4be387a2 0x24dc4728b9897e7 0x3412472c9290786)) (q (w 0xf1649683c50c6e 0x1074611ca850bc9 0xffc26f891f03fa 0x1c9445089310792) (w 0xdf42ca859d147e 0x24b41e2870d0886 0x33ac2b0887d17da 0x1a9449589230a7a))))) (q (q (q (q (w 0x2fe4366892f092e 0xb4c39243c59266 0x23941e28b988887 0x178a1e2c3c31252) (w 0x18bc2fa48e58ff2 0x1c145eb86b91262 0x247e49789230c46 0xd6407883c10685)) (q (w 0x71a496c70d0d7a 0x1c545f0892f8226 0x1ff43f9876d1576 0x28fe5ef891b0bc2) (w 0x2f7e26184b90b11 0x215c1938bef15ed 0x215e26a84e10d46 0x247c49686c3147d))) (q (q (w 0x2dac0aa856110fa 0x248c4958bf919d6 0x2ff248fc9330a1e 0x247c49b8a3f8b72) (w 0x248c2878ceb17be 0x2e644998bf91256 0xf1449383c31252 0x43426f8bd2923f)) (q (w 0x1854317854f1262 0x248c38286b90bea 0x17d62b0887d03ca 0x5546328cc517a5) (w 0x1b4442b4be18b1a 0x2f8426f8931125a 0x5dc46181e50bea 0x16345ef887d02aa)))) (q (q (q (w 0x248c2878ceb0ac2 0x1ef42f845f59256 0x215e54188148f7b 0x16ac45085f51731) (w 0x24a45fc8933126e 0x16541e289270786 0x2f7c67543c3923e 0x2ff45cc85f58a1e)) (q (w 0x248c48f85950786 0xf144938bf91256 0x12f422c43c39266 0x228626f8c5e878b) (w 0x247e368833d0d79 0x17d667585f5147d 0x1c8a491c0770189 0x19e45fe49298cf6))) (q (q (w 0x24ae2868a4708b2 0x322a482c9050d71 0x30ec1e1492d8be6 0x24c600381328787) (w 0x1162499c2850c7d 0x19e467749378cde 0x2e6616482ac947f 0x11625f0c6750e45)) (q (w 0x1fe43494bed97e2 0x2fc62db858e97df 0x1b8622c86730dc1 0x173a5fcc6c50e29) (w 0xc2c39c4c5f889e 0x4840e54c65860e 0x339e1a68a629917 0x20be3e0882f0d95))))))) (q (q (q (q (q (q (w 0x187a682c4b716cd 0x20c43654d0b8c46 0x343636786b89063 0x12e434d4d0f8a12) (w 0x344e5ca8a509a23 0x19b46658b7f08b1 0x28ae51587fc96ff 0x15c268ac2810d41)) (q (w 0x15c268bc44d08a6 0xd6c1a14d19891e 0x34466888bbe9a37 0x17925d4c6331751) (w 0x347e3478d1d8ff2 0x1472690c51519ed 0x123c5214d238a56 0x114c66c4d258c32))) (q (q (w 0x349e13c826499b3 0x139c2e987f90d29 0x34ae0b881d49a53 0x1b82696ca950761) (w 0x44c5cd46e1953e 0x34c65b487209a5f 0x17b4699c569153d 0x34de36a87249a6b)) (q (w 0x34e622c84c30d35 0x19e439087050d35 0x1b8e29a86e29a77 0x2fbc2e94d3d8e1a) (w 0x137c34a4bef89ce 0x123c14286429a7f 0x350e0af857c9a83 0x341a6a2c5f31485)))) (q (q (q (w 0x5c44754d078b36 0x28962d58a249a8f 0x2e0a6a4c6bd12a1 0x254a6a5c3e30b56) (w 0xf3c20f4d4d8722 0x166c5438cf89a9f 0x354e2f9865e9aa3 0x15fa6aac3e312a9)) (q (w 0x5cc6a34d57892e 0x1b0c3628d489a8f 0x356639e8b5e9a93 0x1cda1c8c3911965) (w 0x10726adc16102ca 0xd5438a4d5d87ba 0x1cca6afc3dd083a 0x33e26b0c2f705f6))) (q (q (w 0x1cd26b1c3d114de 0x11626b2c16302ce 0x33026b3c5c50b82 0xe2420e4d698b3a) (w 0x17245aa4d6b8796 0x2bbe2768aee96ab 0x35b617b82fb0475 0x252400a801111d5)) (q (w 0x170c6aa88a29adf 0xbac6934d558b8a 0x16745e442eb8066 0x35be0058d6e9ae3) (w 0x187a67ec5ef19f9 0x14ac35c4d7385d2 0x28e45284d758a6a 0x35e620988c49aef))))) (q (q (q (q (w 0x35426bdc40b1275 0x35d26bec1ff05fe 0x14ac28c4d7f8be6 0x163c07985889b03) (w 0x158c6788b729b07 0x361612f861a99e3 0x193a61ac52b1869 0x2a4c2bd4d87892e)) (q (w 0x12e42534d898bc2 0x2b8c2674d8b8cae 0x35be4a48d6e9b1b 0x121a6c7c1790371) (w 0x364606380cb0506 0x364e1fd83f71add 0x6fa6c7c1011b1d 0xa2072c1bb01ca))) (q (q (w 0xa6067828b0926 0x365616582cf0e4d 0x317664c85f318b9 0x33b46cbc48f08b1) (w 0x31ea6ccc5f31afe 0x31ee49f88eb14c2 0x366e19e86d10d75 0x2c4a6cec2cb0d3d)) (q (w 0xe6c6b74d9f82be 0x5640e44da1872a 0x3696261865a9b47 0xe0c55e85611119) (w 0x2c4c3d48b5a957b 0x291c2c64da787b2 0x2d7c14a8a489b53 0x36ae25a84f89493)))) (q (q (q (w 0x36b622c85330b19 0x24026d7ca6f083d 0x3b41194db18262 0x163c29683c49b67) (w 0xd7c1a143c58b26 0x11c26dac6c10d72 0x36e62a78db78906 0x1b026ddc50f0d81)) (q (w 0x36f628786b906be 0x1b026dfc2b71649 0x37062878dbd0686 0x33e26d6cb6b1b59) (w 0x23f26acc30d1ab2 0x9926e1c131025e 0x371630c862104fe 0x107a6e3c1fd1115))) (q (q (w 0x25126e4c3cf03e6 0x6145974abd957a 0x372e5c78dac965f 0xeb26e6c4691b89) (w 0x2e6432a47a38f46 0x10344bd4b998cbe 0x2046408864c9b9f 0x21ea6e8c48f0c3d)) (q (w 0x2c926e9c889025e 0x2d7a12ac25b04aa 0x130c2e7425b91ca 0x216a6eac7250e46) (w 0x2c0c4fb4dd78606 0x376e180884e9bb3 0x36da6eeca4105b9 0x18826dbc54f006a)))))) (q (q (q (q (q (w 0x36b26efc033006a 0x36b6568854f08d2 0x37860bb85bd0b1d 0xeb26f1c62f0c35) (w 0x24da19ac33507aa 0x379634f8937960a 0x181c2c18ceb1209 0xed432b865f0e4a)) (q (w 0x1ae421f86bb077e 0x365c3864de78d9a 0x365e1a18a67049a 0x1ae407a843f1bce) (w 0xd0a6f3c6cd0d76 0x12dc1ad865d0776 0x197633987210e46 0x3d432e8d751bcd))) (q (q (w 0x197636686bb0d72 0x90c14086a10d11 0x2914247870d0746 0x197c3038cef08b2) (w 0xefc6cd84090cae 0x3d421f865d1b2e 0x365e6ba86bb0d72 0x379e32b84b90cbd)) (q (w 0x283c6f4c08b1739 0x21bc4b588dd1306 0x239c60a88e29bd7 0x218a60ac4e3061a) (w 0x239a6f6cc150df2 0x216c4638def89c6 0x37b460a88589be3 0x75c6f58df11562)))) (q (q (q (w 0x3242f68155182b 0x20e424385730b1e 0x104c310845b08da 0x8c41568ddf04c6) (w 0x924122843f0666 0x121e07a83bf0686 0xaa46e2854708dd 0x30540a94deb800e)) (q (w 0xd745338333090e 0x324236803908b6 0x5546ef82e7005e 0x98c31088390b1e) (w 0xab4209843f0462 0x3d41df83430492 0x18fc6f582ad0816 0x12fc25c84c70cde))) (q (q (w 0x924122844d0986 0x3d46f383bf0686 0x188431f44878c46 0x151c17382ed0d3e) (w 0x128425a8905055a 0x1c342438655093a 0xd0c53382450492 0x365c2268de7077e)) (q (w 0x1aec35c80f50cba 0x25c42a44879aea 0x138c34a4839811a 0x347e26f8d1e982b) (w 0x17926cbc4e310cd 0x2bd26c6c4df1b1a 0x1e40674deb8602 0x23240f4885c9bdb))))) (q (q (q (q (w 0x16ac2f04df192f6 0x37d60898af49be7 0x37de4a186f91361 0x23146fcc6f711b1) (w 0x37f626f84ce9bf7 0x1fea6ffc0971191 0x38064f980110016 0x2594008800b11dd)) (q (w 0x138c34f894e9c07 0x20f42674e0589aa 0x380e00a8e02907b 0x235c00580110f59) (w 0x38263e984ce9c0f 0x381e46b80151c0d 0x2c008801511e5 0x14bc52a4e0b92fa))) (q (q (w 0x12fc58e4a558d76 0x383634e86a1163b 0x383e2708497182d 0x186a708c5f30c41) (w 0x14b428c4e138be6 0x164c5b584a89c2b 0x110e22187209c2f 0x38662cd859d1179)) (q (w 0x13e270dc4df0bc9 0x13bc3504e1d88a6 0x25842ce88a49c3f 0x388e57084ce9c43) (w 0x17c2712c66d0d39 0x1332713c739100e 0x125c2674e29892e 0x17b426081be9c57)))) (q (q (q (w 0x144c6dc4e2d8b8a 0x38c627085e49c5f 0x386445685ab13a9 0x38ce36687229c33) (w 0x30fa71ac4c30d09 0x38645854c3f8d86 0x386633188da9617 0x38d63918e350e49)) (q (w 0x2b143788bfd11bd 0x13c422c4ac5919e 0xb247034e3789d6 0x2a7c52385ce9c73) (w 0x38ee29c8c79097a 0x387271ec17f0b1d 0x113427e4e1d889e 0x1be446244fb89f6))) (q (q (w 0x237c71988e089fb 0x381a71fc6ef0dd2 0x3352720c321064e 0x3356227844709de) (w 0x1a8433d82791c0d 0x9e42174e438d36 0xc7c6494e4584f6 0x2a047228e070cf6)) (q (w 0x7d40ff889d1192 0x233a722c70f03ae 0x1bc446f4e478dd6 0x233c72388e10d9a) (w 0xd443df87329c8f 0x107c13a801f08ce 0x1ebc05684d10842 0x1e4451a874b0fb2))))))))) (q (q (q (q (q (q (q (q (w 0x14f426a883905c2 0x11cc3188e471c86 0x215412888d5117e 0x31ac412401f8c16) (w 0x18e435142758cda 0x1ba471f88e10596 0x31ae33d8b5311b2 0x238446f86cd1a61)) (q (w 0x235c46686e90dde 0x1c8c00f88c89c7f 0xc44165831f1186 0x187c6498e4505ea) (w 0x13cc42a8e3f11b2 0x924635848b0902 0x1c9a00fc67b0566 0x298a240c7231c76))) (q (q (w 0xd4c06b836f0d62 0x10740cf83af04e2 0x1ee43b087411792 0x57c2f1876b0ffa) (w 0x234c0fb88d50b3a 0x12d422c43539192 0x1dae28786d30b12 0x236446ac62f0d39)) (q (w 0x38ee37386ef11c2 0x13bc1a9c35311a1 0x1c7456286d30ed6 0x235c24083c909aa) (w 0x291c1a9476b919a 0x237c3b58721184e 0xff4463889d1c76 0xf241f984030596)))) (q (q (q (w 0x235c46684d50902 0x36721a9c67b0566 0x383a3b5c3530cf6 0x196c0f988db1072) (w 0xb0c42a88c31192 0x1a7c7208311063e 0x234c468889d096e 0x2a7c5238c7908b2)) (q (w 0x1c8c39385950a72 0x235c46683530ed6 0x234a1a9c67b0492 0x113c635801f09de) (w 0x7e46b88cd06a6 0x1c8a0c6c0650319 0x173a1a9c6db07de 0x65c2ec85770a66))) (q (q (w 0x1dac54f88d28ed7 0x291c63c88d1113a 0x235c46686a10c72 0x1dae1a98cfb0986) (w 0x2b1646b88cd16d1 0x23240fe8a2b0bc1 0x33bc1be839710f2 0x1b6c46b88cd0e1a)) (q (w 0x34cc4694a2b8b2a 0x1dac17a86971456 0x33ec1a984c3158a 0x1a8a3b5c8d7119a) (w 0x18ec68a4ac58502 0x31ae46688d716d2 0x2da46358cab0e19 0x31ae31d88d7119a))))) (q (q (q (q (w 0x1edc5418d090bc9 0x232443c81fd083a 0xe741d082810792 0x18ec386872506fa) (w 0x342637988c49957 0x32ac3668d1591be 0x13a469d4cab98d6 0x233465588d316e6)) (q (w 0x32ae7038c6b11ae 0x24345b9476b8ed6 0x233a486c8d7119a 0x1c8433c8ceb0dea) (w 0x236438288cd11ae 0x2ca46b44d338c5e 0x19e439183f91192 0x14cc468889d08b2))) (q (q (w 0x34cc5238c7916d2 0x1c14703890d11a6 0x235c466863b0c72 0x28aa3b5c76b118e) (w 0x2dcc46986a105ea 0x233446b8b690cf2 0x233446b8b690d36 0x24346358e06921b)) (q (w 0xe74386490d8ed6 0x1c941b0870c9457 0x1dac4868cab0db6 0x243624b88d08ed7) (w 0x2362594c4f308b1 0x6042c64c6b8c5e 0x34ce20087249957 0xa246cec48f0c85)))) (q (q (q (w 0x8e419d4e0f8e16 0x1cd43bf879704ba 0xeb41d8802301be 0x28d451e82dd05be) (w 0x8e614a841b0f5e 0x28f416f804d0761 0x8e43d7877f946a 0x1dfa11cc2950836)) (q (w 0xa54325477f852a 0x38fe2cd88d09c77 0x390624784831461 0x97c1a1800f1731) (w 0x1b043688be51c0e 0x390e2f988cd0d72 0x338a722c6370c35 0x391e12182a10c86))) (q (q (w 0x392623780090a31 0x392e23685130f59 0x393622c849d1c91 0x334428a84a30f59) (w 0x20e417a80c899a3 0x2372727c2e305ba 0x20e426884e30d42 0x38e2728c0c910aa)) (q (w 0x2fd46f38c990c6e 0x392c24184591c9a 0x1b3c2f988d7119a 0x390a71ccacb0da2) (w 0x381c31b861b0076 0x2b2c2f98c990592 0x97c5f282ac9c87 0x381c31b861b0076)))))) (q (q (q (q (q (w 0xee56585f3119a 0x286444e8c610fb5 0x3c407388d3037a 0x116c23787ad0ab2) (w 0x241a14c618666 0xb1415188c718c2 0x23443d088dd0076 0x12d425b84b90976)) (q (w 0x379c7218495093a 0x1b3c46b88cd08b2 0x17cc3608acb0da2 0xec2348ab28077) (w 0xd0a01dc8e31c72 0xec2434c6181ea 0x197201dcacb0be6 0x379c5ba4e398be6))) (q (q (w 0x1b3c368834317ca 0x1c2f988d7119a 0x2b2c71c803b001e 0x2f9656585f3090e) (w 0x9f47288a8b1c9d 0x381c58788c304f2 0xa3c16482a900b2 0x11a4668427d84a2)) (q (w 0x233432f8de708b2 0x38e401d800711ae 0x2f9429786c11596 0x116c13e4cd18be6) (w 0x186c0338c99167e 0x33441528e070c6e 0x1aec3688e390076 0x24dc2f98acb17ca)))) (q (q (q (w 0x381c31b861b04f2 0x334403382a51932 0x2f9435d852f0da2 0x23345658e390076) (w 0x116201dc5f311ae 0x317213ec66f0c62 0x1b5413e8643089a 0x1c1548dc4854b)) (q (w 0x1eb25f2c03b0be6 0x1aec15680f504c6 0x33463688d9b0d72 0xcf43d682630559) (w 0xcf635c86bb01ea 0x334419e86d70549 0x233416486531c0e 0x17cc310827f11ae))) (q (q (w 0xa965f2803b1462 0x18841248cd11595 0xcf65f2803b0be6 0x1b9236bc0091b89) (w 0x318435d852f0e0a 0xcf4703870f0546 0x28c42f9862104fe 0x1b5c1a14cd18076)) (q (w 0x233464686428daf 0x334447186cd054a 0x1b5c36085150d76 0xcf470382a30542) (w 0x28c42f9862104fe 0x208460a42a58076 0x215418182dd146a 0x124c3d68ddf0192))))) (q (q (q (q (w 0x237432182a50916 0x334447186cd003e 0x230c36b86bb0d82 0xb0c16382a10546) (w 0xa3c5f2833d1c0e 0x188413f82510c46 0x7e01d8a310be6 0x18d422c86cf090d)) (q (w 0x7c6f3803b1462 0x2b2c46688d70be6 0xee2458642803f 0xd7c35a80f5068d) (w 0xb1e24b8a08854b 0xcf62d7849f0b15 0xd1e27f8c1b1a85 0x1b5e1fd83f71c0d))) (q (q (w 0x31aa461c44d1765 0x2f964628acb0dee 0x306e1ce83971c0d 0x2364635c01f11bd) (w 0x1c3429a8936991b 0x18ec70649379c1a 0x24be0ec892e99a3 0x297c42a81ff11a5)) (q (w 0x390e03c8a3294bf 0x295a699c6d51a65 0x24fc721894119de 0x2ab2721c0791292) (w 0x12440a980c70062 0x2fac4a84e4b8ae2 0x1bd4378894d1296 0x25c5d58943092e)))) (q (q (q (w 0x6fc2ca85b70986 0x1e44a78d6f020a 0x24fc194831d0646 0x246c212842b1292) (w 0x393620688c50816 0x16dc2ef8d771285 0x177e4a4893f0b2a 0x72405587490ed1)) (q (w 0x6e40df815500d6 0x15bc27081e90bbe 0x177a6bbc56d128a 0x15bc204893909c2) (w 0x23142b6894503d2 0xc7c6b745df881a 0x1ac0dd4e4f864a 0x1d340e480ab02aa))) (q (q (w 0x139c2e987fd0eda 0x4142ef8e4f129e 0x2e4442c81e91aee 0x102c21582f51c9a) (w 0x24e420688c5084a 0x2524677856f0812 0x25142b08941127e 0x19cc39345df8ada)) (q (w 0x16ac4a689551aef 0xb7c2f082950b2a 0x1da43b1878f0fe2 0x39460ef81570392) (w 0x25142ef88a3012e 0x252449f856d19de 0x102c48d842505ea 0x102449c840d118a))))))) (q (q (q (q (q (q (w 0x394e04b891a8bbf 0x395620688c50816 0x25142f68d051b49 0xa3c14a894d1ca2) (w 0x7243b4878f05be 0x252449f815703b2 0x246c212842b05ea 0x24e420688c50816)) (q (w 0x3954226887f0812 0x17142f64da58bbe 0x16dc68989429caf 0x344e4a4893f0b2a) (w 0x19bc72cc4df129d 0x250a72dc49d0cb6 0x17942f08e5b0b36 0xa544a68d7712aa))) (q (q (w 0x1e3c3f882df051e 0x6ea72dc7690ec6 0x5544a1858f0976 0x344c72d81c914a2) (w 0x228c72b894503ca 0xbd42268e551b4a 0x102c48d84250856 0x102449c840d118a)) (q (w 0x2542689c5df10fe 0x1a2431f8da595ba 0xb3403f83290de2 0x6e40df828500ae) (w 0x14d45aa85370e1a 0x1094214842b08b2 0x252449f8ceb1282 0x246c14a894d051e)))) (q (q (q (w 0x2d5620489390816 0x187c72dc6f51295 0xb7c5aa848f0906 0x2bf43b482510f1e) (w 0x102c48d82f50396 0x7946758941022a 0x24fc6898b73128a 0x23142ef887f1292)) (q (w 0x102c48d8097081a 0x17825aac40d118a 0x2e540e54e5d8fe2 0x103446285951caa) (w 0x397e72d89409cab 0x1c94730cdf312a9 0x14d45ba4e638e0a 0x397c731870d0c3e))) (q (q (w 0x102c48d8afd04a2 0x2f043b187f11caa 0x25140f284091272 0x33ac4a0811516e6) (w 0x1034462893f1292 0x39545aa88a3012e 0x25044a2811503ca 0x24fc6898ceb16e6)) (q (w 0x109421482f51292 0x1034462840b1236 0x196a2efc5df10fe 0xb7c4a68b55851e) (w 0x1da4583878f16be 0x1c9c0f08bb112aa 0x12fc42c8115129e 0x21fc41c84e9096a))))) (q (q (q (q (w 0x246c2b68b73173e 0x135420688c50816 0x2dd649f894916d2 0x55442c81e91779) (w 0x394445181bb1c9a 0xbd422984c10ae6 0x102c48d84250856 0x102449c840d118a)) (q (w 0x24fc4a48b6909aa 0x2ec64a289410912 0x1a643b48b09129d 0x79438681cb0c46) (w 0x116443f8535022a 0x13542148bb119de 0x2514244893f1292 0x23142ef894116ea))) (q (q (w 0x25c17a8425081a 0x1034462840b1236 0x72461e88a29613 0x1ff43b68e531ca2) (w 0x13044a281e50bca 0x1584675855910fe 0x177c26a8b691612 0x10ac17a8949127e)) (q (w 0x2314205891b084a 0x177e2048939081a 0x55c584c1bb1145 0x1db40e48b7582aa) (w 0x139c16686951056 0x2e4442c832f03d2 0x1a52166c94f05ea 0x139c2ca88e591ca)))) (q (q (q (w 0x35bc18e8859059a 0xb36727894f05ea 0x21625d8ca830ba5 0xbd416683231a52) (w 0x2c22166ce4f129e 0x1ac0aa81570b2a 0x2a0c05581c90bc6 0x25423a5c74b0e7e)) (q (w 0x253456e8b098dce 0x1a4c14782950cc2 0x1d2c3c8882905be 0x246c5c8885909ce) (w 0xc741918d6e987b 0x30f4312894a9a27 0x393c4a782f5059a 0x16cc53a42cd9a26))) (q (q (w 0x55c4a188a3187b 0x24fc0e48a5102aa 0x19846d24e4d9292 0xf6438b8bf91402) (w 0x16c42d989551146 0x28026d2c59512a6 0x15fc4a884951aa6 0x36944a181690dce)) (q (w 0x11126d2c9530b2a 0x196c3be8a450a3e 0x12cc00e866104ba 0x1a4c314862b0c4a) (w 0x135434a80ab015a 0xa544a68da50bda 0x1e3c16f82e1051e 0x2b9455d8b070e92)))))) (q (q (q (q (q (w 0x251472687650ed2 0x251c49e8949059a 0x24e4212842b05ea 0x393c4a7891b0812) (w 0x23145c885df12a6 0x344c42c840b081a 0x12d425f865a803b 0x1116564887e859b)) (q (w 0x7a40f084b3928a 0x216420688c5003a 0x2dbc52d401d9a26 0x252449f85af0a3f) (w 0xccc27f8d488c53 0x2aec420857d0e2a 0x39343b28a9715ca 0x255445183d903b2))) (q (q (w 0x155c5b78a9f1cae 0x252449f8a571282 0x250c0b4859512a6 0x246c04b84450c52) (w 0x177c20489390816 0x18a6215840d118a 0x18ae2778e37065d 0x252449f8b690c51)) (q (w 0x1d2604b81ca8c53 0x35264a4893f16d1 0x1ff43b680970391 0x253c19488589b4b) (w 0x39462f18bcf09c2 0x2314205891b1b4a 0x18a44a28595081a 0xccc361836c9b4b)))) (q (q (q (w 0x67c1d7871501f2 0xf643ae8a971576 0x39540868dca9ca7 0x1b9c52d89510a1e) (w 0x36940aa81691286 0x102449c8949127e 0x251420688c512a6 0x392a6d2c5df0c52)) (q (w 0x392e082844f0abe 0x25442618c991299 0x1b9c22c84971402 0x24fc2998d051756) (w 0x39562ca89531292 0x197c4a885f31401 0x250a72bc94d0dce 0x25c72585b71caa))) (q (q (w 0x4144a78e43036a 0x216443f88a30652 0x36940f481e503be 0x24fc31489451a92) (w 0x246c21284291292 0x231400e85df0816 0x2162314c42b081a 0x10344628d49906a)) (q (w 0x36960aa85ed128a 0x15d2725c5f31299 0x280272ac537020a 0x6541a48ba51afe) (w 0x14d4295836d01e2 0x390c02b80790aea 0x39540dc81bf1b4a 0x10242128429127e))))) (q (q (q (q (w 0x18a42f6840d003a 0x39426d2c5df0856 0x25542d58e530fe6 0x1094214836b0e4a) (w 0x102449c8157003a 0x251420688c503be 0xdae21586290bda 0x16ac72987f30bc1)) (q (w 0x2c22728c1df02ae 0x39444aa87250daa 0x10a46d288a31613 0x254c2048939084a) (w 0x251420688c5003a 0x177c21586290bda 0x10942148b089b4b 0x744a984091272))) (q (q (w 0x17b44a2840d118a 0x10a62ef842b0c52 0x79404b84df1779 0xca4721894f10fe) (w 0x6fc0aa805700fe 0x109421488a30372 0x74124840b1236 0x17b44a2840d118a)) (q (w 0x3694226842b0c52 0x2c2670d894e8853 0x21643b183290fe2 0x246c04b88350392) (w 0x41443f81e50816 0x10a400e836b1146 0x10ac31485ed128a 0x3632728c40d118a)))) (q (q (q (w 0xca44a78e53812e 0x163c24a805b00fe 0x5540b481bb1286 0x41443f81e51ca2) (w 0x1134214836b1146 0x10942f689451b4a 0x102449c840b1236 0x1034462801d0492)) (q (w 0x116202dc6290856 0x2c3c25f87250dba 0x392c671436b8492 0x1b9c5008a4912a2) (w 0x12241b5872712aa 0x24fc194894f0076 0x24e421282f51292 0x9142ef89530812))) (q (q (w 0x16c26a8629003a 0x2314205891b012e 0x1594315403b881a 0x7a40f0894510fe) (w 0x9142058949127e 0x1034462801d0492 0x28c44a8436b80b6 0x239c22d86e71402)) (q (w 0x327c03f442992a6 0x5a45ba89430982 0x216426a842902aa 0x1d2c726894480ff) (w 0xa5416f87910e7e 0x1a641b5807f129a 0x25c01d8859065e 0x102c48d842505ea)))))))) (q (q (q (q (q (q (q (w 0x9142ef84091272 0x1034462801d0492 0x16c26a86290856 0x1c9425f8b6c803b) (w 0xee2448b690902 0x16e1e781f71511 0x23aa03fc5570b59 0x17e2197c1250252)) (q (w 0x152461a436b8882 0x177e52f8df08853 0x16d22fcc43d1a09 0xfb46c745b58da6) (w 0x18ae00a88468c53 0x9f234cc4171579 0x34519427d8c0e 0x1d2e5538ba48dbb))) (q (q (w 0x20ba423cafb1825 0x10fc495482f8c02 0xf1659883c49257 0x334252fc1f71a95) (w 0x92c5dc4a898486 0x9561138254957b 0x129a587cad11b95 0x2dd632a865700ce)) (q (w 0xe42315c24f0c55 0x16e465f439183fa 0x2ee64b28e02974b 0x304e29786e50d75) (w 0x387a61ac03118dd 0x2f6c2374c6f8636 0x64a237ca310be6 0x2a0c2f04193800e)))) (q (q (q (w 0x327e270887497b7 0x2dd265fc4b5094d 0x181c34e4cd18c0e 0x2aec5ad4d058c0a) (w 0x192a6c7c7f31a97 0x7c44534da58cc6 0x186c65e86429b97 0x195403382ac9be3)) (q (w 0xb0c1564e038cae 0x392e56e8c9900ce 0x1c32406c80d0c59 0x379c3444e4d86d2) (w 0x10143924e518cae 0x4400a88029cab 0x2efa72fc9f70016 0x1c52731c69b098e))) (q (q (w 0x11a732cc691536 0x204c32744938926 0x399e2e28b6e9027 0x2c00880150469) (w 0x541174e698c06 0x22ec2d189d29cd7 0x39be3b987aa9cdb 0x198433182a71299)) (q (w 0x39ce28786b89ce3 0x1cda6c7cd8f179d 0x6042c74e758222 0x1fcc2d58d4a9cef) (w 0x30762518c1c9cf3 0x1cb65ad872d16bd 0x153c568848316cd 0x207c236861e9cf7))))) (q (q (q (q (w 0x394416786569cfb 0x3a0618188549cff 0x30fe2be8c3f0e29 0x237e46f801f11b5) (w 0x34f61ce86371a79 0x1c3451583971cd1 0x14f40988dd29457 0x4400a887a9ba7)) (q (w 0x3a0e447800b111e 0x54008800b0031 0x290420d401993d6 0x2c1184a4185be) (w 0x1c6c34e4e85802a 0x3040224e878e1a 0x3714133828d029e 0xec1b5800d0876))) (q (q (w 0x1c343508b050d9a 0xc9431d842f1c4a 0xea022c40b048e 0x1a8436d867b049e) (w 0x1bf46ec870d0d3a 0x6b405e807c8183 0xac434f872705ae 0x11241278b990cf6)) (q (w 0x1a7a03ec013087a 0x1f422c86790902 0x1b3436d86d90bee 0x1fbc37b88ea80fb) (w 0x340098017017b 0x1c9433c853308b2 0x18e4317807d0e46 0x10bc2048dd90182)))) (q (q (q (w 0x1f6022840b0dfa 0x30639186970e19 0x29440a7c1571159 0x204452e41ad8392) (w 0x30403e4267852a 0x17de3178ce28183 0x380436cc6f30039 0x182436686db002a)) (q (w 0x1f418f80450182 0x1f62058af6808b 0x18ac56c86f31c01 0x3764060c0151cd2) (w 0x1141fc83fd0dfa 0x1141fc83fd1ade 0x2bde366870c9023 0x53a6ecc4971389))) (q (q (w 0x18ec743414f82d2 0x1160228811064a 0x35ba3fdc6f30ff5 0xe5c303867b0182) (w 0x1fba060c045073a 0xe5c1ce8d6f0dee 0x1bdc6b74811808a 0x27a40228397073a)) (q (w 0xe741cb88110016 0x1bdc4f44811808a 0xe746b788110022 0x1a72408c045072e) (w 0x204400a8605085a 0x1141cb839d0182 0x204400a86090e46 0x1141ce83970182)))))) (q (q (q (q (q (w 0xe7473482d90bee 0xe5c03e8045072e 0x24a203ec045073a 0xc7c022869d0e0e) (w 0x116060807d07fa 0x222203ec6f713fd 0x2532060c1210226 0x2402216c939052a)) (q (w 0x204600880150016 0x24a60fa81f110a1 0x27fe0af81691139 0x30443f81151281) (w 0x3a1e715894c9c03 0x3a260f081e510cd 0x3a2e16f8a4f14a1 0xb7a408c9d91021))) (q (q (w 0x2c3f74acd959a 0x1fbe4f48011002a 0x3a3616f8a8b099d 0x2c3a747c0891d15) (w 0x123c2fc4e918a1e 0x3a4e287858d16ba 0x28ee5e780971475 0x234a74ac157125d)) (q (w 0xc0420f4e97812e 0xe0c0f1841c9d33 0x183c137862c9d37 0x3a7604b8afc84df) (w 0x2bd236fc5350dbd 0x1c9274fc2ff0112 0x270c4d888ab0b7a 0x1bcc37c89be9d43)))) (q (q (q (w 0x2d6450b89829d47 0x28245328980942f 0x2f765ee8a6496b3 0x38ea752c2810659) (w 0x26345d94ea78cc6 0x156c4db88ab0b8a 0x3aae00783429d53 0x1b5439383bb16ae)) (q (w 0x182442386c1153e 0x10fc22588468777 0x168c7324ead8882 0x11842684e6587c6) (w 0x3ac6696857e9d5f 0x32a3a8c7630ea1 0x218a759c2d5059e 0x75c26a80a70196))) (q (q (w 0x3ad62ca81ba814f 0x3ade0b480890391 0x30a275cc7b91901 0x137c5af4c2987ba) (w 0x16941aa882e9d77 0x2d6c389841d0b52 0x16943e143558cc6 0x128c32f482f8b52)) (q (w 0x1e8e3d182dc9d7b 0x1b1636286c91c4d 0x972364cc65100d 0x8e16e82df0046) (w 0x169435384e50f79 0x2d6c3898b5f0b52 0x1ec43da8abb160e 0x13942f246a7883e))))) (q (q (q (q (w 0x1ed45838eba8f7b 0x1a9e33186a69c4f 0x29a713ce27083d 0x1c40da40a78102) (w 0x1ccc3bd80229d77 0x3a8c2f989b88047 0x14545a24ebf8dee 0x31fe3308c7e9d83)) (q (w 0x16ac4d88d211155 0x178a761c5950b36 0x1f2c2334ec58b36 0x9e46714ec78e6e) (w 0x32bc37f8cb29d93 0xec4631864e9d97 0x1caa631ca3d1622 0x18bc3864ecd82ca))) (q (q (w 0x250475f86ba9d9f 0x97c7224ed19376 0x26e2769c5f31c8b 0x23e47698ed58dee) (w 0x25047688a5b0da2 0x250475189bb0542 0x1c5c5bb841e8543 0x23541648e0c96ef)) (q (w 0x3b4630589bd15da 0x14ac2b9839911f1 0x3b3c18a831117e6 0xd5276bc9bd1da2) (w 0x1ee454188430f7a 0x192c40b88151622 0x17640f58ed70cc6 0x1914147870f1316)))) (q (q (q (w 0x3b5e1738ed086ab 0x26c4455821114e9 0x5540b481570b2a 0x3a6c1d88b5b1112) (w 0x2c443dc87411086 0x3b5c331864b102e 0x296c37683551366 0x1aec35e85ef103e)) (q (w 0x1c3c4a0898d136e 0xa3c467897707a2 0x1a944ae82a10c8a 0xc5418888f886ab) (w 0x2992768c9bd1da2 0x192c1b785f10d92 0x1d0458883ad066a 0x1c4c42688430f72))) (q (q (w 0x1b444dc8ed10cc6 0xd543618a5b0dee 0x1c3c4a088f7136a 0x1914147897707a2) (w 0x3a8c352895d0542 0x390422c42a19282 0x26e46f3852f06ab 0x26344db86f71d7e)) (q (w 0x2502364c9bb1282 0x1b263648ed19d46 0x3b5e33e831511f1 0x22ac76ccc391765) (w 0x3b544a04edb90c6 0x218c2708a369dbb 0x3b7e31786a10636 0x3b7c770c4d5146d))))))) (q (q (q (q (q (q (w 0x26f426f8a369dbf 0x1edc5418edf9dbe 0x7ac20e8a5b1dc7 0x2fdc5144ee59366) (w 0xebc2be83770b2a 0x5a43b18a3d1522 0x2d6c0eb889e97ef 0x2fdc3d78843083a)) (q (w 0x15b4700489f87a2 0x79c04587630396 0xc6c53288630f5e 0x18bc2b18e1f05ea) (w 0x71a5fbc98d136e 0x163c0aa856d1c02 0x2eb45ad84950b2a 0x1ec43b18b111576))) (q (q (w 0x2222773c41d0f5e 0x78c0ee85ed1d52 0x227c4d88ee703ae 0x227e52d83d11282) (w 0x356443185631c6d 0x3aa626a898d136e 0x79c0ee8edb1111 0x26dc44f8ea903c6)) (q (w 0x17bc27f8a5b131a 0x222244fc6bb0d7a 0x21343dc8e9b1592 0x198c44f86c30e26) (w 0x3b9452d8bf7137a 0x227e46783d11282 0x18bc3d08ed70d41 0x2f4c0aa859097ef)))) (q (q (q (w 0x1acc5fb84d5148a 0x1b4467789b119da 0x3b3c2ca859b0d9e 0x26344db862f1866) (w 0x188c68f459183d6 0x3aa60f5870d17ef 0x1ef4183880d17a9 0x1ee45838a83083e)) (q (w 0x1c4c42688491096 0x26f43318ea90d86 0x26cc0f583730b22 0x182c1e888f7136a) (w 0xdfc1c0838506fa 0x22242b683831112 0x3b7444f8ab50706 0x1b2446789771282))) (q (q (w 0x25744a082a11d46 0x77476d89b28543 0x26344db81eb03ce 0x30522c8c1e31112) (w 0x14bc28c46c9861a 0x104c15047bd8d82 0x227e2cd8b948543 0x30fa60ac56309dd)) (q (w 0x29d261fcabb15ca 0x55c45585b3042e 0x29d64c689b702aa 0xec454cca990399) (w 0x5a453a89b09d53 0x3b162738ec494eb 0x2c92150c40b0541 0x4641c0837f060a))))) (q (q (q (q (w 0x1ebc0e3841d083e 0x28f404280830e7e 0xf441d78b9d0f4e 0x5a461e89b08107) (w 0x3b64431808302aa 0x23dc4db89b51316 0x3afc73f4b9d931a 0x3b7c4dc4ed79376)) (q (w 0x26cc76dca5b0dee 0x107c3db8a831282 0xcc276fc1d705ea 0x26e412282491d9e) (w 0x1bdc1a18a67054a 0x854690858d14b6 0x26c44558edf0b66 0xebc0aa816902ae))) (q (q (w 0xbd420f87af147a 0xf4415083331282 0x75c4ae88cf12ee 0x299c1528ece8663) (w 0x2f8c2ca8ec30b1a 0x3b0c6da4edf92ba 0x3afc24385e3054a 0x35643db89bb1506)) (q (w 0x26f418684e7083e 0x296c37b89b91dbe 0x20c0aa81691362 0x84410689b310c6) (w 0x250447b89b51316 0x25741e882a10666 0xa3c17942a583ae 0xdec1d6808104a2)))) (q (q (q (w 0x1d8c3cc8a3d0396 0x38041c18e9b0f5e 0xf443ccc9411112 0x37cc2b689b29d87) (w 0x2a0c3d7841d156a 0x55c1d787a7147a 0xcc476182a51156 0xf44150833303ae)) (q (w 0xa964ae88cf12ee 0x1edc5418edb1281 0x25741e882f5083e 0xcc461e89b28663) (w 0x5a40ab89b11156 0x1ebc51e83af02aa 0x26344db82f5083e 0x25741e882a10666))) (q (q (w 0xf44771841e8663 0x1ebc1b9841c9db7 0x227c51e8edf9452 0x227e1e88169075e) (w 0x235435084bf19dd 0x3b8e4c689b70c5e 0x26e452d830d1db5 0x3b6e4ae89410dee)) (q (w 0x6ec0db83670685 0x33bc2db80791a42 0x26dc76d88630ade 0x227c4d88a5b131a) (w 0x25041508333119e 0x1e40624edb92ba 0x218c04e803f19de 0x3c40bf808314fe)))))) (q (q (q (q (q (w 0x26dc4da898b02aa 0x25044ae898d11ee 0x20e46782a10666 0x20c76d8ee31379) (w 0x1bdc4dc889f1362 0xa84199894114b6 0x233c4ae82a50662 0x2e74467408392ee)) (q (w 0x28f439f8ede813b 0x26c40b483af0f4e 0x2a0c6f9489f919e 0x22ac0ab83af0f4e) (w 0xf4415083330106 0x20e4ae88cf12ee 0x107453fc56d1569 0x55c1d78a3d0f5e))) (q (q (w 0x20c4d9809d1156 0xf4415083331282 0xa944ae88cf12ee 0x20e46789770b22) (w 0x22240f183311d85 0xccc4ae82a50106 0x3a8c46789770542 0xbd420f40839282)) (q (w 0x20e2098082813b 0xa860b4859b1991 0x23e2041c40b0105 0x2702152c4010806) (w 0xa0457b83318dda 0x27064e182a5050a 0x296a5cecbfd14b5 0x3b6e3928ec38d9a)))) (q (q (q (w 0x2ed276fce3314b5 0x1d8c3f54ee38fce 0x324c5234ee58f5e 0xcc636683309927) (w 0x26c42de89c10e4a 0x10843d787631452 0x270617a83831386 0x332773c763125d)) (q (w 0x19244dd4ee98086 0x19842f784950ca2 0x5a42c789b09dd7 0xddc1d74eed82aa) (w 0x3bac77681c7147a 0x10743d787631622 0x3b0c35d87210792 0x3bbe46789771282))) (q (q (w 0x33bc778c673103d 0x2b6457b8bfd0c6e 0x26dc777837d156a 0x2f22777c2a5131a) (w 0x26cc0b48ef389fe 0x1c742e389b10d7a 0x233c77785950b7a 0x1db41bb8a289ddf)) (q (w 0x3b0c35e4ef58fda 0x227c77a857d09fe 0x233c4d881691282 0x3bcc35e489f92ee) (w 0x3bcc38c8ede9de7 0x171c4d889b302d2 0x3bbc76d85950b7a 0x20c4e188cf12ba))))) (q (q (q (w 0x25044e088ce8e33 0x1aec77587209383 0x2c440e38eed0662 0x3b6a198c7af0ec6) (w 0x38041988e9b0792 0x270c46789411112 0x28a2198c95d0106 0x26c44d98edf972a)) (q (w 0x3bae2ca85bd0b8e 0x257438c8e010662 0x20c4e188cf12ee 0x1c662ce8d428663) (w 0x209440f8ecf14b5 0x296c5fb8af69ddf 0x10141b08eef137a 0x1aec390866105a6))) (q (w 0x20c4e18edb1366 0x3bbc38d8b9c9ddf 0x2b1c04189c31db6 0x15bc55a4ac78662) (w 0x291c658841d156b 0x26344db89b3113e 0x227e2ca8977079e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053941280395296874),(14,12953460790),(15,1094503917570736158),(16,1012735900393173226457181380626),(17,411078048925814595148352666896638757109794),(20,70427603630808318149271692),(29,1139536064077643964),(34,139104932995265),(45,29319845686888028321480733),(62,133056342933559),(63,8412728729038447370434),(65,963872586583744598),(78,1441249191900184608),(83,64684025233847838876901391),(94,126453636219014),(96,963853886832238615),(114,8117414157133615882380),(133,121508719665298),(167,981870484633411611),(198,7490215850328657715346),(199,981886983952629915),(200,878304192523108507),(201,981886983818403975),(214,86446239585456102966550542),(279,873790146729820294),(280,873792345753075846),(281,873796743799586950),(282,124804368777350),(284,1271288134118283426971757827006145081196797986),(285,14905419600110310195234),(286,873791246241448070),(287,873793445264703622),(288,873797843311214726),(295,107214464712872),(298,2089335797133173826439968242941962),(301,309519165923789313519569469472),(302,10847144912192706764806),(306,95668787273862),(307,32644945066125572801159182),(311,1621361843598065703),(314,1139543212648267957),(318,72846525446946367144100034),(333,10994520702001000833034),(334,10994736874783114616842),(335,10994736881380184383498),(336,309514329630138465305336471574),(338,9335016375532414804054),(339,1062978718233223343),(342,837765199746654346),(343,1053937981860438154),(344,1053944579064422538),(355,1135035757280059467),(358,129206643695786),(373,11879637135),(407,716156463526002742),(408,40379641283047197800951077033023815712),(410,11585118260682304167978),(413,11289920813158069854226),(414,8302021236950171861131),(417,102266662445202),(418,133053390684339),(419,15828256725347812728861),(420,133053390676114),(425,1139547610761617589),(426,73450914551760238329561282),(437,16242262243),(451,9150449786876590481433),(456,4464548965583463874585),(477,2765625921717467369494812263307431251170148523),(478,9335115471767922434203),(481,1425454),(482,8412701700842472407194),(532,14631461015),(534,1053944571010342955),(545,139104597278893),(546,15099936792),(558,2028456387322249135360833805762570),(563,12027736550504451858438),(567,8966176093294126874824),(568,126457260597382),(575,15200585535083281694728),(576,76473265980763713637466300),(579,1121530463943221474),(585,1049431082355728518),(589,12175328519691929477130),(594,128657491853515),(595,119860459298954),(596,128656552321162),(597,128657491845258),(601,6442893336),(631,8892357587952331268290),(637,131956429430928),(638,10603913246),(642,12470512451469814947858),(651,1089990970954121427),(652,981902380739747986),(653,1089988771796639890),(654,1089990970819895442),(655,1117018067014615234),(663,133605831123122),(712,963817603619627039),(726,8412728729038447247554),(730,1139544312226996437),(731,8412710713539151020189),(744,1135030266232520860),(745,1585329197751205905),(751,1008911880251637793),(760,194621209362531),(762,76473745663674071132070082),(763,9187564043226314031272),(764,125359158288584),(788,8117409665079062012051),(789,1026919683100868776),(790,13282196222757367775272),(798,1117024664621465800),(799,1080992019110232232),(800,74962293209726508034818248),(801,1117024664621220008),(814,1139547611231772898),(820,13429788191944845393964),(821,13429788193594314162220),(832,1135039063399416012),(833,1135039063399415980),(834,1080994218401956012),(835,76171219020335037466517712),(836,1135039063399170220),(844,1008924520473960505),(851,1393950400318505707552222457911884469349253152),(866,2535600817310809674953263623241762),(868,1657386792259166225),(869,13724918087124272185396),(875,7121294485151041167390),(876,12953460851),(878,1026938926231920775),(879,138555110105330),(880,5132063721132041249219137427275970),(881,138554908754100),(882,1135043461982617780),(893,15053083658781287170102),(908,12765583798204147130397),(917,14351864145614343323654),(918,37783101309053563100954672),(919,14499438098204019736582),(920,14647012050793696149510),(921,14315123789751604543522),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,3449143),(926,3023169),(927,3514655),(928,3547451),(929,37783101309053563839332412),(930,3219725),(931,3318029),(932,1288055334098952214),(933,1053963273782313164),(934,3547409),(936,2351385),(937,3449113),(938,3514649),(939,3547417),(942,3416349),(943,3514653),(944,3547421),(945,3383583),(949,9335174030106943537182),(950,3547423),(951,14499591230488700059682),(952,14647165183078376472610),(953,14794739135668052885538),(954,14757935753601934344246),(955,14462787848422581518390),(956,16309330098),(957,3186983),(959,124825538748690652589318155),(960,3350823),(963,3350827),(964,1860013037537509390),(967,3481903),(969,3547439),(970,3186995),(972,291310952650028633279141096203784154251295),(973,1292586425543950368),(974,3547447),(976,1121528814205984976),(977,18136064235226508149735462),(980,3121467),(982,711649014735487006),(988,3547457),(989,3187043),(990,8966135553199758000274),(991,3187015),(992,14942313105852063088706),(993,15052993570294320398402),(994,3219811),(996,3318087),(998,3252579),(999,3187019),(1001,3023183),(1003,3481935),(1004,3514703),(1008,2892119),(1010,12802603372845937917984),(1011,2842911),(1013,1288047087694594065),(1015,1035926881885814886),(1020,3023201),(1021,1089951383434608695),(1023,1080944184179867760),(1024,702641815480746012),(1025,1116972981198831736),(1030,2434149150677748454006948261855266),(1031,2974017),(1032,1008905284121591904),(1033,1562807901146923050),(1038,13466573562360965169186),(1039,15705358563),(1041,1711502556964683836),(1042,1139544862318485724),(1043,136355885326525),(1047,123315045737123898500644930),(1048,2434178864865468816020628893401122),(1049,26296350451642499535708185),(1050,53328394534929),(1051,950357939344203914),(1052,86871082655759),(1053,3449209),(1054,190770636734478),(1055,1292566082363998234),(1056,11585118278274758623261),(1058,209464549187676),(1059,9298276039463033012434),(1063,11806208971389683367961),(1067,2974049),(1085,684627416971264024),(1103,23112704485766248890262962530840857779726450950173),(1104,13577366650333239771233),(1120,1558304301049856026),(1121,1026944423589068953),(1130,1121528814205984944),(1135,1040418382992457758),(1138,34155991763780352531103776),(1139,2951794321361710825489),(1141,80273610948662),(1143,837749804301860922),(1145,864771402066083904),(1146,11806208973589243494429),(1148,963869287847886934),(1150,981864992377716826),(1152,1008886590141939808),(1153,64080595611984007657504902),(1154,9003105606939157643476),(1156,1085489020191482032),(1158,981871587366625310),(1160,32342160285460896812359702),(1162,109411771653769707727052827),(1164,1135006073687965820),(1166,109962371203209),(1167,1121529911972421813),(1169,53199119357155448965939336),(1172,684626314707345437),(1173,626472924476876542457144828104),(1174,9187573052624927908041),(1175,10551785325185745502233),(1176,711652314142883979),(1177,1080992019110232241),(1179,41875732783974895613087122125630079148),(1227,34156139261156903793066016),(1231,1562766664964194318),(1248,2709831852739929451230607279864659305275006998),(1279,711654509138894875),(1280,2031846),(1291,8855301942176215605295),(1292,1504264404458881094),(1293,100954456603869159950467142),(1294,1026937277300441282),(1295,11142049619144025038865),(1296,2629919),(1297,1445673074652561430),(1298,4612122903329129103389),(1299,1292568831210160160),(1300,10551947470165694996502),(1301,9187577554575019221164),(1302,1292568830941724704),(1303,8264979067335235330075),(1304,1094503917638443206),(1305,1026938926232256665),(1306,3383599),(1307,1585320400517603359),(1308,2892063),(1309,34155733486820580227538966),(1310,3383611),(1311,76473745654671820283461785),(1312,19647258430254539801444366),(1313,74962256293719262832951494),(1314,125358554357963),(1315,9335079443522806939842),(1316,309519165923712734181814820878),(1317,11806425149669892284448),(1318,8855419025868775497821),(1319,2482463),(1320,10551947470165694996494),(1321,86441775180659589822799886),(1322,9298276039463032791218),(1323,2031703),(1324,16644751446),(1325,2031830),(1326,11142315338119512449038),(1327,563003284097728541),(1328,8965991420966902775942),(1329,282280554095039643588122443794),(1330,11806479192865622130736),(1331,102266997989522),(1332,1080959577744744497),(1333,10551974489564368805902),(1334,14362927238),(1335,1445688469694529562),(1336,309514328670813196232205615135),(1337,1139543212648366288),(1338,68009973429028449807491099),(1339,1139547611231568050),(1340,19647258394216945615552526),(1341,37782916796570231252451357),(1342,12952387614),(1343,8301998709052940140601),(1344,6973580914923319853086),(1345,3514721),(1346,2892097),(1347,1445708812874547232),(1348,9298280541963685331113),(1349,2744623),(1350,166581380890638),(1351,3121473),(1352,3383643),(1353,2892123),(1354,2842939),(1355,3416379),(1356,1418650926796947470),(1357,3121499),(1358,1134987379708313724),(1359,9335079445721964413122),(1360,1589806406616612896),(1361,19647110820272602746191886),(1362,1139536612692541596),(1363,14765744323),(1364,1414228693312036890),(1365,16980418780),(1366,963857192078991494),(1367,12885614656),(1368,14362869824),(1369,14362591262),(1370,7896111792636174188601),(1371,16912449623),(1372,76472970792326687528386754),(1373,3416445),(1374,8892375595202806939821),(1375,136354475982944),(1376,14315123807345938333762),(1377,16980418748),(1378,8892393620597372297385),(1379,330791018757947352051066471055413150924832),(1380,1843353),(1381,16644292638),(1382,1589797059895312398),(1383,10670784566),(1384,14430003350),(1385,16644571200),(1386,136354475016247),(1387,16644833376),(1388,1139547611231699122),(1389,228706002673756),(1390,1094504467595583658),(1391,19647258394225192422604814),(1392,3383631),(1393,2892111),(1394,3416411),(1395,9298028305192797995054),(1396,2744607),(1397,11584825526706189361181),(1398,9187528005075795230806),(1399,1139543210634641553),(1400,1085494517078286505),(1401,1134992872366907451),(1402,19647110820264355939139598),(1403,1139547611231748280),(1404,66196252509633430609363084),(1405,16309330130),(1406,14508844000472858901004302),(1407,132505111175335),(1408,74962293209726508034556072),(1409,16711983288),(1410,16174882992),(1411,3481969),(1412,1585399016739749920),(1413,1135030266030686301),(1414,129206173802669),(1415,8412701704141543784598),(1416,3383659),(1417,94905289007684416478355482),(1418,11806208971939372072977),(1419,267427390867211971266286649376),(1420,136352328261805),(1421,3121515),(1422,1135037413930442924),(1423,1445688469694595098),(1424,19647258443769736931311642),(1425,2028448957264014187361744988487686),(1426,2028404384168011861222355525255174),(1427,2170465435547780508135207559380998),(1428,72846193301957052991029393),(1429,11142315338119445266446),(1430,19647258394225192691040270),(1431,8265127720761850642528),(1432,14698438810),(1433,1116976274834137143),(1434,9150422825756194070571),(1435,837705268711596057),(1436,990912328639144095),(1437,129207784136843),(1438,1711498158918238268),(1439,129207784038539),(1440,1139543212648317098),(1441,1026938926231920787),(1442,990912328639144083),(1443,3481963),(1444,139104060407989),(1445,11585073225236054728730),(1446,13355929156954310008879),(1447,3416427),(1448,139102985756733),(1449,1085497268072218825),(1450,129758144315435),(1451,851278747542053002),(1452,792357796103220073476047437872),(1453,14020088508102268911676),(1454,1094495120404332698),(1455,13577366650333239574576),(1456,133605831188693),(1457,7084252354570109820987),(1458,118211594215559),(1459,1026942224767189186),(1460,125359158337730),(1461,120410617782426),(1462,1103507266723184834),(1463,1026944424528675010),(1464,1013430876397363357),(1465,1121521666641985730),(1466,1062978719844090060),(1467,7708108003858232444792497196466208),(1468,7084401006900636123292),(1469,136905573728361),(1470,123709823721632),(1471,9335137998015148163266),(1472,2951812335760220307470),(1473,3579082717203525926944),(1474,13577348635934797078569),(1475,1139539913039519898),(1476,2730433392477196206094),(1477,1094498968963555482),(1478,1013430326775750810),(1479,118211594494102),(1480,783705503623798799),(1481,8154384215269987958920),(1482,157786428899360),(1483,3579082699059637731350),(1484,8670987639222433071242),(1485,27808651491856696322809878),(1487,1013430876196315281),(1488,1099011915513651410),(1489,1292566082363932698),(1490,1139539913039519931),(1491,11806479192865420607517),(1492,1085497268072095913),(1493,508960090381434894),(1494,13356005721448725102666),(1495,1121528813870252208),(1496,1932106369058734097),(1497,1026944423790395545),(1498,12765628834750780399645),(1499,3948044635120968810538),(1500,837768498281513018),(1501,157786428801056),(1502,3579028655864109285390),(1503,9298244509318241714380),(1504,10551803340134145040406),(1505,5756068777307792465944),(1506,12765709902292852490266),(1507,190771777732640),(1508,3579082731498653351962),(1509,1139539913509396685),(1510,1657386792527863856),(1511,1585329197751697440),(1512,436893149286678560),(1513,3579028655864109285398),(1514,1657386792527921249),(1515,4612194984016132972636),(1516,55616491349509745386070151),(1517,235851754471456),(1518,309517654212968340240143417392),(1519,130306826453197),(1520,1139544861915447469),(1521,5050916748228279694518374927654944),(1522,132506788806686),(1523,1292583126337929242),(1524,1589788262728417302),(1525,73450951463264434129682626),(1526,5132066196407620016681475903127746),(1527,4169450602747650113553),(1528,68916852301775236653883546),(1529,1135039612953878729),(1530,8560329705974331408578),(1531,1049400842832846880),(1532,14020088512500852293692),(1533,1562802403186180128),(1534,1139547611231781084),(1535,129758143275051),(1536,11584965138294637936671),(1537,1026936727209050306),(1538,3579082717203525926941),(1539,1044962122311327955),(1540,1058469622188753101),(1541,12765561280205473407007),(1542,226506979418204),(1543,626472924476854024459007885506),(1544,1058466873409683661),(1545,9298276039463032750258),(1546,9187564041576979767490),(1547,3579082725450802528270),(1548,29319845686892974311727121),(1549,9187347845151808798750),(1550,1058466323049701515),(1551,626471413208890032881827225804),(1552,1139544312227045589),(1553,176478126473248),(1554,123709354016928),(1555,76473561164708137047490754),(1556,123617277192009961460531234),(1557,4612172457219889520669),(1558,12765709907790410276893),(1559,1914091971287842864),(1560,1630433372470599754),(1561,5050916748228279694518374927663136),(1562,118211594018951),(1563,133597307232307),(1564,123708816728209),(1565,15100919854),(1566,68917073739262014017216666),(1567,1032515441575152628765896966170),(1568,134156726722611),(1569,2951812335760220307473),(1570,4169297444625050714129),(1571,623997044324487282064988283088),(1572,4612194984015260246045),(1573,1139540462862344379),(1574,9335043413625335685147),(1575,1040449725516660871),(1576,1878069771875614780),(1577,1950094376806318112),(1578,132505111232621),(1579,1292568831210225696),(1580,1139544860908806301),(1581,9298240006267967611082),(1582,76171292834334579537576138),(1583,8265136760399987286172),(1584,116010960453811),(1585,1022604971449958754996294475818),(1586,123616834470152191827386402),(1587,34155991687204313848217632),(1588,12765709898993713274909),(1589,1058472916629209118),(1590,544757697290793403921059741836),(1591,596757225045819665082477830289),(1592,1062978719844114637),(1593,100957333674372041076719688),(1594,2028448957264014187361745860968463),(1595,235851754471504),(1596,9335079443521531822237),(1597,73450582456301171074187318),(1598,2744641),(1599,1094503917570334763),(1600,11806353092076122865689),(1601,1878069771875745884),(1602,1085494518957547718),(1603,1085494518957662409),(1604,1558361475721682970),(1605,10551929453568162258958),(1606,1058432781501906974),(1607,8966203116541158547657),(1608,132506990485703),(1609,626470506366924345523415040176),(1610,1085495067505336465),(1611,623996742166823858302160109778),(1612,1094504467595583690),(1613,1139544311555875029),(1614,1044962121573015718),(1615,1134986279256858705),(1616,1058466873409249419),(1617,1085496717980950733),(1618,100957481266341228285886534),(1619,62871706699349633019265160),(1620,8892199941622528737425),(1621,990912328639144093),(1622,209463475404832),(1623,4612208489316651335712),(1624,176478126571552),(1625,3579082717203525992480),(1626,851282595832750218),(1627,8966104026352293486731),(1628,183632065593358),(1629,133602609111139),(1630,127008761258150),(1631,119860794843274),(1632,3579082717203458818077),(1633,1135043461982617789),(1634,118211594469399),(1635,118211593429015),(1636,29319845686869884500394006),(1637,139104396075209),(1638,8929215044004330766538),(1639,72846193360509895997669536),(1640,1058471821681836236),(1641,72846193360509896198996128),(1642,76171219020334487710736585),(1643,120960977158219),(1644,9335169527061703000269),(1645,1441253589946695712),(1646,1414224295265525810),(1647,136904768422005),(1648,2150183021712667094620374800023562),(1649,1044962122310992040),(1650,1139544862318362829),(1651,282280554205729115229634494482),(1652,75264524651118265860980930),(1653,1121521665970897090),(1654,1044962122311319746),(1655,1121521665232617625),(1656,75264524660127665212891330),(1657,1139539913106604205),(1658,11806479192865622130720),(1659,990912328638898323),(1660,11806479192865622065184),(1661,1139547609687875765),(1662,127006881423459),(1663,1139540462862180509),(1664,1139539913106366621),(1665,7084346957107501006992),(1666,16175112368),(1667,37782510941170765541015584),(1668,10604142622),(1669,127006881923177),(1670,1121529913046376658),(1671,1121529913046393045),(1672,9298244509318241714379),(1673,869293696008462390),(1674,16241639454),(1675,136354475983053),(1676,1117020815726657748),(1677,103916332540050),(1678,202866405539872),(1679,508966138500882464),(1680,1094495670428213395),(1681,133055538421906),(1682,9150666051479402201286),(1683,97318457368710),(1684,4169432588349140631569),(1685,5903674262249538740366),(1686,1562782060006162458),(1687,227808473021290068920909422617),(1688,9335151509363786129602),(1689,1139544311152943261),(1690,76473745596118426715701408),(1691,1139544311153000629),(1692,596757225045801650684908077250),(1693,9335174030110165172429),(1694,76171514204268461733347497),(1695,1657386792259428400),(1696,136355549880497),(1697,12765561280206010277917),(1698,614091710584585833374241325254),(1699,716158662817660982),(1700,648571676279431194),(1701,15385147569556775731260),(1702,1116928445541433369),(1703,11806208973588706623517),(1704,309514329630138468605683433504),(1705,1094503917571096746),(1706,8302030241391251529782),(1707,1558304301117038618),(1708,309519165923712737481087778833),(1709,123615100291544634567647238),(1710,11806479192865420779552),(1711,114859759342597481028821024),(1712,117269494144196338226946082),(1713,37781330205425513064038426),(1714,122407096840658888262115334),(1715,8412728729037172129949),(1716,3579078213603831447581),(1717,11806208973589042167833),(1718,122105197422654854925770786),(1719,98967590600758),(1720,3579078222947868188698),(1721,1044962120431968431),(1722,16309305557),(1723,1139539913106628796),(1724,11744493598),(1725,11744575542),(1726,309514329630138468605683425297),(1727,133606435250389),(1728,119861130453138),(1729,120960977551507),(1730,1044962122311000233),(1731,1630361895557619754),(1732,3579082731498653696032),(1733,8670987648019666911370),(1734,508960089173131278),(1735,37783101309056312685330464),(1736,62871485144761566481203340),(1737,869298643206905910),(1738,139102986313901),(1739,1008885488952279121),(1740,73450914551760238463779010),(1741,1121529913046163637),(1742,136355549880488),(1743,94905289007702009469853725),(1744,869296444452053046),(1745,10551947455322220896270),(1746,13356005721448725102634),(1747,309519165923766777377276010522),(1748,76472970792326687394119834),(1749,1008921229120831632),(1750,69823878784448976383066262),(1751,19647258443765338347929626),(1752,67707778714526292569571424),(1753,873796744135131270),(1754,1094498968359354514),(1755,1035946125889290383),(1756,1035946125889290374),(1757,1094498968963571890),(1758,1094498968963571893),(1759,16616688737389691836617105506075492358),(1760,8966135553749580988562),(1761,8043748777478558138458),(1762,1040455772025503878),(1763,8043465016613079097377),(1764,11806208973588706598929),(1765,7084252339176946802713),(1766,8523413693780588871814),(1767,123155973406784),(1768,127007083511974),(1769,7932816107608877383704),(1770,76473561110659443088392348),(1771,6862837375892594237487),(1772,1008926170479853643),(1773,96718234826095207838384153),(1774,1445681871819456550),(1775,127008760782983),(1776,1139531115805270173),(1777,1121528813870399654),(1778,72846451628433328498557104),(1779,129207784546474),(1780,37781330205426611837419537),(1781,279794095989311702883513843726),(1782,62871706577752443885592712),(1783,4169279430226541232145),(1784,9150666051479267508390),(1785,1585335794820972573),(1786,160949132097932079029763121166),(1787,14631485530),(1788,126454440845342),(1789,15436333086),(1790,1504264404458881038),(1791,864777994169081871),(1792,117657944973335),(1793,8707921672960638042284),(1794,1062946274518941713),(1795,810742502202261534),(1796,202865264640014),(1797,864790096045736000),(1798,9298244509318241452204),(1799,16108036281),(1800,1094503917571063974),(1801,1094503917638443174),(1802,995415378779332754),(1803,1053962723422060682),(1804,8633787863964255625246),(1805,193521630584864),(1806,123159598211216),(1807,72846340947976033335263408),(1808,8264979100320718872634),(1809,227054520451086),(1810,1139543212648366256),(1811,309519165923789298674820317216),(1812,1504261105521393734),(1813,1504261105521393678),(1814,8301958174457740894356),(1815,8966153565944704819334),(1816,193520556310545),(1817,1139547611231781052),(1818,9335151511563211866284),(1819,8412728724089973784721),(1820,1139547611231772903),(1821,13355929156955920621615),(1822,990912328102027403),(1823,8043492053604476100638),(1824,133606435250377),(1825,707149263868633142),(1826,1121523315976298665),(1827,614090803705735664516096958635),(1828,8043744303020015943879),(1829,73450951463264431780536494),(1830,1121523863249158325),(1831,1085473625149415478),(1832,9298240006267967209642),(1833,4169401050507298209823),(1834,626471412470831097305934168220),(1835,9150494881151275843638),(1836,131947905556534),(1837,15435751478),(1838,226505905635360),(1839,1116991675178483832),(1840,12987642788327559790621),(1841,9298244509318241714317),(1842,37783211917454912755327005),(1843,8412728729038178762909),(1844,124806650757288),(1845,564559297457987292910505246854),(1846,9150566931049000927325),(1847,11695686131284848214050),(1848,61057653761021002545733686),(1849,1099011914909573335),(1850,1012654900665982928595003260938),(1851,990912328102273181),(1852,106692315775975040330727453),(1853,8412710711340798935190),(1854,8634121186418619629703),(1855,9298240006267967250602),(1856,5829819707764255350814),(1857,810742502202212376),(1858,68915929865476964667949194),(1859,12323478933583933390862),(1860,1008885483583037465),(1861,225322920576877649162462814222),(1862,2951812344557387202574),(1863,225322920576877649162462814225),(1864,8966144560948835467414),(1865,8966167083895043580058),(1866,10551803352778528759833),(1867,1008893184392421391),(1868,11806425149670160719904),(1869,11806208974138932191257),(1870,1771099121151472033814),(1871,19647110815760756311769105),(1872,73752371049700833052246044),(1873,16242098231),(1874,8855301948225745174700),(1875,109412398870107956040917039),(1876,18136064199188363872485390),(1877,102266662445195),(1878,138555110088899),(1879,1504258906229702670),(1880,27808651491857247890653210),(1881,8744693534779314937998),(1882,6936696433977169379421),(1883,86441553675605619815735313),(1884,15975317252734481530905),(1885,56825417187140972093513867),(1886,1058470171944239243),(1887,1058470721363820599),(1888,1094495670428459155),(1889,139104664576214),(1890,106390084321065885076029457),(1891,2069018727022511956627962493747206),(1892,8560329705971848167591),(1893,37783396411922745173442592),(1894,963137300016918435382201303046),(1895,1121530463808970936),(1896,16242098262),(1897,9187573052624927580329),(1898,126458199195703),(1899,623994323245012230446976254007),(1900,8412728714190879137937),(1901,1139544311153213628),(1902,15436791894),(1903,29319845736424323875594262),(1904,1585381974309609503),(1905,10588913034053053308957),(1906,1445673074652561425),(1907,15237258319907971612697),(1908,62871559003799853940744334),(1909,5131996863904560769703971328876566),(1910,66498816195042559985442843),(1912,1139541013289525453),(1914,104877672424733114051592223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575404,get4 s2575404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb43a08ef5075d 0x227c2d889b11a86 0xf3c4a086bd09fe 0x1654467815712ee) (w 0x20c4e18ac71d86 0x227e4ae83311156 0x3b9a563c03b0bd9 0x1ebc74d4b9d82ae)) (q (w 0x22ac44483cf173a 0xcc444f8977119e 0x3b44198c94112ba 0xd6c1af8724913f) (w 0x1ae431b8ef0973b 0xe8407a8af719de 0x1c9420082a50686 0x3b4452d86cd17fa))) (q (q (w 0x227c4e1898d136e 0xb4c5bc42a58106 0x29643668bfd0e4a 0x227c4e182a51da2) (w 0xcc44df42a58106 0x25044ae83330672 0x38044e08ea28663 0x1e644a08889119e)) (q (w 0x20fc74a4799919e 0x1e64455883f82ae 0x1e664a08889119e 0x1e641e48edb1385) (w 0x20c19882a512ee 0x98c17942a592ba 0x25041528ea28f33 0xebc5ed87a6854b)))) (q (q (q (w 0x171c4d889b302d2 0x227e2ca88cf0b7a 0x1caa4e0c157163d 0x72408c811d0092) (w 0xaec39981571782 0x1e9c3af873f0342 0x10741c0837f075e 0x23dc4da898b083e)) (q (w 0x55c2ca89771282 0x233c44f88ab1382 0xecc54a8c0a8093 0x474395804f00a2) (w 0x5a40e381c90232 0x8342798ee8809f 0xc241858863137a 0x72402780810e66))) (q (q (w 0x5a447b89b51316 0x2ad42108b9505ea 0x171c4d889b31962 0xf2c45585bd18f2) (w 0x26dc02483cd079e 0x233c4bb8941131a 0xf3c41f40498b2a 0x22247008eeb1156)) (q (w 0x257419882a50092 0x25dc04189c31282 0x25dc4678591119e 0x13e2b18cce8093) (w 0x38da041c537037d 0x1012152c5ed0aca 0x1b3439242bb84ea 0x10741b783ae8663))))) (q (q (q (q (w 0x12620980488ebf 0x178c3fe876d0fd5 0x227e1fe88f8907f 0x3a9a024c40b0091) (w 0x1a9e18083d10d4e 0x4fc6ad847b105d 0x29ac0e38093146e 0x3a944448e011866)) (q (w 0x26d44c582490732 0x1d4c3d7876311ee 0x33e43db8a830f66 0x1bdc4dc81eb05ea) (w 0x24944bb83d106fa 0xdd453849c19282 0x2b744dd829505ba 0x23e416782c31da2))) (q (q (w 0xa0437b89b91382 0x28d4492894106fa 0x7ac17a8cf90f5e 0x1e824e0c977119e) (w 0x1c4c51b866109aa 0x26e44de8ecf0d86 0x29c61ba83ac94b3 0x39fc1478ab585ba)) (q (w 0x1a2c35389bb1d7e 0x2a0c4e086f714b2 0x28d451e8b111576 0x33e43d787b10f6e) (w 0x25044da898b05ea 0x7ac4e183d1124a 0x1a824e0c977119e 0x29664de8aed1dc2)))) (q (q (q (w 0x26ec75f8709090d 0x2c445418a590d4e 0x1bdc76887af0f6e 0x26d44c5837d083a) (w 0x7ac1e889251282 0x2af252cc977119e 0x235476789370a6a 0x26344db89bd15da)) (q (w 0x25c5964abd9372 0x1c4c3308add051e 0x26ec75f84870d86 0x3a8c5888abb0d4e) (w 0xc0467c87af0f62 0x296437b89b9157a 0x26cc0f58a5b1382 0x24944a089b51316))) (q (q (w 0x233c4e1897707a2 0x26ec2f78e3a8d4f 0x3b3c1408cf10bee 0x1e8433087130d86) (w 0x26f4576856309de 0xf44492898d136e 0xa5476b49c19372 0x27043458ab5051e)) (q (w 0x28d451e8b111576 0x250467c87af0f62 0xbd44e183d1124a 0x25dc4a086f70b22) (w 0x25743538a5b119e 0x158c70f49c18092 0x26344db89bd15da 0x121c330882294b3)))))) (q (q (q (q (q (w 0x26ec75f882395ba 0x2aec55a828f052a 0x1ebc3d88a35147a 0x26e452c830119f2) (w 0xf444a086f71d46 0x233c4bb89c10b22 0x1a9c49289c314b6 0x1e82353c04912ba)) (q (w 0x26f4677866f09da 0x1c4a4e0c98d136e 0x28f455d8ab518fe 0xf443d787b1146a) (w 0x212e63b884a94b3 0x33ba5bcc3d10e2a 0x26c40bb858f093a 0x137c5bc85950b36))) (q (q (w 0x22ac44488631382 0x33e40fb81fd03fe 0x3b544c689b714b2 0x1c2455e49c19d46) (w 0x1b0c4e082f50602 0x3b543058ebf090e 0x250449289c31d46 0x28d451e8ab49383)) (q (w 0xdbc1b887a294b3 0xf4452c87af14ca 0x92467783a28f47 0x2a2470686a1097e) (w 0x2af44de8aed11aa 0xa543d182f50602 0x3b5430589c11376 0x26344db89b314b6)))) (q (q (q (w 0x124492894112ba 0x270635389771386 0x82c27a8c251bc9 0xc0417f89bd10c6) (w 0x2ad64c689b705ea 0x11625bccddd14c9 0x309634f8b050986 0x201433285f11c75)) (q (w 0xcdc39587350e66 0x1dfc1d683350672 0x95c1298a3d1622 0xf445328b790f5e) (w 0x18dc47c477f852a 0x121c30d82b30da2 0x26fc39a85f30476 0x95c1298339066e))) (q (q (w 0xcd41d8804d04a2 0x262c5208b79075a 0xf444a088f7136a 0xcde53287af147a) (w 0xa3c75185f31045 0x29943d88abb066e 0xcde4dc83d11282 0xe0c402c56d1111)) (q (w 0x2ad437b83371047 0x2de219bc9c31282 0xa435149bf9046 0x2dcc2b684c3098a) (w 0x218c10584f50bda 0xbd418082ff137a 0x1dfa520c98d136e 0x29044df82591046))))) (q (q (q (q (w 0x296c19b89bb052a 0x262c4bb86a71382 0x24944a088f7136a 0xcde4ae89c30092) (w 0x32e2353c2951375 0x19840e58c990bb6 0xeb4389871506ee 0x2a5c55d873f0fb2)) (q (w 0x1bdc4dc878b0f22 0x16dc10981ba8bb7 0x22ac43183fb00ee 0x55c18188f91362) (w 0x2bb431b815502d2 0xde465e861b1d52 0x176c16f82e304a2 0x26e475f898d136e))) (q (q (w 0x1b0c36880970dee 0x24944ae8ebf090e 0x250419b89c30092 0x38ec65d87128bb7) (w 0x26f41948abc8eff 0x7a4431877f0cc6 0xddc44481cb073e 0x1cfc1d68a6b0666)) (q (w 0x1e4454b8b4f1576 0x1dfe37b89c30f16 0x3a9c444839f1579 0x2d1c39f85f114d6) (w 0x356c3d287a7100e 0xde41ba8ea9075a 0xb7c17182f504ae 0x270c47b898b0efe)))) (q (q (q (w 0x20323bfc6f70d4a 0x2d7c348834b09ca 0xc744de88f90cc6 0x23dc4da83290646) (w 0x26ec04b877e89cb 0x257402489250bb6 0x218a2edc941066e 0x1c1c181842f0426)) (q (w 0xbd4128861b15da 0x1c1e4dc82df05c6 0xb3c47c828519d9 0xe7c107842f1c96) (w 0x1e4439f8a6b1112 0x24944a0898d0e0e 0x1b444dc83370092 0x249475f8097090e))) (q (q (w 0x1c1e4a086f70092 0xeca3bfc1611d99 0x94c399877f1532 0x1f6612b837906ea) (w 0xea61d483770399 0x3b3c2fb86b30b25 0x3a9c32789bd092a 0x201c39985f104d2)) (q (w 0x26d44c58d5b0efe 0x26e4352892511ee 0x208e0b489b102aa 0x9dc4d8c6630d21) (w 0x218c19484e5137a 0x4741bd8afd03d2 0xbd41d483b31046 0x22241cf820f085e))))))) (q (q (q (q (q (q (w 0x1cec39f882114d6 0x1e4451a8a97169e 0x1f64171878b0f1a 0x249447b89b51316) (w 0xf244a086f70dfa 0xf6445583d507ae 0x22ac38389bb012e 0x24942ed83c907b2)) (q (w 0xcdc4ae89c30092 0x1b3c6f3835489cb 0x1bdc75f89b9090e 0x139414782951376) (w 0x25044ae898d136e 0x3a8c4d98049124a 0x1396467894114b6 0x1e941bc878f05c5))) (q (q (w 0xeca2edc3b11d52 0x1e4454b873f0752 0xf543ec82e30f16 0x262c04b85db07ae) (w 0x29d44a088f7136a 0x379c5b943a9919e 0x25044c689b71d7e 0xea414782951376)) (q (w 0x13944e1892514b6 0xea64ae8049066e 0x13962f685c516e5 0xcde19b840d0751) (w 0x26f21d4c6f71281 0x198417a830111aa 0x26ec14a864b05ba 0x106a2edc5ef0be6)))) (q (q (q (w 0x1162325ca590f5e 0x2354582852b0cf2 0x192c17a8301137a 0x1af475f89bb052a) (w 0x26dc199836f15b2 0x1972383c6cd131a 0x33b239dc9411d7e 0xb742ed830115da)) (q (w 0xeb43d2878f168e 0x1c1c39d89bb052a 0x176e4dc8941131a 0x320446a8a3f1111) (w 0xbd418087af137a 0xa541d6864b147a 0x1c1c39d83711376 0x25744c689b70bb6))) (q (q (w 0xcdc02489251282 0x250475189b91366 0x192e4bb83a914b6 0x38ec0fe8bdb1029) (w 0x17cc67789bb1112 0x172c2de89050bde 0xcc433085950b92 0x26344db86cd1c66)) (q (w 0x1bdc75189b91366 0x296c1e788ab0792 0x25044ae89770c96 0x192e19b8049124a) (w 0x714383c40d119d 0x1f661fc889e8f1b 0xff43ec86371455 0x178405385dc9047))))) (q (q (q (q (w 0x20543c98a8305c6 0x38ec16782d5102e 0x165426186610d0a 0x17bc41187251c66) (w 0x1b344dc804515b2 0x38ca053c9bb052a 0x17bc4118e3b0cc2 0x2d845f642d58d9a)) (q (w 0x1c92411c44f08a6 0x2bdc1fc8635148e 0x3d44828a670686 0x2d1c16a86b91046) (w 0x26dc19983ad0f4a 0xa543668045131a 0x257419b8e391376 0x29c207ac049124a))) (q (q (w 0x29c16a88170e82 0x26ec14a80f515b2 0xea44dc89411c72 0x249419b89b30c96) (w 0x3a8c52d895d0092 0x23c39a40f59282 0xbf411d87070126 0x262c17182dd05f2)) (q (w 0x1144de88f7136a 0x1ae41248c60811f 0x1c92049c68515b2 0xb5404947a58da6) (w 0x38cc19889bb0986 0x24944ae8e390d9a 0x11407a83c90092 0x26e452d864b066e)))) (q (q (q (w 0x86421740938752 0x10344678e01073e 0xb7c17a830310c6 0x11e431642d58f1a) (w 0xae415f86930d22 0xccc1ba80a68c5b 0x344047478d9d46 0x29c1bd834306a2)) (q (w 0x130c34282490f3a 0xecc16a8e330662 0xa543a089b30f1a 0x205c3c9873b1376) (w 0x26f44a08ea30126 0x296c19b83a9008a 0x249432580f50792 0x1cd2047c95d0092))) (q (q (w 0x1eac1f3815d02b6 0x1c1a053c23b0ee6 0x29c1e98ea102d2 0xecc047825704a6) (w 0x1a143a082b30f1a 0x26ec2618817052a 0x1b3471983310126 0x296c0228ea30e76)) (q (w 0x23dc4da898b0752 0x124492894112ba 0x105c4d983370e1e 0x23e07a83c90c96) (w 0x17b2049c66d0d3d 0x233a053c20b09ea 0x14cc61240f59c02 0x3bb425c8b7285ab)))))) (q (q (q (q (q (w 0x55c45585c717fa 0x22aa1bdc98d136e 0xf241e783310b8e 0x1bdc1ba85da8753) (w 0x22221e9c3a91282 0x25dc4a0838314fe 0x1ebc74d880487cf 0xea41e983af147a)) (q (w 0x233c4bb894106f6 0x24944a0895d1d46 0x296c04783370092 0x1cec3538a5886f7) (w 0xf9c4a0841b0f5e 0x290419b895d0752 0x25dc52d808f06f6 0x25047518049124a))) (q (q (w 0x38cc33f8b728093 0xe5c1ce87d911f2 0xd0a1bdc98d136e 0x2b6448286b90a2a) (w 0xfe43ec8637103e 0x170c61383310ce6 0x2bdc5b985690ac6 0x26344db86cd06f6)) (q (w 0x12452d808f066e 0xb7a024c9411d46 0x5a461f408f949e 0x125c75843378b36) (w 0x5a4554833686f7 0xea624b8c0a866f 0xf4e16182cf0cb5 0xf9e1e883011c4d)))) (q (q (q (w 0x1a7c350867d19d1 0x192e2768b288bb7 0xa541d646858bb6 0xeb406f8ce68d4f) (w 0x123c49940df8762 0x123c63c470795ee 0x133a39dcaf70662 0x13cc5a9478d811a)) (q (w 0x1eae40e866a8f3b 0x13ce31884f30d41 0x193a3ecc595179d 0x25c5284805969e) (w 0x208e24b8b4c903b 0xa92278c4f1153d 0x13bc27242a58436 0x1dc0df489f8b82))) (q (q (w 0x166c5ca8eb69157 0x1a7649b869c91ef 0x23e650a859b13a5 0x24161f683f11add) (w 0xb8a492c45b0c3d 0x2fa2499c1cb149e 0x24de5e485e10a82 0x1c521f2ce6f07c9)) (q (w 0x22453c495d8b36 0x19de33b865a936b 0x26e616982cb11a9 0x26d233bc2a30ced) (w 0x18bc4a749b585fe 0x137c43749bf9296 0x5645cb49c189c2 0x290631b861e947f))))) (q (q (q (q (w 0x15ca527c6f91cb5 0x29663868533091e 0x37aa538c0971189 0x353443f4a75812e) (w 0xe1c4414a7f9666 0x94449243879666 0x380408b8878924b 0x4543a441178a7a)) (q (w 0x93c0088e84822b 0xfcc1f788109533 0xe2c1ef823a956b 0xc04525841f071e) (w 0xc84193862a87bf 0x28fe2ce8a3e957b 0x277a576cafb13e5 0x1a4c4c14b298602))) (q (q (w 0x1ee4583841f169b 0x2cb25bcc7fd0fee 0x1da25cbc2ff011a 0xc045e64bdb985e) (w 0x2fa626f8982979b 0x2f3a5f6c08d10b9 0x2f52612cbcd0ff2 0x2392617cbcf0ff2)) (q (w 0x125c5e248e589be 0x32c671f88e298ff 0x32e645b83e3141d 0x2a165e78a851495) (w 0x368a65dcee31b45 0x5a449b4ce98eda 0x25542708d7c926f 0xb6c1d84cf190b2)))) (q (q (q (w 0x35363db87a7083e 0x356e45186ed1175 0x3776220843b0c31 0x3126f2c0770375) (w 0xd7c3154deb865a 0x22ec1f18a149c4f 0x396e1e482d69c7f 0x6da737c1691271)) (q (w 0x100c6f24e7f80f2 0x41420081b89bcb 0x1c841b484049d0b 0x2cd659a8a069d2b) (w 0x3a861b883731d39 0x1e263d783790f11 0x1d8c54b87af0ebd 0x37644ee475f8eca))) (q (q (w 0x1cc43ac816e9d7f 0x7fc42940e181c2 0x1bcc646416f83ee 0x20143c547318dee) (w 0x1d6612882dd0bde 0x270a402cb69036d 0x293c76e49c3956e 0xe8431b870c956f)) (q (w 0x2c00a87fe991b 0xb440db4ec38022 0x379c22c4ecd880e 0x3b566d587a09da3) (w 0x229a76bc6d10e19 0xa546004edb83be 0x3b7633c87a09803 0x302a770c59d1769)))))))) (q (q (q (q (q (q (q (w 0x2a62409c2951026 0x1fea771c2850586 0x35bc0058011002a 0x1bcc377894a8ff7) (w 0x3b9c03e89509dcf 0x3ba667487ec80fb 0x25c770cee103be 0x125c0ac8c449dd7)) (q (w 0x3bbe18f8e689ddb 0x3bc61fe83f91cd1 0x3684779c6ed1cbd 0x250a77ac3950736) (w 0x3bc277bc9d30dda 0xfe472f4ef18c6e 0xfe471a4ef987fa 0x9946f84efb8492))) (q (q (w 0x3a0674088dc9dfb 0x2c4a3dec62b0f79 0x285445d88e102ae 0xa545024eff92de) (w 0x1bb450a4f0192d6 0x3ba46164f0392aa 0x3ba604b88c6985b 0x2f026ebcdd712d5)) (q (w 0x1cc44624f0583be 0x3c263038e029e0f 0x24e4785c6ed12dd 0x3c3e4218b5a9e1b) (w 0x260a47bc1e911ed 0x220a788c89503fa 0x24e2789c1eb03ca 0x21e278ac943103a)))) (q (q (q (w 0x283278bc1eb03fa 0x224278cc94f0dda 0x1ef278dc87f0dee 0x23f23dec0151cd2) (w 0x3c7600a80110016 0x3c7e0f281df10ed 0x3c7c43c81f11139 0x3b0e4f78ec29e3f)) (q (w 0x3c864e9816912dd 0x214a78ec9c91e39 0x24a6494887703f6 0x354e6a982c91931) (w 0x3c8e50785ab116d 0x3c960f481fb10f1 0x3c9442a81e510a1 0x3c9e04688649e4b))) (q (q (w 0x3ca644a81f1116d 0x6d40dd853b0211 0x84c18e842e9e57 0xfec1fb8f1c9e5b) (w 0x3cc63158ad89e5f 0x18fa799c66d1c05 0xfec7964f358aba 0x166c0f28ede9e5b)) (q (w 0x25c40b489d49dbf 0x3ce625e85cc9e6f 0x3cee4b386e912dd 0x281a79ec4530ae9) (w 0x13844384eff9dfe 0x25c414a8a089e7f 0x3d0e30286189e83 0x3d161f48213085d))))) (q (q (q (q (w 0x3d1e3f884e11c45 0x39aa7a4c2ab0cbd 0x39ae008824f0016 0x15d25f0c3fd17c1) (w 0x257a7a5c54f0906 0x18cc7064e219c42 0x23727a6c243064a 0x152c5364f4f89be)) (q (w 0x5644af4f518072 0x184c2684f53914a 0x20843c98ae105c2 0x25c16f4f559056) (w 0xc0c6944f578f26 0xfa4107842e9a53 0x3d6e37489e89eb3 0x3aca7aecb5b139d))) (q (q (w 0x1a063418681097e 0x143c0c28afb1d21 0x32c24680468d07 0x234439448d818a) (w 0x124e14584929d67 0x374a50bc2d9142d 0x18147494dd38256 0x3bd61cf8ef49d27)) (q (w 0x230a66ac45119a9 0x91469e4447888e 0x2c066828b009187 0x203260fc5bf183d) (w 0x8b4362480d8bfa 0x26d60f389b48d8b 0x3bb269ec1e71d3d 0x17fc3d54e9f83b6)))) (q (q (q (w 0x2fc65988bf08f57 0x176a11bc2370c59 0x92c34245db8496 0x1a16682869c8c5b) (w 0x111a1ddc3bb0d71 0x1b4c60f444788a2 0x1b1630086c48d3b 0xb525eec3d117b9)) (q (w 0xc8431642d59a0a 0x28fe0ef8a3e8c5b 0x133a512c1f71449 0xb2454c4c1f89c2) (w 0x35c60af8d708593 0x3bb643186eb10e5 0x27727afc15f1169 0x10fc35c4f618cc6))) (q (q (w 0x3c04181886c9ec7 0x7844294f65852a 0x2f0e5e188789ecf 0x3da647181d91179) (w 0x2f027b5c3f71021 0x7647b34f6d83b2 0x15946674f679786 0x333e2718eae8acb)) (q (w 0x22ba7b7c4e31491 0x7844394f7183b2 0x3dd614783b09ee7 0x350a7bbc15f1aad) (w 0x28f454883af1882 0x143c6048b6e9ef3 0x3dbe1818f6e9ef7 0x2baa7bec50f0b11)))))) (q (q (q (q (q (w 0x55c6f74aeb87b2 0x1f2c26e84669bdf 0x1f2e5b0884689bb 0x298c3be800304b9) (w 0x38ea001c22b0ede 0x9ac00185fb0bfe 0xec417182b9069e 0x8ae14a8a5d1802)) (q (w 0x1da454b8b4f0f1e 0x1aea7bfc1690eca 0x1c8c73486070c56 0x7b442a472397c2) (w 0x7b67b38bc3113a 0x355a5e1c59d13a5 0x16747b3cbcf1526 0x3dfc40e4f8182be))) (q (q (w 0x20744694f7f812e 0x39461188e509f07 0x3e167898f171191 0x22027c3c1fb10b9) (w 0x25727c4c95703fa 0x38a2656c59b195a 0x83475d4f8b89be 0x1ca633087289d77)) (q (w 0x1a527c6c7b91495 0x1c047c64d1d9a3a 0xc042f28d1d0ffa 0x3e3639e8a4a8e03) (w 0x54a7c3cf871105 0x23227c7c0ff041a 0xaa475e4edb9db6 0x3e4628486bc9d7b)))) (q (q (q (w 0x22727c9c20d0369 0x3b6e76d81f703d6 0x23627cac5bd0b19 0x25e27cbc97f03d6) (w 0x1eb27ccc9811182 0x6f27cdc8f303d6 0x32246dc435d86ba 0x33243f8810d1522)) (q (w 0x3b2a644c4df179e 0x304a6dcc59b07a2 0x8c412082331682 0x12dc2534233846a) (w 0x2d041628f329f3b 0x324e38f8c929f3f 0x10127d0c4130785 0x3cc3604fa386c2))) (q (q (w 0x7f44284fa581e2 0x355c46d4fa783fe 0x3eae0fb88009f53 0x21727d6cb610b99) (w 0x5be0b788a703ea 0x7d654b83d1066d 0x1a9a72ac4431ca9 0xf4c1564faf8666)) (q (w 0x19cc6134fb18cb6 0x92c7844c27889a 0x1b4c7c84f098c06 0x3ece24f85889f23) (w 0x3ed630286070d35 0x3ede24f818b0b1d 0x2d12692cf431a49 0x3ecc3a54b458a22))))) (q (q (q (q (w 0x3ece18086909e87 0x193a627c10d189d 0x45c07a4fb9852a 0x45e2c18c5a81eb) (w 0x3dba2c1c6631905 0x7cc4284c83811a 0x56c0ae872a9edf 0x114c286874a82b7)) (q (w 0x7bc0fc88529f77 0x3dbe7b788769f7b 0x37c2728c23f1ca1 0x3942117c22f047a) (w 0xf8c5ad4df1846a 0x91c1d18b029ca3 0x2c4c49c4fbf849a 0x33b2589c94d1146))) (q (q (w 0x39444b84fc18c5e 0x3f0e452896912d6 0x18bc30d82791511 0x1cf420d4fc58bee) (w 0x10fc00b8db49f8f 0xf443964fc98882 0x3f3607481089f97 0x3dba7e7c66d16e9)) (q (w 0xe1c49d4f6f9f7a 0x228c6d3894e870f 0x27526d3c955129a 0x12927deca091aae) (w 0x3d744e644a5896e 0x1f7413887729ebb 0x33e46af82b50c02 0x107438a85230a0a)))) (q (q (q (w 0x1d8c40e89cc8fbb 0x107c6b187af052a 0x260462489889fa3 0x31264c188a712f2) (w 0x1d9455d8af316ed 0x214a5bbc7630f5e 0x15f2429c1e703ba 0x18e479d4fd382d2)) (q (w 0x17042778cd50d0e 0x25fa79dc9651ace 0x3ce27eac93b0dee 0x1bb45034f399c3a) (w 0x34bc4694fd7929a 0x25144ee888d1bb2 0x250c37b89ca9a5f 0x223474488d29fb3))) (q (q (w 0x1bdc4fd4e899e4a 0x7ac4c049fb929a 0x7ac4bc4f2593ba 0x302c54d8b5a9fb7) (w 0x27746ec88d307a2 0x3f764bd89df138a 0x236a7edcfdb11a1 0x311c4b74f259e4a)) (q (w 0x259437b86ed12ce 0x3f865488d569fbf 0x1fac1e1831b10b9 0x33e445388c91b3e) (w 0x26226cfc9ff05ea 0x1d046cf88bd1a9e 0x355c3f687b90eda 0x219245ec2f513fe))))))) (q (q (q (q (q (q (w 0x3f443f583c30636 0x25e40a783d116ee 0x367e17a88d113aa 0x1fac1e1831b10d9) (w 0x26041e88b771fa2 0x27fc45e88db1412 0xb546b382f51b3e 0x16542f385571f6a)) (q (w 0x210c5ad8f18917b 0xc041334b779522 0x125c4ff8eb084cf 0x23440ee88ac9b3f) (w 0x23227e8caf31b3e 0x3f8e453888303b2 0x22d27e8c2951fa1 0x3f8c7e888db03ba))) (q (q (w 0x359c0f6831b0786 0x156c2ab8fb505aa 0xf0a0f6c5950bce 0xb54758831b052a) (w 0x177c25e83d102d2 0x27744bd8dd911a6 0x7b42e689e5138a 0x21da0f6c5330b2a)) (q (w 0xf647584fd183c6 0x3f9e24b8fe582be 0x3fa678d81fd1fa9 0x224a6e3cdc712f1) (w 0x226a7f5c98103fa 0xe3450a8fed8ac2 0xeac32687ab071e 0x2a4458884211f7a)))) (q (q (q (w 0x1fc41e683cb0f72 0x28242f08b830ffa 0x137c12d438f922e 0x20c212dcd071306) (w 0x242c4f685230cca 0x2d6c4ae871704e2 0xeae1e88d5f19ea 0x260c5ad86631229)) (q (w 0x125c2bd825b0756 0x2a443fe87b91aae 0x1fcc55d87f11622 0xf447ae425b8bc2) (w 0xeae4e7884512f2 0x25e44c083a91191 0x1fc43dc8a9119f2 0x2322291c5e10ffa))) (q (q (w 0x125c12d8c0b1b72 0x19962f087f11522 0xf441d880dd0fb9 0x26040b48a291fa6) (w 0x2aec33288db120e 0x1ee43b687411522 0x17843fe87f10fe6 0x137c4258b5a8ccb)) (q (w 0x1eae1e881eb11ba 0x137c6058a930bb9 0x125c3d589831192 0x17641d586651e4a) (w 0x125c48a8d568ccb 0x17823d5cb111522 0x78c4ba47dd95c6 0x130c5b085d49063))))) (q (q (q (q (w 0x3f9a422cbeb0be6 0xa546cf484b852a 0x9ac1bc8002920f 0x73426982e30c22) (w 0x3004327809714ba 0x1f5c5a388b1113a 0xf5c3c9876d0e82 0x1fb43f48fe507aa)) (q (w 0x125c6ab8295120e 0x9ae3528fd713fe 0xde674d81131445 0x24ea308c60319a1) (w 0x2aa461f48b18dee 0x113422785cc920f 0x193c61b857a922b 0x28f424b82950d4e))) (q (q (w 0x2772511cb111522 0x33e43d78a231a0e 0xa543d14aa987a2 0x2347a385e29803) (w 0x7e44334c3789c2 0x21d2668cfa7111a 0x21ca3c6cc9f0f1a 0x7d476587650fd6)) (q (w 0x3bdc0b483d115ae 0x367e2ef8acb15a6 0x2a440fa8ebf1815 0x33e43d787b117ca) (w 0xbd47ec85df1faa 0x2d842e684c30d3e 0x1a1c6cf8c47103e 0x7d679c85951f6a)))) (q (q (q (w 0x10523f3c7e71aad 0x130c7d64be58636 0x241a6cfcbeb0be6 0x241e3d787b1147a) (w 0x36e64ed86f71289 0x242241fc4e1107d 0x34b47e94909897a 0x17bc3e54ebf82d2)) (q (w 0x3ce620583c29e4b 0xb8c11582530e71 0x2d1c1ea83d7100e 0x17ec2f887930e82) (w 0x1fb43f48eb1045a 0x355c04b82951026 0x102c7eb83c3092e 0x1a942ca860b02d2))) (q (q (w 0x12f42618640845b 0x2d842e684550bf7 0x8b648a822d103e 0x2422409cd9f1401) (w 0x36e27a3c4b707a6 0xca44844f5d9b3e 0x280c37b89549f4f 0xea27f2cd9f1f5b)) (q (w 0xea65658fd716ee 0x2f3a5bbc8451401 0x180c6094fef8fe6 0x144c1a14ff1849a) (w 0x84c41f886a9fe7 0x3c047f34ff583ae 0x3fde1d38a05116e 0x3fe65ad8a231085)))))) (q (q (q (q (q (w 0x1eae33187ab1819 0xf444c1898112f6 0x228422d8cfc981b 0x2c445838e290c92) (w 0x137c421884915c2 0x212624b8b5b0cc6 0x2a6e5ad8a9b1aad 0x1d9419bca97066d)) (q (w 0x3b7e0898ede99fb 0x3fee0f281131475 0xf0a70cce1911b9 0x3ffe2058ffd812e) (w 0x27f64fe86f7129d 0x20fc800c6f710b1 0x75c0b48db91fea 0x2fec6054ff58426))) (q (q (w 0x57c483500383d6 0xbd41e88d5b14ca 0x165416a8ad314fe 0x241c3318f5ea00b) (w 0xc0453f841b17ba 0x40146248ff707a2 0x179c2ca84130786 0x106e42285590ab6)) (q (w 0x7b62ec81ed1179 0x7b462483d10751 0x21142ac85950836 0x2bea0f6c5591dee) (w 0x399c3018605180e 0x156450041ed83da 0x179e0ee8fd08837 0x27da0f6c1ed0835)))) (q (q (q (w 0x1034135441b9eb6 0x211477b840b0786 0x7b60f685590b2a 0x93457d8ff31fe1) (w 0x399c0f68a0084d7 0x7b61d3855904d6 0x29944ae86ff12a5 0xa543d788430f46)) (q (w 0x2b4c7eb83d11446 0x9ae20983c315ae 0x9ac1d38be503e9 0xb5417a8d9f0b2a) (w 0x14cc0f685cd097a 0x137c1808fca83eb 0x3c6456b8ad31fae 0x3f72135c4130786))) (q (q (w 0x7d413586658cca 0x367c35285950a7a 0x277a0facef703da 0x3fe44ee426b9ec2) (w 0x3c3c788484593be 0x22f6352825b1446 0x260418081fd1aa1 0x22f4502889309be)) (q (w 0x22f66068845908a 0x3e821d5c3ab1389 0x311c33283ab117a 0x367c0fa86fd0ac2) (w 0x115435285950a7a 0x7b429985cd097a 0xeae156865a83eb 0x3eba45ec1f51401))))) (q (q (q (q (w 0x1ff41e186bb0e82 0x32bc2f084130d86 0x1a9a483c3d103fa 0x13fc199857b152a) (w 0x1c5436186b90d76 0xf4424b8a231086 0x178254ac97b13ba 0x2f7651187f11fd2)) (q (w 0x1a8c43682030051 0x7f455482f505fe 0x2a541e88bdd1126 0x104c1e18fd5103e) (w 0x2a5654a8fa09553 0x16541e888451f41 0x96a422c5610dfa 0x2a5442289811fd2))) (q (q (w 0x12f42e886a51552 0x14cc2e684c50986 0x15840fa881f0dfa 0x96e2ca81ed117a) (w 0x25e44e289071399 0x7b42ca825b1116 0x7d440f88bd0ac2 0x22340f18d2e84b7)) (q (w 0xb52422c97b11a6 0x21147c2852305ea 0x96c3328fd90b2a 0x12f435285950a7a) (w 0x7d40f685330b9a 0x37a12dc8bd0ac2 0xaf45aa83ad06de 0x2aec67a871704e2)))) (q (q (q (w 0x1fcc30087b90e82 0x17845c18caf0ffa 0x15842ca8fe907a2 0x96c3528db91faa) (w 0x130c25b81f5117a 0x37e29981ed0b9a 0x311c1e1826b1045 0x2b5c6dc89dd0816)) (q (w 0x234c60587e9168e 0x277424b8595081a 0x173425e8455138a 0x8b456541f58a66) (w 0x8b60f680df081a 0x3c647eb87ab0751 0x37c0fa840d045a 0x8b677b859503da))) (q (q (w 0x202212dc6631045 0x307c42a43a98e8a 0x1db4570849714a2 0x20e43fe87f113f6) (w 0x102c74483c30bc2 0x11542ca8c471f4e 0x3b7c4a74523897a 0x236a332c89511ba)) (q (w 0x96c449894d1ff6 0x137c2ee87f11622 0x148c20583c30cca 0x14cc2e68595081a) (w 0x3c52291c56103ea 0x102c4e583c30dee 0x3fec79c4665988e 0x1db433289cf1286))))))))) (q (q (q (q (q (q (q (q (w 0x23440f285e10ffa 0x1584291888b081a 0xe9c2ca81f5045a 0x7b42e684bd08aa) (w 0x273a0fac0df0a66 0x3d740fa422d89be 0x20e4745452383da 0x741e1828f0e62)) (q (w 0x102c744865b05ea 0x130c25e8fa705aa 0x364442c4665896e 0x30d408681130a9e) (w 0x2f2464482a109fe 0x3fd426f81e5106a 0x3c1c4fe8f1b02d2 0x158426284bd0cca))) (q (q (w 0x148c2068fd90b2a 0x17442e68d9f1402 0x37c0fa853303da 0x7b624b8bac81bf) (w 0x3c0a0facf831389 0x302a291c0df0ab2 0x3c0a332c1eb178e 0x1c14351474581be)) (q (w 0xe3c40f82f50d72 0x13fc4fc868b188e 0x275450484970af6 0x7f42f087f11522) (w 0xe3e2ca85611136 0xe0c09e85250a09 0x1cdc4aa810d0fbe 0x286422d80250a9e)))) (q (q (q (w 0x13fc1c78a0f1756 0x125c0b6816b0af6 0x1a9429e8a091f7a 0x1d5c4ea89ad122e) (w 0x1fc45488ae10ffa 0x158444d81fd0bc2 0x26243a28fe50b2a 0x14cc2e684ad0986)) (q (w 0x148c4fc8b6913ca 0x7945e3438f81be 0x165420688e31816 0x226c4ea8a09092e) (w 0xe3c3a28fe50ac2 0x37e06f852313ca 0x3f5a1c7c3cf172d 0x2a4477b8d5b1eee))) (q (q (w 0x2b4c6a78d5a8a47 0x2b4c0fb8d5a8a4b 0x1814671474595ae 0x27723d5c603048e) (w 0xf3c75848099fd6 0x376414a884582be 0x226245ec9dd115e 0x77446949078dda)) (q (w 0x245e76d897b115e 0x2a5656581eb15a5 0xc6c2794aa995ae 0x321c6188b5296ab) (w 0x13545a38fb518f2 0x125c6ab90030fd2 0x5a42ca8ad31fae 0x2f766e68458978f))))) (q (q (q (q (w 0x17cc2618c9b0b9d 0x113462f4c0797d6 0x30c66038a00981b 0x171c56b4c5f81be) (w 0x277c6cb8c669913 0x3e1c4bd4d4f92f6 0x3fcc35d4dcd99a2 0x2a7c126860315f6)) (q (w 0x3b7e14a8bb69db7 0x170c76d860908b1 0x182439145bf8b7e 0x2b2a391c24d048e) (w 0x2b5c7eb8d5b1dd6 0x3bae4ff83ae9db7 0x1492787c557153d 0x2b5c2f087fd0f72))) (q (q (w 0x104c16a82f5122e 0xe9c5528b690b2a 0x22f645e897a8a4b 0x1d142f085230fe1) (w 0xf0c2ca88bd0a47 0x37c5528f0f0a4a 0x301c2fd4525874e 0x149477b45fb981a)) (q (w 0x2a9478785cf0bf6 0x149606f8533074e 0x2b2a2fdc0df1912 0x1d162098a01178e) (w 0x321c17a87590c3d 0x31e416a848f0906 0xa5424b87ab16d2 0x1d661e18a011fae)))) (q (q (q (w 0x149406f85fb0e8a 0x1d163088b7e8bf7 0x3bda45ecb111c75 0x14942e587450bf6) (w 0x2a94787452581be 0xe9c06f8ad70bf7 0x28141808d688e8b 0x1d12552c981116a)) (q (w 0x37c2fd85950a46 0x37c2fd8c31074e 0x37c6448523874e 0x17c4114864e8bf7) (w 0x5b40b587c50e5e 0x355c21980250f8e 0x2a445888a1918e6 0x2eac2ee87f115c2))) (q (q (w 0x3c64305849709be 0x11cc0b5ca011fae 0x1a942ca853d0aea 0x151c692416d8a66) (w 0x28cc3018afb0836 0x172c2e3852502da 0x5b62fd80df0a46 0x15d4292ce411401)) (q (w 0x2fac20d45fb8a66 0x5b42fd8a330c0e 0x37c29185cb0b8e 0x29fc210416d9dee) (w 0x2b5c2ab85be8837 0x3b6a291c3a701be 0x176420583c3081a 0x1d622dfc52302da)))))) (q (q (q (q (q (w 0x5b406f85bf0816 0x17ec352816a8bf7 0xffc5618c7908e6 0x5b42ca853d0b7e) (w 0x317a0b5c52301be 0x148e0b585230bb2 0xffc391852518f1 0x5b406f816b0a46)) (q (w 0x245c697416b9dee 0xa541e184130816 0x22bc6ec815f1d62 0x5b62b0855913ba) (w 0xd6c20282cb05a9 0xe9c3d0881f15b2 0x12f406f86cd1baa 0x156429985cf0986))) (q (q (w 0x288c3f8452382d6 0x177426f8f108b7f 0x16fc55245fb8bc2 0x3bac620857c8e47) (w 0x2a443fe874113fe 0xf0c20987458fe2 0x158429185fb0e46 0x14cc6ea83c902da)) (q (w 0x37c0b585590d9a 0x57c7bc45238b2a 0x1fc42df88b50e47 0x177426f8f288b7f) (w 0x11479c85bf0bc2 0x15842ca816d0a46 0x1b342998dd50792 0x5b60b5855901be)))) (q (q (q (w 0xbd42e784bd05a9 0x165445681f11706 0x14cc6ea83c9138a 0x222c2ac80df0d9a) (w 0x148e4bc816b0ac2 0x1ee464083831285 0x25e42f085bf8ffa 0x14cc6ea83c90b2a)) (q (w 0x22b40f880df0d9a 0x5b44e285611116 0x3f623acc16b0ab2 0x3c741ce8af70c6e) (w 0x1d640228efb07fa 0x15642998dd502da 0x5b606f816b0d9a 0x15ec4be8eb90fd9))) (q (q (w 0xdf424b83c907fe 0x27ac4478ac309fe 0x27644e48afb1606 0x37c2ca816d18f2) (w 0x5ac2ae85610ab2 0x1af41a387a682db 0x2044147835b0762 0x29cc31d865b161a)) (q (w 0xd1e0af83c90d9a 0x136c22f862708fd 0x1074632813b0f86 0x3f41a389df083e) (w 0x1ebc3ad819f01f6 0x25ec0af81ef1ef2 0x23fc44688af13b6 0x1b342ac89d71326))))) (q (q (q (q (w 0x350a07ec3c90ac2 0x2e0c453815f1a5a 0x26403181d503ae 0x1dac173832b055a) (w 0x1af427f84291d7e 0xbd4734828f06b6 0x18ec32a865b161a 0x1b341d38a730126)) (q (w 0x7f45c140938792 0x21dc45388b70602 0x1d1420983c30e46 0x3f404985fb0fe2) (w 0x24e1e485610d9a 0x2b947758c411fa5 0x7640fa8765152e 0x22bc1e1840d11a6))) (q (q (w 0x3f6366888d0816 0x1c8c45986f71145 0x103478f85e08277 0x24c07e813b0fe2) (w 0xf242b086cd0ab2 0x148c2df85fa8127 0x158444583c912f2 0x130c25b8093138a)) (q (w 0x37542e784ad097a 0x5b460386cd0a66 0x5ac2ac859501be 0x11940ad819e81fb) (w 0x1f3c3b88ca501f6 0xaf433488191036 0x2c1c3118bd511ca 0x1fdc57b876115c2)))) (q (q (q (w 0x9a41ce87fd0fe2 0x273c78e84df179e 0x3f40228be107f2 0x222c45689cb03e2) (w 0x263c4e388fb138a 0x130c25b83c90126 0x173c6ea84ad097a 0x14cc3878595180e)) (q (w 0x158406f86cd0ab2 0x24e0b6864502d6 0x24c2e5861118f1 0x37c0b5855d02da) (w 0x3ab42ac85cc8127 0x24a06fc4490896 0x3f5a049c3a71f92 0x107c0ac87af1fc2))) (q (q (w 0x238207dcd5b1596 0x2a4445d8a07176a 0x10846aa87af0dda 0x38fa07ec59514fe) (w 0x2b4c07d8d550dda 0x4ee2ca890905ea 0x179c6ad81ef10f1 0x3c34208813b1fc6)) (q (w 0x24c299855b0baa 0x17bc0f6413b8ba2 0x210c27f8b11108e 0x25ac1f18fc30e86) (w 0x25a44b888a512ae 0x3ec1808f1882b7 0x32e418080fc81f7 0x16542088ad301f6))))))) (q (q (q (q (q (q (w 0x56c2078c3b0baa 0x174409d85950126 0x21e40f7889c81f7 0x2b4c2f3841101fb) (w 0x3f8c2f380fc82d7 0x56c0b580fa81fb 0x3ee2ca80930276 0x3c620adc3e31e05)) (q (w 0x5ae7818fd71536 0x2b2c0b581591ab5 0x17442ad80fa82d7 0x7b458d8e5081f7) (w 0x25c4452895712d6 0x56c6ad416d92d2 0x5b42088ad302d6 0x4ec07d8b610bde))) (q (q (w 0x3bdc5bb80930b2a 0x4ee0498f0c81f7 0x3ee07d815b8812 0x5ae44a8383129d) (w 0x3ea0b6ca8f1d31 0x30da07dc5d10ab2 0x115462341f5892e 0x245429985750b9a)) (q (w 0xff62708c18868f 0x2b5a214c40f12bd 0x103c4b2445f8bc2 0x17042e28cd508b2) (w 0x13404380e088cb 0x2a44267857b1aae 0x13842f187f115c2 0x24246754087892e)))) (q (q (q (w 0xc6c49c86ed12de 0x104c46383fd10b6 0x11944b089650b2a 0x231a070c969092e) (w 0x258407081eb0826 0x24c07d846512ae 0x22fc043885481c3 0x311a232c8db1196)) (q (w 0x103c070447f9f6a 0x1162070c0930852 0x17042e28cd50f56 0x7243f3886c8853) (w 0x7d442e44db907e 0x1f9c0e441f59302 0x16fe5b48c468a47 0x174604989650276))) (q (q (w 0x44426c87bf08cd 0x1d2426784d31ac2 0x1ee43b68ae10836 0x21fc2f087fd0fe2) (w 0x119e4a388e9012e 0x2b843a48cc709a5 0x1ff43f884ff0eda 0x3f5c24b85e11b12)) (q (w 0x2b2c2ca83c3012e 0x1744214841115ae 0xd1a2e8c0fb01c2 0x14cc2b085cd097a) (w 0x3ec21485d1068f 0x16fc77b45d181c2 0x2b5a2dfc5d11392 0x7ac56545d18852))))) (q (q (q (q (w 0x17442088a948bab 0x3842df80931e1a 0x10447ed45bf81f6 0x10a41a385be8ba3) (w 0x2804070c0fb01c2 0x7fc1fe80868b7f 0x2584484831b10b6 0x255c24b8f3b0b9a)) (q (w 0x1654476896912b2 0x2d8407d81970126 0x179e20780e1103e 0x189e4b386f71271) (w 0x173425e8fdf1271 0x2d8404986698ab2 0x1d162df80e1103e 0x29ac42c47598822))) (q (q (w 0x2af43b6883908ca 0x178478d86a30ffa 0x1b0435c85610e0a 0x125c61b8d8909fe) (w 0xf0c6dc881f13f6 0x366c0cb80930b2a 0x173426184bd08aa 0x3ec2df87450ab2)) (q (w 0x1d64070881f16c2 0x7ac45845e78bce 0x1a8e6dc8f971bf6 0x3842df85590bce) (w 0x3860708fd90eb2 0x10a41a345bf82b6 0x2d842048668868f 0x24c2058347103e)))) (q (q (q (w 0x38607080fb0b7e 0x1b121a3c40912bd 0x210c0f68711170a 0x1fa45488b07168e) (w 0x125c3a1857b07c2 0x31dc40a44298cc6 0x3c940f645bf89be 0x13fc73389610b7e)) (q (w 0x255c4b5896f0852 0x16544b2896912e2 0x10a44fb45bf8c16 0x10a64f5897d13de) (w 0x399a2f3c6031ccd 0x182c2ca8f030852 0x17042f3884709fe 0x5e60bc82348853))) (q (q (w 0x36322e0c40f0b7d 0x25c7eb8f19092e 0x2b5c56985d51596 0x10a42e083c30822) (w 0x24c07d80e10b7e 0x16fe26f8a048853 0x20845e7841916bd 0x137c40a8b111506)) (q (w 0x14c7f088208833 0x1e1c632829b16be 0x2eb432685f1100e 0x137c1f083dd0832) (w 0x258424b88490cc6 0x258c4b8895712d6 0xb6430588ed12d2 0x7b458d8b5a8537)))))) (q (q (q (q (q (w 0x17064f289dd13be 0x17564bd86991a9d 0x2902232c4db08c9 0x98c31044db84be) (w 0x103c14d45e788da 0x38404986a50b2a 0x1cb214dc4290ab2 0x7b418084df0832)) (q (w 0x255c4b589610786 0x292a326c96912e2 0x277c34c81ed101e 0x19a64f289dd12f6) (w 0x16fa0bcc17d02f1 0x16fe26984d1092e 0x238c46e8e191849 0x2b842df80971bfe))) (q (q (w 0x116c33485e10fe2 0x4cc795854f03ae 0x16fc54582de8d8b 0x285c2ef88390cd2) (w 0x11c30f8b9308b6 0xabc161824304ca 0x1af41e38705051e 0x1b1400783410146)) (q (w 0x16541e1841102f2 0x158448f85ef0ab2 0x28e3018ceb098a 0x177c41c84650cd1) (w 0x16540aa81a3018e 0x7b446e41a3832e 0x2c443a488e311b6 0x17843fe87f10eda)))) (q (q (q (w 0x68c79581d70cd2 0x434098802b0786 0x242368c350a9e 0x33ac5b484c50146) (w 0x180c48a891f0ac2 0x156414d85ef0c9a 0x24c07080fb0852 0x3fec44940a38b2a)) (q (w 0x236c0d1c94d140a 0x1782157cbb713ba 0x2792232c9dd1012 0x3e142f0466984d6) (w 0x119424b86490cd2 0x1fa45488b470fe2 0x11960aa81750afa 0xf1c208828f055d))) (q (q (w 0x1adc1e1856108ca 0x17bc32680a309fe 0x3ec21485590536 0x28e2ca809301c2) (w 0x68e6ab81a31f51 0xabe4c48e99141d 0x1c342a3827b0c3d 0xabc65786c30d7a)) (q (w 0x3e142f087fd0f72 0x18dc1e48411076a 0xf0c1e485c10ac2 0x28c1f883ed1cd2) (w 0x3ec2ac85ef0c9a 0x10a42ca809301c2 0x98430f40a38536 0x15847c443c788da))))) (q (q (q (q (w 0x25841e18663184a 0x25a44b8895712d6 0x5b60b68b5a87e3 0x7d62f18aa103e9) (w 0x223418080971be9 0x25144ef869911a6 0x44c3a4446592f6 0x253c46e88950b83)) (q (w 0xafc1b880228c9b 0x309474c85fd06a2 0x89c18088e5150a 0x11943ee85be8047) (w 0x3cac03481d70102 0xd041e083bf14c2 0x371422d85470d82 0x15846cd83c30822))) (q (q (w 0x22340f184648b7f 0x68a232c97b11a6 0x11947c285e11526 0x2e4a0d1c15502ea) (w 0x188c0168d1d05ea 0x137c30c86211bbe 0x17843fe876d0c9a 0x75c2088465044a)) (q (w 0x11b41e181a31e56 0x15642ca85bf0012 0x68e2b08d9b098a 0x193474c8b5b1301) (w 0x1ee43b68abb055e 0x3e142f087fd0fe6 0x15841e1841108ca 0x17341f881a30792)))) (q (q (q (w 0x156414d80a316c2 0x3ec04985950852 0x3092051c0e1094a 0x271420789270ba2) (w 0x273c3318ef70ab2 0x27544af8979139a 0x38404985950146 0x15d20adc15b0147)) (q (w 0x7a41fe41a3825a 0x10347748baa8537 0x258424b840b0786 0x1654204896912d6) (w 0x28c0ad83470ab2 0x2804051c0e10126 0xabe1cd8f5882b7 0x3e5a0adc55902b5))) (q (q (w 0x38a434785e30c1a 0x137c58387d70fe2 0x27f43f48a910cc6 0x1fca1a3c4970af6) (w 0x1b0c2f089fd0b06 0x27ec1a384ff0d72 0x36e420886a31f5a 0x24c3138595103e)) (q (w 0x102407080a302b6 0x3f6405180930c4e 0x1bdc4b340a38146 0x130c25b82a681c3) (w 0x28c3088e6682b7 0x28a07dc0fb0b8a 0x189a1a3c0fb1026 0x3ec0518d9f0126)))))))) (q (q (q (q (q (q (w 0x1ff47ab8f0687e3 0x15846dc8f170bc2 0xbd4208828f1faa 0x130c2ca89090cb6) (w 0x17340ad83c3096e 0xc0404b8acc87fb 0x3e144fe8f070bc2 0xa3c7ea856108ca)) (q (w 0xf0c2ca84110cb6 0x7f41c18a848853 0xd1c1fe842888cb 0xfc40ad84b70986) (w 0x3ec6cf85330b9a 0x10241f840a38146 0x259478780a38146 0x3ba477040fb8126))) (q (q (w 0xe0c75c4347918e 0x375444087fd0792 0x165429985610bc2 0x24e44b088a503ee) (w 0x33aa1f8c6cd12ae 0x3c341f883fd8b96 0x24c07d89650146 0xf0c206834687e3)) (q (w 0x22944b4895f0816 0xfc409d83fd0126 0x3ec4b089650146 0x38e407040fb8126) (w 0x24c49c80fb0276 0x1eac78740938146 0x28c049840f1402 0x22c1868af481c3)))) (q (q (q (w 0x4ee3a987b281f7 0x3b6c376840f1269 0x3bdc07080930822 0xfc62088092868f) (w 0x25c214c40f1235 0x228c20888c51dc2 0xd1c4a68943128a 0xd52070c0e10126)) (q (w 0x2fac64d85c30c0e 0xd1e05185f3180e 0x2152070c0e11402 0x2262252c89d03e6) (w 0x2e541328a6b0dba 0x30dc43984f3064e 0x281c4708497012e 0x187c56b86ed13a6))) (q (q (w 0xf0c23484110c62 0x2a122c1c595081e 0x283447083011d42 0x160c2088ad50dda) (w 0x31e42e385cb0b2a 0x28c07083f51586 0x160e049840f0786 0x35bc1a5855f08cd)) (q (w 0x13cc19388c50cf6 0x31e429e84110f3a 0x216430583f51586 0x251420783c3186e) (w 0x23121a5c5950b8e 0xd2c208894f1ca6 0x250c4a2894d092e 0x171c20783c30b06))))) (q (q (q (q (w 0x280405180e10126 0xfd45618c790a4a 0xd2e05180e10126 0x119e4f181eb11c1) (w 0x14964a281eb1189 0xd2c20884670dda 0x28c07085c70126 0x386049840915a6)) (q (w 0x1c1a1a5c90d11b5 0x3a7c46945838502 0x22bc4ee89df10ce 0x103c04945bf938a) (w 0x2e0c0fa89788ba3 0x7d650b89291382 0x18ac31d8ac515ed 0x18463d0881f15b2))) (q (q (w 0xa1c06781f50b7d 0xf0c31b8af71d4a 0x119474141f58446 0x382c55a8d6f1d86) (w 0x2b62232c3f307de 0x11940fa881f076a 0x12f426283f10c22 0xf2438f83ef07e6)) (q (w 0x3efc2998dd50b9e 0x156436680930b2a 0x17441e180a301c2 0x11967348f3083eb) (w 0x7d6070856103e9 0x17522dfc55901c1 0x260a2e8c97b19a2 0x17444948b8311ca)))) (q (q (q (w 0x334456f45d1942e 0x25144bd89db04b2 0x18ec34d4259942e 0x188c01485d08bab) (w 0x229c67488c88ba3 0x17ec5c187fd12f2 0x33c50b883904b2 0x160c2e88af7050e)) (q (w 0xfc448b82230baa 0x12f42628e690ac2 0xf2438f83ef07e6 0x16fc2998dd50b9e) (w 0x24c2ca840f0786 0x7d432e83470d9a 0x24c20480a301c2 0xfd456183fc83eb))) (q (q (w 0x28c04980e103ea 0x125c41e857a8127 0x5c37688ea8147 0x1b344d5800d0026) (w 0x110421f80df0d72 0x214c25240938126 0x1bb43798a1081bf 0x7d6373895281c3)) (q (w 0x2fe212cc0e112a2 0x1b8a1a3c3af0f52 0xfc646a8ecf0cf6 0xff63d3873f0fd5) (w 0x116421fc4411ec5 0x2aac5fe86cd0cf2 0x380407a88c4894b 0x160e18f85da81eb)))))) (q (q (q (q (q (w 0xf4e33883d30d3d 0x16fe45983d912cd 0x257c4b48cbb1149 0x17460c88b308b9f) (w 0x72a2edc08b0395 0x28e453545fb8112 0x292c3c48af48c23 0x25c1808ea10602)) (q (w 0x3842b08ea28ce3 0x1a8e1f187148d33 0x1ade1bb83731641 0x1082362c76d0bb5) (w 0x29e2371caf50f12 0xf0a383c08b061a 0x1564070471f881e 0x12fc67547459d46))) (q (q (w 0xbd43acc8d50d42 0x25c5058af50c5e 0x3844d389f30ce2 0xe0c089807d1d46) (w 0x1e1e34c889703c6 0x27cc317831b0eb1 0xf0c75180e1134e 0x1d6603e8d150f0e)) (q (w 0x3e40cc81bd1171 0x1d5c74d813d0792 0x13040aa87fd0f72 0x33ac5b48bd30bca) (w 0x3a8c07089a713e6 0x225c0f183830226 0x2a0c51b41998d32 0x1e2626f87878f6e)))) (q (q (q (w 0x2541ab80d31649 0x1d5c535813d0122 0x2f4c2f287fd0eda 0xc2c3c48e9b0226) (w 0x243c4d289f1060e 0x1a6444b81e30706 0x1e263a289e109be 0xe0c3c487870841)) (q (w 0x137c34c889703c6 0x1d64505874513c2 0x66435047599a2a 0x2bd450582f50c5e) (w 0x21c479f808b01f6 0x78c3a289e10eb2 0x44c03e80e10706 0x66634c88971a2a))) (q (q (w 0x38c43a2c55913c1 0x7840e587630fe2 0x44c75180e10116 0x33aa3acc699112e) (w 0x1d644388c9509da 0x3844d389f30c5e 0x3ce23acc07d1d46 0x1e263fe876d0e92)) (q (w 0x27840f284df0bca 0x44c75180e10ab2 0x1d645058699112e 0x66668a8199130a) (w 0x1d6626f87fd0bc9 0x1a6444b8ddb1f41 0x10344c2479d8332 0x1d643dc879d0f7f))))) (q (q (q (w 0x3a8c07087450332 0x125c14a8e8c8f3b 0x1efc0fe87448f87 0x1a6444b80e10f3a) (w 0x34423cecea30332 0x141c5228ceb093a 0x22e40bb858d0b1e 0x16542cd85ab13a2)) (q (w 0x269c4f98a1317c6 0x308c21047bf8c5e 0x389453982f509aa 0x33ac33c88d48f8b) (w 0x1f141b5861b04f2 0xe0c31789a713e6 0x1a6444b81fd0f7e 0x10344c2841112da))) (w 0x1f40cc879d1416 0x3e3c0e11d46 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053941280395296874),(14,12953460790),(15,1094503917570736158),(16,1012735900393173226457181380626),(17,3568530311641554682739263168802364421652668448),(20,70427603630808318149271692),(29,1139536064077643964),(34,139104932995265),(36,14362820694),(39,75264524628598618993475744),(45,29319845686888028321480733),(62,1982694),(63,8412728729038447370434),(65,8117526762517664342156),(67,145656971797817563039802907948494673379345),(71,1292559484488859662),(73,133605495619799),(78,1441249191900184608),(81,3948017612972844777486),(83,1085491220019667089),(94,126453636219014),(96,963853886832238615),(111,711654512695713825),(112,16644980791),(114,8117414157133615882380),(122,117658348617751),(125,34154552733062029826506769),(126,864778000343957537),(133,121508719665298),(138,10551929449170115747865),(139,76171182131347190670123219),(157,2629913),(167,981870484633411611),(173,1058467422225785007),(181,1080947480969355321),(182,309519165923766780676683456544),(183,864776900026572833),(188,1022419930287661190),(198,7490215850328657715346),(199,981886983952629915),(200,878304192523108507),(201,981886983818403975),(204,133051511095351),(209,74961665925842512251117703),(214,86446239585456102966550542),(246,13356005721448725102683),(250,16643940406),(277,33069976172687890742095584226902422332824149508110),(278,1080983763846643793),(279,614090803558139176332473483398),(280,873792345753075846),(281,614091710621479301175191879814),(282,124804368777350),(283,111234457600773039487164461),(284,1271288134118283426971757827006145081196797986),(285,14905419600110310195234),(286,873791246241448070),(287,873793445264703622),(288,873797843311214726),(295,107214464712872),(298,2089335797133173826439968242941962),(300,2031858),(301,109412398870107955571154991),(302,10847144912192706764806),(306,95668787273862),(307,279807093823562070999276314638),(309,8855491120847081283680),(311,1621361843598065703),(314,1139543212648267957),(318,72846525446946367144100034),(333,436899746356125713),(334,10994736874783114616842),(335,10994736881380184383498),(336,309514329630138465305336471574),(338,8412728728487013326993),(339,1062978718233223343),(342,837765199746654346),(343,7121285482350571135129),(344,1053944579064422538),(349,5132046387855317505098096957554844),(355,1135035757280059467),(356,1067478468093370536),(358,129206643695786),(362,1085489020191391920),(373,11879637135),(407,716156463526002742),(408,1139547611231649980),(410,11585118260682304167978),(411,1032515439619671655611281924127),(413,11289920813158069854226),(414,8302021236950171861131),(417,102266662445202),(418,133053390684339),(419,309521584070553912365539541018),(420,133053390676114),(421,1053962170175938590),(425,1139547610761617589),(426,73450914551760238329561282),(430,66497856869826268782346380),(437,16242262243),(444,19647258425742143007178777),(445,32342160285461448380203034),(451,1116998270905221177),(455,19647221496230696194383889),(456,4464548965583463874585),(468,2957581),(469,71335294236807155785498762),(477,337600488073151205944757994323605647114411),(478,9335115471767922434203),(481,1425454),(482,8412701700842472407194),(483,1044962121572753543),(489,1085496716772851885),(495,67132504457827065467285634022837059613),(498,2515266397298923014271456770277404),(499,309519165923789298674753200160),(504,616567288468577138173910843565),(510,1418651476888338449),(524,898782251622495135889449558077),(525,11807033183448947097632),(532,12549799982),(534,1053944571010342955),(543,16376553667),(545,139104597278893),(546,15099936792),(547,15101141145),(558,2028456387322249135360833805762570),(559,1585403423309398048),(562,76473745663674068514472104),(563,9150593953745940783137),(567,8966176093294126874824),(568,126457260597382),(575,76171514199766513923891408),(576,76473265980763713637466300),(579,1121530463943221474),(582,435805674616520401644369838214),(585,128103306305670),(589,12175328519691929477130),(594,76473745663681218024734920),(595,119860459298954),(596,128656552321162),(597,128657491845258),(601,6442893336),(621,1121523314097250473),(622,123314197123837315508215814),(626,75264044999732556069077149),(631,8892357587952331268290),(632,76472970819354333076275345),(633,1085494517279621265),(637,131956429430928),(638,10603913246),(642,12470512451469814947858),(651,1089990970954121427),(652,981902380739747986),(653,1089988771796639890),(654,1089990970819895442),(655,1117018067014615234),(657,32342160285446053338234894),(658,1008893182312103969),(663,133605831123122),(690,72846193360509894789431449),(705,75264524556531677361873069),(712,963817603619627039),(726,8412728729038447247554),(730,1139544312226996437),(731,8412710713539151020189),(735,8486340029207381065789),(736,10551785333982039891993),(743,4746623645332425715597820526059534),(744,986395533261389980),(745,1585329197751205905),(746,1121528814205796521),(749,1288047087694561297),(751,1008911880251637793),(755,1040455773166362759),(760,194621209362531),(762,76473745663674071132070082),(763,9187564043226314031272),(764,125359158288584),(765,10551749296938616537105),(776,13023838195441448722446),(787,15436562490),(788,8117409665079062012051),(789,1026919683100868776),(790,9187564032778806075537),(798,1117024664621465800),(799,1080992019110232232),(800,74962293209726508034818248),(801,1117024664621220008),(805,8892357580805304238225),(806,86447051251253678101094432),(814,1139547611231772898),(818,29319845736432572427624479),(820,9298240005718076661856),(821,13429788193594314162220),(824,4169256924873861890079),(827,1058458625931436205),(832,76171182140358783877128334),(833,8966104026349407748235),(834,623997044324478254521815269548),(835,76171219020335037466517712),(836,1135039063399170220),(844,16241598519),(846,76473524289237686672859340),(849,14020088509750529499165),(851,11585037196439035723823),(859,19647258443769185967489047),(866,1950076232918024209),(868,1657386792259166225),(869,13724918087124272185396),(875,7121294485151041167390),(876,12953460851),(878,1026938926231920775),(879,138555110105330),(880,5132063721132041249219137427275970),(881,160949132097932087276167487502),(882,1135043461982617780),(893,15053083658781287170102),(896,36574175444396339576037408),(899,34154552751076428335988753),(908,12765583798204147130397),(911,1531950),(913,1022612225890252600466699935773),(916,1139544860908814445),(917,14351864145614343323654),(918,37783101309053563100954672),(919,14499438098204019736582),(920,129203219914782),(921,14315123789751604543522),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,626472924476817976968210743453),(926,3023169),(927,3514655),(928,3547451),(929,37783101309053563839332412),(930,1121529362551554144),(931,3318029),(932,1288055334098952214),(933,1053963273782313164),(934,3547409),(936,2351385),(937,3449113),(938,3514649),(939,3547417),(940,237502095695904),(942,3416349),(943,86742825904327642453377050),(944,3547421),(945,3383583),(949,9335174030106943537182),(950,3547423),(951,14499591230488700059682),(952,14647165183078376472610),(953,14794739135668052885538),(954,14757935753601934344246),(955,14462787848422581518390),(956,16309330098),(957,3186983),(959,117570471193471488694116358),(960,3350823),(963,1445708812069117983),(964,1589876773481603094),(966,100954603745421208274419759),(967,3481903),(969,3547439),(970,3186995),(972,8523188491806907154567),(973,1292586425543950368),(974,133048558297143),(976,1121528814205984976),(977,37781330205429361757511722),(978,1139544311153205436),(980,3121467),(981,15504023726),(982,711649014735487006),(988,3547457),(989,3187043),(990,73450656238788712510881960),(991,2810232856466347275744579010603082901302501408),(992,14942313105852063088706),(993,32342123342433154566053902),(994,626470506330048803594448601120),(995,1089964026207412279),(996,3318087),(997,9298276039463033086162),(998,3252579),(1001,3023183),(1003,3481935),(1004,1585388572453380128),(1008,2892119),(1010,12802603372845937917984),(1013,1288047087694594065),(1015,1035926881885814886),(1020,3023201),(1021,1089996466230231208),(1023,1080944184179867760),(1024,702641815480746012),(1025,1116972981198831736),(1026,564563831446265632590063108236),(1028,8634085138375918829601),(1030,297137347494716228791800496162),(1032,1008905284121591904),(1038,10551947470166701637663),(1039,15705358563),(1041,13355929156955450859567),(1042,1139544862318485724),(1043,136355885326525),(1047,123315045737123898500644930),(1048,878307482668359705),(1049,26296350451642499535708185),(1050,53328394534929),(1051,950357939344203914),(1052,86871082655759),(1053,3449209),(1055,3579082699059637731345),(1056,11585118278274758623261),(1058,27808651491859996669722653),(1059,9298276039463033012434),(1060,571966081251154743316080975932),(1061,37782879880570133010571293),(1063,11806208971389683367961),(1067,2974049),(1085,684627416971264024),(1103,616566985757479887344309108893),(1104,13577366650333239771233),(1109,66497856833787026402869393),(1118,15237497052474294886447),(1120,1558304301049856026),(1121,9298280542513239957673),(1130,1121528814205984944),(1135,1040418382992457758),(1138,4169432588352093552672),(1139,2951794321361710825489),(1141,80273610948662),(1143,837749804301860922),(1145,864771402066083904),(1146,11806208973589243494429),(1147,37782510941167466200686609),(1148,9298276025712023183453),(1150,981864992377716826),(1152,1008886590141939808),(1153,64080595611984007657504902),(1154,851283145185796150),(1155,136349642842136),(1160,32342160285460896812359702),(1162,1135030266232520905),(1163,1008911880251736097),(1164,1135006073687965820),(1166,109962371203209),(1167,1121529911972421813),(1169,53199119357155448965939336),(1170,127558851551271),(1173,626472924476876542457144828104),(1174,9187573052624927908041),(1175,10551785325185745502233),(1176,711652314142883979),(1177,14206428078128464511811598),(1179,29319845736439718850330655),(1198,14020088509750865256508),(1227,34156139261156903793066016),(1231,1562766664964194318),(1240,13577366650333239771184),(1242,2398346971400487747601),(1244,1121528813870096557),(1247,1121524407836917814),(1248,131951059804241),(1249,16913186940),(1277,15705358442),(1278,16108011632),(1279,711654509138894875),(1280,2031846),(1291,1080969473349263407),(1292,1504264404458881094),(1293,100954456603869159950467142),(1294,1026937277300441282),(1295,11142049619144025038865),(1296,2629919),(1298,563003284097794077),(1299,1292568831210160160),(1300,10551947470165694996502),(1301,9187577554575019221164),(1302,1292568830941724704),(1303,8264979067335235330075),(1304,1094503917638443206),(1305,1026938926232256665),(1306,3383599),(1307,1585320400517603359),(1309,34155733486820580227538966),(1310,3383611),(1311,436899193714614294),(1313,74962256293719262832951494),(1314,125358554357963),(1315,9335079443522806939842),(1316,309519165923712734181814820878),(1317,11806425149669892284448),(1318,8855419025868775497821),(1319,1884247),(1320,10551947470165694996494),(1321,86441775180659589822799886),(1322,9298276039463032791218),(1323,2031703),(1324,75264635291046463315312792),(1325,2031830),(1326,11142315338119512449038),(1327,563003284097728541),(1328,8965991420966902775942),(1329,282280554095039643588122443794),(1330,11806479192865622130736),(1331,102266997989522),(1332,1080959577744744497),(1333,10551974489564368805902),(1334,14362927238),(1335,1445688469694529562),(1336,86865042857999),(1337,1139543212648366288),(1338,34154552733070276230897686),(1339,1139547611231568050),(1340,19647258394216945615552526),(1341,37782916796570231252451357),(1342,12952387614),(1343,136349642924089),(1344,6973580914923319853086),(1345,3514721),(1347,1445708812874547232),(1348,9298280541963685331113),(1350,166581380890638),(1352,3383643),(1355,3416379),(1356,1026919682631098536),(1357,37783101309053563839152154),(1358,1134987379708313724),(1359,9335079445721964413122),(1361,19647110820272602746191886),(1363,14765744323),(1364,1117015865776390177),(1366,963857192078991494),(1367,12885614656),(1368,14362869824),(1369,14362591262),(1371,1884374),(1372,76472970792326687528386754),(1373,3416445),(1374,8892357563211104788625),(1375,136354475982944),(1376,14315123807345938333762),(1377,16980418748),(1379,76472970819353782313779360),(1380,1843353),(1381,16644292638),(1383,10670784566),(1384,14430003350),(1385,16644571200),(1387,16644833376),(1388,1139547611231699122),(1389,228706002673756),(1390,1094504467595583658),(1392,3383631),(1393,2892111),(1394,3416411),(1395,9298028305192797995054),(1396,2744607),(1397,11585118260681968443421),(1398,15369650290),(1399,1139543210634641553),(1400,1085494517078286505),(1401,1134992872366907451),(1402,19647110820264355939139598),(1403,1139547611231748280),(1404,66196252509633430609363084),(1405,16309330130),(1406,14508844000472858901004302),(1407,132505111175335),(1408,9150670557827942449320),(1410,16174882992),(1411,3481969),(1412,1585399016739749920),(1413,1135030266030686301),(1414,129206173802669),(1415,8412701704141543784598),(1416,3383659),(1417,777497073694557694128294322202),(1418,11806208971939372072977),(1419,267427390867211971266286649376),(1420,136352328261805),(1422,1135037413930442924),(1423,1445688469694595098),(1425,2028448957264014187361744988487686),(1426,2028404384168011861222355525255174),(1427,2170465435547780508135207559380998),(1428,8855446014478036377647),(1429,11142315338119445266446),(1430,19647258394225192691040270),(1431,8265127720761850642528),(1432,14698438810),(1433,1116976274834137143),(1434,9150639005139001606187),(1435,837705268711596057),(1436,990912328639144095),(1437,129207784136843),(1438,1711498158918238268),(1439,129207784038539),(1440,1139543212648317098),(1441,1026938926231920787),(1442,990912328974688403),(1443,3481963),(1444,139104060407989),(1445,11585073225236054728730),(1446,111230030706451772110012464),(1447,3416427),(1448,139102985756733),(1449,1085497268072218825),(1450,1085494517279613073),(1451,851278747542053002),(1452,792357796103220073476047437872),(1453,14020088508102268911676),(1454,1094495120404332698),(1455,13577366650333239574576),(1456,133605831188693),(1457,7084252354570109820987),(1458,118211594215559),(1459,1026942224767189186),(1460,125359158337730),(1461,120410617782426),(1462,1103507266723184834),(1463,1026944424528675010),(1464,1013430876397363357),(1465,1121521666641985730),(1466,1062978719844090060),(1468,874058210368691508877979942944),(1469,136905573728361),(1470,123709823721632),(1471,9335137998015148163266),(1472,2951812335760220307470),(1473,3579082717203525926944),(1475,1139539913039519898),(1476,2730433392477196206094),(1477,1094498968963555482),(1478,1013430326775750810),(1479,118211594494102),(1480,783705503623798799),(1482,157786428899360),(1483,2398346971401226027025),(1484,8670987639222433071242),(1485,27808651491856696322809878),(1486,139102986346675),(1487,1013430876196315281),(1488,1099011915513651410),(1489,1292566082363932698),(1490,1139539913039519931),(1491,11806479192865420607517),(1492,1085497268072095913),(1494,13356005721448725102666),(1495,1121528813870252208),(1496,1932106369058734097),(1497,1026944423790395545),(1498,12765628834750780399645),(1500,837768498281513018),(1501,157786428801056),(1502,3579028655864109285390),(1503,9298244509318241714380),(1504,10551803340134145040406),(1505,9150566911255912357917),(1506,12765709902292852490266),(1508,3579082731498653351962),(1509,1139539913509396685),(1510,13577312604388260847663),(1511,1585329197751697440),(1512,436893149286678560),(1513,3579028655864109285398),(1514,1657386792527921249),(1515,4612194984016132972636),(1516,55616491349509745386070151),(1517,1292595222710714416),(1518,4685801187413691864390696734933126),(1519,130306826453197),(1521,5050916748228279694518374927654944),(1522,8892195436922919960721),(1523,1292583126337929242),(1524,1080969470195408960),(1525,73450951463264434129682626),(1526,864770297587687439),(1527,4169450602747650113553),(1528,8412701696994047139994),(1529,1135039612953878729),(1530,8560329705974331408578),(1531,1049400842832846880),(1533,1562802403186180128),(1534,1139547611231781084),(1535,129758143275051),(1536,37782879758955350617096239),(1537,1026936727209050306),(1538,3579082717203525926941),(1540,1058469622188753101),(1541,12765561280205473407007),(1543,626472924476854024459007885506),(1544,1058466873409683661),(1545,9298276039463032750258),(1546,9187564041576979767490),(1547,3579082725450802528270),(1549,9187347845151808798750),(1550,1058466323049701515),(1551,1504255606821888014),(1552,1139544312227045589),(1554,34156139337732941200875552),(1555,76473561160204537420161218),(1556,123617277192009961460531234),(1557,4612172457219889520669),(1558,37782879876034095910985742),(1559,4169450606599229636640),(1561,5050916748228279694518374927663136),(1562,118211594018951),(1564,123708816728209),(1566,68917073739262014017216666),(1567,1032515441575152628765896966170),(1569,2951812335760220307473),(1570,4169297444625050714129),(1572,623994323983066653078063677499),(1573,1139540462862344379),(1574,9335043413625335685147),(1575,1040449725516537879),(1576,1878069771875614780),(1577,1950094376806318112),(1578,132505111232621),(1579,1292568831210225696),(1580,1139544860908806301),(1581,9298240006267967611082),(1582,76171292834334579537576138),(1584,116010960453811),(1585,1022604971449958754996294475818),(1587,34155991687204313848217632),(1588,12765709898993713274909),(1589,1058472916629209118),(1590,544757697290793403921059741836),(1591,596757225045819665082477830289),(1592,1062978719844114637),(1593,100957333674372041076719688),(1594,2028448957264014187361745860968463),(1596,9335079443521531822237),(1597,73450582456301171074187318),(1598,2744641),(1599,12765709907790813421594),(1600,11806353092076122865689),(1601,4612194984013112664081),(1602,1085494518957547718),(1603,1085494518957662409),(1605,10551929453568162258958),(1606,1121530463137374361),(1607,8966203116541158547657),(1608,132506990485703),(1609,626470506071744914045481230512),(1610,1085495067505336465),(1611,623996742166823858302160109778),(1612,1094504467595583690),(1613,1139544311555875029),(1614,1044962121573015718),(1615,1134986279256858705),(1616,1058466873409249419),(1617,1085496717980950733),(1619,62871706699349633019265160),(1620,8892199941622528737425),(1621,990912328639144093),(1622,4612208489316584226848),(1623,4612208489316651335712),(1624,9298140884736309698590),(1625,3579082717203525992480),(1626,851282595832750218),(1627,8966104026352293486731),(1630,127008761258150),(1631,119860794843274),(1632,3579082717203458818077),(1633,1135043461982617789),(1634,118211594469399),(1636,29319845686869884500394006),(1637,139104396075209),(1638,8929215044004330766538),(1639,12322934004626560786446),(1640,1008889889078911009),(1641,72846193360509896198996128),(1643,120960977158219),(1644,9335169527061703000269),(1645,1441253589946695712),(1646,1414224295265525810),(1647,136904768422005),(1648,2150183021712667094620374800023562),(1649,1044962122310992040),(1650,1139544862318362829),(1651,282280554205729115229634494482),(1653,1121521665970897090),(1654,1044962122311319746),(1655,1121521665232617625),(1656,623965304708415998803279527983),(1657,1139539913106604205),(1658,11806479192865622130720),(1659,990912328638898323),(1660,11806479192865622065184),(1661,1139547609687875765),(1662,710651029405472784137509625887),(1663,1139540462862180509),(1664,1139539913106366621),(1665,7084346957107501006992),(1666,16175112368),(1667,37782510941170765541015584),(1668,10604142622),(1669,127006881923177),(1670,1121529913046376658),(1671,1121529913046393045),(1672,9298244509318241714379),(1673,869293696008462390),(1674,16241639454),(1675,136354475983053),(1676,1117020815726657748),(1677,103916332540050),(1678,4169432588351288246304),(1679,508966138500882464),(1680,1094495670428213395),(1681,133055538421906),(1682,1117024664487215302),(1683,97318457368710),(1684,4169432588349073522705),(1685,5903674262249538740366),(1688,9335151509363786129602),(1689,1139544311152943261),(1690,76473745596118426715701408),(1691,1139544311153000629),(1692,596757225045801650684908077250),(1693,9335174030110165172429),(1694,2398328957001978265617),(1695,1657386792259428400),(1696,136355549880497),(1698,614091710584585833374241325254),(1699,716158662817660982),(1700,648571676279431194),(1701,15385147569556775731260),(1702,1059696320886729280101571313679),(1704,309514329630138468605683433504),(1705,1094503917571096749),(1707,1558304301117038618),(1708,309519165923712737481087778833),(1709,16644276252),(1710,11806479192865420779552),(1711,114859759342597481028821024),(1712,117269494144196338226946082),(1713,37781330205425513064038426),(1714,122407096840658888262115334),(1715,8412728729037172129949),(1716,3579078213603831447581),(1717,11806208973589042167833),(1718,122105197422654854925770786),(1719,98967590600758),(1720,3579078222949680152605),(1721,1044962120431968431),(1722,16309305557),(1723,1139539913106628796),(1724,11744493598),(1725,11744575542),(1726,309514329630138468605683425297),(1727,133606435250389),(1728,119861130453138),(1729,120960977551507),(1730,1044962122311000233),(1731,1630361895557619754),(1732,3579082731498653696032),(1733,8670987648019666911370),(1734,508960089173131278),(1735,37783101309056312685330464),(1736,62871485144761566481203340),(1737,869298643206905910),(1738,139102986313901),(1739,1008885488952279121),(1740,73450914551760238463779010),(1741,1121529913046163637),(1742,136355549880488),(1744,869296444452053046),(1745,10551947455322220896270),(1746,13356005721448725102634),(1747,5111761502066994175337067939487770),(1748,76472970792326687394119834),(1749,1008921229120831632),(1750,69823878784448976383066262),(1751,19647258443765338347929626),(1752,67707778714526292569571424),(1753,873796744135131270),(1754,1094498968359354514),(1755,1035946125889290383),(1756,15436873824),(1757,1094498968963571890),(1758,1094498968963571893),(1759,16616688737389691836617105506075492358),(1760,8966135553749580988562),(1761,8043748777478558138458),(1762,1040455772025503878),(1763,8043645190835213647905),(1764,11806208973588706598929),(1765,7084252339176946802713),(1766,1008911879848984609),(1767,123155973406784),(1768,127007083511974),(1769,968361341193633816),(1771,8855274904080005603375),(1772,1008926170479853643),(1773,96718234826095207838384153),(1774,15571148995),(1775,127008760782983),(1776,1139531115805270173),(1777,1121528813870399654),(1778,76472675437228434505547921),(1779,129207784546474),(1780,37781330205426611837419537),(1781,39880734527046500988218038830977089672),(1782,62871706577752443885592712),(1783,34154737214013565804191761),(1784,76171182131329593450250374),(1785,1585335794820972573),(1786,160949132097932079029763121166),(1787,14631485530),(1788,126454440845342),(1789,15436333086),(1790,1504264404458881038),(1791,864777994169081871),(1792,117657944973335),(1793,8707921672960638042284),(1794,1062946274518941713),(1795,810742502202261534),(1796,202865264640014),(1798,9298244509318241452204),(1799,16108036281),(1800,1094503917571063974),(1801,1094503917638443174),(1802,995415378779332754),(1803,1053962723422060682),(1804,8855491084563197567006),(1805,193521630584864),(1806,123159598211216),(1807,72846340947976033335263408),(1808,8265123232005697019962),(1809,227054520451086),(1811,1103507265045233832),(1812,1504261105521393734),(1813,1504261105521393678),(1814,8301958174457740894356),(1815,8966153565944704819334),(1816,193520556310545),(1817,1139547611231781052),(1818,9335151511563211866284),(1819,8412728724089973784721),(1820,1139547611231772903),(1821,13355929156955920621615),(1822,990912328102027403),(1824,133606435250377),(1825,707149263868633142),(1826,1121523315976298665),(1827,614090803705735664516096958635),(1828,8043744303020015943879),(1829,73450951463264431780536494),(1830,1121523863249158325),(1831,1085473625149415478),(1832,114852565058373786924490781),(1834,76473561092630749182853276),(1835,9150494881151275843638),(1836,131947905556534),(1837,8707655931444491026493),(1838,226505905635360),(1839,1116991675178483832),(1840,12987642788327559790621),(1841,9298244509318241714317),(1842,37783211917454912755327005),(1843,8412728729038178762909),(1844,124806650757288),(1845,1026919682631073959),(1846,9150566931049000927325),(1847,837719562094108699),(1848,61057653761021002545733686),(1849,1099011914909573335),(1850,1012654900665982928595003260938),(1851,990912328102273181),(1852,106692315775975040330727453),(1853,8412710711340798935190),(1854,8634121186418619629703),(1855,66498483964537087903039633),(1856,8855148803289835233310),(1857,810742502202212376),(1858,76472675473257231524511897),(1859,12323478933583933390862),(1860,1008893188151312417),(1861,225322920576877649162462814222),(1863,225322920576877649162462814225),(1864,8966144560948835467414),(1865,1094502817254269082),(1866,626468994619191869697254850716),(1867,1008893184392421391),(1868,11806425149670160719904),(1869,11806208974138932191257),(1870,1771099121151472033814),(1872,2103176548773827706911),(1873,16242098231),(1874,8855301948225745174700),(1875,109412398870107956040917039),(1876,18136064199188363872485390),(1877,102266662445195),(1878,138555110088899),(1879,1504258906229702670),(1880,27808651491857247890653210),(1881,1116971880478531599),(1882,6936696433977169379421),(1883,86441553675605619815735313),(1885,56825306493165181198278795),(1886,1058470171944280203),(1888,1094495670428459155),(1889,1080962878159519856),(1890,106390084321065885076029457),(1891,2069018727022511956627962493747206),(1892,8560329705971848167591),(1893,37783396411922745173442592),(1894,41875144472763757057525538908229812372),(1895,1121530463808970936),(1896,71032804635587153011163306),(1897,9187573052624927580329),(1898,616566986052654815771297906832),(1899,1121529913448792245),(1900,8412728714190879137937),(1902,9335174030110903369933),(1903,32342381650910976496066607),(1904,3948040130967558660110),(1905,1049464069583937707),(1906,1445673074652561425),(1907,1884275),(1908,837756396002205711),(1910,136353804320784),(1911,8892353066758370107560),(1912,76473745618639724662497469),(1913,1116991675178483767),(1914,106115288629401),(1915,16644784218),(1916,9335169500120178032760),(1917,9335151511563211907253),(1918,74962256293718159831400582),(1919,6369300612288459074867893543829551),(1920,8855491099955487432747),(1921,16913465468),(1922,10551974491763392094230),(1923,15771877406),(1924,129207985717422),(1925,136351924568119),(1926,16644522042),(1927,9335079445721964536002),(1928,8855301930079440609313),(1929,864774697848676383),(1931,711652310518341665),(1932,16644964464),(1933,15436283928),(1934,981883686357368922),(1935,711654513232846881),(1936,9150566947541339070491),(1937,9298239962829606887517),(1939,981863889644150799),(1942,869295894763380881),(1943,8043649714780571410522),(1945,76473450479738993033724076),(1946,9187559540726467059880),(1947,9298140900131283918875),(1948,1581102),(1950,1117015866649149592),(1952,9298212957725321977899),(1953,1053963273782313099),(1954,7121285486749087408273),(1955,1085496717645291693),(1956,1058470170803527819),(1957,74961665925842512922214550),(1958,9298244509318174482601),(1959,1080950778497736734),(1960,1630359),(1961,8043618171433854951451),(1962,13614161041142954975246),(1970,594281947880267333963476230187),(1971,34156102444244795526479898),(1972,9297870667660967288857),(1973,67706967192906584519057504),(1974,10551803339584254976022),(1975,702645114417717281),(1976,8264843959342521901081),(1977,9150233644879191466009),(1978,1414224295265525786),(1981,73450914538247790649860290),(1982,1094495670428688586),(1983,2312459644815663473045342135779359),(1984,34156102444244243623182365),(1986,864778000075071521),(1988,7084387477404552478753),(1989,12322934006826255736902),(1990,13614206068893428342816),(1991,55616380669045303061651592),(1992,1139544310817661106),(1993,56825306493165181198278796),(1994,1139531116342124698),(1996,104580717454782197068726298),(1997,58034269170230913495998497),(1998,121510666264714),(1999,76473450479738993235148974),(2000,1302574),(2001,7084401006901038776476),(2002,133605830647955),(2005,47153494035810483368894497),(2006,16913318012),(2008,71335294236807155986841738),(2009,13577312604388730609711),(2010,16175112400),(2011,990912328303599755),(2012,13355924648406880313391),(2013,1094503367077224661),(2015,136904567160984),(2016,9187564043226314358978),(2018,76171514199766513923932334),(2019,1661864000654606384),(2020,16309051578),(2022,954879131560116373),(2023,9335137998015014060236),(2025,12765561280206010277919),(2026,15436611648),(2027,16644915306),(2028,15436824666),(2035,37782879880570133010530333),(2036,1035933477612822561),(2038,1135044009724444696),(2039,1873559573903409184),(2041,8966086009753687195827),(2046,11677196303),(2047,12952264719),(2048,9664520208),(2049,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c2fb87c506d5 0x25b41c181fd0f7e 0x10342098411130a 0x66434c88971d46) (w 0x3843ce8a0b0c5e 0x384751874500fa 0xb8449284d080fb 0x13a476e40e195c2)) (q (w 0x1d1651081c88d33 0x13423cec1571b92 0x16642f147bf812e 0x12d427b47c589ae) (w 0x1f3e0ab81c88f8f 0x224047c08f0395 0x1d2426f8bba8fbb 0x149c0698b228fcf))) (q (q (w 0x292c09d813c8a4f 0x9c1368dbe8277 0xb8416f80d900a6 0x1db43c981cb0392) (w 0x14c39b480786a2 0xb8416f80d9004e 0x1d8c51a87490392 0xb3c5d74027812e)) (q (w 0x9dc40642cf8f42 0x1084403841e901b 0x34c0e348078f72 0x2542069c10f027a) (w 0x2da4067407d80fa 0x2fe05f81be901f 0x33a409c5c7158d 0x1e40a5c1b70296)))) (q (q (q (w 0x1ca61e487289033 0x20f60388173036d 0x11a321c2450c85 0xe0c20e48538922) (w 0x179457184d090e3 0x2f32456c4df112f 0x1ee4583841f0e52 0xc042f287fd0fee)) (q (w 0xf8c74c472989be 0x22e618088069163 0x220a47fc303143d 0x3bc70b490983c2) (w 0x4bc47940ef8312 0xb44067490d8262 0xd6c3de490f8596 0x9ec19886bd1372))) (q (q (w 0x18bc30c861f06d6 0x18bc6ee49259d9e 0xe1e53f8386924f 0x16602c80670991) (w 0x24a61058e370bd9 0x1d2a362c6c50fb5 0xf0a49ac6790cda 0x37745fa42db85b6)) (q (w 0x12540aa8b8892a3 0x259655385891b52 0x33fa4b3c1550391 0x2f9c528496d8cf6) (w 0x12d45ba498582d2 0xb1439349a58caa 0x269e33d8b411e8e 0xde24e4c5950bc5))))) (q (q (q (q (w 0x168c61f437983c6 0x27462a081c69397 0x16440248411119d 0x25dc20480488b23) (w 0x171473f45918b22 0x111c6b3856493af 0x27be2cd85e093c3 0xd9638483650749)) (q (w 0x166c384c4970535 0x27ce059880493e3 0x33a505c6330d41 0x6da508c07909da) (w 0x38842e74a1381fe 0x26ec37c894c8b9f 0x287e720846e9377 0xb72511c3611c99))) (q (q (w 0x1ee43c9842106e2 0x222430885e49473 0x13d432589b30ace 0xbfc5d7886309aa) (w 0x26dc2c8898d05ea 0x1b8e75086e28c23 0x25c33889bd0c22 0x103c46789770786)) (q (w 0x164402484110812 0x18464a08a5b156e 0x218e12282490659 0x1e42467c3971dad) (w 0x1e4618182e11762 0x2506152856b153d 0x11624bbc59d0afd 0x87c5cf8fbb16fa)))) (q (q (q (w 0x92436d8e34936f 0x278610889e08db7 0x1ad635a83c10b19 0x14b42c280f30a31) (w 0xb8c7b28dd68a5b 0x1d4409e458585c2 0x141406e80d7038e 0x3760af897681af)) (q (w 0x6c15c83571649 0x1084069813d04e6 0x2bd2069c1cb027e 0x103446e427381ea) (w 0x16240c6858c86af 0x1d460ee88f4831b 0x3ac2069c0d30839 0xe144ab497787a2))) (q (q (w 0x3c4c4bd4a4192de 0x90c33d8b00950b 0x2a3e18082dc9517 0x195a39ec73d1799) (w 0x2f3a32bc727058a 0x1d1420f4a938ffa 0x139c5ed81c88e8b 0x4340e344e78112)) (q (w 0x38243494a958eda 0x2a9625a8ca69543 0x1b7239ec73d1d31 0x201c3fe46dd889a) (w 0x2ad61c18df49557 0x2b162e382110bd9 0x2b1e0a9849116cd 0x134a05fc0c3017d)))))) (q (q (q (q (q (w 0x79c2fd40c3812e 0x2b3610c80ce8bf7 0x1faa56acdfd13c9 0xb52513c30d144e) (w 0x79c38342d596d2 0x276c0f288908e0f 0x78c542489191b2 0x2a167c2888d11a6)) (q (w 0x1f256fc30116bd 0x30e45b94b018de2 0x2c6e65888d29607 0x2c863a48ae90185) (w 0x27064e08d9713bd 0x26c23e3c48b0f8d 0x2254449889b0602 0x1c039848c9363))) (q (q (w 0x279442588ae80e7 0x2c2c4b089c513ba 0x5644e88c68891b 0x3862425ca910ec6) (w 0x2aec38b884b003e 0x168c58087af0f62 0x158c277869a803f 0x1c5c31788d30cc2)) (q (w 0x23641f1801f1866 0x238446488d7119a 0x1ebc3d8884b1576 0x7e2d186eb0dea) (w 0x1b2c41688e90ee5 0x1c5c16085290c02 0x6840cf86a31abe 0x564425875b1086)))) (q (q (q (w 0x1bac37886f909fa 0xf8c20f82710b46 0x1be400f893b174e 0x6862cd8936803f) (w 0x1db420785fb0785 0x2aaa160cec50ffa 0xf0c5c885e305fe 0x253c167840f09aa)) (q (w 0x23a449e80a50582 0xe8a052c59b128e 0x18b43678ecf0ace 0x2a4a160c2430492) (w 0x28ec1e143a38b36 0x2164160894f081e 0x254c4628b01014a 0x24fc29e8ab70dd6))) (q (q (w 0x1be44a2859b155e 0xf0c17d8806814b 0x1cac2078d5f0e66 0x1540e287b91576) (w 0x36245e487fd0fe6 0x46c08f85410bc2 0x2abc4a2859b014a 0x23a449e88c50566)) (q (w 0xb3a02ac6f9128e 0x3ff2052c24b182a 0x23140e4811f881e 0x22e41e144fd8df2) (w 0x1db427e81c5081e 0x251c474893d118a 0x2adc49f80a5129e 0x1be437589530a7a))))) (q (q (q (q (w 0x14a627184d089fb 0x125424b8d531375 0x159e29e8ab71602 0x159c2c081c509a5) (w 0x150427e87db0fda 0x13f637c88c50a86 0x11e634884791019 0x414f866315be)) (q (w 0x1dc43be878304ba 0x2bf41ee826d0ede 0xc045258e99011e 0x1d8c3d78769160e) (w 0x47c38f80018396 0x154052894f09fa 0x23a455b8947127e 0x14f415988c512a6))) (q (q (w 0x2abc37586f50df2 0xdf41cc827280ab 0x1512136c6d11d9e 0x1c442bc856d01ea) (w 0x13a43d086610c92 0x116c4f78459128a 0x187c36186cf17e6 0x1ef414082791d9e)) (q (w 0x1ff440b884d04da 0x383417a88070fc6 0x231438785770c5e 0x23a449e86eb12a6) (w 0x17bc49f89471292 0x2adc58085f3129a 0x7b2136c6f90a7a 0x253c1808807102e)))) (q (q (q (w 0x17bc2f9894d04da 0x23a449e88c51602 0x1be44a3853d156e 0x41f08a7883db) (w 0xe8c4a28ac901ea 0x231437a8301100e 0x14f4474893d0dd6 0x3f12000c6f9128e)) (q (w 0x18dc000894f143e 0xf0c0f68d9b0f7a 0x2c043878577081e 0x14f455b86eb12a6) (w 0x2162000c6f91292 0x47c00041ed8116 0x2abc02a86f9118a 0x268a000c6f91272))) (q (q (w 0x13bc2b94055924e 0x3b3c5d78535160a 0x9b64a7811f9a0a 0x9ce23a84770d1d) (w 0x261a14fc63b0d09 0x16e466c42b38dd6 0xf761318cbc8747 0xf8622785071b51)) (q (w 0x88a227c63b0d41 0x13f606580c9007e 0x21ca164c6070591 0x143435e45078116) (w 0x38ec50245418da6 0x15ce7ca89168acf 0x15e6191839b085d 0x229c46481db10b9))))))) (q (q (q (q (q (q (w 0x1bcc0cc40df81be 0x17ee36686b88333 0x1a7210cc2190af1 0x80c41e457988a6) (w 0x181e10a89d68c03 0x309a052c9270149 0x168c7f3445588aa 0x3be00780ee8c77)) (q (w 0xb52342c1e31569 0x90c03942d59a0a 0xf8622b83e080e7 0x33b222bcfb50d0d) (w 0x2b0c24046879bba 0x1a760f4883e8903 0x1e72351c22919c1 0x249c16046cb83ba))) (q (q (w 0x1b4e33c87268583 0x139a388c20d1031 0x8c54744e78606 0x115622484548047) (w 0x3ea228c4510db9 0x9241f840fb83ce 0x1b764938fc087e3 0x24923adc59b1091)) (q (w 0x1c240434771904a 0x8ae0b4822a810f 0x1c2604482ff0e89 0x1d161cd83950015) (w 0x2c723b9c2ff0fb9 0xb0646a8baf0582 0x1edc3c1ca831c35 0x1f8e2b7892a8f3b)))) (q (q (q (w 0x20661f983ef1cd1 0x209639284c31c65 0x8d240cc8190e49 0x3a442a7818308da) (w 0x3492341c50f0d06 0x1c742c6482d88da 0x19f434f43b98772 0x16842cf87c08cfb)) (q (w 0x168604987208b3f 0x3ad21fcc3f91a6d 0x1c762c0857b02aa 0x310a3e0c66314f5) (w 0x219c4e28dd902d2 0x2cc40d58aa6907b 0x3e244b041ab8ba2 0x3c7c7b8888c907f))) (q (q (w 0x4e609c819e9093 0x15f2425cb9d0c55 0x33f4529457d933e 0x1a245ba48b987a2) (w 0x1a7c771869a924b 0x267e6f3866f134a 0x274644581131285 0x6540c78057037d)) (q (w 0x63e76681b880af 0x217443a8d5110c9 0x5a446049d790b6 0x21ae800886a9183) (w 0x72250fceab0559 0x1b020d6c1ad1ea6 0x258253dc5130682 0x20f646989dd107a))))) (q (q (q (q (w 0x250a549c0610955 0xb1c4ea4aab9d0e 0x208a163ca0f15aa 0x18aa557c6a716a2) (w 0x2b641988bfd05a6 0x119e2338986956b 0x2832520ca411271 0xe164a78983070a)) (q (w 0x2eb256ac99f1f9d 0x166c24b875b0832 0x3c6477b8f031fae 0x215c5e7441995a6) (w 0x1b9629a86e490af 0x2ff257ec2951b0d 0x33d2580c33105a6 0x125c3244b1d86e6))) (q (q (w 0x2b5a591cef71fae 0xf441bc44198832 0x2d0608982a0964b 0x3e3a5b3c59d0cc9) (w 0x25c46e4b77824e 0x1ee42108ad2970b 0x2c944bd4b918ffa 0x285477c8724964b)) (q (w 0x1b4436a8a149727 0x189c75b83c29757 0x3b3c194831910d6 0x28042f984189763) (w 0x49c07b44198bde 0x22941f18970824f 0x15c0dc4bb795e6 0x25bc1e8895c80af)))) (q (q (q (w 0x2f1e4c389d3142a 0xb2632a82c90cbd 0x333432d867319d5 0x16242c7852b00c6) (w 0x32d432d40638946 0x197e33987270cab 0x18e2dc8063093a 0x34e25edc2f505a9)) (q (w 0x219a5f0c53316d2 0x5bc457897b03e6 0x45e08b86b882df 0x25aa433c4a3196d) (w 0xbd46604bf589be 0x113e18a844e97f3 0x121a2eac66f0ba9 0x30361648c078da2))) (q (q (w 0x2e7421f8c030d79 0x14bc481443f8daa 0x2c7348015049e 0x2e21f80110c56) (w 0x10fe3fe87b91d31 0x17842f284d9105d 0x357c15e87328a5f 0x107c20e82710e2e)) (q (w 0x30566758a009807 0x36ec40f8c19893a 0x16340aa83af0666 0x143c4cd89e91efa) (w 0x5545b58c149847 0x1b0c35e8333075e 0x143c61185950e2a 0x2aec54b899b13d2)))))) (q (q (q (q (q (w 0x14c15a86a29847 0x1162029c3af075a 0x30f2369cc790da6 0x1ea41d84c278302) (w 0x30e45b74c318e2e 0x171c5be8b6c986f 0x2df63178be096db 0x23342d680931565)) (q (w 0x1a5246bcd1511ae 0x18963128eaf0fa6 0x257c0ac89ff1149 0x19ec5a9414f829e) (w 0x22961928a0a8fa7 0x22624ffc45b0f7d 0x25e25a9c9871d36 0x289a61dc88b0706))) (q (q (w 0x79c42c4a2783ce 0x39c0db4c3f9276 0x311e73789429883 0x1a4a62fc6eb1355) (w 0x2d740494c659f8e 0x31de0048e2e98d3 0x2cc4644cb6b19d5 0x195e33a8656994b)) (q (w 0x19d646a84bf175d 0x1d42653c5f31f49 0x1c22537c3cf14de 0x12c40364cb583ce) (w 0x12c62e487a480db 0x10841e188bd0f5d 0xbd417481fd0cc2 0x278c34d861f0bde)))) (q (q (q (w 0x321c5828489140e 0x11a464785570c62 0x22ec50a84b10da6 0x27dc4d583cf07a2) (w 0x24a2e4c9870792 0x1e9633c87270b72 0x24c2878b6504c9 0xba473486d50e4a)) (q (w 0x2c143e9861f15fe 0x11642348631190e 0x18c6561803b0f4a 0x3f243d2c40f1b89) (w 0x18c4220800d0876 0x22f6651899e8c63 0x28e440b4ac39f8a 0x255450481fd1b0e))) (q (q (w 0x3bba582c89b1e82 0x2c144ea4c8f9e9a 0x1084532883e960b 0x22340fb888294cb) (w 0x7bc4574cb790ee 0x11ee23d8526915f 0x30d2293cd6716e1 0x15ac2d64b718a1e)) (q (w 0x19b46388fce8ad7 0x235413c85f698e3 0x2dcc52c4cb99bc6 0x3b1a52cc6cd19de) (w 0x9402685010a06 0x38ac2668d570af6 0x9624b8ae11522 0x2422280cc3f1189))))) (q (q (q (q (w 0x25f44ba885d13c2 0x218443489e08a07 0x140c0f181e710a2 0xd566bf83548a07) (w 0x13e46d584bd0b11 0x28a27cc4890a1e 0x4a40ea40a38b36 0xd9c0dd41298136)) (q (w 0x15ee00780710212 0x2d7a430c1690b01 0x201a434c983142e 0x22ca484c2ff0112) (w 0x23824beca0307c6 0x20924f0c89903c6 0x243c20348258d9a 0x2d7e5278048921f))) (q (q (w 0x108420e82f51cb5 0xb5c26181ba987f 0xc0468e42d780f6 0x23cc0ee88009977) (w 0x20061868c6683bb 0x28aa58fcb1f19e9 0x4441c94a2b9de2 0x298c39a879f0dce)) (q (w 0x36c1a6823b0ede 0x251c14c8de918cf 0xc14184893d11d2 0x33041fe83b09983) (w 0x1bc409143fd87a2 0xe343cb874f0676 0xd3463387350e5e 0x7241d7808501b6)))) (q (q (q (w 0xa641498763147a 0xff420f8d630f5e 0x24f4474894707a2 0x2161e88ee5083a) (w 0x96431783f11c19 0x1dda06dc6a51dce 0x1bf4305811f0a7a 0x1b0c32387128247)) (q (w 0x37047ec86bb0b02 0x4dc091881f156e 0x1e7c49f86fd0726 0x1c3c1be80db00fa) (w 0x30d417941238c8a 0x143c7a188eb04c6 0x191c2ca85811286 0x280437f87130e2a))) (q (q (w 0x38c091895314b6 0x36c03e833b01a2 0x1ccc3b7894f0f2a 0xbd4184830d06fa) (w 0xa3c1498333069a 0xec41d78cf9083a 0x2a5c5728abb0f5e 0x2140e387650ec6)) (q (w 0x19141d3894711d2 0xf4438483c30e1e 0x1d7c35b81c6810b 0x200a042c3d1010a) (w 0x370206dc131025e 0x3a443418183030e 0x143c2088db48247 0x346c41386bc826f)))))))) (q (q (q (q (q (q (q (w 0x376c2e48f1885e7 0x1f437c8611083a 0x1bb44c38a010de6 0x22ec61b88728677) (w 0x7f40f781f915ae 0x205c3dc833b0727 0x2cd44c383870c9e 0x25bc209840d0786)) (q (w 0x281c09b85ef0822 0x6142c984950946 0x4ac09780db1132 0x1be4308850f0246) (w 0x26ac50086f300fa 0x184206dc6ed13ee 0x27dc4d586f90726 0x2640ea41378dda))) (q (q (w 0x39fc519439382e6 0x26ac094880301fe 0xfc6095839313ee 0xcb420c86b30885) (w 0x314063864b1486 0x153c01e807904c2 0x11b401f84511466 0xfc40e981711006)) (q (w 0x104c4fb89ab0126 0x7fc43983930aaa 0x2b2456b81f71176 0x22640958a0101b6) (w 0x1bb42068987026e 0x1f437c861103ae 0x1b0c5e341378de6 0x3c643918abb15de)))) (q (q (q (w 0xbd418087f10fe6 0x16741e78d690bc2 0x74c1f88d5b1466 0x10444b78ef71356) (w 0x10344c384130786 0x24c5648ad7026e 0x184406d86ed13ee 0xfc6379807d0df2)) (q (w 0x25bc5038b3506f5 0x17cc59d880286f7 0x16741e7837b194e 0x1bcc03e8d5b0326) (w 0x1bb44b78ef71402 0x33fc196419382aa 0x2f2432584bf11f2 0x13fc13080c5018e))) (q (q (w 0x28cc2a7803d00f2 0x5c4401846d007e 0x7540aa81930726 0x27dc4d5809307e2) (w 0x261c20984111dee 0x155409b86ed081a 0x2b2456b86f300fa 0x36c37c86110256)) (q (w 0x3ccc416432d9402 0x3c0c40185f31a02 0x35f40b98171140e 0x3acc27081930f86) (w 0x1f437c86110126 0x36c77b8a010de6 0x21cc17f841112de 0x10344c384130786))))) (q (q (q (q (w 0x18c478c41938dda 0x1ebc58a83710f22 0x2cb47818a350792 0x281c59a8c0114ba) (w 0x1bcc03e86f90c22 0xbfc376896f1402 0x377c050437b8786 0x2041bd85f3167e)) (q (w 0xcb4439819303aa 0x10445008ac915ae 0x1bb420689870826 0x1bcc03e8555026e) (w 0x64e37c86110256 0xbfc2ce84e100b5 0x80456b88731ab6 0x3bdc0c98209040e))) (q (q (w 0xf0c208896f01b6 0x1bb420689870826 0x35d4720857480b7 0x2aba0c9c5d90be6) (w 0x300416e8f0306ea 0x358419a866a8403 0x1f343dd83011036 0x208c2f88201057a)) (q (w 0x64c5038b351b0e 0x27d450086f70f8a 0x28d44c38ef71226 0x2a0c3d78b11147a) (w 0x4dc1c3833b0f6e 0x25bc20684130786 0x1bb402d88990822 0x1be430880db0126)))) (q (q (q (w 0x21ca0c9c6f300fa 0x17bc17f8d751252 0x281c59a8d870402 0x27dc4d586f300fa) (w 0x28d44c380db1dee 0xcec3d78b11147a 0x104c1e18137070e 0x2264208896f081a)) (q (w 0x3b42100c6ed00b6 0xb7c128828f197a 0x21cc75982ff1546 0x8042f98d751252) (w 0x1844049819315ae 0x2804379807d0df2 0x261c06d89f71356 0xe1c19d87af146a))) (q (q (w 0x103420983c3026e 0x16c44c841112de 0x15346da405b8dda 0x16c47040db9b8a) (w 0x15644e041378dda 0x1a5413782e08327 0x74465242018606 0x6fa103c50f0246)) (q (w 0x1b441018ecf06c6 0x398c31d88a71446 0x192c14a8c011cd2 0xc6c7df83c31f8a) (w 0x249c19383290642 0xbd42a985610c5e 0x1be430885770126 0x2fb2104c6f300fa)))))) (q (q (q (q (q (w 0x205c3c98a5d081a 0xbd414a8c011b0e 0x104c1e185ef0412 0x8242098fc48413) (w 0x2b9c42789888413 0x1fc43dc8ae10f1a 0x327c0fd85e50ffa 0x2c120fdc2f510ea)) (q (w 0x26241e18fc50bde 0x27940fd83290636 0x191424b82091136 0x15842ac868b074e) (w 0x15dc04984a505ea 0x15742a986f300fa 0x7ee02d86f90c22 0x33ac2098c071585))) (q (q (w 0x249c50489f90be6 0x104c2368d268413 0x2602137ca311c26 0xaf64ee88091a0e) (w 0x3d34467831f0031 0x12940fd8209057a 0x15742ac85770126 0x9bc17a85530ac2)) (q (w 0x1bcc03e805b0c5e 0x81a0fdc6f90c22 0x81a104c9cd13d6 0x2192103c50f15f6) (w 0x1edc18d8a831c62 0x371c6008cf90786 0x3c7215ec2f512f2 0xaf47a688cf063e)))) (q (q (q (w 0x24c4e284a513aa 0x15640fd8209040e 0x9bc2a985610aba 0x1bcc03e805b0c5e) (w 0x33aa0fdc6f90c22 0x7ec103cd050cea 0x16c49386f90c22 0x81e493820683f7)) (q (w 0x8267358e691bc5 0x323a137c3a70829 0x12942f9826f119e 0x18bc49387ab17c2) (w 0x7ec103855d0aa6 0x1be430886f300fa 0xaf6764861a84df 0x1844103862f04de))) (q (q (w 0x151c6b9426f8df2 0x3b3c1ac86bd065b 0xc647df82090da2 0x158413783150622) (w 0x1be4308862f040e 0x117a137c6f300fa 0x2dac2c68b6f0b2a 0x5540b48a831dee)) (q (w 0x184467c80850f6e 0x1bb44fb89ab0df2 0x14cc318433b83ce 0x1af419f8d1b173a) (w 0x261c19d8f031756 0xc4418c88731cbe 0x1be4308831b062a 0x23841d386f300fa))))) (q (q (q (q (w 0xbd40fd86ed04de 0x18c429983f88677 0xc9418f84251cbe 0x16dc049437b882a) (w 0x3bdc47b8ad687e3 0x12541f88f7d19a6 0x2a5c5a78eff0c9e 0x10ac0448a5d0f16)) (q (w 0x2b4c1948bf310e6 0x18441bd8f031802 0x26ac0fd88e10df2 0x281c2f782f513ee) (w 0x17cc1378b350786 0x1bb41d386f300fa 0xcb434b85a08113 0x3bdc0b480851e06))) (q (q (w 0x261c28786b303ce 0xc6c18c833b10e6 0x238437c86110112 0x1f42f98a0703f6) (w 0x226376826f0de6 0x339434b8c9d08b1 0x397c7c886d51692 0x26ac18a82e91096)) (q (w 0x397a196cd9513ee 0xcb420a832507f2 0x334c56b433b9b2a 0x1be430881d703d2) (w 0xdee37689f71356 0xfc66f38d7508b1 0x27dc4d5828f166a 0x36f477b43f9990e)))) (q (q (q (w 0x21cc72f837b1d1e 0x2b4c1948325063e 0xcec78183f90f46 0x1bcc03e86f90c22) (w 0x1bb413788e1074e 0xf0c04482f503f6 0x143c52387ca864b 0x1bcc03e83250126)) (q (w 0x1bb413789f71356 0x1be43088089190e 0x1d7c1e88f02864b 0x5a404987eb065a) (w 0x261c6de81e71dee 0xc4418c88731cbe 0x224192831b062a 0x1bcc03e86f90c22))) (q (q (w 0x7ec376826f11c2 0xc461e8875e8113 0x2c7a192c28f0765 0xc44514837706e6) (w 0x102c4c3832d87a2 0x1bb44708ef702d2 0xcee1378f0303f6 0x75c669840b08cd)) (q (w 0x27dc4d586f90c22 0x1d7c3f543778dda 0x2bbc39388730792 0x102c22c89870cf2) (w 0x1f41bb833b1936 0x2244fb89ab0de6 0x5a437c8611190e 0x1bb413788e11dee))))))) (q (q (q (q (q (q (w 0x2ea477c433b83f6 0x105422c86790e4e 0x321c4fb89ab1936 0x330c68d86ba87f3) (w 0x39b410b8ad687fb 0x1bb40eb857d11f2 0x295220ccf031dee 0xff420c842f14ce)) (q (w 0x35d442384ff0a26 0x1bcc03e86f90c22 0x3bdc0b48089074e 0x7ec47083c3012e) (w 0x294a1fec26f0dda 0x5a456b84670622 0x1066376898711c2 0x226420c821b19a5))) (q (q (w 0xf4465a837910e6 0xfe478183fd130e 0x184419d83c3012e 0xe9c379807d0df2) (w 0x3bdc0b489f71356 0x7ec376826f11c2 0x37047d2858c8437 0x1be4308821b0a1e)) (q (w 0x86e1d386f300fa 0x1d2c5228bdf0d3d 0x184428785891f76 0x17cc37689f70df2) (w 0x310a19dc6f300fa 0x44c5e943f986f6 0x155444c81e507fb 0x2b5c37c86110dda)))) (q (q (q (w 0xfe4439864b09ea 0x5a44fb89ab09aa 0x17cc503849711c2 0x3bdc37686f300fa) (w 0x7ec044821b0676 0x22435043f984de 0x7341bb8ffc8833 0xcec77b81691452)) (q (w 0x9bc47080890436 0x2c8a212c1fb0dda 0x10943b28b4f18aa 0x106430a854f021a) (w 0x17bc37c861107f2 0xcec379807d0be6 0xfe613780890436 0x22945c9859b1dbd))) (q (q (w 0xf0c56b84670c96 0xdec1bb8cd310e6 0x27dc4d588e103ae 0x1bb42f98a070bde) (w 0x7ec044833b1dee 0x184428484ff04de 0x1f41fc86b30df2 0x31521bbc21b0de6)) (q (w 0x2d1c4398b230c96 0x23044c287e90116 0x27dc4d588e1092e 0x1bb42f98a070bde) (w 0x22410d833b1dee 0x142427f826f03f6 0x1f437c861107f2 0xb520fdc3770de6))))) (q (q (q (q (w 0x9bc4d581fb0112 0x158478d40898dda 0x280437c861103e2 0x86e2ae85b683f7) (w 0x276a137c99b13d2 0x184437b81fb0ab2 0x1fca0fdca010df2 0x178419dc5bf1846)) (q (w 0x15642fa89db1406 0xe9c13788b303f6 0x280437b899b13d2 0x1be430885950112) (w 0x184404986f300fa 0x7ee379807d0df2 0x36d436080ed18ed 0xdde2068fe884df))) (q (q (w 0xfe64ed837b9122 0x2ec446c44198dee 0x1ff44bf876d081a 0x276c1d389ef1a0e) (w 0x1f42a984a51406 0x18442ae81fb0de6 0x22437b8a010df2 0x30447ec442585ea)) (q (w 0x1a6c3858705084a 0x9bc40f866f0d3e 0xe9c379807d0832 0x266c4f48ceb0ac2) (w 0x7ec37c86110ab2 0x106637b80891402 0x196c20980590559 0x5a44fd88d90cde)))) (q (q (q (w 0x36245e48495092e 0x266c4f48ceb074e 0x143c7ec859b09fe 0x154c2528a030832) (w 0x276c2ae86f300fa 0x7ec37c86110ab2 0xdec37b80891402 0x18442ac89db0ac2)) (q (w 0x1bdc0448a010df2 0x154c2c18fe880b3 0x15644ed899b0ac2 0x22450086f90c22) (w 0x18421bdc0590dee 0x22450086f90ac2 0xf441c18cb2884b 0x1be4308855913b6))) (q (q (w 0x7ec02c8b011406 0x1bdc379807d1402 0x2242128f1b06f6 0x117e206897e8887) (w 0x15644ed859b0886 0x2c0450186f90c22 0x1f450081fb00b2 0x110e04486f70de6)) (q (w 0x1be4308850f0831 0x3f6220cc6f300fa 0x110e04484190886 0x2e6c4fd849507a5) (w 0x110c46c81131222 0x3c6c20c8fd90b36 0x2c04501837b084a 0x18442ac89db00b2)))))) (q (q (q (q (q (w 0x2804379807d0df2 0x16637b808903f6 0x15644ed81691069 0x28042a9864b10d6) (w 0x27a402c86f90c22 0xdee04486f71336 0x117c1e9c3d110e1 0x280c2f287fd0f72)) (q (w 0x15842528f1b06ee 0x7ec1bd88d90aba 0x1642ac89db09aa 0x22450085530dee) (w 0x1be430886f300fa 0x7ec27c8fd883f7 0x1642ac85530c96 0x22450089e91336))) (q (q (w 0x1f437c86110dee 0xcec2ee40598de6 0x280c7be85950b76 0x27a467585f5093a) (w 0x27f437b84df1336 0x143c137881f00b2 0x1bcc03e83a71402 0x1bdc4ed86f90c22)) (q (w 0x280437c86110ab2 0x2d0420688d88113 0x158478d83d312fe 0x166c2ee87fd0f72) (w 0x27f426f80891fb2 0x28042ac89db00b2 0x7ee37b86f90c22 0x158437b855907f1)))) (q (q (q (w 0x9be37c86111402 0x17ec35d8a231fe5 0x19cc68f881f0c46 0x2ff419886cd0cc2) (w 0x276c13781fb1f5a 0x1844049855919d6 0xe9c379807d0df2 0x27a4500805913fa)) (q (w 0x22604486f71336 0x17ec35d85131a35 0x44c51441fb8d9a 0x2bf4046886c84df) (w 0x57c43b433b9e4e 0xdbc61d8383075e 0x1ff43dc8741083a 0x2c2c62485e115e6))) (q (q (w 0x2c442b3436f80b2 0xdde2f087f1185e 0x188c1bb8d1f1499 0x104c3308a230786) (w 0x1b345fe83311caa 0x1641d3809306de 0x70409b85610ab2 0x17bc20686f90c22)) (q (w 0x224379807d0be6 0x4bc0c2823486ef 0x143c0918b6b0262 0x346c1ae41238c06) (w 0x1254711435d8686 0x275c03487f1011a 0x285c20382c50bca 0x6f41e181cf1382))))) (q (q (q (q (w 0x424209818f0c02 0x16453b86bd0da2 0x152420685610ab2 0x8d403a817306ba) (w 0xddc049812f0262 0x11043018ceb0246 0x2240e081370aa6 0x1be430886f300fa)) (q (w 0xdc45ac4069874e 0x2c4419d858514ba 0x1ff43f887b90f26 0xe9c4e08a170bca) (w 0x80c1c941bd80b2 0x38ec3498a04839f 0x1fdc3308b11160e 0x6f42f28bfd0fe2))) (q (q (w 0xf0c0e789c1142e 0x10342ac80590826 0x24c1bb85f30bde 0x11043018ceb0246) (w 0x184404481c1026e 0x1a4379807d0df2 0x285c5bc85e48677 0xa1c01e809b1382)) (q (w 0xf0c31b82610e1a 0x104c3308e690792 0x2ff458083311a66 0xddc206855900b2) (w 0x180c67581230126 0x1acc0e081370882 0xcec11a846d0a9e 0x1be430880690112)))) (q (q (q (w 0x283a01ec6f300fa 0x1644d88cbb07a6 0x1fdc58387fd0f72 0x30fc6f542878bca) (w 0x187c1be891d04f6 0x3e6414386230e1a 0x1ff43f887b91522 0x55426484d50bca)) (q (w 0x1e404d81d50d02 0xf0c15881bd0406 0x13fc359803d0826 0xe9c11a846d0a9e) (w 0x15842ae855900b2 0x24c1bb85ef081a 0x17cc19d84ab00d2 0x11043018ceb0246))) (q (q (w 0x1f404481c1026e 0xf637c86110de6 0x20426484d5112d 0x754080840705a6) (w 0x80c03c81b70376 0x10342ac83a7037a 0xcec25580930bde 0x48c1bb81710be6)) (q (w 0x4dc220860319d6 0x153c22d80890382 0x1844034803d0a26 0x6f6379807d0df2) (w 0x1ee4583841d1699 0x285c2f287fd0fee 0xdf40db82031382 0x198426383c901ce))))))))) (q (q (q (q (q (q (q (q (w 0x2ff41988a7715ee 0x10342ac8059037a 0x48c1bb81710126 0x4dc220860319d6) (w 0x144c2a786150382 0x1be43088069007a 0x3e8404486f300fa 0x283c1868874807b)) (q (w 0x2142034ccf50842 0x225444d88931ab2 0x1a602c80690706 0x1b020dec1fb0661) (w 0x7ee28981711882 0x1aec06288630685 0x3714382891d0066 0x36d42a386190c42))) (q (q (w 0x3f24675807903f6 0x15842ae83a70f56 0x1f4049836f0406 0x156404480590de6) (w 0x18440e081370ac2 0x104c01e840d0df2 0x2bec0978dac83f7 0xa1e2878dc10306)) (q (w 0x1c1450f824319c5 0x2e843608de70da2 0x17ec0fd8f0906aa 0x70409b80170a26) (w 0x22401e82870826 0x1844379807d074e 0x1c14243433b8df2 0xd766da85470c32)))) (q (q (q (w 0x24c0de833b03f6 0x4dc01e8089050e 0x1bcc03e83a70382 0x338a0fdc6f90c22) (w 0xab45d082430e0a 0x33ac00785131bce 0xab6784835d1f92 0x1a44c488691301)) (q (w 0x1fdc3dc8b07055a 0x7ec4e085e50ffa 0xf0c1438093037a 0x1f4206803d0826) (w 0x22402c83a70de6 0x70409b85610ab2 0x373a01ec6f90c22 0x1a640b87b91bb6))) (q (q (w 0x24c0de89e504b6 0x223402c89df0786 0xa1c4e289dd0ac2 0x1bcc03e83a70112) (w 0x70409b8559007a 0x7ee20986f90c22 0xf0c14a80690c9d 0x17bc0918dd90826)) (q (w 0x1bcc03e89dd03f6 0x223402c89df0112 0x26544ec8ceb0ac2 0x1be43088559007a) (w 0xab201ec1c1026e 0x184401e85f30826 0xe9c379807d0df2 0xf60e081370112))))) (q (q (q (q (w 0x1a61fb83fb0029 0x1af430a80ed0a9d 0xa1e38281fb8d72 0x1592156cb9f16e5) (w 0x1c9a19dc4470b5a 0x52a1aec3f30cf6 0x165460b414b841a 0xdbe2c9858d092a)) (q (w 0x12543f889c90b11 0x5540e48b810ec6 0x15646ce436f86de 0xdde0f085da86e3) (w 0xa1bdcae91c55 0x2974171834f05fa 0x1da454b878f0766 0xa540e68ea90eca))) (q (q (w 0x5940b0872e8007 0xbe412e80030efa 0xa54047893305fa 0x5964dc84068007) (w 0x1f20e6c6ed10fd 0x73444c42f98dce 0x24c17c41cd8ab2 0x1a7c3dc809c85f3)) (q (w 0x57c2bf86610fda 0xbf61e885a31856 0x1c7a1a7c6f300f9 0x328c6cc43939212) (w 0x384403e43d38be6 0x10662cd897687f3 0x10962cb85991581 0x15ea221c57b0c01)))) (q (q (q (w 0x111e0b986010a6e 0x117e44486f910fd 0x33ac255c82500f9 0x221c447805b0de6) (w 0x21fc78b86f91112 0x1426049834e89f3 0x2ff41be866118c9 0x2bdc26f83010126)) (q (w 0x222431b889500fa 0x3c6c02d80590de6 0x21f443f8f170df2 0xf242bb8f170826) (w 0x13e420184011d06 0x105c65b8411107e 0xfc227cc88d1e2e 0x224c147892d0be6))) (q (q (w 0x1f4180875b0f46 0x16c02c86f3112a 0xf4437c88891e36 0x1044209883f10fa) (w 0x221c44784f91136 0x223478b841710fe 0x13e632e807c87e3 0x754288809b10f5)) (q (w 0x15964478dd3161e 0x38321a7c867069d 0x1cc06288950926 0x226c60082f50602) (w 0x110a039c893000e 0xd3c03985bd07c2 0x20fc2b2809900e2 0x104c43e845f0822)))))) (q (q (q (q (q (w 0x21fc1f8888b02ee 0x105c6688f17196e 0x1ce44681d7110e 0x5fc0998e910331) (w 0x21fc4478007001e 0xac552434f881a 0x2dc42368ceb0a9e 0x86c2c48d2110f6)) (q (w 0x6642878887111e 0x3c6c43f86ed1132 0x6666dd807c8057 0x2124744834f0055) (w 0x1cc441840d10f2 0xcdc03e402b83ae 0x21cc0f489e2866f 0xa5449c434f91c2))) (q (q (w 0x117e30886f91376 0x236a249cf0f19a5 0x18247134565881a 0x15ee08981cc8acf) (w 0xdaa2bfc5b10b19 0x160e3178fc5119e 0x1f22c2c40912d1 0x103470345938d82)) (q (w 0xc0c0f087dc8b33 0x34d427882ac8b43 0x1034462421f843e 0x16fe20688cc89e3) (w 0x204a2e4c6d51df5 0x2fac03e45f187fe 0x10242f98e028c13 0x191e53b807c8c77)))) (q (q (q (w 0x19760eb8ca91d11 0x302335c09317f9 0x31dc03e40c18af6 0x1a061c38ba68af7) (w 0x3f2341c6f31275 0x220a34bc9171592 0x22c1bd407380e6 0x78c428437786ee)) (q (w 0x79c43c437b90aa 0xeca1bdc37b03f2 0x103441c46b786ea 0x1f236ac31d0d83) (w 0x17cc60346ff95ba 0x1c2e2068b1a8e13 0x1c567748ea711b5 0x17bc38a81230e95))) (q (q (w 0x1c2c2878dbd123e 0x1c2e2ca87090bb2 0x1c2e385840d11c5 0x1c2c38ac40d1565) (w 0x20a45888a830bba 0x25c26f8d3f1042 0x123c122863f0c46 0x25c17a8357119e)) (q (w 0xca4317886a86af 0xd5c38485c88e17 0x233c247870b0c7e 0x721abc245011a) (w 0xd5e04b8357026e 0x234a391c40d1595 0x233c1228371081a 0x1c8c467870b0e2a))))) (q (q (q (q (w 0xd5e04b808d06ae 0xd5c36083230b31 0x1f21abc6d5012e 0x1f21abc3570db2) (w 0xcfc03e43718a1e 0x143e368807c867f 0x1f22ccc6bb00f9 0x1af403e46b98d72)) (q (w 0x1af635f807c8d77 0x1f22f9c5f300f9 0x1a941b546bf94c2 0x1ace359807c86d7) (w 0x1f228ec6a50a39 0x143403e46c18d9a 0x145e35285168a1b 0x1f228dc6a50a35))) (q (q (w 0x144c03e45158a2a 0xd2635283488a27 0x1f21a2c6a50689 0xd0403e46cd8d9e) (w 0x1b3e5ae807c8683 0x1f2368cb8b00f9 0x2ff403e46d5908e 0x1c2e610807c8db3)) (q (w 0x1f22bcc57900f9 0x326c03e4715992e 0x1cbe518807c8e47 0x1f23a7cb6100f9) (w 0x343c03e45b58b6a 0x1dbe496807c8ebf 0x1f23bbcc9900f9 0x24ac03e45f58bea)))) (q (q (q (w 0x1b8635286e08efb 0x1f23c5cd4500f9 0x35fc03e478d9aea 0x1e56690807c8f23) (w 0x1f23cbcdc100f9 0x121c03e479f9b7a 0x1eae62e807c890f 0x1f23ddcd9b00f9)) (q (w 0x2b6403e47c598f6 0x1f36609807c8f97 0x1f2237c46f00f9 0x38cc03e47dd9ce6) (w 0x206e756807c9027 0x1f2410c6a51185 0xeec03e482395ee 0x20966da807c8777))) (q (q (w 0x1f2413cc0f00f9 0x3a4403e48299d26 0xcc6198807c905b 0x1f239dc73b00f9) (w 0x38e403e48479c96 0x213e760807c9097 0x1fea428ced300f9 0x2e8403e47fb8d4a)) (q (w 0x21967bd807c90c7 0x1f21d1c6a50745 0x3e9403e42338466 0x966352825890cf) (w 0x1f2049c09300f9 0x3df403e48699f76 0x21c67e4807c90db 0x1f23dec7bd00f9))))))) (q (q (q (q (q (q (w 0x129403e45fb8bf6 0x21de4db807c894b 0x1f243dce1300f9 0x1ad403e487d919e) (w 0xb06160807c8d6b 0x1f236fc6a50dbd 0x1a9469148899396 0x1f8e3f1807c911f)) (q (w 0x1f22a0c54100f9 0x343403e47798ef2 0x2296580807c9123 0x1f2232c46500f9) (w 0x34cc03e48b398d2 0x233e55a807c9187 0x1f247bca7b00f9 0x1a940314117822e))) (q (q (w 0x2e005807c80c7 0x1f2352c8b900f9 0x18c403e48b9981a 0x6f60de807c8c63) (w 0x1f2258c4b100f9 0x296403e491f9c82 0x24b6653807c9257 0x1f20fdc1fb00f9)) (q (w 0xbcc03e435586aa 0x36e06d807c85e7 0x1f2091c12300f9 0x2dc403e4287850e) (w 0xf4e1e9807c92ef 0x1f22e4c5c900f9 0x19ac03e463b8c76 0x1f6384807c8cd7)))) (q (q (q (w 0x2be2152c56b0549 0x2f0c4f1456b841a 0x9423b8e288e13 0x198c3f88c2f15c2) (w 0x253c4a689550bc6 0x24f447489451286 0x385a4bfc6ef0de6 0xb146b749b186e2)) (q (w 0x1ea438949b78802 0x272627f88c08f53 0x6ea4e5cabb0e2d 0x1a4a0cac0e5032a) (w 0x7f41f8447988f2 0x1a4e26f8bd087e3 0x253a341c3f10d05 0x3e2c4a749d78de6))) (q (q (w 0x22ac6d049d9929a 0xc9432d48ab87fe 0x276e206893a864b 0xc944a649e9918a) (w 0x57c38c8d570d62 0x130c2ca85b91286 0x337432d4325896e 0x1f04657894d0d56)) (q (w 0x137c192895507b2 0x1e843a08a91129e 0x178477387fd0fe2 0x130c25b894503e2) (w 0x1584675855910fe 0x2da42ca893904b2 0xc964518949127e 0x22c438cc4091275))))) (q (q (q (q (w 0x27de0ad89eb8786 0x27dc4a68e510e31 0x255477387a1129e 0x24fc67584c316d2) (w 0x2aec3fe87b91292 0x21fc0f885e10fe6 0x25142ca88a30ac2 0xb6c6c349f78ab2)) (q (w 0x11dc356841311ca 0x2ed40128d89118a 0x25344ec8e87092e 0x2a44570893d11d2) (w 0x1bbc2f087f11622 0x1c62012c94f09be 0x1fec14782690046 0x56c33b865b0786))) (q (q (w 0x1bbc3d0894f004a 0x16e41a989431dce 0x1ff43dc879313ee 0x12dc4a281f10bc2) (w 0x33ac2ac887f0986 0x24fc5b485950ac2 0x8e0fa88a31292 0xf8c2d58c331dcd)) (q (w 0x151c30c8ee682b7 0x1c9c3928bdf0e0a 0x24fc6758ba506d6 0x1ca44a742699292) (w 0x3b9a16dc6790e36 0xb6c3908705078e 0x24ec13483f31ade 0x2d147db88eb0812)))) (q (q (q (w 0x33ec2ac89450786 0x9a64a4893f19d6 0xbd416dc675129d 0xfac49d8b831d32) (w 0x17843fe87b90792 0x19cc33c802486a7 0x167477383530e4e 0xf0c01182691286)) (q (w 0x252449f8ceb081e 0x21fc2ac894503e2 0x24ea011c8a30ac2 0x253c0ad8675003a) (w 0x3b9c4a4893f19d6 0x25140f8802312aa 0x228c2b0887f0ab2 0x37cc3fe87b913d6))) (q (q (w 0x25140f8802312aa 0x228c2b0855910fe 0x3b9a011c259081e 0x9641b586791972) (w 0x1e7474c402592aa 0xf3c0fb8025129e 0xf0c01189391146 0x9a62ac8258804b)) (q (w 0x960128353928a 0x114c22685590dc1 0x2a0c0af8d4c878f 0x253c70d8d8d1286) (w 0xb345398495093a 0x101416287050cb6 0x105c5a487270e42 0xf3c0fb82590ce6)))))) (q (q (q (q (q (w 0xb6a162c9391146 0x301477382f50602 0x251412c82c50b2a 0x25241e18025078e) (w 0x24e445183cf127e 0xc92012c9550046 0x2d9c46242c58046 0x125424e84131286)) (q (w 0x2d24393840519e6 0x105c0118939058a 0x24fc1e389450ce6 0x3a52162c8a31292) (w 0xc9633c87271372 0x186c17880c51a91 0x35bc16582d10e0a 0x39145a487270e42))) (q (q (w 0x1862168c413118a 0x19845ef854717ee 0x55c192894f05a2 0x39144628223008e) (w 0x250c77384130bce 0x105c49c85950b3a 0x1764162836b089a 0x9642b088a303ee)) (q (w 0x4e478242c58046 0x1d8420e8d7902ae 0x17843fe87b90eda 0x9642b0887f058a) (w 0x24e445183cf03ee 0x255401283530046 0x25246758258804b 0x5743514139927e)))) (q (q (q (w 0xebc180830716b6 0x253c3a08abb075a 0x1ff43f986c70d56 0x37cc657827102b6) (w 0x16ac5128a5f04b2 0x228c1e7894703ee 0x4e401280231272 0x113479e402586a6)) (q (w 0x318c5a88e3a8273 0x31341d9415b9622 0x1d040ad86af075a 0x10b470d87fd0fe2) (w 0x2524523840b0786 0x56e4a68939127e 0x25541ec8e791be5 0x24ec011893902b6))) (q (q (w 0x9a44a281f1004a 0x252449f8ceb1146 0x56e4a682590aba 0x11433a83191f89) (w 0x56c7c0894282bb 0x25341b5815d129e 0x25140f880231272 0x24fc67588a304d2)) (q (w 0x9449d82591292 0x2ffc06e415b9dce 0x1fc43a08a910766 0x167435885e10ffa) (w 0x250a06ec15f1ae2 0x19cc20580dd00c6 0x9449d80231272 0x228c134894503e2))))) (q (q (q (q (w 0x252449f825919d6 0x2bac278406382b6 0x1ff465787410d56 0x25541ec8df30b56) (w 0x24e445181f100c6 0x2514012893b0046 0x77c278402384d2 0x18e2b08258804b)) (q (w 0x2162011c02310fe 0x1bc430840dd9282 0x10ba011c02302b7 0x15640ad415d803a) (w 0x5dc61e41f184b2 0x33ac0fa4269840a 0x6e425d80e90a36 0x60449f89490376))) (q (q (w 0x33aa162c52b0046 0x3f340db81f50976 0x32ac29582c507da 0x60449f89491cee) (w 0x157412c41f58046 0x25240ad81f50b6e 0x56c0318023127e 0x18e031815a83eb)) (q (w 0x1c9c67d84c718d9 0xfd467585530b96 0x8c49f894904b2 0x2162162c6f10c22) (w 0x24f447489470726 0x23aa168c4091276 0x5540be81c7189e 0x223c16880790376)))) (q (q (q (w 0x1db477380230c52 0x96467589ef0ffa 0x25140fa894312aa 0xb464a4893f03e2) (w 0x2ac1538a691275 0x64c4bf81ed1042 0x1ec3d088591ade 0x12ec26384c100f2)) (q (w 0x8c1688c6d00d6 0x1ff43a68ee70b36 0x252449f8ceb13de 0xb144aa82590aa6) (w 0x21fc378861103ca 0x7c44a281f51286 0x3a6473883c280d7 0x30cc6c4894f092a))) (q (q (w 0x32b438b893b0d52 0x3b9c2cd83c907d2 0x2aec3fe87b904b2 0x187a0c9c9ef0fe6) (w 0xbd442c82510052 0xb7c47f82e308b6 0xf0c14780970f7e 0x137c4bf82a70cb6)) (q (w 0x12dc2628b7d129e 0x64c0358b690986 0x1e4c5708ceb0aba 0x1ff43f88ee704b2) (w 0xb144aa859b13de 0x21fc0f286f10c22 0x25240fa894300c6 0x7c44a28023127e)))))))) (q (q (q (q (q (q (w 0x36442a74029918a 0x2040f6810d09fe 0x250c5288a291fa6 0x158467585bb098a) (w 0x1fc4024876d1522 0x8c2f086f10ffa 0x24e446281f1128a 0x24fc5b485950052)) (q (w 0xe7c0ae40299292 0x7940f5887f1276 0x344c0208acc80c7 0x21640d983f71b26) (w 0x7a4031887f1276 0x8c01481e503d6 0x2da446281f1128a 0xa612c8949127e))) (q (q (w 0x1ae17a830705b5 0x1d6c35985891285 0x18dc4a6870d0d0e 0x12d40ad8a4f0eee) (w 0x2b344a78b69097e 0x158403c8a110c22 0xf2449f894919de 0x364c02083ff12aa)) (q (w 0x77c451839f085e 0x64e0eb840d118a 0x4520d9c9090e31 0x2dfc27b41159776) (w 0x12d43a584590aa2 0x7d6436848906e2 0x73427581e110b1 0x24fc4a48b6f0ab6)))) (q (q (q (w 0x1c9c25f8a1c854f 0xffc49f89490aaa 0x79449d88a310fe 0xa9c4a2852503be) (w 0x7f44f442a7918a 0x7644f442c583ca 0x171c168c8a303de 0xb6e43f82c5128a)) (q (w 0x7cc06ec0dd1289 0xbc649f894903ee 0x25240ef81db01b9 0xbc449d84f1127e) (w 0xcba178c2db01bb 0xc960ea80c700e2 0x31e42af856f14b5 0x252a1a9c949127e))) (q (q (w 0xd4c45143938dd2 0x296a16dc2db05e2 0x52403b8acd054e 0xe544558da11a26) (w 0x24ec1ff806302ba 0xb6c0eb88c50a4a 0x24fc4a48941128a 0x351c50988ea854f)) (q (w 0x2ce05980990136 0xbc6059814303a9 0x252417881a70075 0xa040a942f1927e) (w 0x1004201832f1ade 0x31417881bf0c02 0x6a401d42f18166 0xbc4038832f03aa))))) (q (q (q (q (w 0x2ce49f89490166 0x54c392828106c9 0x1c40d281a9065e 0x103406680c7064a) (w 0xc0431242f18166 0x187c4a7894b09be 0x29b435089530c22 0x9ec14480791466)) (q (w 0x35bc0db82810742 0x379474280ff1f1e 0x246c1978d4711d6 0x20404f80990136) (w 0x25044a280b305e2 0x103449d893f1292 0x37947428d6e8167 0x2cc01f80411a8e))) (q (q (w 0x2ce16d81d7054e 0x2ce05980dd1145 0x37605982d110fd 0x14ac2bc88630725) (w 0x29c5b681f112a6 0x251461c8b031252 0x2524206893b03fa 0x21fc16d81d7127e)) (q (w 0x24ea153c0dd0166 0x7940f189450be2 0x21fc06e82a7118a 0x75c49f89490166) (w 0x2ecc0a68e2c8167 0xffc43f894502ba 0x231428081e103d2 0x21640eb893f1292)))) (q (q (q (w 0x12ca06ec40d0166 0x37449d81ff03f2 0x27a206ec0b310b2 0x37445181db03e6) (w 0x2512059c0b310b2 0x1112012c8a3004a 0x228c20688c503b2 0x7bc2224025804a)) (q (w 0x9449d81f7128a 0x14ec56340259146 0x33bc52d40dd88a6 0x24fc4a48a3303b7) (w 0x75c72180c683e7 0x4a429241f7804a 0x3fc21788eb1276 0x1c40eb81af034a))) (q (q (w 0x13040f94129804a 0x7ce1fb8d12834b 0x24ec2928601065d 0x54c5b480bf03e6) (w 0x940eb893f1292 0xb2c2088406854f 0x25245b481ba85a3 0xb6e01281d7127e)) (q (w 0x11644a684bf1f61 0x104c2cd84890e5a 0x5cc0bb8943197e 0x104449c83d105b6) (w 0x253c49d852505a2 0x41c082864b1a26 0xbd476c8945054e 0x7dc26a81a5018a)))))) (q (q (q (q (w 0x25540eb893f1292 0x23aa0fbc0250166 0x2532153c0990136 0x1e2c4a184ff0146) (w 0x96431e886d0a9e 0xa3424587c71a32 0x252401980350062 0x135404080b312aa)) (q (w 0x10bc0128d93128a 0xce0eb85251276 0x166c0b48a9b1cad 0x17c030858f1286) (w 0x24e44a9803311d6 0x64c1e481b1034e 0x149449d842f1e8a 0x192c4a782a7118a))) (q (q (w 0x2cc4aa810701fe 0x3b644a281f70172 0x252449f81d7004a 0x3ac01888ea8067) (w 0xcc402815300ba 0x75c49f8949034a 0x2eca019c1f7004a 0x7cc7c940358c0e)) (q (w 0x28e01281d7019e 0x28c058819314b5 0xd44a285251276 0xcbc4758b7701d6) (w 0xcc012893f1292 0x7dc0eb81530062 0x6dc01488b2806b 0x1c4030805d026a)))) (q (q (q (w 0xc401a800f0132 0x7dc01281d702a6 0xc676c85248053 0x24fc4a48d131276) (w 0x2ecc0944035804a 0x24fc4a480cf00f2 0xa4019802503ae 0x9408280348067)) (q (w 0xa407f82a70066 0x6fa014c02503ee 0xe6c6898d93101e 0x75c49f8949072a) (w 0x3a92019c14d004a 0xd606280c70c96 0x15ac030c093036d 0x104c01a82a702e2))) (q (q (w 0xcc49d8b190a4a 0x28cc4a980790dce 0x25242ad85550ac2 0x53401281d7127e) (w 0xd8448740a38052 0x5c40ea8f9313e6 0xc40a681470822 0x2cc0eb893f1292)) (w 0xc649d8029004a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,698902533048504409910094260174072548548156678403346513926),(2,14794586003383372562438),(5,626466576767606689680808280178),(8,1026919682631073931),(10,1026919682631073939),(12,1053941280395296874),(14,12953460790),(15,58034269075629479643316253),(16,1012735900393173226457181380626),(17,10469924918),(18,10469425185),(19,1022662087549966119252370128927),(20,6789090949591822942241),(21,8265127751547974066200),(24,475415221922182141718714302497),(25,477900773628670748186424819745),(26,2542573544317313572470609018532289537534689416),(29,1139536064077643964),(30,87415134281760),(34,139104932995265),(36,14362820694),(39,75264524628598618993475744),(41,52174349017582079009859655311515041832),(42,136904701403248),(43,4462669911486872350414054800654482),(44,16173719607),(45,16644300855),(48,539806842794895339575040901234),(49,75262568967411651234242591),(52,8412584596254762442899),(53,75264155590046381301440557),(54,9887873682463994781706),(57,1008911879848075288),(62,1121525515335147634),(63,8412728729038447370434),(65,8117526762517664342156),(66,309517350985362219609727647761),(67,17780392065163276738257190911681462289),(68,15435522103),(71,14508844018487257410486286),(73,121510666362994),(78,1441249191900184608),(81,7932789082161815142433),(82,1121528813870391469),(83,1085491220019667089),(89,16978984993),(94,126453636219014),(95,66498631664601462463430801),(96,1013393482733314071),(97,1504242962169978911),(105,29233222134314315883381309761762851770956257607690),(107,56162195229558589182323228187994308633),(109,4685796232327918636607165634232434),(110,564567458924853888509690454166),(111,864778000343892001),(112,1022629754909434637268208181262),(114,8117414157133615882380),(119,1053962721878532243),(122,117658348617751),(125,4169256925422543880209),(126,864778000343957537),(133,121508719665298),(138,29319661219437393809235993),(139,623995533130323776481479319666),(143,616566985868110797346587410584),(145,69823841890960828628459634),(147,64987511238522682488291475),(155,16643448862),(156,136354475909272),(157,279794095989311702883111190548),(165,544756487922148345432622899340),(167,8043618172539943247899),(173,1753203),(174,869298094524858422),(178,623997044324473749823011897524),(181,1080947480969355321),(182,309519165923766780676683456544),(183,1008911880117420065),(188,1022419930287661190),(198,66499000698567076326113426),(199,5111711971772808855189187672096916),(200,878304192523108507),(201,616552476728858827167296307233),(202,4462669911486872350414054800588938),(204,1017933926738837618),(208,37782510941182860168790047),(209,74961665925842512251117703),(213,986395533462945950),(214,86446239720617418101612558),(217,71948258330062411608847579471835029521),(222,76473745587108479151587442),(230,123709487775768),(231,716158662482206859),(237,1026938376476442777),(238,58034195383254618657267743),(246,79168461332495),(248,1843315),(250,626466576767674251924039286898),(253,73753072219680453824766066),(256,61151790221315500427210358911792193550),(259,1121528813870309552),(260,75264524642111064458494120),(268,869298093518168209),(269,75264044981724206283112605),(271,76473745596118425776169105),(277,4036862325767564787853464871448049601174822926),(278,1080983763846643793),(279,614090803558139176332473483398),(280,873792345753075846),(281,614091105937023891002551746674),(282,124804368777350),(283,111234457600773039487164461),(284,1271288134118283426971757827006145081196797986),(285,14905419600110310195234),(286,873791246241448070),(287,873793445264703622),(288,873797843311214726),(295,107214464712872),(298,2089335797133173826439968242941962),(300,2031731),(301,109412398870107955571154991),(302,10847144912192706764806),(306,95668787273862),(307,279807093823562070999276314638),(308,8412728727937257562269),(309,8855491120847081283680),(310,5050891984292105296092227779297334),(311,86441553675610017862246425),(313,1657386792527667271),(314,1139543212648267957),(318,72846525446946367144100034),(323,75264229494198740293148786),(333,436899746356125713),(334,10994736874783114616842),(335,623997044324307112237880148137),(336,309514329630138465305336471574),(338,8412728727937257513105),(339,716152614832693302),(342,75264044999739153139114129),(343,7121285482350571135129),(344,1053944579064422538),(345,136352327458880),(349,5132046387855317505098096957554844),(350,1044962122311016622),(352,5111783787106199814656589785342066),(354,53329938096153),(355,827020117424760866123944001550),(356,1058470170803470504),(358,129206643695786),(359,1121528813870252205),(362,132505983795376),(363,507612242114560930430376452250),(373,11879637135),(377,74961555222847426533671026),(380,121510666363001),(382,4888575735318684794046332956573725),(392,86745039536134485736423450),(406,309512515282083773737479692314),(407,716156463526002742),(408,1139547609687883890),(410,11585118260682304167978),(411,1032479775902164654429017956383),(413,72846193360509345033617561),(414,8302021236950171861131),(415,99517816004722),(416,102816350888050),(417,102266662445202),(418,102266662445171),(419,309521584070553912365539541018),(420,102266595065971),(421,1053962170175938590),(423,9150593953747551846433),(426,8671010171515429208178),(427,106114750734351),(430,1139543211641364653),(437,15705333875),(439,66196436693305051794628622),(440,120410953375858),(443,32342123342417759859556369),(444,2398346975798534291481),(445,711652313672458273),(450,1117024661869035577),(451,136352327991353),(455,19647221496230696194383889),(456,4464548965583463874585),(465,9335169526510470668403),(468,2957581),(469,71335294236807155785498762),(476,9335156003616356540603),(477,337599324795828318297691182729269783912562),(478,9335115471767922434203),(481,1425454),(482,8412701700842472407194),(489,596758131850878355145131311218),(494,1040455772226838663),(495,67132504457827065467285634022837059613),(496,9335038907827223019674),(498,2515266397298923014271456770277404),(499,309519165923789298674753200160),(504,8264825945497660825633),(508,1058472919313989746),(510,29319402852422124786892825),(524,309514329630111447007919161370),(525,11807033183448947097632),(530,117269494288334069109948482),(532,12549799982),(534,1053944571010342955),(543,13023910258534991126560),(545,4462655047742924050855373231497355),(547,66496823753066854281781387),(551,1121528812326477993),(552,118210990121095),(554,1139544861915750605),(555,9298244509318241820880),(558,2028456387322249135360833805762570),(559,1053959973031501867),(562,76473745596093685287944306),(563,9150593972440189042721),(567,8671014676764995158130),(568,126457260597382),(572,61146921975065661993044060364001869858),(573,136128400686889749762659555718424179056646),(575,76171514199766513923891408),(576,9335115465721481019580),(579,1121530463406276722),(582,623992510225402346361575964719),(585,76473450448213247832637600),(589,12175328519691929477130),(594,76473745654662473360932978),(595,119860459298954),(596,128656552321162),(597,1139547608681250930),(600,1139527816330846322),(621,1121523314097250473),(622,123314197123837315508215814),(626,75264044999732556069077149),(627,279807093454505574191325200401),(631,8892357587952331268290),(632,12952453150),(633,1085494517279621265),(636,1139547610694828146),(637,131956429430928),(638,37222603098597377640277616519279640711),(641,72846082531392026856136735),(642,12470512451469814947858),(643,1116971880478400527),(644,121510666362935),(646,120410819158130),(647,136905640812658),(649,118211661160562),(650,120410684416114),(651,981902380739747955),(652,981902380739747986),(654,981901281160478835),(655,1117018067014615234),(657,32342160285446053338234894),(658,1008893182312103969),(659,68917073689725718932742301),(660,1504264402646474766),(662,121510397894811),(663,123323420671525002857168928),(672,1139531116543623282),(690,128655813328926),(691,134702188298408),(697,626465367804920604102992543777),(701,1035946121862733938),(702,27808651527870649867649038),(703,1139534415481421978),(705,623997044324487282062639145134),(706,128655813328954),(712,14362001441),(713,124258908258418),(716,134155586650226),(719,122407429003680743806222365),(720,34153888587224431340994577),(726,8412728729038447247554),(730,1139540462795399282),(731,8412710713539151020189),(735,13087809566),(736,10551785333982039891993),(740,9335133493863415980146),(743,4746638510285410789952951438008334),(744,986395533261389980),(745,1585329197751205905),(746,9187564045424129581225),(749,1288047087694561297),(751,1008911880251637793),(755,1040455773166362759),(761,129208120270962),(762,76473745596115128650580082),(763,9187564043226314031272),(764,125359158288584),(765,1139547610090717298),(768,8117283551094550700171),(772,71335294367430789385699442),(776,1753174),(787,15436562490),(789,1026919683100868776),(790,9187564032778806075537),(792,76473450461718548955234418),(797,71335294367415393269940338),(799,1080992019110232232),(800,74962293209726508034818248),(801,1117024664621220021),(803,1139547609016713330),(805,8892357580805304238225),(806,86447051251253678101094432),(810,71335294236808805858263178),(811,1139539913509404845),(814,596754805902741702082668199969),(815,626468692387795519981942587530),(818,29319845736432572427624479),(820,9298240005718076661856),(821,9335174027361251942514),(824,4169256924873861890079),(826,1121528813870227632),(830,1085481873164337325),(832,792356585627693823115938496541),(833,67706930132753910040584225),(834,2398324453952106733582),(835,127558852821206),(836,1135039063399170220),(841,508960089173442592),(843,105563720744993),(844,9335174030110903509197),(846,436899743470403601),(850,309519467786282299260091490318),(851,11585037196439035723823),(858,9039895508444775866482),(859,11584821020907001929754),(860,134155586912370),(861,134154512908402),(862,1099002567986659442),(863,7158178972145177116786),(864,139104933027954),(866,1508723469435715601),(868,1657386792259166225),(869,19647221500728248306376718),(870,136905641074802),(871,986406529451376754),(872,1017933926604423282),(873,626470506071704371203474423965),(874,9298276030116244635762),(875,7121294485151041167390),(876,1139547610761887858),(877,9335174029561348718773),(878,1121528813870399702),(879,138555110105203),(881,19647073926784454924427278),(882,138555110105268),(893,15053083658781287170102),(895,1062978720179241074),(896,36574175444396339576037408),(899,4169256927621567135761),(900,9150593986731289845789),(901,1139540463198052466),(904,544756488992145071750031548561),(906,623996741871657937073956601970),(908,12549881910),(910,856711332602670283501880361034),(911,1531950),(913,1139534964968824946),(917,14351864145614343323654),(919,1058473471284658290),(920,129203219914782),(921,14315123789751604543522),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,626472923923262529070790058098),(926,34156139337718097458356256),(927,3514655),(928,3547451),(929,37783101309053563839332412),(930,8412584594056007590023),(931,3318029),(932,1288055334098952214),(933,1053963273782313164),(934,3547409),(935,124259646742642),(936,11806208973589243486237),(937,3449113),(938,3514649),(939,3547417),(940,237502095695904),(941,69820078277728850502443068),(942,3416349),(943,1121520566459342962),(945,3383583),(949,9335174030106943537182),(950,3547423),(951,9187537021627811831922),(952,344407132494863230745301159405556894154950),(953,19646778751849431402987537),(954,14757935753601934344246),(955,1062978720179503218),(956,15369388146),(957,3186983),(958,626472924403031014418811519090),(959,117570471193471488694116358),(960,3350823),(961,235852828254240),(963,1445708812069117983),(964,1589876773481603094),(965,614090803705735665615608791154),(966,15168348274),(967,3481903),(968,129208120156274),(969,3547439),(970,990912325082046578),(971,8338914727845094899826),(972,8523188491806907154567),(973,1292586425543950368),(974,176479200354336),(975,1017933926738862194),(976,1121528814205984976),(977,37781330205429361757511722),(978,1040455772025610374),(980,1418702609883955260),(981,76171182131349938308202610),(982,711649014735487006),(988,3547457),(989,1121520564580032626),(990,68916815462319288170643570),(991,1504246260704862239),(992,309519165923789306921090285597),(993,32342123342433154566053902),(994,68312389324379838768627766),(996,3318087),(997,1139547610090455154),(998,9298276030114096889970),(999,10551803340134145040398),(1001,9335137995814782705837),(1003,3481935),(1004,1585388572453380128),(1006,1099002568590942322),(1008,2892119),(1009,626472924403031014418811134066),(1010,12802603372845937917984),(1011,4169401035662884593686),(1013,1288047087694594065),(1015,1035926881885814886),(1020,3023201),(1021,1026919682631073907),(1023,1080944184179867760),(1024,34155991687204313848086545),(1025,1116972981198831736),(1027,71946493676246668789299004826024402958),(1028,8634085138375918829601),(1030,297137347494716231541116469282),(1031,564567458223796535720288551048),(1032,1008905284121591904),(1033,1139547610761625714),(1036,9335151504415446753448),(1037,138555109695602),(1038,10551947470166701637663),(1039,15705358563),(1040,9298280536463375671411),(1041,1139547610493157490),(1042,1017928976990093426),(1043,626472924218563573680977756274),(1044,1049459124130234482),(1046,8412701704137785655410),(1047,123315045737123898500644930),(1048,878307482668359705),(1049,26296350451642499535708185),(1050,53328394534929),(1051,950357939344203914),(1052,86871082655759),(1053,3449209),(1054,4746638510285410799007433988112416),(1055,8265006138415116664865),(1056,11585118278274758623261),(1058,27808651491859996669722653),(1059,71335294367411545180586098),(1060,8264852999535111446559),(1061,1139547610694869106),(1063,990912327095312498),(1064,9187537021625127215218),(1065,92369178402950),(1067,1634868793652772896),(1072,12765556771658043711519),(1073,1099007517198532722),(1074,71032804631087402681122930),(1075,124255217016946),(1076,1053963273782337650),(1077,15436218384),(1078,990912328974811250),(1080,13087752306),(1083,4746648415922599919719318056738930),(1085,1058473471284396146),(1086,1121523863517569138),(1092,1032495794575179479080858001434),(1096,1121520566325100658),(1099,436893149017931790),(1103,616566985757479887344309108893),(1104,13577366650333239771233),(1106,1139547609687761010),(1110,508960088904695822),(1111,8264843959344669401113),(1112,96718677764131256539545629),(1113,995413728706117746),(1116,9187537018878160076914),(1118,8892389114799929794740),(1120,12765628834200420835359),(1121,1139531664151781490),(1127,626472923923406661850783613042),(1130,1121528814205984944),(1131,1013431425616298014),(1135,1040418382992457758),(1139,2951794321361710825489),(1141,80273610948662),(1143,837749804301860922),(1145,864771402066083904),(1146,11806208973589243494429),(1147,1017931725836279922),(1148,9298276025712023183453),(1150,981864992377716826),(1152,1008886590141939808),(1153,64080595611984007657504902),(1154,851283145185796150),(1155,136349642842136),(1156,8782530966338704681682979587874833),(1158,7932964730244871307328),(1160,32342160285460896812359702),(1162,1135030266232520905),(1163,1008911880251736097),(1164,1135006073687965820),(1166,109962371203209),(1167,129208120057970),(1169,53199119357155448965939336),(1170,76171182131347190468673708),(1171,136905372786883),(1172,68917073743775511530954897),(1173,5132066192780362879432480383238258),(1174,1058472916428152946),(1175,10551785325185745502233),(1176,711652314142883979),(1177,14206428078128464511811598),(1178,9335137999114123043026),(1179,29319845736439718850330655),(1184,9335079445720152088721),(1192,1044962122311319752),(1198,14020088509750865256508),(1202,42041460300847410784164049526129418254),(1203,1288114707726852110),(1206,1139543211641249949),(1211,986406525491798130),(1214,9298194926832661831741),(1218,27506087995559712257204238),(1227,34156139261156903793066016),(1231,72846451628441025751130292),(1234,1062978719844090065),(1235,9335137998015013953709),(1240,8634062633022300176498),(1242,2398346971400487747601),(1243,9334903775646125891638),(1244,1121528813870096557),(1245,15705227370),(1247,1121524407836917814),(1248,131956428898385),(1249,16913186940),(1252,12766097217358364368927),(1253,1878069771338743868),(1256,981868287690530839),(1259,16107069552),(1260,100954161428872561898864694),(1261,10670833718),(1264,9150296712871999447073),(1268,4295409694),(1271,1585335794821455904),(1272,4612167956919937654801),(1273,4624906907207808062177796982710415),(1277,15705358442),(1278,16108011632),(1279,1504311682317803551),(1280,2031846),(1285,1085494517749383337),(1289,66496823744058005826723980),(1292,1504264404458881094),(1293,100954456603869159950467142),(1295,6862999541770848927915),(1296,2629919),(1297,136904768463029),(1298,563003284097794077),(1299,4169256927621567168529),(1300,10551947470165694996502),(1301,626472924513724994056789401772),(1302,1292568830941724704),(1303,8264979067335235330075),(1305,1026938926232256665),(1306,3383599),(1307,1585320400517603359),(1308,130868618297737561342558240),(1309,34155733486820580227538966),(1311,436899193714614294),(1312,1116998273186873401),(1314,125358554357963),(1315,9335079443522806939842),(1316,309519165923712734181814820878),(1317,11806425149669892284448),(1319,1884247),(1320,10551947470165694996494),(1321,86441775180659589822799886),(1323,2031703),(1325,2031830),(1327,563003284097728541),(1329,282280554095039643588122443794),(1330,6490925728341436600939762757861424),(1331,102266997989522),(1332,1080959577744744497),(1333,10551974489564368805902),(1334,14362927238),(1335,19647221536763092773609498),(1336,86865042857999),(1337,1139543212648366288),(1338,34154552733070276230897686),(1340,19647258394216945615552526),(1342,12952387614),(1343,136349642924089),(1344,6973580914923319853086),(1345,3514721),(1346,1008911880251703329),(1347,1445708812874547232),(1348,9298280541963685331113),(1349,9335169526511208628397),(1350,166581380890638),(1351,11142342363015744405542),(1352,3383643),(1353,128657491845263),(1354,1950141653927059482),(1355,3416379),(1356,1026919682631098536),(1357,37783101309053563839152154),(1358,1134987379708313724),(1359,9335079445721964413122),(1360,4169450593403546238990),(1362,7564079388915934544008),(1363,14765744323),(1364,1117015865776390177),(1365,12323479003402921754638),(1366,963857192078991494),(1368,14362869824),(1369,14362591262),(1371,1884374),(1372,76472970792326687528386754),(1373,3416445),(1374,8892357563211104788625),(1375,136354475982944),(1378,1139534414742790297),(1379,4624936620792319960538468557439124),(1380,1843353),(1381,16644292638),(1383,10670784566),(1384,14430003350),(1385,16644571200),(1386,76473450479740095230066868),(1387,16644833376),(1389,228706002673756),(1391,111225787599529898595065903),(1392,3383631),(1393,2892111),(1394,3416411),(1397,11585118260681968443421),(1398,15369650290),(1399,1139543210634641553),(1400,1085494517078286505),(1402,19647110820264355939139598),(1404,66196252509633430609363084),(1407,132505111175335),(1409,9187505493130475708561),(1411,3481969),(1412,1585399016739749920),(1413,1135030266030686301),(1414,129206173802669),(1415,8412701704141543784598),(1416,3383659),(1417,777497073694557694128294322202),(1418,11806208971939372072977),(1419,267427390867211971266286649376),(1420,136352328261805),(1421,9298167939323516395550),(1422,96718677547955176427749399),(1424,2730433400723600564246),(1426,4543735157975533664551676160458777),(1427,2170465435547780508135207559380998),(1428,8855446014478036377647),(1429,11142315338119445266446),(1431,8265127720761850642528),(1432,14698438810),(1433,1116976274834137143),(1435,837705268711596057),(1436,990912328639144095),(1438,1711498158918238268),(1441,1026938926231920787),(1443,3481963),(1444,139104060407989),(1445,11585073225236054728730),(1447,3416427),(1448,139102985756733),(1449,792356585627693820366824071199),(1450,1085494517279613073),(1451,851278747542053002),(1455,15436791994),(1457,7084252354570109820987),(1458,118211594215559),(1460,125359158337730),(1461,120410617782426),(1463,1026944424528675010),(1465,1121521666641985730),(1466,1062978719844090060),(1467,64986551913254707258335368),(1469,136905573728361),(1471,9335137998015148163266),(1472,2951812335760220307470),(1473,3579082717203525926944),(1474,1080950779504091151),(1475,1139539913039519898),(1476,2730433392477196206094),(1478,1013430326775750810),(1479,118211594494102),(1480,13024518314303406080032),(1482,157786428899360),(1483,2398346971401226027025),(1484,8670987639222433071242),(1486,139102986346675),(1487,1013430876196315281),(1489,1292566082363932698),(1491,11806479192865420607517),(1494,13356005721448725102666),(1495,1121528813870252208),(1499,1135009371148263485),(1500,837768498281513018),(1501,157786428801056),(1502,3579028655864109285390),(1503,9298244509318241714380),(1504,10551803340134145040406),(1506,12765709902292852490266),(1508,3579082731498653351962),(1509,1139539913509396685),(1510,13577312604388260847663),(1511,1585329197751697440),(1512,436893149286678560),(1513,3579028655864109285398),(1514,1657386792527921249),(1515,4612194984016132972636),(1516,55616491349509745386070151),(1517,132505983795249),(1518,4685801187413691864390696734933126),(1519,130306826453197),(1520,8892375604000712097986),(1521,5050916748228279694518374927654944),(1522,8892195436922919960721),(1523,1292583126337929242),(1524,1080969470195408960),(1527,4169450602747650113553),(1528,8412701696994047139994),(1529,1135039612953878729),(1530,1080966171660525626),(1532,6530584301838933647389),(1533,1562802403186180128),(1536,37782879758955350617096239),(1537,64475265903537215234865257122017591328),(1540,1058469622188753101),(1541,12765561280205473407007),(1546,1035953273050857666),(1548,71032878431574496401514690),(1549,9187347845151808798750),(1550,1058466323049701515),(1551,1504255606821888014),(1554,34156139337732941200875552),(1555,68917073739262015829180573),(1556,123617277192009961460531234),(1557,4612172457219889520669),(1558,37782879876034095910985742),(1560,37782916774041237999403034),(1561,5050916748228279694518374927663136),(1563,8412728725738234290321),(1570,4169297444625050714129),(1571,981886976972283931),(1573,1139540462862344379),(1576,1878069771875614780),(1577,1950094376806318112),(1579,1292568831210225696),(1580,1139544860908806301),(1581,9298240006267967611082),(1583,16644595799),(1584,116010960453811),(1585,1022604971449958754996294475818),(1589,1058472916629209118),(1590,544757697290793403921059741836),(1591,596757225045819665082477830289),(1592,9335137998015014084826),(1593,100957333674372041076719688),(1594,2028448957264014187361745860968463),(1596,9335079443521531822237),(1598,2744641),(1599,12765709907790813421594),(1600,11806353092076122865689),(1601,4612194984013112664081),(1602,1085494518957547718),(1603,1085494518957662409),(1604,75264044972714807669571738),(1605,10551929453568162258958),(1606,1121530463137374361),(1607,623994626214580122774450634929),(1608,132506990485703),(1609,626470506071744914045481230512),(1610,1085495067505336465),(1616,1058466873409249419),(1617,1085496717980950733),(1621,990912328639144093),(1623,4612208489316651335712),(1624,9298140884736309698590),(1628,9187564045975429071022),(1629,34155991763773754454695968),(1630,127008761258150),(1633,1135043461982617789),(1634,118211594469399),(1636,29319845686869884500394006),(1637,139104396075209),(1639,12322934004626560786446),(1641,72846193360509896198996128),(1643,120960977158219),(1645,1441253589946695712),(1647,136904768422005),(1649,1044962122310992040),(1650,1139544862318362829),(1651,282280554205729115229634494482),(1653,1121521665970897090),(1655,1121521665232617625),(1656,623965304708415998803279527983),(1658,11806479192865622130720),(1659,990912328638898323),(1660,11806479192865622065184),(1664,1139539913106366621),(1665,7084346957107501006992),(1667,37782510941170765541015584),(1668,10604142622),(1669,127006881923177),(1672,9298244509318241714379),(1673,869293696008462390),(1675,136354475983053),(1677,103916332540050),(1678,4169432588351288246304),(1679,508966138500882464),(1684,4169432588349073522705),(1685,5903674262249538740366),(1688,9335151509363786129602),(1690,76473745596118426715701408),(1693,9335174030110165172429),(1694,2398328957001978265617),(1696,136355549880497),(1699,716158662817660982),(1701,15385147569556775731260),(1704,309514329630138468605683433504),(1707,1558304301117038618),(1708,309519165923712737481087778833),(1709,16644276252),(1710,11806479192865420779552),(1711,114859759342597481028821024),(1712,117269494144196338226946082),(1714,122407096840658888262115334),(1715,8412728729037172129949),(1717,11806208973589042167833),(1718,122105197422654854925770786),(1719,98967590600758),(1723,1139539913106628796),(1725,11744575542),(1728,119861130453138),(1729,120960977551507),(1730,1044962122311000233),(1731,1630361895557619754),(1732,3579082731498653696032),(1733,8670987648019666911370),(1735,37783101309056312685330464),(1736,62871485144761566481203340),(1737,869298643206905910),(1744,869296444452053046),(1745,10551947455322220896270),(1746,13356005721448725102634),(1747,5111761502066994175337067939487770),(1751,19647258443765338347929626),(1752,67707778714526292569571424),(1753,873796744135131270),(1755,1035946125889290383),(1756,15436873824),(1761,8043748777478558138458),(1762,1040455772025503878),(1763,8043645190835213647905),(1765,7084252339176946802713),(1766,1008911879848984609),(1768,127007083511974),(1772,1008926170479853643),(1775,127008760782983),(1776,1139531115805270173),(1779,129207784546474),(1782,62871706577752443885592712),(1783,34154737214013565804191761),(1784,76171182131329593450250374),(1785,1585335794820972573),(1787,14631485530),(1788,126454440845342),(1789,15436333086),(1791,864777994169081871),(1792,117657944973335),(1793,8707921672960638042284),(1794,1062946274518941713),(1795,810742502202261534),(1799,16108036281),(1802,995415378779332754),(1804,8855491084563197567006),(1805,193521630584864),(1806,123159598211216),(1807,72846340947976033335263408),(1813,1504261105521393678),(1819,8412728724089973784721),(1821,13355929156955920621615),(1822,990912328102027403),(1826,1121523315976298665),(1827,614090803705735664516096958635),(1828,8043744303020015943879),(1831,1085473625149415478),(1834,76473561092630749182853276),(1836,131947905556534),(1838,226505905635360),(1840,12987642788327559790621),(1841,9298244509318241714317),(1842,37783211917454912755327005),(1843,8412728729038178762909),(1844,124806650757288),(1845,1026919682631073959),(1850,1012654900665982928595003260938),(1851,990912328102273181),(1853,8412710711340798935190),(1854,8634121186418619629703),(1855,66498483964537087903039633),(1856,8855148803289835233310),(1857,810742502202212376),(1859,12323478933583933390862),(1860,1008893188151312417),(1861,225322920576877649162462814222),(1867,1008893184392421391),(1868,11806425149670160719904),(1869,11806208974138932191257),(1870,1771099121151472033814),(1872,2103176548773827706911),(1880,27808651491857247890653210),(1885,56825306493165181198278795),(1886,1058470171944280203),(1889,1080962878159519856),(1893,37783396411922745173442592),(1895,1121530463808970936),(1898,616566986052654815771297906832),(1900,8412728714190879137937),(1902,9335174030110903369933),(1904,3948040130967558660110),(1907,1884275),(1910,136353804320784),(1913,1116991675178483767),(1914,106115288629401),(1915,16644784218),(1918,74962256293718159831400582),(1920,8855491099955487432747),(1921,16913465468),(1923,15771877406),(1925,136351924568119),(1926,16644522042),(1928,8855301930079440609313),(1932,16644964464),(1933,15436283928),(1934,981883686357368922),(1935,711654513232846881),(1936,9150566947541339070491),(1937,9298239962829606887517),(1942,869295894763380881),(1943,8043649714780571410522),(1946,9187559540726467059880),(1947,9298140900131283918875),(1948,1581102),(1952,9298212957725321977899),(1953,1053963273782313099),(1954,7121285486749087408273),(1956,1058470170803527819),(1957,74961665925842512922214550),(1958,9298244509318174482601),(1959,1080950778497736734),(1960,1630359),(1962,13614161041142954975246),(1971,34156102444244795526479898),(1972,9297870667660967288857),(1973,67706967192906584519057504),(1974,10551803339584254976022),(1975,702645114417717281),(1977,9150233644879191466009),(1978,1414224295265525786),(1983,2312459644815663473045342135779359),(1990,13614206068893428342816),(1993,56825306493165181198278796),(1994,1139531116342124698),(1996,104580717454782197068726298),(1997,58034269170230913495998497),(1998,121510666264714),(1999,76473450479738993235148974),(2000,1302574),(2001,7084401006901038776476),(2005,47153494035810483368894497),(2006,16913318012),(2009,13577312604388730609711),(2012,13355924648406880313391),(2018,76171514199766513923932334),(2025,12765561280206010277919),(2026,15436611648),(2027,16644915306),(2028,15436824666),(2038,1135044009724444696),(2039,1873559573903409184),(2047,12952264719),(2049,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc14083611add 0x38dc2e28b19019e 0x75c49f89491606 0x2fa05cc453004a) (w 0x31c01a8b690596 0x149420982a7018a 0x252422980310172 0x53401281d7127e)) (q (w 0x25240ed893b0052 0x76a018c0a3127e 0x24fc4a4803100f2 0xca018c0a3004a) (w 0x940188da100ee 0x3fc03040298052 0x149409582a7105a 0x25246c986e71276))) (q (q (w 0xb5a018c02503ae 0x3fc22c88eb00be 0x24fc4a481b5020e 0x345a019c02503ae) (w 0x6dc018cac70062 0x1494153812501fe 0xcc6c9893b074a 0x75c49f89490492)) (q (w 0xc2019c953004a 0x24ec29282a7024a 0x3e4c0db836107ee 0x25240198d6f020a) (w 0x254c01281d7127e 0x364c0a8842e8063 0xc46a385251276 0xfc021802503ae)))) (q (q (q (w 0xa405780b50082 0x198c24b82668063 0x2c3434f894d129e 0x1d0c4a6403385a6) (w 0x13fc4a7863f0eee 0x3dc16a84c30a2e 0xd6c56380dd0ac2 0xcc6b783991446)) (q (w 0x16542db8f9d1286 0x2b3c7c981b707a2 0x351c09280ff1236 0x1494153809f0132) (w 0x251401881931276 0x25540eb893f1292 0xfc02180250166 0x2d405b80810082))) (q (q (w 0x252476c8029015e 0x3b62018c025127e 0xce4a48025127e 0x116416584bd0195) (w 0xbcc1b486cd1ade 0x346c49f89490d76 0x1c42db8e150de2 0xcbc09286110c02)) (q (w 0x351c0ea81410256 0x364c482893b0a4a 0x940eb893f1292 0xa4020803f0086) (w 0xcba01ac0330062 0x351c0ea81411d76 0xa401f802503ae 0x2ab202fc0350062))))) (q (q (q (q (w 0x10bc05d81b505f2 0x24ec01f81450282 0x231403189530a4a 0x75c019894500be) (w 0x252401285b7006a 0x18649f80290086 0x17c462806304b1 0x75c01a8033128a)) (q (w 0x5e40788a66813f 0x116429c874f0d76 0x368418e80cb097a 0x940eb893f1292) (w 0x28c06e85708147 0x6d449f89490a5a 0x27c04981d7004a 0x23140318031007e))) (q (q (w 0x24ec01a81d7128a 0x16dc019805f0a4a 0xa40218949004a 0x2b1a018c061127e) (w 0xc403c80771b42 0x940eb893f1292 0xcc02f85251276 0x344c217403180c2)) (q (w 0x940eb81050292 0x2ec6d0842e807f 0xfc01881bf00ee 0xd402f85251276) (w 0x940eb80290066 0xc656489448053 0x216420688c503d2 0x7fc01840338052)))) (q (q (q (w 0xa442c80331276 0x198c24b8aa08053 0x24fc4a485268063 0xd619986ba8067) (w 0x24fc61b8b0314b5 0x96012803f9292 0x21640f081f913d1 0x96014887f004a)) (q (w 0x21fc01282c51289 0xe1c06940258052 0xe1c67a40299276 0x4ea02fc0251276) (w 0x253c0db891b01f2 0x351c66984c10826 0x252410280330262 0x1860868025127e))) (q (q (w 0x19bc054886d1555 0x13a434f813f0972 0x253c17a87530fae 0x3ec57a87670ed2) (w 0x18446281ed0bb6 0x2164012893b070e 0x2dbc0f8887f007e 0x155c4a4893f1cce)) (q (w 0x13c2030c10d14b6 0x21b44a6894306ee 0x334c26a8a450f16 0x43403082170bda) (w 0x21fc01f88590a9e 0x24fc7338a0103e2 0x296c2a885571292 0x18e04687c280c3)))))) (q (q (q (q (q (w 0x1e2c48d8a69129a 0x24e426a893b0826 0x1044019840d19a6 0x216449f8949040a) (w 0x6dc1f68108813f 0x2b940aa89390e3a 0x125c3ea8b81130a 0x13043c5894d1d0e)) (q (w 0x9426a84e90bd6 0x399c5b78a0103e2 0x15442ab8949127e 0x31f420d40a394b6) (w 0x1e2c271830d1d0e 0x2a60128949129e 0x9c74384dd09a5 0x24243d781110fb6))) (q (q (w 0x246c17f8b151a7a 0x125c4c28939081e 0x24f44748947129a 0xb9c68140af804a) (w 0x19bc6f38aff0d3e 0x2a405785f307f2 0x17b410b893b070e 0xfc42c81ed0146)) (q (w 0x1ba45008a5710fe 0x24fc7338b6f12a6 0x144c27f85571292 0x7c403083711286) (w 0x27c46240a394b6 0x1841b889430146 0x399c50081f1007e 0x296c2ab8949127e)))) (q (q (q (w 0xe1c1e4841c80c3 0x10340dd809f9276 0x8140198d470982 0x6cc48d4033804a) (w 0x23145288939081e 0x1f6c3dc876d0066 0x24f4474894709a6 0x2dbc01f8859004a)) (q (w 0x155c4a4893f1cce 0x184500846d08b6 0x752019c49714b6 0x231410280a39a8e) (w 0x23aa054c0810116 0xcc4a187951e86 0x24fc73381f1129a 0x152c05485471292))) (q (q (w 0x296c500806108da 0x2002019c03f10b2 0x24ec1c38e050c46 0xffc1738d85129e) (w 0x1c9c4db83bb133e 0x1c546f388c30ce6 0x151c01985f31812 0x399c2ab855100c2)) (q (w 0x252452d8a0116de 0xfc42c8025127e 0x104c48d403383e2 0x296c12c809280c3) (w 0x2be56480328153 0x1ddc4a68d5913b5 0x940ba8939156e 0x2e5c586845e816b))))) (q (q (q (q (w 0xd9c49d84071236 0x103420884130792 0x255405a81b70376 0x12fc260894f0db2) (w 0x158c5b48a4509d2 0x2164012855916e6 0x2bc27284d5007e 0x7c44a4893f040a)) (q (w 0xf2407a8706816b 0x171c1988ac50ab2 0x133c2d98cd6816f 0x5540b48ae11286) (w 0xf4467c8a270f5e 0x138c05a88c5004a 0x12fc5b940b9861a 0x25542e386d9016e))) (q (q (w 0x231449f89490172 0xfc42c81f1016a 0x246c001894c816f 0x251c31b84db08de) (w 0x252c012893d11d2 0x35bc03d8c6c8007 0xc6c9815d072e 0x1f5c294845b08c6)) (q (w 0x3d437a85db0ed2 0x15645b985630c22 0x24fc4a4856d0ad2 0x85c42c81f1004a) (w 0xfc0f680b71276 0x239a001c0b5118a 0x5a4308857d0a7e 0x16542d989430126)))) (q (q (q (w 0x253c0f684e30006 0x7c405a88c5004a 0xe01f88591272 0x3b3c49d837d15e9) (w 0x15b4287887d01ea 0x387c17a82791ade 0x26fc2b180a50c3e 0x252422d84611296)) (q (w 0x1a2c4628025127e 0x1ebc04e407b8c22 0x2adc3b183d10cea 0x359c25285db12aa) (w 0x15a45b9856301ea 0x9449f89490ada 0x7c4462803f10b2 0xc49c893b016a))) (q (q (w 0x387c43e8e4e813b 0x2745af85630c5e 0xc0f8893f1292 0x27652b80038ab2) (w 0x296c001855b0065 0x18dc45c40038006 0x252c24a872f0be6 0x14a466784cf08b6)) (q (w 0x1da41bb87d7129a 0x3d42ed808b09c6 0x253c05785590c22 0x216405a88c5004a) (w 0x24fc6138943007e 0x21fc0f880031292 0x2524027408b9592 0x252449f889f127e))))))) (q (q (q (q (q (q (w 0x22e56480330116 0x39dc1f280011285 0xe341c48495056e 0x2c543b980c3136a) (w 0x23a44a3840f1236 0x24ec00183a7032e 0x1d8c3d7887f042e 0x942ed87690fae)) (q (w 0x22c10880f510b2 0x2bc2ac807b0c22 0x231401f81ed03e2 0x1ee04585e9016a) (w 0xdc426780f50d89 0x2de73b8cab092a 0xc62c86c10065 0xce045821103e2))) (q (q (w 0x2552057c559015d 0x2dc4a180330002 0xc1d381f1004a 0x138c46281ed042e) (w 0xfc42c807b129e 0x84405a80af0c22 0xce04585e90116 0xfe1808a71100d)) (q (w 0x280403dc559156d 0x2be5b9851e8117 0x2e7439283b50685 0x2de02c8f0c816b) (w 0x26ac6438a4706b9 0x1f743608a01016e 0x184437986ed0496 0x24c1ae40b98df2)))) (q (q (q (w 0x1be430886f3016e 0x19ec05c866b01bb 0x2e637c86110de6 0x1bcc06e80931149) (w 0x324a06ec6f90c22 0x92c45288130596 0x12243e940f98cf6 0x280405b835d148e)) (q (w 0x2e422080dd01f2 0x221a05cc24b0de6 0x3764ba88a903de 0x164207dcc911909) (w 0xe6c00841098df2 0x1bcc0594011872a 0x1c0098bdc8167 0x4a62418dd0824b))) (q (q (w 0x36c209dc491018d 0x1bcc0124141825e 0x5d60fe88ae828b 0x1cc0ba8dcb12f5) (w 0x5e678f88d282eb 0x28020c9c57f0ae5 0x25242dc81a586aa 0x3b441641b1927e)) (q (w 0x3b63cb819910ce 0x2dac4a4893f1829 0xef45b541b386e2 0x2dbc36a85af17be) (w 0x1e340cc83710ab2 0x66435a87dc83b7 0x32220f9c94901da 0x7de4a48371127e))))) (q (q (q (q (w 0x31c0648d130445 0x2042a7802f03da 0x940e381c9021a 0x1fc40c38763118a) (w 0x12f426285610bc2 0x6040c585d70f8a 0x9436a81f702aa 0x2524076879f06e2)) (q (w 0xbe3a785950bb2 0x16e43fe8a951cf5 0x76c4a2802f0bc2 0x24fc0128187118a) (w 0x16544a480ed06e2 0xe430e81b2805f 0x2524416882916ca 0x4940d941db86e2))) (q (q (w 0x2dac0ed88eb081e 0x3b40cc834106e2 0xba092c74f1292 0xbe0f9812502aa) (w 0x253c2d584df1991 0x15d436c87a112aa 0x49646280250bb2 0x9420486811275)) (q (w 0x312c04f87268367 0x1d8c3d781b312aa 0x25142ac8025038e 0x153c086812d024a) (w 0x127425a881f08da 0xbc226845317be 0x228c2c6815510da 0xdc459c88c51956)))) (q (q (q (w 0x4962f9874a813f 0x253c3f88b7f1cc1 0x246c3a487e70ec6 0x434092881f081e) (w 0x32ac451802f004a 0x25141b88b39118a 0x24fc4a4809f16de 0x246c5388b88813f)) (q (w 0x27c2a7845b081e 0x12540128b39118a 0xdc42c6815510da 0x137c320894e813f) (w 0x25146758bd109aa 0x207c432849d0ca2 0x153c22d846b08da 0xdc44a4893f004a))) (q (q (w 0x6ce4368495005e 0x252449f83f91831 0x6cc01c8b6510da 0x1e84584403986e2) (w 0x207c0928bdf0272 0x1fc45e984d50072 0x71c0198763128a 0x4b409888c5031a)) (q (w 0x2404f81b3021a 0x16340aa802f004a 0x1bf43ba403986e2 0x1a34381409f8a7a) (w 0x2c4441d84cd0c92 0x23d43d787b315c2 0x1a4c4a2855b070e 0x24ec4a7809f12a6)))))) (q (q (q (q (q (w 0x246c002840b0d36 0x18545388091012a 0x11c44a68b890c16 0x291422c8bdf093a) (w 0x116c24186c30a6a 0x23142a788a30d76 0x3ac3ca80f11272 0x23ac068884f0306)) (q (w 0x12540aa80650072 0x24f4474886d0b1a 0xdc44a4893f004a 0xd2002c02f0bde) (w 0xf6465783af0d86 0xd64aa80251272 0x22b401cca710851 0x3324662802508b6))) (q (q (w 0x55401a8187118a 0x291c2fc88a31166 0x137c2ca83710b6e 0x251470d87fd0e82) (w 0x24fc4a4800500fe 0x2d9473e4065804a 0x246a04fc18b046a 0x1f24209893b07be)) (q (w 0x1c63981330812 0x27c36789b1092a 0x6c440f80ef0c16 0x23a44a381970bae) (w 0x137c299802f0a7a 0x1fc457087fd0f72 0x24fc03f89451c36 0x157c2478473004a)))) (q (q (q (w 0x113473d855d12a6 0x25241b8800500ca 0x2eb40d2894c813f 0x6044aa86cf092a) (w 0x17bc04f88a30b7a 0x386c3f88b11005e 0x9449f807f128a 0x15744a48005089a)) (q (w 0x17cc4a6409f80ca 0x17bc4aa8bad1402 0xa540304125929e 0x25347b6864f118a) (w 0x4942de81b11146 0x1ff43b6802f0bde 0x251470d87f11622 0x1574012893f00fe))) (q (q (w 0x39ec086855f10fe 0xdc40028065089a 0x253c04f89391292 0x33240e888c4805f) (w 0xbc24a88b302aa 0x1942268e7b021a 0xdc4012894f09be 0x1403f89450b2a)) (q (w 0x24ea017c93f1292 0x103445182d517f2 0x1fc4a2859502ee 0x18649f8949000a) (w 0x16ec2dc80351145 0x23140e3810d1cf6 0x1db41b8815500c2 0x25142f087fd0e82))))) (q (q (q (q (w 0x9449f894900fe 0xd649c80050b2a 0x16f464a805f12a9 0x2f0414d88a310b2) (w 0x106a02fc595004a 0x103416a893b05ea 0x33ac519805f118a 0x1b3c5b5810d092a)) (q (w 0x24e401a8829105a 0x1db43dc8b6906e2 0x1fc4a285e10ffa 0x1654012893f1292) (w 0xa201ac02f000a 0x72c0268859192a 0x43443f81c70536 0x20a44168ceb1466))) (q (q (w 0x251c24a8587096e 0x1ee45b4893d11d2 0x17843fe87570eda 0x24fc4a4807f128a) (w 0x23140028595004a 0xa601780350822 0x22cc0aa80390391 0xd420888c50052)) (q (w 0x25142f087fd0eda 0x9449f894900fe 0x2162002c0050b2a 0xcc15288a31bde) (w 0xa64a4893f004a 0xbe00286f50c21 0x12b43d584f914b5 0x125402887d10936)))) (q (q (q (w 0x23a450c84d10042 0x19140028577127a 0x862f984df0d16 0x2b8401ac7f11c35) (w 0x94017894b0042 0x16d407d84588043 0xbe2f98ca30cda 0x144a4893f07a5)) (q (w 0x19b466588268073 0x253c01c8ab680a3 0x14308811b0042 0x14454582ba8043) (w 0x19b42d88727005e 0x25546738aea805f 0x2a5c3d78751005e 0x1d8c17a83050612))) (q (q (w 0x24ec3f586cb0eca 0xa9410e885903da 0x24fc01289470676 0x46c0e080f51292) (w 0x228c0ab80050c22 0x253a017c9390066 0x844a2802f0052 0x140e080f51272)) (q (w 0x142a186108043 0x3f1412c40218042 0xa61b5894f0e1e 0x1bc412c8ceb0c21) (w 0xe8a017c949127e 0xd441f240399a76 0x3a6465d82bf04ee 0x1ee426f8bcd1496)))))))) (q (q (q (q (q (q (q (w 0x386c3fb8b070ffa 0xeaa030c71900bf 0x12743398ca11a02 0x5545de40658b96) (w 0x37845f888c514e2 0x24ea04fc949004a 0xf241ff8e1b087e 0x12e43d08727129e)) (q (w 0x3ee2e58025096a 0x137c4a786791971 0x1941b580fb013e 0x7c44a280231dce) (w 0x255448d802f089a 0x2b8c743406584b2 0x94270808d0bca 0x17544a7409f9236))) (q (q (w 0x2a0c2f285d309aa 0x24ec17f841f0f6e 0x1c9c6b783c907fe 0x943398d011692) (w 0x255448d809f0b96 0x19e43d08ee6813f 0x7c44a284df129e 0x255412c84d5005e)) (q (w 0x340407d83aa824b 0x3ee2e5891b0ce6 0x1ab435383c90e39 0x10b424b8d870d5e) (w 0x80c22380fb129a 0x2a44588881d1a12 0x1fc4773876d0e82 0x1e409285e50ffa)))) (q (q (q (w 0x9642b0809f10b2 0x9449c80651286 0x172c48d81f1128a 0x56c017802312aa) (w 0x23a44a3806080cb 0x25140cb83a7004a 0x1b4c4a7891b03e2 0x2554032845307ea)) (q (w 0xbc226893f0046 0x1e4c07040619292 0x21643fe87f1011a 0x1e8426a84ed0bca) (w 0xa433a866f05ea 0x2514012894f137e 0x18448d802f03e2 0xa677386ef04b2))) (q (q (w 0xb74032c28f0599 0x3474311861f04a2 0x1e4c26f891b05ea 0x27e0128e1b0ffa) (w 0x24ec48e8d0b1975 0x29c4101840d018a 0x38626f80250102 0x24ec6c9821302b9)) (q (w 0x188c70786371976 0xb8a07dc68b004a 0x38430f825100ca 0x1e4c48d844d013e) (w 0x13040128e1b0ffa 0x29c410180a280cb 0x3d4423684d10102 0x13ec07d806508b6))))) (q (q (q (q (w 0x3b9c48d802f0046 0x96437886110ac2 0x1fc457084df0d16 0xa40f889451c36) (w 0x247430f4065804a 0x33a04fcd91018e 0x116c30f82eb123a 0x27e04f8081115a)) (q (w 0x80c49d803f1189 0x1e407d809f0426 0x113449e88e9128e 0x9470d87fd09be) (w 0x1bc1d48200807f 0x307c23e86670096 0x2fbc04680ab015a 0xfc42c8d290606))) (q (q (w 0x1d345708b0700ca 0x1ff43f887f70f26 0x65c01284df1c36 0x12b40f889450046) (w 0x1bf4030891b005e 0x96437886110ac2 0x338a01fcee70052 0x2b7c311893b1042)) (q (w 0x25341b58b071142 0x137c70d803f0fee 0x25140128ee70052 0x184387891b03e2) (w 0xc6c33a402984b2 0x12e2078028807f 0x13844a7803f10b1 0x2d441d7406189be)))) (q (q (q (w 0x160434986b104e6 0x1fc454887fd0e82 0x19670d87f7160e 0x1c9c32d83c91ee9) (w 0x125424b894d0ce6 0x166c212895500ca 0x24e449e89470b2a 0x9470d87fd0e82)) (q (w 0xecc15b829c80cb 0x3f4c6ab86b1075e 0x1cac39a878500ca 0x1fc408787411522) (w 0x137c70d8bd30ffa 0x254048803f129e 0x9449e88e903da 0x158443f8ee702d2))) (q (q (w 0x2314025893902b6 0x7c44a2802f05b2 0x3b7472c40658052 0x13543f889ef12aa) (w 0x1945288bbd0ec6 0x251401281691dce 0x24e4462802f03e2 0x33e449d40658096)) (q (w 0x19d44aa82f50632 0x8c2dd80250072 0x35ea01cc029005e 0xa2037c02519f2) (w 0x337c389409f8816 0x2c1c45086630c46 0x28e3f98abb0fee 0x12743558b3d0991)))))) (q (q (q (q (q (w 0x28c4a3894d00a6 0xc341be885900f2 0x35ac1e88cf50616 0x2554037809f1276) (w 0x16ec2b0887f05b2 0x1fcc55d87410046 0x1ff43dc8039129e 0xa40ad80610bca)) (q (w 0x7c44a28025005e 0x24e403289431dce 0x4443bf40538096 0x3240408bbd0396) (w 0x1ac42c873300f2 0x107c1c682f5061a 0x24f447489471902 0x1ff43dc8d6b0eda))) (q (q (w 0x1fea035c0250bca 0xf2439386db0cfe 0x179c722885300d6 0x21fc462894906d6) (w 0x253c01185bb0ac2 0x17943fe87b90072 0x2514012802f00c2 0x24ec025893903e2)) (q (w 0x250c0ad80530816 0xe60148ee700ca 0x19cc6bb81a90991 0x14c01c8b87093a) (w 0x250c01780230b76 0x136c6b7403980ca 0x2ae424085470806 0x14e4a4893f1692)))) (q (q (q (w 0xbd4040828f0f31 0xf445de83b111d6 0x24ec0aa817f19f2 0x252420583c51b06) (w 0x17943fe87410f72 0x12d40298955004a 0x3b9c0308039097e 0xa422681f1128a)) (q (w 0x16ec0258939118a 0x1944a1802f0046 0xa4209825902b6 0xa61ad83448047) (w 0x278a017cfab11e5 0x2d8c4c4403991f2 0x1bcc4a4404b976e 0x338c37b87ee80a7))) (q (q (w 0x91c3028603081e 0x1864a4824b049a 0x9343bc8c6115d9 0x198c612405380a6) (w 0x18402940658b36 0x6442d98aa680a7 0x1ae7cd890080c3 0x1be514816917cd)) (q (w 0x12e0258bb712ad 0x220204fc20f036d 0x222a055c8c703ca 0x189a056c8d103ca) (w 0x1f044c440e18112 0x25ec4c0898312ae 0x1f842a240fb914e 0x1c044a941258bca))))) (q (q (q (q (w 0x24e4150895482b7 0x231401289451286 0x346c66186ba830f 0x964049805707fe) (w 0x1584107817d02fe 0x1584054417d8aaa 0x1d41078af9013e 0x5f402980131466)) (q (w 0x4cc09a85490286 0x14740494075800e 0x4d60298c36813f 0x22f20a1c05319d5) (w 0xc7c33e417d80a6 0x6460298458831b 0x28ca0d2c053153d 0x14c52341a980a6))) (q (q (w 0x6ce0298b428363 0x13ba0e8c05316dd 0x14c5b941db80a6 0x7de029871483e7) (w 0x334a00ac0530029 0x14c2fa41f980a6 0x8060298b6883ff 0x16da108c0530ef9)) (q (w 0x14c698421780a6 0x88e0298d34843b 0x1e2a123c05319dd 0x14c587424b80a6) (w 0x9460298c78849b 0x18aa133c0530789 0x14c55c427380a6 0xa360298e1e84ef)))) (q (q (q (w 0x20b201dc0530075 0x14c39d429b80a6 0xa9e0298ed8853b 0x2af215dc0531531) (w 0x14c63742bf80a6 0xb2e02985ac858b 0x192a166c0531acd 0x14c40742d180a6)) (q (w 0xb5e029896485ab 0x1dc216dc0530f79 0x14c49442e780a6 0xbc6029887685d7) (w 0x27ca179c0531281 0x14c73542f980a6 0xc1602987e28607 0x1192184c0530e89))) (q (q (w 0x14c467431980a6 0xc9602986d2863f 0x2c0a197c05317c1 0x14c005433b80a6) (w 0xd160298ad48017 0xd521a9c0531255 0x14c104435580a6 0x1a602980688413)) (q (w 0x13a156c0530559 0x14c249404f80a6 0x87e029821e86bb 0x86a152c0530549) (w 0x14c44f421b80a6 0xd9602983d286c3 0x7d2134c05304d1 0x14c05741f580a6))))))) (q (q (q (q (q (q (w 0x460298010815f 0x1fa076c05301d9 0x14c028407f80a6 0x14e25e845680a3) (w 0x25121b4c4ff0c8d 0x50c4d983778df2 0xcc440984c3132a 0x4f423d813e8727)) (q (w 0x30a420e43a1895e 0xe9620489728747 0x1a144d485611109 0xea637c898b0dda) (w 0x3f1446a8583191d 0xe961d483a48757 0xea6207805912b1 0xe921ddc5591325))) (q (q (w 0x81c46582f5012e 0x25644d4898b0822 0xf0c02c86ed0df2 0x5ec0dc43a58752) (w 0x1be44c543a9842e 0x10dc21a8860877b 0xe9437b8998878b 0x217c19d8992874b)) (q (w 0x232c34b81e703d6 0x10441e3c9730862 0x104433888ca87a7 0x25cc1d289a107a6) (w 0xf4e49086ed1352 0x135442f820b0445 0x1334465808d1326 0x10cc06184d31432)))) (q (q (q (w 0x19aa046c431086a 0x2d3c324866103fe 0x10c421a808d0faa 0x10241e9408d8872) (w 0x17cc7dc899c8417 0x2d3c1e2898f01da 0x10cc06187d515ca 0x88e4ac8439086a)) (q (w 0x1bcc111840d1195 0x88e490820b01c2 0x2564600808d1359 0x268449083010416) (w 0xa3c6f3408d874a 0x26b43af87a30322 0x2674425876f0be6 0x88c4b98301011a))) (q (q (w 0x38437986ed1352 0x24841d289a10862 0x2361de820b12b2 0x102c20983c70d25) (w 0xe944d084350866 0x23637689a9011a 0x82e2f9840f01d9 0x26a44c5808d0775)) (q (w 0x2242046c6ed0df2 0x166c76542238a1a 0x1b046728142874b 0x24f21dec0930777) (w 0x362c164408d811a 0x164c412835f077e 0x1c397827f0d72 0xd7e1fc85f30012))))) (q (q (q (q (w 0x3c0c77b8e651ab5 0x8543618c6b15a6 0x211c19585990822 0x1a7c41b82c30856) (w 0x379c27481f904fa 0x24c48f81910496 0xd7c27f87910a32 0x17cc006872f04fe)) (q (w 0xfe413180070012 0x98e382848683f3 0x7e639785f303f2 0x195c12582750605) (w 0x1e4428c8093123e 0x240fc884b06be 0xfe4397827f0be6 0x9f66f3835483f3))) (q (q (w 0xfe420782ed10e2 0x7e60fc85f31b8a 0x7e421d85f304f9 0x10ec339835484fb) (w 0x151c724427f83f2 0x1c2c5ba844d0587 0xc0e2f981f904fe 0xd7e0e586ed0a0d)) (q (w 0x20ec3d7870316a5 0x3041af87670ec6 0x8541c3862318d6 0x36142098003158a) (w 0x109c5ab81d7080a 0x1b0c2b383c9076e 0x195c5a485ed0b26 0xc0c22a87270db2)))) (q (q (q (w 0x19c4d28b750c12 0x10ec2f9827f0eee 0x11ba001c27d03f2 0x1ae40fb85590e0a) (w 0xc0fc85f30586 0x17cc5ba844d042b 0x9fc2298b7484ff 0x914671427f8be6)) (q (w 0x852161c3430be6 0xb9467142158f22 0x12143d5828d04f2 0x10ec2f9844d197a) (w 0x9fc329800303f2 0xe10a879104fa 0x7e604881670391 0x856046810f1ce9))) (q (q (w 0x4d213cc2d10d3d 0x315c0e3427d8892 0xa3651681c884ff 0x3a6a172c49d0321) (w 0xc0e0f185c11442 0x71a1afc5110499 0x78446443bf9746 0xdee1bd888310ba)) (q (w 0xf164668831110d 0x341c2108b371101 0xf1e4f787fd0f72 0x21d21e9cb9f03a1) (w 0x7940f089e5026a 0x7864d788e31ed2 0x17cc5688bcb06a9 0xf96568835487bf)))))) (q (q (q (q (q (w 0x3bdc6c4859b1e05 0x63431d43eb95ae 0x340c34f418d8cde 0x6341f581d7154a) (w 0x19bc3bb89a5092a 0xc2f98de70496 0x1c9c1db8f9e831b 0x98c125818d0cda)) (q (w 0x98427f8371013e 0xfe42a78de7005a 0x247c3c883550e5e 0x242368ddf0bce) (w 0xaea016c5f315a2 0x29cc7238e0304be 0x2904381409f8c2e 0x2b8441d83ad1436))) (q (q (w 0x1ff43f887f50e82 0x6342f28ad6831b 0x3246bb89c10792 0x391a064cde7051e) (w 0x3220c6c44d134e 0xa240a981d705de 0x102c319828b050a 0x188c0c68e030576)) (q (w 0x116c361809f10f6 0x218c199833f01ce 0x144c47b85930a9e 0x12dc33582310272) (w 0x125425a84bb0942 0x11346f386730eee 0x2b441ef83e50006 0x7da04fc02d0be6)))) (q (q (q (w 0x3262f985130f1a 0x6361a186430585 0x6343e682451df9 0xf942268de70552) (w 0x2b440648df10be6 0x37c425c8f49005a 0xf942f98ad10cde 0x19c3bb802d0192)) (q (w 0xb456880c90462 0x19e2f983e51bce 0xaac6e285471049 0x379c016800f0552) (w 0x287a0c6c5f307ca 0xcfc17682650486 0x23dc143859310f6 0x19c0c682310a26))) (q (q (w 0xf946f3802d15a2 0x2372033c09f0be6 0x80c695409f8822 0x26f437c894e831b) (w 0x92e2b0889483ef 0x198438d8b7b17a9 0x986638827484bf 0xd1213ac6c30b31)) (q (w 0x23422e426184c2 0x1cbc2a68592850b 0xfe2143c0670be6 0xb6016803708da) (w 0x283a01bc5591e31 0x1fc478c833113de 0x193418187630792 0x23740f5894f112a))))) (q (q (q (q (w 0xa242b08f188513 0x273c1e180930822 0x1ffa144c98313be 0x253a0c4c1890316) (w 0x62e0c188dd0226 0x3c8c2d38c7505ad 0x135c3f885e10b2a 0x71c5e9876309b2)) (q (w 0x153c5c7845b0316 0x5544f6890b01a2 0x22dc0ef80f301d6 0x2340c188dd02f6) (w 0x34401b89de81a3 0x1be478c89bd0496 0x17cc25440d1929e 0x145407686cf16d6))) (q (q (w 0x253c37c86f3137a 0x3ae4fe80d1001e 0x253c37c89b11379 0x1afc28a85930be6) (w 0x3c00b800913ae 0x34607589fd01a2 0x26f2075c41112d5 0x158409b40f38df2)) (q (w 0x7dc125c1c10317 0x4bc033428b929e 0x166c5438cf48587 0x7540eb803c85df) (w 0x253c0b881f7025e 0x22dc0f7803c83ef 0x22544a7840d1306 0x3c444ef41ef8516)))) (q (q (q (w 0x5c02d803d0676 0x2844a7840d0516 0x7dc00780090826 0x260a050c0eb03de) (w 0xcc41e483ff06f2 0x17844f78595141e 0x28fc3b188b70fe2 0x3ae0f28113038e)) (q (w 0x1cda0f7c08d164d 0x23439541f7811a 0xcfe0468d648517 0x8e212ac08d04a9) (w 0x2344174239811a 0xeb6046877e868b 0x201a043c08d010d 0x23401343b7811a))) (q (q (w 0x34e04680d2804f 0x14ba1efc08d0b3d 0x23448443e5811a 0x23604683a087d7) (w 0x71a1d0c1890535 0x1d5c0698a6b009a 0x2ccc3fe87b90eda 0x50c4a788950bc2)) (q (w 0x2dac086812d0b2a 0x242c4f6829b0b1a 0x1360f583711346 0x1fc409e819b0bc1) (w 0x24bc3b387630ea6 0x7ac1c1811306f2 0xc4c3cf8ec281a7 0x13f440f83c3061e))))))))) (q (q (q (q (q (q (q (q (w 0xb5c25d849d170a 0x16e40fa827710de 0x116c2368a0f106a 0x6a41c2854f144a) (w 0x22542288561025a 0x5540c088b701a6 0x268c0e081eb009a 0x25dc4ef84091306)) (q (w 0x13604f8371129e 0x2dac20881a90265 0x268c02681890742 0x13601b80d106e2) (w 0xdc026840f0511 0x70442440378812 0x27e0e0814e809b 0x5e203ac00f00e9))) (q (q (w 0x17641f8404d809a 0x34e1b0804e81a3 0x139a08ac1e50229 0x5b44b4413d83d2) (w 0x53e4ab896b12e2 0x5e62ef850301bd 0x62677380ed156d 0x3c0a0cdc3710b19)) (q (w 0x7860f0889b0ac2 0x183c3068a8d05c1 0x2320f4cf550d2a 0x17842f2801b02ce) (w 0x2a0c09f81c714d6 0x44c0f287550e7e 0x250c1e3893a8037 0x2092046c955004a)))) (q (q (q (w 0x7ac4c4413f8be6 0x100c0df416791c6 0xbb431041f580ee 0x9de11a82310876) (w 0x8d413b8b990561 0x1e9213bc231087a 0x9dc118843b046a 0x9de26f836e8463)) (q (w 0xa26568855b0265 0x294205ec2310179 0x2cc2118c59b0f36 0x16f42e8406180c2) (w 0xc9c50542b1954e 0x25e40b4895685af 0xbb6337819085c3 0xc3e01281e5026d))) (q (q (w 0x2922189c8cd0285 0x238c31f88df06ae 0xc4c14e887d089a 0x381c36b8c1b119a) (w 0x3d3c37988dd05ea 0x9436b842f0cba 0x3c7c53e84090156 0x79460d81d70bb2)) (q (w 0x210a189c40d061e 0x86c38985ef18c6 0x1c3405686c301da 0x18dc46e875b052a) (w 0x38402c88db1c32 0xf2454081451e0e 0x306c1898323085e 0x2ac4668025082e))))) (q (q (q (q (w 0x3a2478f8a7d0812 0x75c187840d0bb2 0x86c04940ab83ca 0x1bcc056c55318da) (w 0x2ac12483fb00ee 0x10347448f1f119a 0x940eb81e5061e 0xe7421740ab8bb2)) (q (w 0x2f5c44941e58646 0x225431f859b00fa 0x1974311855d1136 0xe5c1fb887d053a) (w 0x5144458887048a 0x1764055802b1e3e 0x2b6c14f8894848b 0x220444d859b066e))) (q (q (w 0x79420483c907fe 0x9147418323073a 0x3a24445888703ae 0xac78f814510f2) (w 0x2b2015c5d90156 0x9241fd80ad80ee 0x221c0eb81450056 0x2ac78f85d91d12)) (q (w 0xac48380248057 0x2232015c40d0156 0x2b440840ab839a 0x26541cb84230de6) (w 0x3cb47b5424595ae 0x75c1228249885e 0x2b5a122c0250056 0x70c171429f873a)))) (q (q (q (w 0x1d0435383b106ea 0x1b0c389884d0f26 0x19a46dc86370e1a 0xf2446980251512) (w 0x277414a81d7085e 0x25841ff8ad713ca 0x75c14f8f45085e 0x102c1e1840d0056)) (q (w 0x18dc14341c3848a 0xa1c03a8db2850f 0x36e4410802d00ce 0xac206899515ae) (w 0x9140eb842f07fe 0xac122829f0386 0x3400b82888387 0x10340e18245826a))) (q (q (w 0x21f403e8f348387 0x1e4c74b82de850f 0x19a434882951056 0xa1c14e862313ba) (w 0x277c4ca839710fa 0x2b5c4b083f70786 0x91440884090de6 0xbd41948323063a)) (q (w 0x103401580250386 0x17cc67141c38816 0x7660ec8d5a848b 0x155c0e888d7173d) (w 0x103402681d9119a 0x15640e1802b0156 0x13620681c3009a 0x15643768f7311c1)))))) (q (q (q (q (q (w 0x2ac206804d1d12 0x156c015c0250056 0x10243778870809b 0x3504132861d1336) (w 0xfdc2178329062e 0x3421d8441049e 0x2b440a38f2d0ac2 0x166c0b483468157)) (q (w 0x21c44d783391322 0xf241ff895b0356 0x2ac1918219055e 0x23344ca85611356) (w 0x4b403a823c8157 0x177419b87f280eb 0x23e450a89d312de 0x1bcc37689e311c2))) (q (q (w 0x6a426a84b504ce 0x6bc0a585610abe 0x1d40a981a70216 0xabc1e483ff16ee) (w 0xc8c10c80410736 0x94015804d0156 0x1224481404183ae 0x334008830900f2)) (q (w 0x41c0a48923018a 0x52008c42f00ae 0x15a03ac0ff03ea 0x10bc1ca8075029a) (w 0xfec48c407587fe 0x1d40f040c587ee 0x1d60eb802b0082 0x654072805d0021)))) (q (q (q (w 0x3c74008c0770376 0x176797842f072a 0xe5440883fb0021 0x1d402e859b0492) (w 0x94015804d0156 0x462ca804103ae 0x17603b814d037d 0x3b203ac42f1dea)) (q (w 0x41e73480cd8de6 0x165403a410b804a 0x41a03ac02b03ae 0x1d4083c3f707f6) (w 0x4602080250022 0x1d602081070049 0x75c03a8ef5085d 0x85c02e41078056))) (q (q (w 0x33a02ec23f08a2 0x6d410b81490912 0x1dc02e817f0376 0xac02680ab020e) (w 0x75c03a842f004a 0x3fc2af83a880bb 0x134055807500ba 0x1760eb80250056)) (q (w 0x1dc0ca815105a9 0x37b2007c00f002a 0x15c0d481510402 0x10bc1ca800f029a) (w 0x94015804d0156 0x3e02e804103ae 0x210c5a5827512b9 0x3f4c3f68a910e82))))) (q (q (q (q (w 0x565dc81691cd2 0x158437281450d79 0x39a4408801509fe 0x1a47978d1b018a) (w 0xffc1fb83fb0dae 0x4402e800f0792 0x104026802b004a 0x4b45ec400f8812)) (q (w 0xdb436f80928023 0x3940da85cb01e2 0x2ec2b081a90752 0x10e0828b770086) (w 0x24c1a486df06d9 0x15842af817f04a2 0x90403881b5037e 0xe5408280110086))) (q (q (w 0x10e06680248023 0x9cc73485610f99 0x15c18c8ef280af 0x2ac2048011028a) (w 0x75c012802b009a 0x46007831d0082 0x51400a84ff0b25 0x20440858f1d0b36)) (q (w 0x1a468d80c51cd2 0xfa41ff83f70dae 0x3c18e80110792 0x3e02680250082) (w 0x46015818b0049 0x134015856115ad 0x77c2b08d5a802b 0x44007802b002a)))) (q (q (q (w 0x1584376834e801f 0xac026800f004a 0x92c012400f881a 0x9420880e08023) (w 0xae2ac805a802b 0x1adc16e4041804a 0x16043f687930e82 0x27144ef8dd90602)) (q (w 0x50a026c29503fa 0x4dc1e489890956 0x1d045a383b104b6 0x25e47cc87ed0fd2) (w 0xa54007804d1306 0x1cc41f880900b2 0x104c01283c30082 0x704006800f02aa))) (q (q (w 0x104403384ff0022 0x4c4236854f06e2 0x156409b4041828a 0x75404d80251b9a) (w 0x70400781d70082 0x5600a80110262 0x3c020c5611551 0x15e00a804d8ab6)) (q (w 0x1760e8827d06f5 0x15c07e8a85001a 0x3f200ac015001e 0x104542405780ba) (w 0x5ec2c54041801e 0x38f403540698a22 0x3c48b801500d2 0x5fc0a288b280d3))))))) (q (q (q (q (q (q (w 0x3c48b801500d6 0x1a42dd81b300d2 0x1a60078917150a 0x14440bd819303c1) (w 0x2792039c00f122e 0x5140cd407582ce 0x1d403585bd02fe 0x3c48b801500e6)) (q (w 0x2a1424f81a880e7 0x6ca03ac43d001e 0xd6c0c740ab8b76 0x144409380ab0372) (w 0x75c03a806b01fe 0x3c48b8a85002a 0x5ec03540758e1e 0x1a4039807502fe))) (q (q (w 0x1a600a800f122e 0x1eb40f1855b0399 0x1ae00a800f11e6 0x4c02e855b00d1) (w 0x176034800f00d6 0x3f406f80130549 0x7743d6406b801e 0x54007805d00d6)) (q (w 0xa9406f405d80d2 0x1ae00b800f01fa 0x144403585b319ed 0xd7a02ec06900ba) (w 0x23ca034c12f0306 0x1fc175833d1ede 0x1a400a855103a2 0x9340958b8d01ba)))) (q (q (q (w 0x8d4021406b801e 0x5403581850087 0x5141b8406b80d2 0x54021406b80d6) (w 0xa6a021c05d00d2 0x4ea039c12b028a 0x1bcc0cd82170912 0x373404c8071004a)) (q (w 0x3c021801300e6 0x10e02e806b03ae 0x75404c802f1201 0x10c0ba816f0256) (w 0x75c0348015001e 0x2cba021c05d00d6 0x10c0c28177005e 0x3c02e806900d6))) (q (q (w 0x92c0ba402f802a 0x16a021c025001e 0x94229844b0286 0x370c068890c80bb) (w 0x11a035c00f0256 0x11e06380cb0506 0x11a039c1730885 0x2cc2e68915097a)) (q (w 0x26403880730126 0x540eb812b00d6 0x2a4c37982c280d7 0x101c341864680eb) (w 0x3d2c03a84c905a6 0xd9c07480e71b6e 0x74c28481bb036e 0x371c068804711e6))))) (q (q (q (q (w 0x9400a800f03ae 0xbc02e806b039e 0x1d60218079089a 0x16a055c1711425) (w 0x6fc20386f30632 0x16e007802503ae 0x20fa03ac01100e9 0x2ce0eb88ef0156)) (q (w 0x2a740ea81a70e4d 0xc043e18c010102 0x16c00c84130786 0x8fc11e87ff0cb2) (w 0x23cc11a80bd0482 0x5400781d711fa 0x660e78025005e 0x2024323875b1311))) (q (q (w 0x371c068813901ce 0x104c0db83c90caa 0x2ac05085130af6 0x51400c817101ca) (w 0x12d416884bf0166 0x1e403a84d5097a 0x5400781d70892 0xbc02e806b039e)) (q (w 0x1bcc28940198086 0x9400b8191171e 0x2b445c7819080b7 0x34456881a880eb) (w 0x3c02d88fd11e6 0x1ac0e7802f002a 0x64021802f00ba 0x240402e805a8033)))) (q (q (q (w 0x10c00c8015039e 0x5945948c0080b7 0x39c32389dd13ca 0x6dc09c806706ce) (w 0x144c2bd80ab01ca 0x16c03c86f30126 0x540e7890102e2 0x25ec4b08025005e)) (q (w 0x6420983c3001e 0x1ca00ac1d70086 0x5409581410a12 0x75c012805d0032) (w 0x373200ac043005e 0xac00a800f0022 0xc046004011804a 0x440078696802b))) (q (q (w 0x4d42ad83c48033 0x660088019001e 0x4400c855b06f5 0x1bb42334019801e) (w 0x640078a850ac2 0x261a008c0250022 0xf1402b401993c2 0x1044020800f009a)) (q (w 0x23ac01e800f8022 0x1b62008c41111de 0x13b44fe402b8ce6 0x23417a83010196) (w 0x15840a180790056 0xbe49d8a011dce 0x125c0de841912a9 0xbc216894d103e)))))) (q (q (q (q (q (w 0x3b9c500893b0126 0x10440448db91fb2 0x3420983c3081a 0x4c40ea817702aa) (w 0x253a017c09b0406 0xec470d83c90c62 0x1fb454887410fe2 0x125c2cd858112aa)) (q (w 0x14ac216894d1792 0x250c4a2802d09fe 0x11b401e80230a9e 0xf0c208800f005e) (w 0x7540bb81550826 0x4404d82030262 0x17c1dd896a805f 0x13fc5e4859b12e2))) (q (q (w 0x1bcc23680930a9e 0x340078f0d0c4e 0x24e44b188ed0262 0xbc4ab896112be) (w 0x4c40ea815502ee 0x80c0cb80110136 0x104c1e1840d0822 0x129c7ce8e7e8023)) (q (w 0x1e426181b6805f 0x9e4350848f0322 0xd6c0da404185a2 0x1d40208079057e) (w 0x18b419382088083 0x40c7a582d1175e 0x10e00b80ff0202 0xa405881fb0d41)))) (q (q (q (w 0x14cc29a81b9036e 0x10c07b82f90082 0x63400b84110406 0x2512014c12f02e2) (w 0x116c4568961007a 0x197a020c00f0a9e 0x6444aa894d04a2 0x15741808d510f86)) (q (w 0x24e44a1894509be 0x1bcc12c802f1276 0x104289850b01d2 0xf0c2068411001e) (w 0x80c03480170826 0x4bc0c6808102e2 0x19e40c8402f8022 0x10e37980228083))) (q (q (w 0xa46db404d8a26 0x63401780a1009a 0x11a008c011025e 0x80422340298276) (w 0x80c01480130406 0x4ac0388099000e 0x1ca003c011039e 0x4610186010a62)) (q (w 0x3f5a009c00f1375 0x1f9a014c9bb0ac2 0x44c20583c30026 0x4e0148893129a) (w 0xa64a680590b09 0xa450280130ac9 0xa62f982608027 0x18b44dc85330105))))) (q (q (q (q (w 0x4c4ee402f80ee 0x13651789c4808f 0x15e114822705c5 0x228c02dc59d126d) (w 0x1be46fb89451272 0x16c45d405d8092 0x1bac55f896f13a6 0x484010405b8092)) (q (w 0x13845dd85da8043 0x225a02fc6f910b2 0x7b427080698a86 0x642035c12110b2) (w 0xc6c5aa8aef0aaa 0xe4434e887f10b2 0x3c344a9859d079e 0x21c456b8ad31ab6))) (q (q (w 0x3b2c4a94071816e 0x12c56b8ad312aa 0x2dc0e089171616 0x1cc038894280e7) (w 0x245c02d8259013e 0x2e52038c0b70382 0x8ac45a89dd0b3a 0x1d945a78a970b9e)) (q (w 0x245c0d687690f1e 0x32406d40738382 0x17cc033802d0052 0x250c1e1860b00e6) (w 0x2dc03883c3012e 0x9640e0891700b6 0x135422d8bd080b7 0x35bc18a8a0b15e2)))) (q (q (q (w 0x2a424b88c312da 0x1c60148fd715ae 0x3c0c1e883a515ad 0x3c34039cad312a6) (w 0x2dc12c805b00e2 0x16c0e0841480b7 0x258463f896880b7 0x704554805a80e3)) (q (w 0xc6c577405b9dee 0xd742ad81d10442 0x1d652d893f0066 0x21646ad84f505f9) (w 0x3f5c0428033092e 0x70403a8ad31e06 0x3f5a03ac1690006 0x3c3403a83c31efe))) (q (q (w 0x964001860b016e 0x317c166407580b6 0x13d42f685c717e6 0x3c2c881790d2e) (w 0x964001807503ae 0x16e77b805b0382 0x43409080670091 0x1b2423b880c80eb)) (q (w 0xa341e683cb160e 0x138c4738a270ed2 0x141c4398a51061a 0x6203bc91302d2) (w 0x16c78c4019854e 0x5a45e98ad680b7 0x2a4401a40819e1a 0x7dc3ef85051182)))))))) (q (q (q (q (q (w 0x400c5c085970122 0x47408c8a07092e 0x244c4a9808100ea 0x5a456b84df14ae) (w 0x5a45e940359e1a 0x2a444e4854e8103 0x386c34987f108b6 0x434033894d092e)) (q (w 0x137c01a86ed0102 0x3bdc56b8a5b1e1a 0x22ea01ac05b04b2 0xbcc09a83870ea2) (w 0x1d8c18887af1e06 0x20e4a989ab14b6 0x20c1378ac91131 0x1de0b4895300ee))) (q (q (w 0x168c53f82f31e05 0xf3c0b4891104fe 0x302c29080d6810b 0x7dc54887df1182) (w 0x43c08887af0532 0xe1c43f875114de 0x24fc0b4849705e6 0x23601988a311d2)) (q (w 0x2344aa86631855 0xcc42c88a3010a 0x311403b86ed127e 0x295c786849702d2) (w 0xd40018fd71dee 0xd612c860b00b6 0x2b4a02dc6610dfd 0x26ac00c4035806a)))) (q (q (q (w 0x16443758abf1dda 0x7ac0e08697001e 0x296a00cc03503ce 0x641594077801e) (w 0x6601a800f0b22 0xd61c4873907c9 0x4fa042c0ed14b5 0x17cc368850d125a)) (q (w 0x9642f98084811b 0x2dc4a940858032 0x1ff41b98c528133 0x55c1e78e1b17a6) (w 0x137c4a9896f1176 0x11b40d1854e8137 0x1d2c7a18803089a 0x27e1b888690f2a))) (q (q (w 0x28543f983d11a95 0x27c2ca85bd179e 0x278c4b78a5b0136 0x6404c8a0d140e) (w 0x2140e0846704b2 0x26e18881c68133 0x1204fc1b10e95 0x4740e540a18dda)) (q (w 0x2860508a5a8157 0x26600c82590132 0x2c61138a8f1215 0x296a059c2b11035) (w 0x2f605b80bb800a 0xc6c5aa8aef013d 0x264569409f882a 0x6412c80bc8133))))) (q (q (w 0x71c56480c0818b 0x55462288730106 0x1fc436819b092a 0x3c340508f19000a) (w 0x964059809914b6 0x2b4c06281c10032 0x1674422401980ee 0xeb44e3873280ef)) (q (w 0x9dc4f1408382d2 0x288474c4099941a 0x6600c8a008167 0x20d2062c66f0285) (w 0x31e4f288751e6e 0x2ebc57f82e90655 0xcb859e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,1058472921126355058),(2,120410952581174),(3,1008924524702572689),(5,76472675576862014193336434),(7,1761313),(8,66498705320962372656046219),(9,128655813328993),(10,37783101309038718284652591),(12,136352328269855),(13,8701401337294232373236341236031513),(14,12953460790),(15,58034269075629479643316253),(16,71032472413995957490016279),(17,942134),(18,442401),(19,124836680528061379620634655),(20,9335137998015349604466),(21,9335174026811630264434),(22,1058472920454586482),(23,616566985868020713807557140625),(24,37783101309053013345042446),(25,15100780598),(26,479138343840596636246881671159805177495577),(27,1080982120619196528),(28,9298276029017134923869),(29,139102248255676),(30,87415134281760),(31,9187564043224904753297),(32,9335137999113586016450),(33,115),(34,139104932995265),(35,128657894416490),(36,14362820694),(37,1135012671697158205),(38,8265123232001669980187),(39,9187564039927376658592),(40,76473745654670720167854194),(41,9298244509318241820877),(42,136904701403248),(43,166029410197518),(44,16173719607),(45,1058472917434515565),(46,67707889642707956455964703),(47,5313099190223109349398),(48,1013430325769355422),(49,32342123342433154566053905),(50,309519165923789312968807014432),(51,1058472920454709362),(52,3579060207449847029774),(53,5313099190223109349399),(54,9887873682463994781706),(55,27506087995559712257204246),(56,856725237610909689315068428314),(57,623996741465653851740063580192),(58,71032915135853724371771415),(59,29319808766378283138105373),(61,16711991521),(62,1121525515335147634),(63,1013431426891833538),(64,29319808793396580555415574),(65,4421711386238358975924283461820422),(66,9150643533478849101855),(67,2170458015767001518921044707213329),(68,15435522103),(69,1884385),(70,8671010166568230797426),(71,14508844018487257410486286),(73,121510666362994),(76,5030631860632397765816283058921486),(77,309504657042877322720369131542),(78,1013412181276549174),(79,344405803064018587364684185015099208220817),(80,136354139676786),(81,874060930156714315953031880764),(82,1121528813870391469),(83,1085491220019667089),(84,16644808922),(85,10551785325735635435527),(86,338956964390894412194845940815993603498098),(87,15101165762),(88,11142914320168420458531),(89,10588940040805330313248),(90,1139544860908740754),(91,136355616604215),(92,139104395567159),(93,136354139619382),(94,1117025213437395058),(95,66498631664601462463430801),(96,1013393482733314071),(97,1504242962169978911),(98,9187564046525453230274),(99,76170591758953642898456607),(100,76171477279255118398775410),(101,75264524642100070147481744),(105,9187564039925631549597),(109,4685796232327918636607165634232434),(112,15436562487),(117,41377089429394565404126862489820545049),(118,1017933926738903154),(119,1053962721878532243),(121,131955757547575),(122,117658348617751),(124,76473745654661922396938354),(125,41875550224953371713215537228148113440),(132,14361747489),(138,3579060207450853728281),(139,623995533130323776481479319666),(143,616566985868110797346587410584),(145,69823841890960828628459634),(146,29319661228462737555980310),(148,15503794342),(154,1013428126678753425),(155,16643448862),(158,34156139337708199907377169),(161,136903627735234),(167,41875550224943700084874300167228350496),(173,614052415218981403631745884192),(174,869298094524858422),(178,623997044324473749823011897524),(181,1080947480969355321),(182,309519165923766780676683456544),(190,1085496717980836020),(195,623989487689348250317785317398),(196,126459005591738),(200,116561924391106),(204,1017933926738837618),(205,990912328974418034),(208,37782510941182860168790047),(210,1139534415615557826),(212,118211191783577),(216,1139532216458084546),(222,76473745587108479151587442),(230,123709487775768),(237,1085491219483205826),(242,9187347846800874930321),(244,4169428075403664547854),(246,79168461332495),(247,264949393471234821048244518918),(248,1843315),(249,136904298823874),(251,1841990940500246534),(252,1288079523354763275),(255,9335174018015201607794),(259,1121528813870309552),(260,9187564043223227007144),(261,8671010166568364925042),(264,76473745654661923538010226),(266,15089589791725851959306),(269,9187473964635958821021),(270,1139544861982728386),(271,9335174021312327196817),(273,1121520566727778418),(278,1080983763846643793),(279,614090803558139176332473483398),(280,309514329630138465305336471566),(281,614091105937023891002551746674),(282,124804368777350),(283,111234457600773039487164461),(284,155186539809358292502740654338078587346978),(285,14905419600110310195234),(290,8671014676762310541426),(291,136902889455769),(298,255045873156951779398740230154),(300,2031731),(301,109412398870107955571154991),(302,10847144912192706764806),(303,911200342659676513356296888417),(305,1121525515469734002),(308,1013430325702025373),(309,8855491120847081283680),(310,5050891984292105296092227779297334),(315,66196436765371991681392654),(316,8892393609601316421777),(319,19647258430245742634549270),(322,247614305093047990154204168202),(325,1751918947952836614),(333,986406526230118514),(334,76473745442975696809074802),(336,309514329630138465305336471574),(338,1013430325701976209),(342,9187491979582814822545),(344,1139531115335729310),(349,98967590625448),(350,1044962122311016622),(352,5111783787106199814656589785342066),(353,8671010164365583343730),(354,72846340934458086419456145),(355,827020117424760866123944001550),(356,1058470170803470504),(357,1013431426891710658),(359,1121528813870252205),(360,1085484072456175761),(363,1085494517749325969),(365,8043744285425212391538),(368,8043645209524696244251),(370,8670956119523740680386),(371,42041886290876859221802490538449584326),(373,8302025741648572702865),(374,8892398125846535667906),(375,309514329630138468605683499040),(376,579423948580465078960045301874),(377,1139534413803233425),(385,2398346975799608074265),(386,76473745654661923537625202),(392,86745039536134485736423450),(396,9335173996571838972018),(399,76473745587108476802629746),(402,76473450376141908490027165),(406,309512515282083773737479692314),(407,1085495068377809090),(408,1139547609687883890),(410,11585118260682304167978),(411,1032479775902164654429017956383),(413,1121520015293784209),(415,14942272545964605792262),(416,102816350888050),(417,102266662445202),(418,15053106169082507141192),(421,1053962170175938590),(425,626472923665098192828168077426),(426,1058472919716872306),(434,72846451641947976074018930),(436,1139547606868705363),(437,15705333875),(439,66196436693305051794628622),(440,120410953375858),(443,15033172055),(444,2398346975798534291481),(451,136352327991353),(455,19647221496230696194383889),(457,9335174020762168082528),(465,8296297847301297351307029624668192),(469,623997044324496290913711562926),(475,8782530966035846037480816169443342),(476,9335156003616356540603),(478,76473745654661374050582642),(479,18136064199188913963876374),(481,1425454),(483,460559638407429735794497421344),(489,8302025743297840423057),(494,1040455772226838663),(495,14942313110800872046621),(496,9335038907827223019674),(498,15054128499942016950304),(499,309519165923789298674753200160),(501,1072086299564918101250582765585),(510,29319402852422124786892825),(525,11807033183448947097632),(534,1053944571010342955),(551,1121528812326477993),(567,8671014676764995158130),(572,61146921975065661993044060364001869858),(575,76171514199766513923891408),(579,1121530463406276722),(582,623992510225402346361575964719),(596,128656552321162),(597,1139547608681250930),(600,1139527816330846322),(632,12952453150),(633,1085494517279621265),(647,136905640812658),(649,118211661160562),(650,120410684416114),(657,32342160285446053338234894),(672,1139531116543623282),(702,27808651527870649867649038),(713,124258908258418),(720,34153888587224431340994577),(735,13087809566),(736,10551785333982039891993),(740,9335133493863415980146),(751,1008911880251637793),(761,129208120270962),(763,9187564043226314031272),(765,1139547610090717298),(776,1753174),(787,15436562490),(792,76473450461718548955234418),(803,1139547609016713330),(818,29319845736432572427624479),(821,9335174027361251942514),(824,4169256924873861890079),(826,1121528813870227632),(834,2398324453952106733582),(835,127558852821206),(836,1135039063399170220),(844,9335174030110903509197),(850,309519467786282299260091490318),(851,11585037196439035723823),(859,11584821020907001929754),(860,134155586912370),(861,134154512908402),(863,7158178972145177116786),(864,139104933027954),(870,136905641074802),(876,1139547610761887858),(877,9335174029561348718773),(878,1121528813870399702),(881,19647073926784454924427278),(893,15053083658781287170102),(895,1062978720179241074),(896,36574175444396339576037408),(900,9150593986731289845789),(904,544756488992145071750031548561),(911,1531950),(913,1139534964968824946),(919,1058473471284658290),(920,129203219914782),(924,15089887040847405711394),(926,34156139337718097458356256),(928,3547451),(931,3318029),(932,1288055334098952214),(936,11806208973589243486237),(940,237502095695904),(942,3416349),(943,1121520566459342962),(945,3383583),(949,9335174030106943537182),(950,3547423),(951,9187537021627811831922),(957,3186983),(960,3350823),(961,235852828254240),(963,1445708812069117983),(964,1589876773481603094),(967,3481903),(969,3547439),(974,176479200354336),(976,1121528814205984976),(980,1418702609883955260),(988,3547457),(989,1121520564580032626),(991,1504246260704862239),(993,32342123342433154566053902),(997,1139547610090455154),(999,10551803340134145040398),(1003,3481935),(1004,1585388572453380128),(1010,12802603372845937917984),(1020,3023201),(1033,1139547610761625714),(1036,9335151504415446753448),(1039,15705358563),(1041,1139547610493157490),(1042,1017928976990093426),(1049,26296350451642499535708185),(1052,86871082655759),(1054,4746638510285410799007433988112416),(1056,11585118278274758623261),(1061,1139547610694869106),(1064,9187537021625127215218),(1067,1634868793652772896),(1076,1053963273782337650),(1077,15436218384),(1078,990912328974811250),(1080,13087752306),(1086,1121523863517569138),(1092,1032495794575179479080858001434),(1106,1139547609687761010),(1110,508960088904695822),(1112,96718677764131256539545629),(1116,9187537018878160076914),(1135,1040418382992457758),(1147,1017931725836279922),(1150,981864992377716826),(1170,76171182131347190468673708),(1171,136905372786883),(1174,1058472916428152946),(1176,711652314142883979),(1177,14206428078128464511811598),(1178,9335137999114123043026),(1192,1044962122311319752),(1203,1288114707726852110),(1214,9298194926832661831741),(1227,34156139261156903793066016),(1240,8634062633022300176498),(1244,1121528813870096557),(1245,15705227370),(1249,16913186940),(1253,1878069771338743868),(1256,981868287690530839),(1260,100954161428872561898864694),(1271,1585335794821455904),(1272,4612167956919937654801),(1277,15705358442),(1278,16108011632),(1279,1504311682317803551),(1280,2031846),(1297,136904768463029),(1299,4169256927621567168529),(1300,10551947470165694996502),(1301,626472924513724994056789401772),(1306,3383599),(1307,1585320400517603359),(1308,130868618297737561342558240),(1309,34155733486820580227538966),(1317,11806425149669892284448),(1319,1884247),(1320,10551947470165694996494),(1321,86441775180659589822799886),(1325,2031830),(1327,563003284097728541),(1329,282280554095039643588122443794),(1330,6490925728341436600939762757861424),(1333,10551974489564368805902),(1334,14362927238),(1336,86865042857999),(1338,34154552733070276230897686),(1340,19647258394216945615552526),(1342,12952387614),(1343,136349642924089),(1345,3514721),(1346,1008911880251703329),(1352,3383643),(1355,3416379),(1357,37783101309053563839152154),(1368,14362869824),(1369,14362591262),(1371,1884374),(1373,3416445),(1381,16644292638),(1384,14430003350),(1385,16644571200),(1387,16644833376),(1391,111225787599529898595065903),(1392,3383631),(1394,3416411),(1402,19647110820264355939139598),(1411,3481969),(1413,1135030266030686301),(1417,777497073694557694128294322202),(1419,267427390867211971266286649376),(1421,9298167939323516395550),(1422,96718677547955176427749399),(1424,2730433400723600564246),(1426,4543735157975533664551676160458777),(1429,11142315338119445266446),(1447,3416427),(1450,1085494517279613073),(1461,120410617782426),(1472,2951812335760220307470),(1473,3579082717203525926944),(1474,1080950779504091151),(1476,2730433392477196206094),(1480,13024518314303406080032),(1483,2398346971401226027025),(1484,8670987639222433071242),(1486,139102986346675),(1489,1292566082363932698),(1491,11806479192865420607517),(1494,13356005721448725102666),(1495,1121528813870252208),(1501,157786428801056),(1503,9298244509318241714380),(1504,10551803340134145040406),(1506,12765709902292852490266),(1510,13577312604388260847663),(1511,1585329197751697440),(1513,3579028655864109285398),(1517,132505983795249),(1519,130306826453197),(1521,5050916748228279694518374927654944),(1522,8892195436922919960721),(1524,1080969470195408960),(1529,1135039612953878729),(1530,1080966171660525626),(1533,1562802403186180128),(1537,64475265903537215234865257122017591328),(1550,1058466323049701515),(1554,34156139337732941200875552),(1557,4612172457219889520669),(1558,37782879876034095910985742),(1560,37782916774041237999403034),(1561,5050916748228279694518374927663136),(1570,4169297444625050714129),(1571,981886976972283931),(1576,1878069771875614780),(1581,9298240006267967611082),(1584,116010960453811),(1589,1058472916629209118),(1590,544757697290793403921059741836),(1601,4612194984013112664081),(1605,10551929453568162258958),(1606,1121530463137374361),(1610,1085495067505336465),(1624,9298140884736309698590),(1628,9187564045975429071022),(1636,29319845686869884500394006),(1645,1441253589946695712),(1650,1139544862318362829),(1656,623965304708415998803279527983),(1658,11806479192865622130720),(1660,11806479192865622065184),(1672,9298244509318241714379),(1679,508966138500882464),(1694,2398328957001978265617),(1704,309514329630138468605683433504),(1707,1558304301117038618),(1709,16644276252),(1710,11806479192865420779552),(1711,114859759342597481028821024),(1712,117269494144196338226946082),(1718,122105197422654854925770786),(1719,98967590600758),(1728,119861130453138),(1731,1630361895557619754),(1732,3579082731498653696032),(1735,37783101309056312685330464),(1737,869298643206905910),(1745,10551947455322220896270),(1746,13356005721448725102634),(1747,5111761502066994175337067939487770),(1751,19647258443765338347929626),(1753,873796744135131270),(1756,15436873824),(1762,1040455772025503878),(1776,1139531115805270173),(1779,129207784546474),(1784,76171182131329593450250374),(1785,1585335794820972573),(1787,14631485530),(1788,126454440845342),(1789,15436333086),(1791,864777994169081871),(1792,117657944973335),(1793,8707921672960638042284),(1804,8855491084563197567006),(1805,193521630584864),(1806,123159598211216),(1813,1504261105521393678),(1821,13355929156955920621615),(1826,1121523315976298665),(1834,76473561092630749182853276),(1836,131947905556534),(1838,226505905635360),(1841,9298244509318241714317),(1844,124806650757288),(1851,990912328102273181),(1856,8855148803289835233310),(1861,225322920576877649162462814222),(1868,11806425149670160719904),(1869,11806208974138932191257),(1870,1771099121151472033814),(1872,2103176548773827706911),(1880,27808651491857247890653210),(1886,1058470171944280203),(1893,37783396411922745173442592),(1898,616566986052654815771297906832),(1902,9335174030110903369933),(1904,3948040130967558660110),(1907,1884275),(1915,16644784218),(1920,8855491099955487432747),(1921,16913465468),(1923,15771877406),(1925,136351924568119),(1926,16644522042),(1932,16644964464),(1933,15436283928),(1936,9150566947541339070491),(1948,1581102),(1952,9298212957725321977899),(1956,1058470170803527819),(1958,9298244509318174482601),(1960,1630359),(1971,34156102444244795526479898),(1983,2312459644815663473045342135779359),(1990,13614206068893428342816),(1994,1139531116342124698),(2000,1302574),(2001,7084401006901038776476),(2006,16913318012),(2009,13577312604388730609711),(2018,76171514199766513923932334),(2026,15436611648),(2027,16644915306),(2028,15436824666),(2038,1135044009724444696),(2039,1873559573903409184),(2047,12952264719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ebc16b831b0bed 0x12c5c1848c819b 0x5f41aa40cf9616 0x249c03e85f301a3) (w 0x4a4197800a81af 0x2ebc76e80cb0502 0x18bc4118927059e 0x87424480408017)) (q (w 0x249c360800b1c3a 0x2c2c02589ca8017 0xd8c53281bf0f62 0x143c511870d06fa) (w 0x113c06783c28083 0x1040b2820918da 0x398c23f82cf044a 0x1e843308baf05ea))) (q (q (w 0x2c06b8bbf08a6 0xe6438640418c5e 0x113c20a40cb8a1e 0x31c02080cb0412) (w 0x2c31781c1059e 0x27c44b440418032 0xbd467c885b12be 0x6443fe86750f72)) (q (w 0x20f45f980c7146e 0x2c02084d51c3a 0x10c06b89270382 0x2f945d740418032) (w 0x31e02080190382 0xb9c05a800914d9 0x288c05f40098c8e 0xc84193820900ba)))) (q (q (q (w 0x14ac00482c10c5e 0x1b342a985330a6e 0x35c02080c705a2 0x2600c89270086) (w 0x1063c98057076d 0x7b44a182311271 0xc2c21040b592aa 0x31e1bf8082817f)) (q (w 0x3cc2b080eb1129 0x37637c8048819f 0x2fd40b484df019d 0x372067ce59045a) (w 0xf241bc888d0ac2 0x37e02689450726 0x19241c1801b1029 0x6f433088810bde))) (q (q (w 0x258c049866b0ac2 0x257c24b893911da 0x6e49c896901ba 0xd344a387390df5) (w 0x9c41b98229056a 0x107c20e83b1075e 0x2f4c3fe87b90e82 0x24c19883c9146e)) (q (w 0x2762072c6fd0a7a 0x1be43f8854315c2 0x3940248a3717a6 0x3a6a00dc01b02d2) (w 0xcc444583c90f0e 0x250c6fb80930ac2 0x212c06f80cf0036 0x1f945e2401b8c16))))) (q (q (q (q (w 0x294c51484cb06e6 0x5a426f8a0f0622 0x33e72c822d17ea 0x300a05fc381017d) (w 0xa2c405823b046e 0x37e0b18d5f067e 0x3322055c0950155 0x2ac06f807100ea)) (q (w 0x2c1c55d81f9017e 0x1fcc3dc876d1522 0x178c3fe87f10fee 0x25c44b589390b36) (w 0x1c6305896311da 0x2a6c02480671299 0x4341e881a10b36 0x7040c38955129e))) (q (q (w 0xdcc15040bf82d2 0x44c7f640df85de 0x37c4e180df0102 0x33c37e8071017e) (w 0x144c2c940718036 0x379c15488fd1b66 0x19c016875f0322 0x2064c885f30ede)) (q (w 0x1db467a80ab018d 0x26c51b87fd0f72 0x198c4cb830b060e 0x19c41e18081139a) (w 0xf444e788fb0032 0x15844e8408192be 0x37dc4a180190102 0x6c067807113aa)))) (q (q (q (w 0x1c600c80090086 0x1344f2832d1289 0x6c0388961138a 0x2600c80090086) (w 0x50a00dc0c50d3d 0xb4400d402b8056 0x1c60048ee6809b 0x1a92026c31b0099)) (q (w 0x3f640448fad03da 0x21c42a983bd009a 0x70420a8627156e 0x13603880190012) (w 0xf442cd83371fdd 0x24c01589fd1f5a 0x3f643138871156e 0x2400c8071009a))) (q (q (w 0x125c2cd8664809b 0x6f431389fb1f5a 0x3f6455b881f0126 0x2400c804d00e2) (w 0x163a026c0091b72 0xac40ff407198b6 0x2265d181c88103 0x1a60348bbb0395)) (q (w 0x1b0c0aa87a9075d 0x164c35c858d0666 0x71414281248137 0x4ca055c09102c2) (w 0x3400b8ad10ac2 0x5e31a8190801b 0x2f7c436803f1da9 0x18bc0a18053082a)))))) (q (q (q (q (q (w 0x1574040837110e2 0x2f4a01fc0ed0be6 0x14e5b5811302aa 0x2fd42b081431102) (w 0x2fe002837110e2 0x22545b5815506f1 0x283c1e885610286 0x3160e0808106e2)) (q (w 0x15840a180531135 0x14e0e0808106e2 0x5543dc8b1d17a5 0x50c70d8b6b0ffa) (w 0xdc406284df00a6 0x704002803f017e 0x64021804d10e2 0x27c5aa8210807f))) (q (q (w 0x105443880510016 0x14e035805e80a3 0xc6c5aa846f0581 0x144029806b8c5e) (w 0x10c02681c1082a 0x14601f80490032 0xd4c451837d0ea1 0x97a029c5bd0b72)) (q (w 0xcc436c83c919b6 0x1fdc3dc8b0700a6 0x1fca029ce1b0ffa 0x45c5e786c318a2) (w 0x24b42c6409f8b2a 0x127445c40c5904a 0x14546f883dd0322 0x3af4046809f018a)))) (q (q (q (w 0x25541e8894f10e2 0x254204fce451272 0x347c1a2862308e6 0x2ac5e9811b03ee) (w 0x16942d4809b09fe 0x26ec3318d8f0b2a 0xf444748947013e 0x21c44a7805312aa)) (q (w 0xf0c04880951272 0x3964024806914e2 0xdf405140918382 0x386c3fe87b919ea) (w 0xf4404885f31376 0x21c44a7805312aa 0x12402886f91272 0x64021804d007e))) (q (q (w 0x1460028ab6807f 0x3c8462283d310e5 0x3c6477b84971356 0x24c05b8fd70dda) (w 0x14e52d82590006 0x2534048cf7f1e71 0x26e4a18939012b 0x182c12c800300a6)) (q (w 0xbc4622887280a7 0x16242f98155092a 0xdc4076807f0b1a 0x2dc0508a5b1e32) (w 0x704029825900c2 0x14e02982590176 0x1be403fc5590091 0x7c4001809b00a6))))) (q (q (q (q (w 0x16c389409b8c16 0x121c1df86c3051e 0x2c4c1ec85f30042 0x1d9455d8a9702ae) (w 0x228c0e08a710f9e 0x168443f40219272 0x21644a7842d01ea 0x87c022884b0ada)) (q (w 0x1be404e802112aa 0x1841e185590092 0x26c02981c10816 0xf5c041402183e2) (w 0xb1c1d986a7066a 0x89c1ba825704a6 0x1da44998a970fae 0x1d2404b82950eca))) (q (q (w 0x840238f3900b2 0x98c7a8861880a7 0x14e02980670be6 0x6f419888a51455) (w 0x166c7b3405b8d82 0x223444d889502d2 0x44c023856113a2 0x8402c805300ea)) (q (w 0x27ba029c09300b6 0x16c4b8895f0f12 0x18601089610126 0x18408985611101) (w 0x1cba029c0dd00a6 0x116c3478fd70c46 0x25c3df86611c56 0x102c1ff83c30e4e)))) (q (q (q (w 0x1c2458387d71ab6 0x71c66487690072 0xe656b84df1dee 0x281c24b8fff1701) (w 0x3c8426f803900ea 0x1bb40548ef71e32 0x14c0108ad7016e 0x25144f789548073)) (q (w 0x212c04a40539286 0x1d8c3f8860b00a6 0x14e49c89431452 0x36a030c60b0121) (w 0xb403380c90816 0x27fc6e240838be6 0xa42058e590786 0x4c01685f30106))) (q (q (w 0x1f5c0298a5b00c2 0x250c4a28a290ed2 0x19c04a40139272 0x24e44a1860b00a7) (w 0x25541ff829c80c3 0x17407a81a1073e 0x25140e080610092 0x43449c8943127e)) (q (w 0x17601080390026 0x43402e805314b5 0x250c010860b0026 0x1bcc009c0391272) (w 0x18bc64a88588073 0x14e26a8e5909c2 0x4e00980390045 0x16452d83710131))))))) (q (q (q (q (q (q (w 0xf0c04b80a11e1a 0x4c37980210816 0x223445688948073 0x2f7c2b0845b0756) (w 0xdc404081430a9e 0x1d409081130092 0x21c401081c1021a 0x4c20583c3012e)) (q (w 0x38ea02ec6f30072 0x1864b089e504d6 0x2fc78086b71655 0x5541d5806104ee) (w 0x17cc5b58bdf008e 0x3b404081430bde 0x2a5c5a7878f06e2 0x1be43b287690092))) (q (q (w 0x70404b805d0396 0x102c1e188710042 0xe637980390026 0xe405d805d8046) (w 0x29c403440618026 0x184029840b0786 0x251402e80050092 0x70401080130072)) (q (w 0x364c107815c8027 0x15a41654021873e 0x3c0844039855a 0x4c02ec02500a7) (w 0x622030cee70027 0x2460098083903e 0x841cb80ad1add 0x280410981e502ba)))) (q (q (q (w 0x4f461888590792 0x166c33180491b4e 0xa5400989550342 0x24fc1e18061008e) (w 0x2446238943128a 0x144c1a14021929e 0x280455b85fb0f96 0x4c40f80210b92)) (q (w 0x8600980e100c2 0x84048c00f156d 0x382010c40b0026 0xac7d640958026) (w 0x396453880930462 0x28044a1893f0382 0x25140308ab7000a 0x102c1e18021012a))) (q (q (w 0x8600980910026 0x4c40f8189188d 0x126412a4061812a 0xecc5e28b2b01c6) (w 0xf5454b8ae50f1e 0x2243b287690572 0x29c45288e8b0afa 0x1144a189550b36)) (q (w 0x251c0308a010312 0xf0c14a80951296 0x70440f80470816 0x2d2030c0210026) (w 0x154c00d84d505a2 0x14500801d008a 0x8404a8ee7127e 0x4c55b80610026))))) (q (q (q (q (w 0x24200ec0131b72 0xbb200ec01d0026 0x4c31340218c72 0x4c045401d803a) (w 0x57c6d34013803a 0x1034783401d9146 0x20455940618026 0x2052044c013026e)) (q (w 0x17bc6d280918f06 0x2244718ab301da 0x4c46e88c7052a 0x2acc049805a8113) (w 0x16e00980e1026e 0x238c658885704b5 0x237404488d100b6 0x4c463804711a6))) (q (q (w 0x29f4463806100b2 0x13c400986f3081a 0x31842fd40478026 0x102c7e2405b8f96) (w 0x4c09b406186d6 0x25611a822e8113 0x2e6204cc2d90829 0xb646e2409b85b2)) (q (w 0x27e16c85f6813b 0xf0a051c2d91c05 0xb647e240ab90a2 0x2d616283c2815b) (w 0x36a05bc2d91971 0xb6415e40bf85b2 0x31e10583c2818b 0xf0a064c2d90489)))) (q (q (q (w 0x14c023406b80d6 0x11c00984f0808f 0x33e5fd8d56808f 0x36e20680130e61) (w 0x20206ec5510c61 0x1f0c4688ab30de6 0x231c04488391d02 0x215427180db11b6)) (q (w 0x103479c801311ba 0x37e0448047043e 0x38e42a8c831e71 0xcec07140398072) (w 0x23441a58c2b113a 0x386446e88db0072 0x36c00988c711c6 0x1034044804701be))) (q (q (w 0x29443e82088073 0x1147a680610c5e 0x11c06d803901c2 0x13c400985bf0112) (w 0x7fc04940138026 0xf24198402b8056 0x3e8446340398b2a 0x1e9c54189ee808b)) (q (w 0x1860098098808f 0x1a82044c00710b9 0x8616882790042 0x4c0708085026d) (w 0x19c16180be810b 0x1a1a052c5f3005a 0x166c5f140bf8c6e 0x37e330847881b7)))))) (q (q (q (q (q (w 0x4c4ab803f12c1 0x25e40638ab081c7 0x25ec4c48be90542 0x39e37c861081cb) (w 0x2407086f3018e 0x214425801301ca 0x191446f80e300ea 0x25e2004c0e10de6)) (q (w 0x2fa41508ab101da 0x31e009897b1312 0x31c01f867113bd 0x237c03a80e30012) (w 0x21442586450026 0x2607086f30be6 0x29407340759f42 0x384379800900ea))) (q (q (w 0x1d62ac80e68013 0x28a004c0850012 0x14c00440a38d12 0x128c0c280708013) (w 0x32412180a280e3 0x26c24e81910c6a 0x17cc425808d00e2 0x1f4068407190e2)) (q (w 0x1bcc2f988710012 0x1b6a004c0e1010a 0x243e5805b06b6 0x38c31340858de6) (w 0x26e0bb819a811b 0x18442ac808d0089 0x1b62051c6f91e1a 0x1edc3308a830fb2)))) (q (q (q (w 0x3092063ce990e7a 0xcc440985950cc2 0x3c2c063c0c70792 0x25ac00989570de6) (w 0x257a068c9610146 0x26c4af40e3878e 0x309402585950b36 0x231c37c86110e7a)) (q (w 0x3444b88663011a 0x244b486f312c2 0x28c4b5801312ae 0x1bb403a896e811b) (w 0x4da046c053011a 0x220a04dc0130032 0x2fa42b080a387fa 0x25ec558808105c2))) (q (q (w 0x26c3798fa10026 0x396009803e81a3 0x1be430880810099 0x1bcc7d0801301a2) (w 0xf2458b40d18136 0x21e419886610706 0x1584049866b0696 0x232446d8ab30102)) (q (w 0x3e842f7801301a2 0x26c3798009010a 0x70404c408180a6 0x2372042c0810026) (w 0x26646488d3018e 0x2340098085007a 0x14c040809b0de6 0x5600a89e48103))))) (q (q (q (q (w 0x66c2b081550145 0x21600989750436 0x25e4170859b019d 0x23245f480fb010a) (w 0x26c3798fa11562 0x2044c480091302 0x2ac2051c01312f6 0x4c05180cf801e)) (q (w 0x21411889788147 0x7045f48dff01f6 0x26244bd80a31562 0x23400480810136) (w 0x3ea042c0130de6 0x23245f48c830112 0x260c0468ab1010a 0x2044c480091302))) (q (q (w 0x33c051801312f6 0xfc47140858026 0x39404240898026 0x2445d640a381c2) (w 0x3b443685ef092a 0x237c6c785951636 0x1bcc04483d10146 0x3e8407080850102)) (q (w 0x22637c8611011a 0x3e84044803f11b9 0x226042801301c2 0x22345b581551649) (w 0x1341b885610286 0xddc3088fa111a6 0x4c044899513ca 0x26c040808d0de6)))) (q (q (q (w 0x28e43ac4089810a 0xc0400480811e82 0x33e2048c089010a 0x23418080910f3a) (w 0x2372048c089010a 0x38404880e5007a 0x277201ec085011a 0x22401e89df002a)) (q (w 0x214040808d0012 0x3e84565401580a6 0x26a01ec0130032 0x5600a807580ea) (w 0x4c4ab803f118d 0xd4a040cfa112c2 0xd6c5ce84ab0286 0x10c3e5805b06b2))) (q (q (w 0x256c04d8009103e 0x50c08f405b8102 0x31433c827b048e 0x18bc30d80b7013e) (w 0x2160ff83bc8103 0x2041b586f90c22 0x244ad805b01c2 0x5402c809b002a)) (q (w 0x1a2c02a808480b7 0x15434c81f28113 0x54345805b01c2 0x339202dc0530136) (w 0x34a046c44d065e 0x3e842ef4091840a 0x1644ab406b80d6 0x11204fc0150026)))))))) (q (q (q (q (q (q (q (w 0x4c02c8961007e 0x11604f801501c2 0x1bcc022800f00d5 0x54070805b0026) (w 0x48c071400f8136 0xbd446385610286 0x25c44b08207007e 0x4c37c80590c22)) (q (w 0xdac04f868b00aa 0x16c00a800f015a 0x14c004809b01c2 0x16ac5f1400980ea) (w 0x4c00c88c4801f 0xfc02840158012 0x24ec4628945009a 0x6602180090026))) (q (q (w 0x2401140459f42 0x354406389548047 0x1418089431402 0x4c49d89391cb2) (w 0x2adc02280230012 0x24009893a80a7 0x16672c815a80ab 0x16e02280550012)) (q (w 0x35444a680711285 0x3964063895507ce 0x8c00c80091272 0x11402a830100a6) (w 0x2514004894f00b6 0x11604580198012 0x250c216815f1b5d 0x228c00280a5079e)))) (q (q (q (w 0xcc12c8a5b0602 0x24009893b1272 0x5401e80450032 0x7ca01ec009129e) (w 0xc03e82c9093a 0x67a029c5f30156 0x298c06a819d00da 0x2a5c11d83af0e8e)) (q (w 0x1d941c683890eba 0x2f0413f82930532 0x124700887f1066 0x251c4748005054a) (w 0x55c009893b079e 0x216449c80331146 0xd6c1b4405b8012 0x694255806f1caa))) (q (q (w 0xbcc2b480af1c02 0x12400f89550d82 0x16c4a184970ab2 0x21640118053129a) (w 0x228c1e78157144e 0x24ec49c8033118a 0x6401e80090026 0x2cc3e7401f808a)) (q (w 0x231453888a3079e 0x4c49d89390066 0xcc402540538012 0x12c0d280130792) (w 0x14c00f404b8026 0x244a7401f8032 0x1bc403f401f803e 0xbaa029c019007a))))) (q (q (q (q (w 0x16e2b185690596 0x6940a7801d1285 0x15a4175804b0b2a 0x3e8402d80030ac6) (w 0x11400480130676 0x14c00f8019007a 0x1c42168b96803b 0x24009893b10b2)) (q (w 0x12c0228fa1003a 0x14c00f82690ad2 0xe3a01ec019007a 0xcc42c88a3085a) (w 0x24009893b1272 0xc035cfa10097 0x64029801d007a 0x2449f801f008a))) (q (q (w 0x6400480248033 0x13402180508033 0x156402a80090026 0x244628ab7002a) (w 0x4c01f8944803b 0x7e00e80550012 0x4c05a80330441 0x13c2b6862f0012)) (q (w 0x76c0f987a10986 0x18400a80190ac6 0xea00ac01d003e 0x763b582cf1372) (w 0x9400480151189 0x7e7d080158012 0x216427082ff00c5 0x125c03b88a3000e)))) (q (q (q (w 0xa47d0894d085a 0x2f452d894300e6 0x4c49d8939128a 0x280401180150012) (w 0x2f400c40298032 0x29c035403b8046 0x6401d80030152 0xa45008023002a)) (q (w 0x2ada014c009004a 0x24002803b86ca 0x4201ec0190046 0x2c67284a9060a) (w 0x1b046f085bd1f2a 0x8c01480190026 0x3442005c01502ee 0x21a42c7885905a2))) (q (q (w 0x2f8c1e88595172e 0x2adc317800b12aa 0x5dc7d0803d085a 0xa400c8015000a) (w 0x24e4009893b0046 0x2e0048945004a 0x64042800719e1 0x24ec0148023002a)) (q (w 0x250c4a289390026 0x1e00f80090016 0x8c00c80d7156d 0xe42f040118052) (w 0x20543dc8a83083a 0x17bc1be8d87102e 0x36c4aa80811046 0x25342168ab70c5e)))))) (q (q (q (q (q (w 0x250c00f80070022 0xa401180190016 0x9449c80131276 0x8e2003c009128a) (w 0x3e8c1be833117b6 0xf3c47480f91046 0x24e4009893b1146 0x540118fa10012)) (q (w 0x2e00c80290c5e 0x1bd4005800f12a9 0xf4024894d0106 0x8c0148019000a) (w 0x9449c80131276 0x2400388a3128a 0xbd426a801a8017 0x1ec43f98cf90bc6))) (q (q (w 0x11c42083331112 0x35c55b808512aa 0xf3c01180290032 0x167401280131276) (w 0x2c4a1815f128a 0x2400388a31272 0x1dc2168fa0801f 0x250c007894d092e)) (q (w 0x251400388a30016 0x24e4009893b002a 0xec02540078012 0x8c002805b1f42) (w 0xa400a8007004a 0x1ea005c0090032 0xa400380230006 0x1654758400f8016)))) (q (q (q (w 0x7c025842d014e 0x57c007894d092e 0x228c1e7800b1286 0x24e401280070122) (w 0x6400480131276 0x17ea003c029002a 0x24fc003400b9b02 0x261d380078012)) (q (w 0x1a007c409000d 0xa8c003401187de 0x5615580068027 0x1a00cc6bf000d) (w 0xfd4003401b8302 0x8e38f8006803f 0x1a012c411000d 0xed400340298782))) (q (q (w 0xee1a080068073 0x1a01ec3f3000d 0x3074003403f8f76 0x11e0048086808b) (w 0x1a024ce77000d 0x3bc003404b9e92 0x60048000809b 0x1a004c3b9000d)) (q (w 0x23dc003404f9032 0x1e01b800680a3 0x228c4aa83e3083d 0x216201bc93b0066) (w 0x166c72e405393e2 0x250c61688a280ab 0x270c0008df680b7 0x2c447840018c22))))) (q (q (q (q (w 0x7bc17140618452 0xe2c1ed841c80c7 0x4600886da80d7 0xbdc17d80350745) (w 0x1ebc3f8806d87ca 0x97414b82e280df 0x1c60888781042a 0x35843bd825d00c5)) (q (w 0xe246ae406385f6 0xf943fe87b900c6 0x36408882fb00e2 0x1bc3b181c90e92) (w 0x18e0378a35012e 0x125c0618ae100a9 0x17fc7d989ec80ab 0xf8c0b640718bfa))) (q (q (w 0x20405640738b56 0xac55b40758046 0x272015c0431096 0x10c01185f308d2) (w 0x19c028813280ef 0x10c500807b8be6 0xb4500407d8056 0x296c021802b00fa)) (q (w 0xb403d402b8056 0x220c5f4811480f7 0x3d453a407d92f6 0x2bd43b1806e80ff) (w 0x242c507894f1916 0x2e144ef889513da 0x1fe07a861100fe 0xd4458380df0dfd)))) (q (q (q (w 0x1da4113828f056e 0x1d2474e808f14f2 0xc043058043012e 0x1f403f816b0046) (w 0x1844635802b0046 0x2a14021807b01ea 0x1ec2f986fd0dba 0x10c03d8a5b0086)) (q (w 0x22e431a82e480fb 0x88c03fc0bf0192 0x10c00185f30046 0x10c03d807d14b6) (w 0x9e01383e480f7 0x1ebc1808fad1b72 0x37ec52587b71506 0x28d4583806100e2))) (q (q (w 0x3f5452587af0f6a 0x2a14011807b0056 0x7a2030c043000e 0x3a846dc894b1cb2) (w 0x10c0038301012e 0xe0c46240718046 0x3f54038807d90f2 0x186542807b00c2)) (q (w 0x251443f806d12a9 0x279c037406d928e 0x1bdc7d68db91e36 0x1ebc3f8805700da) (w 0x1d243b487630f1e 0x216202bc09715ea 0x8c17a82ff0042 0x1ebc3fe80268043))))))) (q (q (q (q (q (q (w 0x251c01084210082 0x3c6c2a9811311d2 0x15c5008fad1b72 0x9e7838023012e) (w 0x1b62cd87fd0bc1 0x140108fd90082 0x36e478d8383128e 0x10c01180971f5a)) (q (w 0x29fc2a9807d14fe 0x3f545428061004e 0x1ec55b802b00f6 0xcc5d388a28043) (w 0x22c010402792aa 0x2fa42f2402180f6 0x1fc40218ad3010a 0x24ec46485c10ec6))) (q (q (w 0x25ec55880231106 0x21b44bc402b950a 0x18bc23f8d1113de 0x2ac42f284d517d2) (w 0x10c015898915a6 0x1d8c3f8802112f6 0x220c49d88c90b82 0xae7ea8a850046)) (q (w 0x31c44686851289 0x10c04280070602 0xc7a030c023012e 0x39643804071809e) (w 0x19c402c8ad680f7 0x10c003802300c2 0x13cc0d8893480b3 0x138417a869f10e6)))) (q (q (q (w 0x22641b7868509aa 0x25c00280a106e2 0x1f60118043010a 0x356c00f84b10c61) (w 0x25c03e8ef71dc2 0x1640428ad71fae 0x13a02cc0430046 0xb5c06685e10b2a)) (q (w 0x1d8c26a8e590fe2 0x25140e5805f00d2 0x296c37c86c114e2 0x10c02c861101ea) (w 0xac54280230042 0x39640188942809f 0x25344aa8945000a 0x10c00383010ce2))) (q (q (w 0x1b8a018c023012e 0x1b44a14059812e 0x25544a280050082 0x81c17a8059128e) (w 0x10601180970086 0x244c037876314d5 0x1bb402c89f51132 0x2e444f7405f812e)) (q (w 0x21fc00280631286 0x3c0c02f88e9128e 0x1041c38ad71fae 0x182c01180430062) (w 0x26c402689308063 0x8401840418536 0xc6027802b150a 0x1fc41c682910069))))) (q (q (q (q (w 0x18c3b18af5011e 0x29c443f89450396 0x26ec37c88e9128e 0xc430880f51386) (w 0x8c010860b009e 0x2802018c02b150a 0xc40158a8500c2 0xe0c0898056806b)) (q (w 0x184c0378e9c809b 0x13e3a48b210ec6 0x116c2a784ff1b11 0x125c027810d00aa) (w 0x144a58fd90b36 0x3c6c02688e9128e 0x8c4fd8fad1b72 0x2a1401080350086))) (q (q (w 0xc455b80310056 0x8c04280988063 0x3e345e640358086 0x10c0118e19000e) (w 0x6c52f889c809b 0x27bc46840418082 0x10843db8a830082 0x238c026820705ea)) (q (w 0x2b2c37b88d9006a 0x234c54280210086 0x21e401588c50706 0xae0188ab30062) (w 0xac018c55915a5 0x21406e8a00806b 0xc0c33883c9000e 0x35b2020c0430046)))) (q (q (q (w 0xf7c4a9841b00d6 0x1d8c23a85590f5e 0x368c5c08b890a46 0x250c451849702b2) (w 0x251c4a680050066 0x10c04b804111d2 0x73401080350046 0x4d46ad40358056)) (q (w 0x106781887307c6 0x81c435813512f9 0x34f400382f50082 0x19c437b80590606) (w 0x8c06083830dda 0xcc02d40078086 0x1c4a68955000a 0xc40218023012e))) (q (q (w 0xac01081cd006a 0x253c1e48e98800f 0x2bc2e186990662 0x9b2010c0430046) (w 0xdc458837d05ea 0x1ebc01089c3004e 0xcc0e588a30ec6 0x2ac452d86f914e2)) (q (w 0x1c30880f5149e 0x1e02e802b0046 0x1c56585591565 0x11ba003c0250056) (w 0x249415d844d0c6e 0x4e2f9803f0026 0x8656f87f9146d 0x1584003c00f000d)))))) (q (q (q (q (q (w 0x8c111807f004f 0x62015c0430be6 0xdc40cc802d008a 0x6652d80430be6) (w 0x9c55b402b8056 0x2802019c02b0063 0x322015c0330056 0x4c05f8de7002e)) (q (w 0x121c36680270046 0xac021884b0be6 0x5e2b08ab68027 0x379a009c0130061) (w 0x1dc04a8191002a 0x17cc01680510e46 0x125459040158086 0x28ea019c04b08b6))) (q (q (w 0x540868f030b36 0x2b5c78c8ef700ce 0x10c0118c6b14b6 0x4c50080130056) (w 0xc402180d68027 0xcc11940158026 0xb4028810d013a 0x4c0118a5b00ce)) (q (w 0x280402185f3002a 0x1a009cf07002a 0xae00980158ada 0xac50040198032) (w 0xc50040198032 0xac00980430032 0x16e4038400380ba 0x443608247191a)))) (q (q (q (w 0x91a009c0070086 0x1c02186c1011a 0x66a015c62f0033 0xb600d80430436) (w 0x434090829b0c21 0xce01380e68063 0x4c4aa8e590041 0x4e011894d129e)) (q (w 0x862d583e31865 0x83401783271cd1 0x18bc06580750582 0x122017c0070086) (w 0x28dc2ca84d51a22 0x21641f587fd0bc2 0x255401088a3005e 0x23a4009862f0056))) (q (q (w 0x2adc011893b128e 0x10c0198945000a 0x130c12340058006 0xc64452803d1026) (w 0x1c00886c1191a 0x9c00040118086 0xc00880050003 0x2e464682da8023)) (q (w 0x18bc06586c10112 0x4400080070086 0x15840054011800a 0x1c02187cb0076) (w 0xc008881f0002 0x10c0634001800a 0x2552005c023129e 0x24ec4a7800b00ca))))) (q (q (q (q (w 0x8c001894d1286 0x228c01780528017 0x18bc00c89550042 0x25344a1893b0016) (w 0x44a280170006 0x8a000c007000a 0x1600080430132 0x22740168cb11849)) (q (w 0x238c70c80731566 0x232401188dd000a 0xc00088db11a6 0x2e0168ab2800b) (w 0x2c4688cb1008d 0x8444e802f10aa 0x22fc002801d11c6 0x446d88d31192))) (q (q (w 0x44628df90006 0x163388f188003 0x14005c00115a5 0x253a002c0230002) (w 0x24ec4a2895300f6 0x160118001000a 0xa401c83e10c61 0x2431840118086)) (q (w 0xdc400885410d76 0x140008a5b0086 0x155427983248013 0xbfc45d8873003e) (w 0x25c02c8ee105ea 0x2b5c7eb8ef70dda 0x400180070046 0x296c004800b000a)))) (q (q (q (w 0x1554318400b8002 0x29c477088a3003e 0x253402180070046 0x2452d89430006) (w 0x14000800b128a 0x2e4b380308013 0x1fc40cd85950bc1 0x37cc6ad40118ec6)) (q (w 0x1d8c3f880110036 0x2c3a440119e06 0x8c56b80970022 0x296c02180010012) (w 0x402180bb0002 0xb4438881a88017 0x22ec43981550aaa 0x3b844f8852305ea))) (q (q (w 0x1c011809700b2 0x3bdc781859b0dda 0x24c5698ad71fae 0x2c00280430002) (w 0x452d80030012 0x6ec03c81a8800b 0x148c42c8155041a 0x1c0118a7113e2)) (q (w 0x250c02180930b36 0xf241f188a314b6 0x25544a1859b1d96 0x24ec4a2894d12a6) (w 0xc004800b000a 0x2b2c0008a010002 0x1a000c05d0002 0x400a8a5b0ab6))))))))) (w 0x26aa000c00f004a 0x1be44c6800d0dda 0x94000893f0002 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h39 h59 h91 h95 h108
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575404 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z804,Z4156,Z804,Z804⟩,Z1545,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z300,Z3924,Z300,Z300⟩,(R u82 Z1007 82),(R u98 Z1826 98),Z2800⟩,⟨⟨Z491,Z4000,Z491,Z491⟩,Z1191,Z2076,(R u59 Z3080 59)⟩,⟨⟨Z654,Z4074,Z654,Z654⟩,Z1399,(R (R Z2302 u47 47) u61 61),Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R u1 Z99 1),(R u1 Z99 1)⟩,Z824,(R (R Z1631 u31 31) u64 64),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z349 u103 103),Z3943,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1053,Z1888,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z531,Z4020,Z531,Z531⟩,Z1224,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z695,Z4095,Z695,Z695⟩,Z1440,Z2338,Z3589⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,(R u82 Z903 82),(R u98 (R u65 Z1695 65) 98),Z2697⟩,⟨⟨Z397,Z3962,Z397,Z397⟩,(R u18 Z1095 18),(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z593,(R Z4039 u91 91),Z593,Z593⟩,Z1280,(R u59 Z2186 59),Z3339⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,(R u95 Z1485 95),Z2368,Z3639⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3905,(R u65 Z233 65),(R u65 Z233 65)⟩,Z953,(R u39 Z1763 39),Z2753⟩,⟨⟨(R u1 Z424 1),Z3979,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1154 u31 31) u55 55),(R u39 Z2020 39),Z3015⟩,⟨⟨Z630,Z4056,Z630,Z630⟩,(R u82 Z1325 82),(R u108 Z2259 108),Z3458⟩,⟨⟨Z782,Z4138,Z782,Z782⟩,Z1515,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4161,Z810,Z810⟩,(R u127 (R u95 Z1583 95) 127),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z308,Z3929,Z308,Z308⟩,(R u82 Z1011 82),(R u108 (R u98 Z1836 98) 108),Z2805⟩,⟨⟨(R Z509 u66 66),Z4008,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1199,Z2093,(R u108 Z3113 108)⟩,⟨⟨Z663,Z4078,Z663,Z663⟩,Z1406,(R (R Z2323 u111 111) u125 125),Z3536⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z836 1) 18),(R u95 Z1637 95),Z2664⟩,⟨⟨Z372,Z3948,Z372,Z372⟩,Z1065,(R Z1901 u103 103),(R u59 Z2915 59)⟩,⟨⟨Z543,Z4025,Z543,Z543⟩,Z1228,(R u34 Z2137 34),(R Z3228 u125 125)⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,Z1453,Z2343,Z3596⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z910 82),(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z402,Z3966,Z402,Z402⟩,(R u82 Z1109 82),Z1955,Z2978⟩,⟨⟨Z605,(R Z4043 u91 91),Z605,Z605⟩,(R Z1287 u91 91),(R u108 Z2200 108),Z3395⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4126,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1500,Z2374,Z3649⟩⟩,⟨⟨⟨Z244,Z3911,Z244,Z244⟩,Z970,Z1780,Z2778⟩,⟨⟨(R u65 Z441 65),(R Z3983 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1160 95),Z2051,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z634,Z4060,Z634,Z634⟩,(R u82 Z1332 82),(R u108 Z2266 108),Z3464⟩,⟨⟨Z786,Z4142,Z786,Z786⟩,Z1529,(R u108 Z2474 108),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z816,Z4165,Z816,Z816⟩,(R u127 (R u95 Z1595 95) 127),(R u59 Z2608 59)⟩,⟨⟨(R u39 Z315 39),Z3934,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1027,(R u108 (R u98 Z1840 98) 108),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z517,Z4012,Z517,Z517⟩,Z1212,Z2103,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z668,Z4084,Z668,Z668⟩,Z1413,(R Z2327 u125 125),Z3542⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z862 65) 82),Z1659,Z2679⟩,⟨⟨Z382,Z3953,Z382,Z382⟩,Z1075,(R u34 Z1923 34),(R u59 Z2928 59)⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,Z1234,(R u98 Z2152 98),Z3321⟩,⟨⟨Z716,Z4114,Z716,Z716⟩,(R (R Z1471 u31 31) u61 61),Z2358,Z3615⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3895,(R u1 Z207 1),(R u1 Z207 1)⟩,Z917,(R u98 Z1737 98),Z2732⟩,⟨⟨Z406,Z3971,Z406,Z406⟩,(R u82 Z1119 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2995⟩,⟨⟨(R u108 Z611 108),(R Z4047 u91 91),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u18 Z1299 18),(R u108 Z2250 108),Z3432⟩,⟨⟨(R u95 Z762 95),Z4130,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1504,Z2378,Z3670⟩⟩,⟨⟨⟨Z275,Z3915,Z275,Z275⟩,(R u18 Z981 18),(R Z1795 u103 103),Z2783⟩,⟨⟨(R u65 Z449 65),Z3987,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1172 95),Z2055,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z645,Z4064,Z645,Z645⟩,(R u59 Z1350 59),(R u108 Z2270 108),Z3489⟩,⟨⟨Z790,Z4147,Z790,Z790⟩,Z1534,Z2512,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3810,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z820,Z1620,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z328,Z3938,Z328,Z328⟩,Z1043,Z1872,Z2904⟩,⟨⟨Z524,Z4016,Z524,Z524⟩,Z1217,Z2112,Z3220⟩,⟨⟨Z677,Z4091,Z677,Z677⟩,Z1436,Z2331,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3857,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z891 18),(R u34 (R u1 Z1669 1) 34),Z2690⟩,⟨⟨Z389,Z3958,Z389,Z389⟩,(R u18 Z1087 18),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z568,(R Z4034 u91 91),Z568,Z568⟩,Z1248,(R u98 Z2160 98),Z3328⟩,⟨⟨Z720,Z4118,Z720,Z720⟩,(R u95 Z1476 95),Z2363,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3901 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,Z935,(R u98 (R Z1745 u66 66) 98),(R Z2749 u119 119)⟩,⟨⟨(R u1 Z417 1),Z3975,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,(R u39 Z2016 39),Z3003⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,(R u82 Z1316 82),(R u108 Z2255 108),Z3445⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,Z1510,Z2435,Z3686⟩⟩,⟨⟨⟨Z288,Z3919,Z288,Z288⟩,(R u82 Z997 82),(R u34 Z1811 34),Z2793⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,Z1186,(R Z2059 u103 103),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z650,Z4069,Z650,Z650⟩,(R u59 Z1361 59),Z2281,Z3496⟩,⟨⟨Z794,Z4152,Z794,Z794⟩,Z1539,Z2539,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z805,Z4157,Z805,Z805⟩,Z1546,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z302,Z3925,Z302,Z302⟩,(R u82 Z1008 82),(R u108 (R u98 Z1827 98) 108),Z2801⟩,⟨⟨Z492,Z4004,Z492,Z492⟩,Z1192,Z2083,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z657,Z4075,Z657,Z657⟩,Z1400,Z2307,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R u1 Z100 1),(R u1 Z100 1)⟩,Z826,(R u95 Z1633 95),Z2647⟩,⟨⟨(R Z352 u103 103),(R Z3944 u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1058,Z1898,(R Z2911 u128 128)⟩,⟨⟨Z536,Z4021,Z536,Z536⟩,Z1225,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z701,Z4096,Z701,Z701⟩,(R Z1441 u91 91),Z2339,Z3591⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,(R u82 Z906 82),(R u34 Z1720 34),Z2699⟩,⟨⟨Z399,Z3963,Z399,Z399⟩,(R u82 Z1103 82),(R u98 Z1948 98),Z2965⟩,⟨⟨(R u108 Z595 108),(R Z4040 u91 91),(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z1282 u91 91),(R u59 Z2190 59),Z3341⟩,⟨⟨Z726,Z4123,Z726,Z726⟩,(R u95 Z1487 95),Z2369,Z3641⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3907,(R u65 Z237 65),(R u65 Z237 65)⟩,Z962,(R u39 Z1764 39),Z2755⟩,⟨⟨(R u1 Z426 1),Z3980,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1155 u31 31) u55 55),(R u39 Z2021 39),Z3016⟩,⟨⟨Z631,Z4057,Z631,Z631⟩,(R u82 Z1328 82),(R u108 Z2261 108),Z3460⟩,⟨⟨Z783,Z4139,Z783,Z783⟩,Z1516,(R (R Z2459 u47 47) u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,Z4162,Z812,Z812⟩,(R u127 (R u95 Z1588 95) 127),Z2594⟩,⟨⟨(R u39 Z309 39),Z3930,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1012 82),(R u98 Z1837 98),Z2859⟩,⟨⟨(R Z510 u66 66),Z4009,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1200,Z2094,(R u108 Z3117 108)⟩,⟨⟨Z664,Z4081,Z664,Z664⟩,Z1407,(R Z2324 u111 111),Z3538⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z838 1) 18),(R u95 Z1640 95),Z2665⟩,⟨⟨Z377,Z3950,Z377,Z377⟩,Z1069,(R Z1904 u103 103),(R u59 Z2916 59)⟩,⟨⟨Z545,Z4027,Z545,Z545⟩,Z1229,(R u108 (R u98 Z2145 98) 108),Z3317⟩,⟨⟨Z707,Z4100,Z707,Z707⟩,Z1455,Z2345,Z3602⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z912 82),(R u98 Z1732 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z403,Z3967,Z403,Z403⟩,(R u82 Z1113 82),(R u39 Z1962 39),Z2989⟩,⟨⟨(R u108 Z606 108),(R Z4044 u91 91),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1288,(R u108 Z2205 108),Z3397⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4127,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1501,Z2375,Z3651⟩⟩,⟨⟨⟨Z247,Z3912,Z247,Z247⟩,(R u18 Z971 18),Z1781,Z2779⟩,⟨⟨(R u65 Z443 65),(R Z3984 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1161,Z2052,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z637,Z4061,Z637,Z637⟩,(R u82 Z1334 82),(R u108 Z2267 108),Z3465⟩,⟨⟨Z787,Z4144,Z787,Z787⟩,Z1530,(R u108 Z2479 108),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z817,Z4166,Z817,Z817⟩,(R u127 (R u95 Z1599 95) 127),(R u59 Z2614 59)⟩,⟨⟨Z317,Z3935,Z317,Z317⟩,Z1032,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z518,Z4013,Z518,Z518⟩,Z1214,Z2106,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z669,Z4085,Z669,Z669⟩,Z1418,(R (R Z2328 u111 111) u125 125),Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),Z2680⟩,⟨⟨Z383,Z3955,Z383,Z383⟩,Z1076,(R u34 Z1924 34),Z2946⟩,⟨⟨(R Z559 u91 91),Z4031,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1235,(R u108 (R u98 Z2154 98) 108),Z3323⟩,⟨⟨Z717,Z4115,Z717,Z717⟩,(R (R Z1473 u31 31) u61 61),Z2359,Z3616⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3896,(R u1 Z211 1),(R u1 Z211 1)⟩,Z922,(R u98 Z1739 98),Z2736⟩,⟨⟨(R u1 Z411 1),Z3972,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1120 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2997⟩,⟨⟨Z612,(R Z4048 u91 91),Z612,Z612⟩,(R u18 Z1302 18),(R u108 Z2252 108),Z3434⟩,⟨⟨(R u95 Z764 95),Z4131,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1506,Z2379,Z3680⟩⟩,⟨⟨⟨Z276,Z3916,Z276,Z276⟩,(R u18 Z982 18),Z1799,Z2787⟩,⟨⟨(R u65 Z450 65),Z3988,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1178 u119 119),Z2056,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z646,Z4065,Z646,Z646⟩,(R u59 Z1351 59),(R u108 Z2271 108),Z3491⟩,⟨⟨Z791,Z4148,Z791,Z791⟩,Z1535,Z2525,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,Z821,(R (R Z1628 u31 31) u64 64),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z331,Z3939,Z331,Z331⟩,Z1044,Z1877,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z525,(R Z4017 u91 91),Z525,Z525⟩,Z1218,Z2114,Z3221⟩,⟨⟨Z690,Z4092,Z690,Z690⟩,Z1437,Z2332,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1689 65) 98),Z2691⟩,⟨⟨Z391,Z3959,Z391,Z391⟩,(R u18 Z1088 18),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z579,(R Z4035 u91 91),Z579,Z579⟩,Z1259,(R u98 Z2161 98),Z3333⟩,⟨⟨Z721,Z4119,Z721,Z721⟩,Z1478,Z2364,Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3902,(R u65 Z227 65),(R u65 Z227 65)⟩,Z936,Z1746,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z420 1),Z3976,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1132,(R u39 Z2017 39),Z3004⟩,⟨⟨Z624,Z4052,Z624,Z624⟩,(R u82 Z1319 82),(R u108 Z2256 108),Z3451⟩,⟨⟨Z779,Z4135,Z779,Z779⟩,Z1512,Z2450,Z3688⟩⟩,⟨⟨⟨Z293,Z3921,Z293,Z293⟩,(R u82 Z998 82),(R u34 Z1812 34),Z2794⟩,⟨⟨Z471,Z3997,Z471,Z471⟩,Z1187,(R Z2061 u103 103),(R u59 Z3042 59)⟩,⟨⟨Z651,Z4070,Z651,Z651⟩,(R Z1362 u31 31),(R (R Z2297 u47 47) u61 61),Z3498⟩,⟨⟨Z795,Z4153,Z795,Z795⟩,Z1540,(R u34 (R u18 Z2551 18) 34),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3773,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z807,Z4158,Z807,Z807⟩,Z1547,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z305,Z3926,Z305,Z305⟩,(R u82 Z1009 82),(R u98 Z1828 98),Z2802⟩,⟨⟨Z497,Z4006,Z497,Z497⟩,Z1196,Z2088,(R u108 Z3111 108)⟩,⟨⟨Z659,Z4076,Z659,Z659⟩,Z1401,Z2309,Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,Z828,(R u95 Z1634 95),Z2652⟩,⟨⟨Z353,Z3945,Z353,Z353⟩,Z1059,(R Z1899 u103 103),Z2912⟩,⟨⟨Z539,Z4023,Z539,Z539⟩,Z1226,(R u34 Z2126 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z702,Z4097,Z702,Z702⟩,(R Z1442 u91 91),Z2341,Z3594⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3874,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),Z2700⟩,⟨⟨Z400,(R Z3964 u91 91),Z400,Z400⟩,(R u82 Z1107 82),(R u98 Z1949 98),Z2966⟩,⟨⟨Z599,(R Z4041 u91 91),Z599,Z599⟩,(R Z1283 u91 91),(R (R Z2192 u44 44) u47 47),Z3373⟩,⟨⟨Z735,Z4124,Z735,Z735⟩,Z1490,Z2370,Z3642⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3908,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z964 u91 91),(R u39 Z1765 39),Z2762⟩,⟨⟨(R u65 Z437 65),Z3981,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1156,Z2028,Z3017⟩,⟨⟨Z632,Z4058,Z632,Z632⟩,(R u82 Z1329 82),(R u108 Z2262 108),Z3462⟩,⟨⟨Z784,Z4140,Z784,Z784⟩,Z1525,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,Z4163,Z814,Z814⟩,(R u127 (R u95 Z1589 95) 127),(R u59 Z2602 59)⟩,⟨⟨(R u39 Z310 39),Z3931,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1021,(R u98 Z1838 98),Z2871⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,Z1202,Z2096,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z665,Z4082,Z665,Z665⟩,Z1411,(R (R Z2325 u111 111) u125 125),Z3539⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z840 1) 18),Z1643,Z2671⟩,⟨⟨Z378,Z3951,Z378,Z378⟩,Z1070,Z1905,(R u59 Z2926 59)⟩,⟨⟨Z547,Z4028,Z547,Z547⟩,Z1230,(R u98 Z2148 98),Z3318⟩,⟨⟨Z712,Z4101,Z712,Z712⟩,(R (R Z1469 u31 31) u61 61),Z2356,Z3613⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3879,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z914 82),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z404,Z3968,Z404,Z404⟩,(R u82 Z1114 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2992⟩,⟨⟨(R u108 Z607 108),(R Z4045 u91 91),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u18 Z1290 18),Z2211,Z3399⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4128,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1502,Z2376,Z3652⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3913,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z972 18),Z1792,Z2781⟩,⟨⟨(R u65 Z446 65),Z3985,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1166 95),Z2053,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z638,Z4062,Z638,Z638⟩,Z1337,(R u108 Z2268 108),Z3467⟩,⟨⟨Z788,Z4145,Z788,Z788⟩,Z1532,(R (R Z2485 u111 111) u128 128),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z818,Z4167,Z818,Z818⟩,(R u95 (R Z1600 u91 91) 95),Z2623⟩,⟨⟨(R u39 Z318 39),Z3936,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1038,Z1852,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z519,Z4014,Z519,Z519⟩,Z1215,Z2109,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z670,Z4086,Z670,Z670⟩,Z1432,Z2329,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2681⟩,⟨⟨Z385,Z3956,Z385,Z385⟩,(R u18 Z1077 18),(R u98 Z1932 98),Z2948⟩,⟨⟨(R Z564 u91 91),Z4032,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1236,(R u108 (R u98 Z2157 98) 108),Z3325⟩,⟨⟨Z718,Z4116,Z718,Z718⟩,(R u95 Z1474 95),Z2361,Z3617⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3897,(R u1 Z212 1),(R u1 Z212 1)⟩,Z924,(R u98 Z1740 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z414 1),Z3973,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1121 82),Z2011,Z2998⟩,⟨⟨Z618,(R Z4049 u91 91),Z618,Z618⟩,(R u18 Z1303 18),(R u108 Z2253 108),Z3437⟩,⟨⟨(R Z772 u111 111),Z4132,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1507,Z2380,Z3682⟩⟩,⟨⟨⟨Z282,Z3917,Z282,Z282⟩,(R u18 Z984 18),(R u34 Z1800 34),Z2788⟩,⟨⟨(R u65 Z452 65),Z3992,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1182,Z2057,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z647,Z4066,Z647,Z647⟩,(R u59 Z1356 59),(R u108 Z2275 108),Z3493⟩,⟨⟨Z792,Z4149,Z792,Z792⟩,Z1536,Z2537,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,Z822,(R (R Z1629 u31 31) u64 64),(R Z2644 u123 123)⟩,⟨⟨Z332,Z3940,Z332,Z332⟩,Z1046,Z1886,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z529,Z4018,Z529,Z529⟩,Z1222,Z2115,Z3222⟩,⟨⟨Z692,Z4093,Z692,Z692⟩,Z1438,Z2333,Z3579⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,(R u82 Z901 82),(R u98 (R u65 Z1692 65) 98),Z2694⟩,⟨⟨Z394,Z3960,Z394,Z394⟩,(R u18 Z1089 18),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z588 u44 44),(R Z4036 u91 91),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1268,Z2170,Z3335⟩,⟨⟨Z722,Z4120,Z722,Z722⟩,Z1479,Z2365,Z3632⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3903,(R u65 Z231 65),(R u65 Z231 65)⟩,Z941,(R u39 Z1751 39),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z421 1),Z3977,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1151 u31 31) u55 55),(R u39 Z2018 39),Z3010⟩,⟨⟨Z626,Z4054,Z626,Z626⟩,(R u82 Z1322 82),(R u108 Z2257 108),Z3452⟩,⟨⟨Z780,Z4136,Z780,Z780⟩,Z1513,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3703⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3922,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z999 82),(R u34 Z1815 34),Z2795⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,Z1189,(R Z2062 u103 103),Z3071⟩,⟨⟨Z652,Z4072,Z652,Z652⟩,Z1394,(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨⟨Z796,Z4154,Z796,Z796⟩,Z1541,(R u34 (R u18 Z2557 18) 34),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,Z4160,Z808,Z808⟩,Z1548,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u39 Z307 39),Z3927,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1010 82),(R u98 Z1829 98),Z2804⟩,⟨⟨Z498,Z4007,Z498,Z498⟩,Z1197,Z2091,Z3112⟩,⟨⟨Z660,Z4077,Z660,Z660⟩,Z1404,Z2311,Z3525⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z833 1) 18),(R u95 Z1635 95),Z2653⟩,⟨⟨Z362,Z3946,Z362,Z362⟩,Z1064,(R Z1900 u103 103),(R u59 Z2914 59)⟩,⟨⟨Z542,Z4024,Z542,Z542⟩,Z1227,(R u34 Z2135 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z703,Z4098,Z703,Z703⟩,Z1447,Z2342,Z3595⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3875,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),(R u98 Z1730 98),Z2710⟩,⟨⟨Z401,Z3965,Z401,Z401⟩,(R u82 Z1108 82),(R u98 Z1950 98),Z2972⟩,⟨⟨(R u108 Z601 108),(R Z4042 u91 91),(R u108 Z601 108),(R u108 Z601 108)⟩,Z1286,(R u108 Z2198 108),Z3378⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4125,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1498 u125 125),Z2371,Z3644⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3909,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z969 u91 91),Z1770,Z2768⟩,⟨⟨(R u65 Z440 65),Z3982,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1157 95),Z2031,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z633,Z4059,Z633,Z633⟩,(R u82 Z1331 82),(R u108 Z2265 108),Z3463⟩,⟨⟨Z785,Z4141,Z785,Z785⟩,Z1526,(R u108 Z2472 108),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z815,Z4164,Z815,Z815⟩,(R u127 (R u95 Z1594 95) 127),(R u59 Z2603 59)⟩,⟨⟨Z314,Z3933,Z314,Z314⟩,Z1023,(R u108 (R u98 Z1839 98) 108),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,Z1211,Z2102,Z3177⟩,⟨⟨Z667,Z4083,Z667,Z667⟩,Z1412,(R (R Z2326 u111 111) u125 125),Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z859 65) 82),(R Z1658 u128 128),Z2678⟩,⟨⟨Z380,Z3952,Z380,Z380⟩,Z1072,(R u34 Z1916 34),(R u59 Z2927 59)⟩,⟨⟨Z551,Z4029,Z551,Z551⟩,Z1231,(R u98 Z2151 98),Z3319⟩,⟨⟨Z714,Z4102,Z714,Z714⟩,(R (R Z1470 u31 31) u61 61),Z2357,Z3614⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z405,Z3970,Z405,Z405⟩,(R u82 Z1115 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2994⟩,⟨⟨(R u108 Z609 108),(R Z4046 u91 91),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3424⟩,⟨⟨Z755,Z4129,Z755,Z755⟩,Z1503,Z2377,Z3661⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3914,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z974 18),(R Z1794 u103 103),Z2782⟩,⟨⟨(R u65 Z447 65),Z3986,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1169 95),Z2054,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z639,Z4063,Z639,Z639⟩,(R u59 Z1345 59),(R u108 Z2269 108),Z3488⟩,⟨⟨Z789,Z4146,Z789,Z789⟩,Z1533,Z2488,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,Z819,Z1606,Z2630⟩,⟨⟨(R u39 Z320 39),Z3937,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1039,(R u39 Z1866 39),Z2898⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1216,Z2111,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z671,Z4090,Z671,Z671⟩,Z1433,Z2330,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z890 18),(R u34 (R u1 Z1668 1) 34),Z2682⟩,⟨⟨Z386,Z3957,Z386,Z386⟩,(R u18 Z1081 18),(R u98 Z1936 98),Z2958⟩,⟨⟨Z565,Z4033,Z565,Z565⟩,Z1247,(R u108 (R u98 Z2158 98) 108),Z3327⟩,⟨⟨Z719,Z4117,Z719,Z719⟩,(R u95 Z1475 95),Z2362,Z3618⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3900,(R u65 Z225 65),(R u65 Z225 65)⟩,Z934,(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z415 1),Z3974,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1126,(R u39 Z2013 39),Z3001⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,(R u18 Z1305 18),(R u108 Z2254 108),Z3439⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1509,Z2381,Z3684⟩⟩,⟨⟨⟨Z287,Z3918,Z287,Z287⟩,(R u18 Z985 18),(R u34 Z1802 34),Z2789⟩,⟨⟨Z455,Z3995,Z455,Z455⟩,Z1184,(R Z2058 u103 103),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z648,Z4068,Z648,Z648⟩,(R u59 Z1357 59),Z2276,Z3495⟩,⟨⟨Z793,Z4150,Z793,Z793⟩,Z1538,Z2538,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,Z823,(R (R Z1630 u31 31) u64 64),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,Z1048,Z1887,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z530,Z4019,Z530,Z530⟩,Z1223,Z2117,Z3223⟩,⟨⟨Z694,Z4094,Z694,Z694⟩,Z1439,Z2336,Z3582⟩⟩,⟨⟨⟨Z172,Z3866,Z172,Z172⟩,(R u82 Z902 82),(R u98 (R u65 Z1694 65) 98),Z2696⟩,⟨⟨Z395,Z3961,Z395,Z395⟩,(R u18 Z1094 18),(R u98 Z1943 98),(R Z2963 u125 125)⟩,⟨⟨(R Z590 u44 44),(R Z4037 u91 91),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1271,(R u59 Z2184 59),Z3337⟩,⟨⟨Z723,Z4121,Z723,Z723⟩,(R u95 Z1484 95),Z2367,Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3904,(R u65 Z232 65),(R u65 Z232 65)⟩,Z950,(R u39 Z1752 39),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z3978,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1153 u31 31) u55 55),(R u39 Z2019 39),Z3012⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,(R u82 Z1323 82),(R u108 Z2258 108),Z3456⟩,⟨⟨Z781,Z4137,Z781,Z781⟩,Z1514,(R (R Z2457 u44 44) u47 47),Z3706⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3923 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1000 82),(R Z1824 u44 44),Z2799⟩,⟨⟨Z486,Z3999,Z486,Z486⟩,Z1190,Z2064,(R u59 Z3075 59)⟩,⟨⟨Z653,Z4073,Z653,Z653⟩,Z1395,(R (R Z2300 u47 47) u61 61),Z3505⟩,⟨⟨Z797,Z4155,Z797,Z797⟩,Z1542,(R u34 (R u18 Z2560 18) 34),Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
