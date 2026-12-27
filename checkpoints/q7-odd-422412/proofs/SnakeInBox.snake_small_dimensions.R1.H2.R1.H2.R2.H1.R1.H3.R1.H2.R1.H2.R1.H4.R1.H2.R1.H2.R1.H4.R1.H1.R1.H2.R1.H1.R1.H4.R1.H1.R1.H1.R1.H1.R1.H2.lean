import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 933984) (lf 155659) (lf 155659)) (lf 1360113478899384334) (lf 119311240331416) (lf 3359055)) (node (lf 5570224147) (lf 35737953542169) (lf 893029) (lf 3473791)) (node (lf 103914654638235) (lf 11806492703664571285536) (lf 13724936101521842143284) (lf 786462)) (node (lf 1384489) (lf 15906480269) (lf 3490065) (lf 12482797626))) (node (node (node (lf 4765048839) (lf 15704408170) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 120960977617098) (lf 3490139)) (node (lf 17044108140563) (lf 11584825526706189451290) (lf 13282160193960214593576) (lf 835600)) (node (lf 10551960966121102950414) (lf 1876169) (lf 8255332411) (lf 1335374)) (node (lf 1400875) (lf 62128917192777) (lf 3309861) (lf 12885729344))) (node (node (lf 2885902347) (lf 92484965266054652776169490) (lf 53332555702301) (lf 3506535)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 62129722712141) (lf 15369175064)) (node (lf 53328528777233) (lf 7047028807) (lf 139104127525053) (lf 16912449571)) (node (lf 129205167055019) (lf 14228807826) (lf 3424567) (lf 704590))) (node (node (lf 25840603750411) (lf 12685090997) (lf 6376054863) (lf 3178869)) (node (lf 50031738707987) (lf 139100906021037) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 3187075) (lf 138550143057966)) (node (lf 11879686315) (lf 48934106587207) (lf 3408193) (lf 917590)))) (node (node (node (node (lf 1335431) (lf 15704342629) (lf 1335431) (lf 1335431)) (lf 96768768688270) (lf 67626206978123) (lf 3539279)) (node (lf 10134659219) (lf 12416622745) (lf 1941733) (lf 10469212176)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 1135041811574325428) (lf 15704342558)) (node (lf 3825606697) (lf 43435743043599) (lf 3391773) (lf 12483035194))) (node (node (node (lf 11208417415) (lf 16912449650) (lf 11208417415) (lf 11208417415)) (lf 106114751783085) (lf 120410617757850) (lf 3375457)) (node (lf 47830836387863) (lf 11585104749883086422042) (lf 13355992207901063921738) (lf 16912449552)) (node (lf 18144022470673) (lf 125358554317000) (lf 114248065300118170422165562) (lf 14631067738)) (node (lf 32438747488267) (lf 50033618231379) (lf 3244331) (lf 12885819456))) (node (node (lf 11476787339) (lf 98968060313746) (lf 139103053766861) (lf 3178861)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 62129722466349) (lf 10469228572)) (node (lf 53330676293657) (lf 5973286921) (lf 139104060407996) (lf 105564793733166)) (node (lf 8633859947400709554314) (lf 7852433491) (lf 3211577) (lf 1876046))) (node (node (lf 43432789794823) (lf 31339772796967) (lf 53332555800609) (lf 3252619)) (node (lf 102814874558611) (lf 106115557073053) (lf 67627683438675) (lf 10469916700)) (node (lf 1482925) (lf 119860459298954) (lf 3285391) (lf 639030)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 3547567) (lf 14630559834)))) (node (node (node (node (lf 89070240874630) (lf 933989) (lf 89070240874630) (lf 89070240874630)) (lf 35737416622125) (lf 67626072694811) (lf 3359063)) (node (lf 14161207443) (lf 12416524441) (lf 1612345848116297798) (lf 442384)) (node (lf 8117414155484147122316) (lf 581699) (lf 1777849) (lf 11677319203)) (node (lf 7046766601) (lf 12322848423588720590862) (lf 3440927) (lf 128655343566906))) (node (node (lf 110512261243017) (lf 1466419) (lf 68725987057755) (lf 3514795)) (node (lf 47832446984211) (lf 103366643826858) (lf 130307900137643) (lf 95667712540696)) (node (lf 35736342749209) (lf 56630687948871) (lf 68726792364093) (lf 835619)) (node (lf 90067113590792198824411146) (lf 63227623530515) (lf 3408175) (lf 704579))) (node (node (lf 13624500363) (lf 4094107701) (lf 995415378645057692) (lf 3375473)) (node (lf 32437673631771) (lf 68723839311901) (lf 139104127639757) (lf 10469425180)) (node (lf 319523) (lf 1663051) (lf 210015311839326) (lf 119858445107246)) (node (lf 4094009387) (lf 7852499029) (lf 3473723) (lf 933966))) (node (node (lf 9597698182) (lf 1396146674501828646) (lf 106390194929471083827036192) (lf 3219847)) (node (lf 120409073885339) (lf 139100905906333) (lf 13651140117479000129618) (lf 11677319198)) (node (lf 1368103) (lf 7315497035) (lf 3449251) (lf 827446)) (node (lf 8707709976289488486540) (lf 53332287348821) (lf 3260741) (lf 14630649946)))) (node (node (node (node (lf 2617368583) (lf 917606) (lf 2617368583) (lf 2617368583)) (lf 35737416622097) (lf 104576584825608357357895706) (lf 3211609)) (node (lf 86321931657363) (lf 67624059232307) (lf 1908841) (lf 704528)) (node (lf 17044242358287) (lf 696397) (lf 8389615707) (lf 12483584058)) (node (lf 12416589993) (lf 62128917192783) (lf 3178789) (lf 12885540928))) (node (node (lf 2885787659) (lf 63225475784723) (lf 68725718605853) (lf 3342691)) (node (lf 47832446984199) (lf 102816283967642) (lf 1062978719843958954) (lf 10201186328)) (node (lf 53330676293663) (lf 98530627489893313900199942) (lf 114852675792889672121417788) (lf 917539)) (node (lf 129204361732267) (lf 63228026183699) (lf 3522863) (lf 835651))) (node (node (lf 17043571204107) (lf 12416622771) (lf 6510338079) (lf 3539313)) (node (lf 50029859659795) (lf 106115557187757) (lf 62129722695761) (lf 10469687324)) (node (lf 1368227) (lf 50033081278475) (lf 8657969249) (lf 11677777966)) (node (lf 3288702989) (lf 14295916693) (lf 3277117) (lf 827478))) (node (node (lf 82209907429036952849072136) (lf 1515577) (lf 15302680738) (lf 3359103)) (node (lf 1286173) (lf 35738222010401) (lf 2007157) (lf 548894)) (node (lf 56628540137479) (lf 7315628109) (lf 3383707) (lf 917558)) (node (lf 26941189316623) (lf 53332287234073) (lf 3211591) (lf 1876064))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449632) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360112928808026126) (lf 1794139) (lf 3440975)) (node (lf 3422773267) (lf 11511056563710483300376) (lf 958565) (lf 3506559)) (node (lf 121506840682651) (lf 11806492703664302850080) (lf 16980549845) (lf 827422)) (node (lf 3288670247) (lf 44535523139655) (lf 3162391) (lf 12482887738))) (node (node (node (lf 9597689991) (lf 138554169589866) (lf 9597689991) (lf 9597689991)) (lf 62126769446953) (lf 120960977617050) (lf 3244381)) (node (lf 30238247673875) (lf 11585104750433446281258) (lf 15638012073) (lf 15704342544)) (node (lf 10551960965571011592206) (lf 1745101) (lf 8255266907) (lf 704547)) (node (lf 32438747504683) (lf 62128917192721) (lf 3326245) (lf 15369502784))) (node (node (lf 5033385995) (lf 92487031319405306755432466) (lf 68725987057693) (lf 3342697)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 62129722712109) (lf 10201382936)) (node (lf 53330676293661) (lf 5973352521) (lf 139104597410012) (lf 16912769148)) (node (lf 129204361715851) (lf 1744981) (lf 3506487) (lf 14630469710))) (node (node (lf 43432789794827) (lf 16443187381) (lf 6376054815) (lf 3277173)) (node (lf 50031738707979) (lf 139100906021021) (lf 13577380161132188794928) (lf 10469818396)) (node (lf 1417385) (lf 129207314784459) (lf 3195139) (lf 12482723894)) (node (lf 12684992683) (lf 48934106488855) (lf 3473729) (lf 933974)))) (node (node (node (node (lf 1204363) (lf 15705350250) (lf 1204363) (lf 1204363)) (lf 96768768655502) (lf 51133398212635) (lf 3211601)) (node (lf 12013707411) (lf 106115288604825) (lf 2007269) (lf 245776)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 2007273) (lf 917534)) (node (lf 7046832169) (lf 12322848423588720623686) (lf 3490077) (lf 12483076154))) (node (node (lf 9740205152083657170950) (lf 106114751783081) (lf 1810525) (lf 3440993)) (node (lf 47832447000599) (lf 103916399648939) (lf 13355992207901063921706) (lf 85772107743256)) (node (lf 35736342749213) (lf 47834058006599) (lf 2072701) (lf 786467)) (node (lf 58827831894059) (lf 63227757764691) (lf 3309867) (lf 12885835840))) (node (node (lf 13624270987) (lf 1482805) (lf 139103053766813) (lf 3244397)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 68726792233005) (lf 10469269532)) (node (lf 53330676293649) (lf 7047028745) (lf 1139544861982818492) (lf 11677491246)) (node (lf 8633913990596238000266) (lf 6241853525) (lf 3277113) (lf 835662))) (node (node (lf 43433863536647) (lf 31339772796951) (lf 106390194929471084095537232) (lf 3449251)) (node (lf 120407060603027) (lf 139101174472877) (lf 67627683438643) (lf 138548935098396)) (node (lf 1876141) (lf 128656552321162) (lf 3293443) (lf 704566)) (node (lf 12684992653) (lf 12617996333166656798742) (lf 3178821) (lf 15369715802)))) (node (node (node (node (lf 1543577607) (lf 1876082) (lf 1543577607) (lf 1543577607)) (lf 62125695688749) (lf 67626072629275) (lf 3424599)) (node (lf 12013756563) (lf 864792845361676440) (lf 1612345848116297766) (lf 12482723856)) (node (lf 18144022454295) (lf 614467) (lf 134155989614776) (lf 11678277678)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 3473695) (lf 12483166266))) (node (node (lf 109962438189190) (lf 32439284441139) (lf 53332555816989) (lf 3539297)) (node (lf 30238650327047) (lf 103366643826842) (lf 129758144512202) (lf 10200989720)) (node (lf 53328528793625) (lf 47834057990151) (lf 114852675792889672658419804) (lf 1335398)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 3440943) (lf 14630469699))) (node (node (lf 112160656171146) (lf 3825639445) (lf 6510338139) (lf 3457393)) (node (lf 50029859676187) (lf 95509714816837451367415836) (lf 139104127639725) (lf 102265050841116)) (node (lf 352291) (lf 50033081294923) (lf 8658067569) (lf 11677728814)) (node (lf 3020251149) (lf 14564368595) (lf 3506491) (lf 16912449614))) (node (node (lf 44532435656719) (lf 1396146674501828630) (lf 63229100089443) (lf 3375485)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 13651140117479000129586) (lf 442398)) (node (lf 30239724216359) (lf 6241787981) (lf 3482023) (lf 1876022)) (node (lf 1433647) (lf 53332287348809) (lf 3293509) (lf 14630666330)))) (node (node (node (node (lf 4764852231) (lf 933990) (lf 4764852231) (lf 4764852231)) (lf 62126769446959) (lf 104576584825607806998102042) (lf 3293529)) (node (lf 99516339658901) (lf 33539064422427) (lf 62129454243913) (lf 14630469648)) (node (lf 52228882915351) (lf 11953940565911115726914) (lf 8389615675) (lf 12885426211)) (node (lf 11879653513) (lf 53331750412305) (lf 3195173) (lf 12885606464))) (node (node (lf 1812062219) (lf 32439284424723) (lf 68725987057749) (lf 3359079)) (node (lf 84023517438318590189256710) (lf 1548349) (lf 129207784521898) (lf 10201251864)) (node (lf 18143888220177) (lf 1646665) (lf 139104664527069) (lf 1335408)) (node (lf 102815948431499) (lf 102157552558725185994768402) (lf 3211569) (lf 15704342595))) (node (node (lf 25840603766799) (lf 12685058227) (lf 6376087639) (lf 3391859)) (node (lf 32437673615371) (lf 106115557187741) (lf 62129722695729) (lf 119857237147676)) (node (lf 1400995) (lf 58829174300683) (lf 8657969217) (lf 128654538260526)) (node (lf 7315267629) (lf 14832836821) (lf 3309885) (lf 1876054))) (node (node (lf 1204243) (lf 35737953558581) (lf 1876069) (lf 3383707)) (node (lf 51129237069837) (lf 35737953509409) (lf 68727329415253) (lf 639006)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 3178761) (lf 933942)) (node (lf 25841409253391) (lf 12691760790363645214744) (lf 3162443) (lf 835680))))) (node (node (node (node (node (lf 1138823) (lf 835685) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 67626206978131) (lf 3457359)) (node (lf 5570256915) (lf 106115288703129) (lf 1876195) (lf 3539327)) (node (lf 103914386186389) (lf 869298094524989600) (lf 16980549813) (lf 1875998)) (node (lf 3825541159) (lf 44535523139599) (lf 3244315) (lf 12482953274))) (node (node (node (lf 10134610055) (lf 934000) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 120960977551514) (lf 3342685)) (node (lf 17044108140551) (lf 11585104750433446281242) (lf 128108407095464) (lf 917520)) (node (lf 1318945) (lf 1876173) (lf 8255266875) (lf 1335382)) (node (lf 58827026571307) (lf 101553901283135817486237712) (lf 3309863) (lf 12885737536))) (node (node (lf 5033517067) (lf 102816485367955) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 7969822190145161576596) (lf 68723570860085) (lf 68726792478765) (lf 10201464856)) (node (lf 35736342700049) (lf 7047094345) (lf 139104597409980) (lf 11677384750)) (node (lf 129205167022219) (lf 5973385299) (lf 3522871) (lf 786510))) (node (node (lf 43433863536651) (lf 12685058197) (lf 6375989279) (lf 3309941)) (node (lf 85232590831888008332066826) (lf 106115557138589) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 1482921) (lf 120410282221707) (lf 3227907) (lf 12885426230)) (node (lf 15906218155) (lf 47834326425623) (lf 3506497) (lf 16912449622)))) (node (node (node (node (lf 1335435) (lf 917605) (lf 1335435) (lf 1335435)) (lf 96218677297294) (lf 67626206978075) (lf 3277139)) (node (lf 14161191059) (lf 12953526441) (lf 57731273482311) (lf 1335312)) (node (lf 8117414157133615939732) (lf 106115221553312) (lf 2007257) (lf 933918)) (node (lf 3825541129) (lf 100948774286038799349235726) (lf 3359007) (lf 15369453626))) (node (node (lf 92919001325703) (lf 97318457409704) (lf 53332555817045) (lf 3473761)) (node (lf 30238650327059) (lf 103916399583387) (lf 13355992207901063725098) (lf 10200793112)) (node (lf 53328528793629) (lf 56630151028807) (lf 68727732019293) (lf 1335392)) (node (lf 58827026554891) (lf 47834460741651) (lf 3326251) (lf 138551351017536))) (node (node (lf 11476885643) (lf 3825639475) (lf 139103053717661) (lf 3342701)) (node (lf 1269787) (lf 68723839311925) (lf 110016824868412175078228012) (lf 10940022812)) (node (lf 106113677893785) (lf 14564270217) (lf 1056891) (lf 11677581358)) (node (lf 1417261) (lf 7852466261) (lf 3359035) (lf 15704342606))) (node (node (lf 43433863667727) (lf 31339772698647) (lf 106390194929471084095537184) (lf 3162491)) (node (lf 102814874558603) (lf 139101174472861) (lf 67627683307571) (lf 286750)) (node (lf 1876149) (lf 5436448843) (lf 3326211) (lf 14630469686)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3195205) (lf 14630568026)))) (node (node (node (node (lf 2617319431) (lf 16913309820) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 104576584825608357357961290) (lf 3473751)) (node (lf 14161240211) (lf 1531963) (lf 1612345848116068390) (lf 12885426192)) (node (lf 18144022454287) (lf 680003) (lf 8389615731) (lf 442403)) (node (lf 12416524455) (lf 53331750412365) (lf 3490079) (lf 12483182650))) (node (node (lf 1006739467) (lf 63225610018867) (lf 68725718605909) (lf 3162467)) (node (lf 47830836371463) (lf 103366643761306) (lf 129758144512170) (lf 102264782405656)) (node (lf 35736342749201) (lf 56630151012359) (lf 114852675792889672658419772) (lf 15704342563)) (node (lf 90068884532266470469812234) (lf 50033618214931) (lf 3457327) (lf 786499))) (node (node (lf 112161729912970) (lf 7852204085) (lf 6510338135) (lf 3482023)) (node (lf 50031738724379) (lf 95509714830349899516968988) (lf 1067481769849749676) (lf 105563585773596)) (node (lf 417827) (lf 58829174317131) (lf 8658067553) (lf 11677769774)) (node (lf 7315234859) (lf 14832804051) (lf 3522875) (lf 14630469718))) (node (node (lf 44533509529617) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 120409073868939) (lf 1581121) (lf 13651140117478999998514) (lf 12482723870)) (node (lf 30239724199943) (lf 7315529805) (lf 3514795) (lf 835638)) (node (lf 26941189349415) (lf 53332287348761) (lf 3342661) (lf 138553095848026)))) (node (node (node (node (lf 2617434119) (lf 16912449638) (lf 2617434119) (lf 2617434119)) (lf 62125695688721) (lf 121510733439179) (lf 3359067)) (node (lf 954862087519248530) (lf 67624059232299) (lf 62129454243881) (lf 786448)) (node (lf 10551960966121102983190) (lf 1679561) (lf 8255332459) (lf 12886237248)) (node (lf 15637815465) (lf 62127843434513) (lf 3227941) (lf 119859653066816))) (node (node (lf 2885804043) (lf 63225878470707) (lf 53332555767837) (lf 3424615)) (node (lf 1253401) (lf 35738222026805) (lf 1941613) (lf 119856968712216)) (node (lf 35736342732825) (lf 5436416071) (lf 139104664527037) (lf 933923)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 3277107) (lf 917571))) (node (node (lf 43432789811215) (lf 12148170901) (lf 6376087631) (lf 3424627)) (node (lf 50029859659787) (lf 139101174472891) (lf 62129722499121) (lf 10469769244)) (node (lf 1466531) (lf 58829979607051) (lf 8657838145) (lf 11677859886)) (node (lf 4094009357) (lf 16443449557) (lf 3350935) (lf 835670))) (node (node (lf 1812127763) (lf 35737953558569) (lf 827491) (lf 3408255)) (node (lf 85837127663781805736280084) (lf 11806492703664571351088) (lf 68727329415221) (lf 704542)) (node (lf 96218610196615) (lf 15906480331) (lf 3244303) (lf 16912449590)) (node (lf 1360113478899417126) (lf 14564368537) (lf 3293515) (lf 15704342624))))) (node (node (node (node (node (lf 1204359) (lf 1876070) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 51133398278171) (lf 3490127)) (node (lf 5570453523) (lf 12953526453) (lf 1908965) (lf 10200743952)) (node (lf 121506840682637) (lf 106115490054320) (lf 139104664330421) (lf 835614)) (node (lf 2751782921) (lf 44535523106831) (lf 3277083) (lf 119859250413626))) (node (node (node (lf 11208351879) (lf 16912449648) (lf 11208351879) (lf 11208351879)) (lf 91882494582086001678942224) (lf 990912328639266970) (lf 3318163)) (node (lf 30238650343447) (lf 11585104750433446215706) (lf 1925227) (lf 933904)) (node (lf 18144022470681) (lf 1876181) (lf 8255135803) (lf 14630469667)) (node (lf 58827831877675) (lf 1728595) (lf 3162411) (lf 128655746220096))) (node (node (lf 10403045515) (lf 102266662445218) (lf 139103053766869) (lf 3457387)) (node (lf 7969822186296669536392) (lf 68723570860077) (lf 68727060930605) (lf 10201481240)) (node (lf 53328528744465) (lf 7047159881) (lf 139104597278908) (lf 102266258800686)) (node (lf 8633913991695816810658) (lf 6241820755) (lf 3178809) (lf 827470))) (node (node (lf 25840603750407) (lf 16443220149) (lf 53332555800657) (lf 3342709)) (node (lf 85232590957988797898440714) (lf 139101174472885) (lf 64329148555315) (lf 10469900316)) (node (lf 1876137) (lf 129207314768011) (lf 3260675) (lf 548918)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 3522881) (lf 14630518874)))) (node (node (node (node (lf 1335443) (lf 1876080) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 50033349713947) (lf 3342675)) (node (lf 12013723795) (lf 12953526425) (lf 57731273482279) (lf 11677319184)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 2007225) (lf 16912449566)) (node (lf 7046897705) (lf 12322848423588720623630) (lf 3408159) (lf 12483084346))) (node (node (lf 110512261111943) (lf 105564995944616) (lf 53332555817037) (lf 3490145)) (node (lf 47830836371475) (lf 102816351084699) (lf 13355992207350703931434) (lf 10939990040)) (node (lf 18144022437905) (lf 43435608825863) (lf 68727329235005) (lf 1876003)) (node (lf 58827831861259) (lf 63228026200147) (lf 3359023) (lf 639043))) (node (node (lf 13624369291) (lf 7852171315) (lf 139103053652125) (lf 3285391)) (node (lf 17044376608779) (lf 68723839311917) (lf 110016824881924623227781164) (lf 95667980976156)) (node (lf 10805805208) (lf 15638012041) (lf 1007711) (lf 11677646894)) (node (lf 3288703019) (lf 5973385237) (lf 3391803) (lf 917582))) (node (node (lf 81605370723237347941498886) (lf 11437233557518980268054) (lf 106390194929471084095471648) (lf 3187075)) (node (lf 120407060603019) (lf 139100905971869) (lf 63228563054643) (lf 1335326)) (node (lf 1026919682631073954) (lf 6241755211) (lf 3350935) (lf 786486)) (node (lf 15906218125) (lf 1777753) (lf 3227973) (lf 128657491050586)))) (node (node (node (node (lf 1543626759) (lf 15704342630) (lf 1543626759) (lf 1543626759)) (lf 62125695688745) (lf 104576584825608357357961242) (lf 3490135)) (node (lf 14161436819) (lf 33539064487963) (lf 1612345298024710182) (lf 638992)) (node (lf 18144022421519) (lf 811075) (lf 8389615723) (lf 12482723875)) (node (lf 15637749927) (lf 53331750412361) (lf 3522847) (lf 138550948364346))) (node (node (lf 1812045835) (lf 63225878454323) (lf 68725718605901) (lf 3309923)) (node (lf 47832447049751) (lf 846779546229620890) (lf 129758144315562) (lf 105563317338136)) (node (lf 53328528793617) (lf 56630687883271) (lf 114852675792889672658288700) (lf 15704809578)) (node (lf 102816082665643) (lf 63227757748243) (lf 3506479) (lf 1876035))) (node (node (lf 1171471) (lf 7852236853) (lf 6510338127) (lf 3506545)) (node (lf 32437673615379) (lf 106115557187765) (lf 1135037413527748780) (lf 10469621788)) (node (lf 811043) (lf 58829979639883) (lf 8658067521) (lf 15369355310)) (node (lf 4094042157) (lf 16443416787) (lf 3244349) (lf 786518))) (node (node (lf 82209907429036952849072140) (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 981870491076804746) (lf 35738222010417) (lf 13651140116928103333938) (lf 12885426206)) (node (lf 56628540203047) (lf 5436448781) (lf 3547567) (lf 15704342582)) (node (lf 26941189349391) (lf 53332287332377) (lf 3162439) (lf 827488)))) (node (node (node (node (lf 4764917767) (lf 15704391786) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 121510733373595) (lf 3391835)) (node (lf 1237015) (lf 32439015923739) (lf 13282128667113555558440) (lf 1875984)) (node (lf 10551960966121102983182) (lf 1745097) (lf 8255332443) (lf 639011)) (node (lf 15637749897) (lf 62128917192781) (lf 3260709) (lf 12885688384))) (node (node (lf 5033287691) (lf 63225610002451) (lf 68725987057741) (lf 3457383)) (node (lf 48932092846103) (lf 35738222026797) (lf 68727060930667) (lf 10201333784)) (node (lf 53328528777241) (lf 5973286983) (lf 139104664395965) (lf 1335410)) (node (lf 102816082649227) (lf 120410819158163) (lf 3359031) (lf 933955))) (node (node (lf 43433863553039) (lf 16443154611) (lf 6376087583) (lf 3506547)) (node (lf 50031738740763) (lf 139100906021045) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 3162371) (lf 11677876270)) (node (lf 7315365933) (lf 16443482325) (lf 3375425) (lf 15704342614))) (node (node (lf 3422740499) (lf 35737953558553) (lf 860261) (lf 3441023)) (node (lf 85837127663781805736280076) (lf 11806492703664571351072) (lf 13724904574675183108148) (lf 14630469662)) (node (lf 92370185240710) (lf 15906611405) (lf 3457297) (lf 105565599039546)) (node (lf 1360113478899417102) (lf 14564270233) (lf 3342667) (lf 917600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ae34e821d0ea5 0x1d22416c4810999 0x1a52417c21d044a 0x20be417868f0436) (w 0x20c61cc84570715 0x18ea419c05b03fd 0x19ec2c648358cf6 0x47441bc5df0b1b)) (q (w 0x20ee33585b29073 0x179a41ec67b0bbd 0x15d42f245e78aee 0x1e2241fc5950606) (w 0x19ec2d7484181be 0x4e422c84709087 0x1fb406f878e908b 0x21262c68628908f))) (q (q (w 0x19e42a8484b8242 0x19ec33c45798af2 0x213e2a8884d8c52 0x19ec2e6485188e2) (w 0x1c2c1d1868a8b9b 0x18fe2b9863e90a7 0x20f42d74855892e 0x215e33d86508b5f)) (q (w 0x15dc2cb48598cf2 0x17bc334864a90b7 0x1602266c31b099a 0x217632b85818c62) (w 0x7f242fc1c10419 0x210c328486182ee 0x219610d830290c7 0x1a12433c6830aa1)))) (q (q (q (w 0x165e2cb85510aee 0x21a62da86550b25 0x1f52435c2c10dcd 0x1f9a436c45308aa) (w 0x21b643687d708b6 0x1a72437c0df023d 0xbf2438c139026a 0x215c31d48738586)) (q (w 0x82402584b68c77 0x21de434811e90eb 0x21e609980a70241 0x21ee0f181e50a89) (w 0x21f618088370241 0x21fe3d682db0f2d 0x1dfa440c28502dd 0x21fe43f82ed05c6))) (q (q (w 0x18ba441c2e30565 0x195430248858c62 0x181e31886068c0b 0x15c42e048878b6e) (w 0x2226424846e8ae3 0x222e07580ef0021 0x18a430ec67b0c39 0x223e2ba85d2911b)) (q (w 0x18822e7c6770b9d 0x222c3c3488f911e 0x1ca4008488b8e32 0x3c407480ed0e53) (w 0x1c7400840e99116 0x1cb639680108e3b 0x17d238cc7190021 0x222e2d1831b0ade))))) (q (q (q (q (w 0xc2a33fc67f0aa1 0x2246175854903d2 0x16d2440c28b1101 0x178c10088938ae6) (w 0x115c23087d6912b 0x1bec23187c0912f 0x19ec2df4897912e 0x9d444cc5df0b7f)) (q (w 0x22762ba85c29137 0x227e244848b0a85 0x1644309c66b0c25 0x184633d86109143) (w 0x1962451c5710b21 0x9da452c4e50aee 0x1a0244ec595113a 0x16d62a885b50caa))) (q (q (w 0x15dc2dc48a78402 0x22ae114830a9153 0x112419448ad85d6 0x22c63088628915f) (w 0x1652459c6770ce9 0x19c42cd45958aea 0x11ba2e4c1610b92 0x5ba2bac5750c5e)) (q (w 0x1c943a782d70456 0x22d60f387850fb6 0xb7440a87431101 0x15a42de48b785b2) (w 0x5ba121c59f0486 0xc6a2b4c7db0e4a 0x57415847258bd6 0x122c2a248b982b6)))) (q (q (q (w 0x22e444088bb8912 0x20543a1816e9103 0xa1414588810e87 0x5842b785a2902b) (w 0xc6c12985f50adf 0x168e16e82b284a7 0x22e6159804d0561 0x22f610088430c51)) (q (w 0x12da45fc1c1040d 0x225418048c18382 0x231622a846e9187 0x18a433dc67b0c01) (w 0x232633b861e918f 0xe44465c6050b25 0x170641d85c0919b 0x1bc43a688cd0241))) (q (q (w 0x1d3423286f09077 0xc0441e8678919f 0xb0437146798aa2 0xb043ca483d8f1e) (w 0x20fc09048d18dd2 0x1c4e3898010907f 0x1c22390c7210021 0x11cc3fe48d388e6)) (q (w 0x804434812091ab 0x1c1c06886e291af 0x18c434148d98f1e 0x236e2cb81208d07) (w 0x1f9a46ec5730ca5 0x10e636e88030872 0x197246fc2190605 0x3c40a7465d8cd6)))))) (q (q (q (q (q (w 0x1db40bb87ec91c3 0x239611882b091c7 0x239e12c82610565 0x157a2e0c5c10405) (w 0xc2cc88e98cde 0x6940d688eb82c2 0x196e33b865a91db 0x23be0ff85af0601)) (q (w 0x157e2b0855f0005 0x17520e5c1e10395 0x5dc24b45618aee 0x57c24284788aef) (w 0x13402784ba82bf 0x12402584ba88f3 0x175642b86008093 0x150a2b9c5730bc5))) (q (q (w 0x15cc329460189f2 0x194e0cd80c88ae7 0x108442bc447115d 0xbfc44c8272915f) (w 0x13c425e86009133 0x23c607984228c03 0x150a323c6550c8d 0x822479c54904ce)) (q (w 0xa9247ac1e303ce 0x19dc32248f7847a 0x23e61eb83c08c8b 0x23ee3ee84730fc5) (w 0xa8a47ec4bd0a91 0x218c0ff48ff8ac2 0x17ee33785fa90c7 0x138a480c2dd0a8d)))) (q (q (q (w 0x8643524903841e 0x24160f9821b0eba 0x138a483c4bf0a71 0x19ac31e4909897e) (w 0x19ae1be836a8c7b 0x1e9a485c04f06d5 0x12a2486c7a508e6 0x218c27146018c02)) (q (w 0x16e645285b890c7 0x17aa357c6af0021 0x17ae18d800311d2 0x2296119823b11d5) (w 0x582474c2d90569 0xf742a1488b9116 0x24461d18470921f 0x1092489c6310cad))) (q (q (w 0x226248ac44906c6 0xfd423648998a9a 0x1a4248bc54f0a9a 0x90c0b0491980b6) (w 0x47445083e88487 0xdec211491b8a9e 0x19dc2c7491d8852 0x24862ae87fe923f)) (q (w 0x19f2427c84f08d9 0x154420a89239192 0x114c2aa8431124b 0xd4c1ac85ea924f) (w 0x108c485842086a7 0x9cc451812086b3 0x155c16882fe9217 0x12bc14f84f69253))))) (q (q (q (q (w 0x145c25f84a89257 0xfac4588470925b 0x24c606f811c925f 0x187a499c14d0611) (w 0x37c20c8931123e 0xed41d485ea8c3f 0x97c13382b08753 0x47c4248470923f)) (q (w 0x472424c05d0736 0x4a4355493581a2 0x223423646ab8d0e 0x17742ff488d882e) (w 0xd7e001835f0ada 0x18ba49bc4d10965 0xe8426f462f9226 0x231c1c549138936))) (q (q (w 0x228c139493988e2 0x24ee2ac875c9147 0x1d7249ec39909bd 0x4b4367493f8732) (w 0x24ee49d87529283 0x1a0e2a886830c2d 0x250e29385971261 0x213a4a2c67d0aa1)) (q (w 0xb6c49949478886 0x19d433b867c9293 0xc6a33ac5330aa2 0x250408e45f58bea) (w 0x14d233ec0cd01e2 0x52449749418ce6 0x18ec248494b8156 0x18c430b463b89be)))) (q (q (q (w 0x25362b086848c2f 0x17124a7c5510552 0x9cc34285c58bd2 0x171413b45e98aa2) (w 0x254e1cc84e292a3 0x472493c519124d 0x21642a84955816e 0x18ac30983e890b3)) (q (w 0x17be2f7831a8c57 0x10624abc0df0551 0x22c4235495981be 0x17cc18d48b187d6) (w 0x146422f85508be7 0xe3c463846e92b7 0x18c4310495d80ba 0x257e07a84288c43))) (q (q (w 0x9ca4a6c94d0aa1 0x1441b44961816e 0xa924b1c4b50966 0x2134237494d929a) (w 0xc1a426c43112b6 0x248c20b495b8576 0xb6c15949238aa2 0x259e198883092cb)) (q (w 0x47a4b4c0cd0571 0x9fc181496b80ba 0x174466811e92db 0x14262458508919b) (w 0x71a124c15d0491 0x56c0e441c782b6 0x5fe0ac817e8393 0x1352123c15d048d))))))) (q (q (q (q (q (q (w 0x121c25244d58912 0x135e24484d6894b 0x24820e5c15b0395 0x54c0d949218ab6) (w 0x21162ae88448367 0x6d21b0c31306c1 0x11fc24f41b582a6 0x128623f84a0893f)) (q (w 0x13fa280c4830a01 0x55412044ff8906 0x133e24084ce8483 0xeea1dec3150779) (w 0x54c0d843bb862a 0x5ee0a8817a8363 0x11d219cc3110671 0x55c23b447582ae))) (q (q (w 0x21e622c887888ef 0x2052498c45f1261 0x15644884815916e 0x187e293861e916f) (w 0x23b21afc31306bd 0x115449748ed82a6 0xd4e18983529223 0x2122497c4571271)) (q (w 0xc541d4484988ca 0x22c622a88b08753 0x2332446c4531119 0x116442648cd88ca) (w 0x24e61fa894a909b 0x20ea33ec4590cf9 0x4bc498483b919e 0x15ae2b580029297)))) (q (q (q (w 0xa2b6c56d0005 0x159400145638ac6 0xe2b380028acb 0x5822b3c59902c1) (w 0x16740b045998b36 0x16762cf81608b37 0xc6a0b0c5a102c1 0x17c418d459f8bda)) (q (w 0x14a633685288637 0x15422d0c6850aa1 0x19dc2c445518d02 0x15fe32a857e8b13) (w 0x18d22c5c6310b15 0x19bc2fb45ed8cde 0x160e33785828be3 0x14a22d3c66f0b4d))) (q (q (w 0x19c42b145298cde 0x166633885988ac7 0x15922cfc6710b3d 0x19a42cd45658cd2) (w 0x17be33485ee8b37 0x1672001c64f0005 0x193c18d459d8c9e 0x17de31385fc8637)) (q (w 0x15aa2fec6270c35 0x189c2f9456b8c4e 0x16b62ee85ac8be7 0x422b6c5dd0ad9) (w 0x56c008415982b2 0x5760ae801082b7 0x422eec6ef0021 0x1cfc008461b8e66))))) (q (q (q (q (w 0x18c639d80108c4f 0x4231ac6cd0021 0x1a34008464f8e6e 0x26004816e8023) (w 0x5ba006c00d02dd 0xc5c23a400f801e 0x11d618b847682df 0x11d20b7c47d02dd)) (q (w 0x155c439447588fa 0x195616e888088ef 0x187a334c46312a9 0x4dc424461f88be) (w 0x19be2aa884c8cdb 0x106c1f681190725 0x154446486130c0a 0xa92338c9450cfe))) (q (q (w 0x240ae46778b9e 0x1340e4415d801a 0xacc0f181c88d03 0x1a1600580950572) (w 0x138a346c5790bbd 0x15cc27146cd90b2 0x19de33b858e8ddf 0x1542399c8cb023d)) (q (w 0x1d6c3ae892d0c8e 0x151c0f684d48e6f 0x1cfe167856e8e77 0xc02424c8dd09c5) (w 0x15b430746ef8dde 0x3c0048712909b 0x1ccc1c74713801a 0x222a399c05d073a)))) (q (q (q (w 0xb742a44873834e 0x255613c895a9103 0x4724adc4bf0d99 0xbfa4b7c8670b2a) (w 0x9e418449718bce 0xa1c146871292e7 0x1a3417f49758eae 0x137c2ea838a8d1b)) (q (w 0x240e25e890292ef 0x135a4bcc3d70a8d 0x9c0ac497b83ca 0x216642c84de92fb) (w 0x140c39dc73b0a85 0x2606281854292ff 0xe2c1d383510841 0x219c309860707da))) (q (q (w 0x33433449838cfe 0x33411882b2930b 0x1c4e3ab8712930f 0x11aa492c3571249) (w 0x22141f384150706 0x251443386131192 0xca24c4c3b30cfe 0x1932226c44d089e)) (q (w 0xf6c487444f8ade 0x262e0a482fe921f 0x13ca4c6c93f08dd 0xdbc1c5498f82de) (w 0x5c2b6499186e6 0x264e1c8838b007e 0xfac04083bd0c1e 0x188c222499587ce)))))) (q (q (q (q (q (w 0xfc1b046238bde 0x12a24cbc3910716 0x190a4ccc37906de 0xb7415a499b8ade) (w 0x18ae315846c933b 0x9224cfc0f10565 0xae415a89a184b6 0x2696444811c9347)) (q (w 0xf024d3c5df0605 0x19e24d4c425012a 0x2d41a949ab8586 0x26be19883e6935b) (w 0xfb420a80d91359 0x25c34249ad882e 0xacc0f086808d0b 0xb640de82b48d03))) (q (q (w 0x26ce1a884249363 0x2544dac36b0849 0xd661ac83c10016 0x2724dbc5210af1) (w 0x22606480cb0112 0x12cc25d837f12f5 0x166c2d481b2813b 0x265c2fd87248193)) (q (w 0xfcc198836f0bf7 0x25ee1e5839912ce 0x18022bac57510cd 0x108c21283a706a2) (w 0x2214215898c8c03 0x2bc1f6498d90ce 0x25ec23749b9876e 0x260c1c8811708e2)))) (q (q (q (w 0x154430284a70662 0x45e1cc8867110a 0x11ae21d83f108d5 0xffc1fec3fd0651) (w 0x1d5408b875c92f7 0xc3208bc7510e96 0x45c3a74983851e 0x45e3ac86f10ea6)) (q (w 0x221423781370d1d 0x1d4c3ae839910ce 0x45e37881170856 0x26324d4c9a90841) (w 0x263622586cf025a 0x13ca4ddc2c305fd 0x15bc0d884fd046e 0x26f638887550b5a))) (q (q (w 0x17d421d84fb0a65 0x138c0e7849d137a 0xd5448984ab09be 0x1cdc1cc84bf06b6) (w 0x11cc3a587550eba 0x19742bc86730ca2 0x1d6c4a286450cfe 0x1cde3af87610eb2)) (q (w 0x1d3a4dec1170ea6 0x16543008745130a 0x191433f865d10ce 0xc3a300c473128a) (w 0xbb414785491206 0x4e436786b10e92 0x1804092812d0266 0x19443ae83990eb2))))) (q (q (q (q (w 0x1bc43a9875f0af2 0x1d444de81170eb6 0x18061768548861f 0x45c187898d0e6d) (w 0x45e37887530ea2 0x1522187c363126d 0x151a39bc4d305c2 0x1d1249bc50505be)) (q (w 0xa443a486b11272 0x174347497592ea 0xe643a280b71076 0x1d3c3ac83310eba) (w 0x21fc499468f8ea6 0x4e436786b10e92 0x25d4347812d0266 0x1d3c198875d0732))) (q (q (w 0x1cdc38987530eb2 0x1d843a389370eb6 0xad404982488d1f 0x147434747498562) (w 0x1a3e3af85150a42 0x20ee24c84df0eb9 0x25d433e88e70e25 0x14ec26980b70a26)) (q (w 0xdc441d84b30e8a 0x1a42b685ff132e 0xe444dc835100c6 0x1c443a583310716) (w 0x19ec319885b0eb2 0x18b446e86290c22 0x112c367812d08de 0x10ac3ad8751127e)))) (q (q (q (w 0x1d4c0af868f0e9e 0x147429087470de2 0x1d7c08b85150ec2 0x4cc05489108cfb) (w 0xffc18783fc8d1f 0x1d741cc868f0d62 0x1d3c3ac815f0662 0x1d6c33e83ef0eae)) (q (w 0x45c28a851d0ec2 0x1d443af87530de2 0x1a42b685fe822f 0x26e41c8899700c6) (w 0x197427843fd8662 0x99c28443ff8cfe 0xfc44d686f084cf 0xecc4c4833107e6))) (q (q (w 0x188430b87110eaa 0x1d7c08b851f10ce 0x134c17885488a13 0x264c05887448cfb) (w 0xfb423383f30bea 0x1d541d9833107ce 0x10b421787110e96 0x185c30387530e9e)) (q (w 0x1d7c08b851f10ce 0x14243a741178eb2 0x45e3a98759022e 0x26ba25cc3510971) (w 0x142628f86830766 0x1082341c0a70239 0xc1a358c37f06fa 0x60c44546cf85b2)))))))) (q (q (q (q (q (q (q (w 0x89c2cc85ba8de3 0x13dc1278500844f 0x134c2a2459989e2 0x1c464bf83288b77) (w 0x1c4e42b89810651 0x138a3a2c4f90a25 0x167c2fc47478c5e 0x1d5618f84508ea3)) (q (w 0x1d5e10f82230add 0x13fa3acc0b70241 0x4723adc5f30cca 0x1d6a208c3e90822) (w 0x14e42998257079a 0x1d7605b89308a67 0x13da120c5bd0481 0x18bc23845bd8462))) (q (q (w 0xd14248476189be 0x222e0d784ae9077 0xe8c45b862f09c9 0x25d61d983e8927f) (w 0x151a08bc1170e99 0x29c485497f8a0a 0x26262b082a69303 0x45a4c6c5c504e9)) (q (w 0x25c1e041179276 0x26b60f485449277 0x26be1d18747116d 0x26f60b281690459) (w 0x6d206ac0d5082d 0x94a4dfc5670b4e 0x6240ec8377079e 0xae207ec0ff01fa)))) (q (q (q (w 0x145c48342538382 0xf3e2d781fe86ef 0x241e06b80db0ad9 0xb3417f82550a6d) (w 0x84410a85669383 0x256629389589387 0xa0615e828105fd 0x271615a825b0571)) (q (w 0xad24e3c0f10569 0x96c2a349c98382 0xd7e01f835e9397 0x72e10581cb0419) (w 0x25621280950841 0xf6e1ed83d30845 0x12ec25a837d06d1 0x26ae28d89aa86d3))) (q (q (w 0x219a4e6c2850611 0x24c15849cf8aba 0x7ac02a49d1856a 0x47a085c10b021a) (w 0x108a0f5c0d308be 0x97c12449d390ae 0x275e45481fe93ab 0xc0a2dcc5b90401)) (q (w 0x744475489b9136 0x276e0df89a293b3 0x5660ad81590419 0x1ff244dc27f1135) (w 0x1a624eec7890356 0x8f427a49df8746 0x278e2d3856693c3 0x1d4618887510671))))) (q (q (q (q (w 0x13d24f2c4990925 0x22a40fe49e78cb6 0x27ae11e827093d3 0x7f24b6c21b12d9) (w 0x11f447545af8b5e 0x14fc13348eb862e 0x14fe0f684d684cf 0x257c1e083d50849)) (q (w 0x27b61ea83c092bf 0x274a4f7c1770ff5 0x25e618f844712f2 0x27c611982c50545) (w 0xdf625a837d0975 0x27ce02f806d0d15 0x1bec4fac05b0d2d 0x233c08b49f393e6))) (q (q (w 0x15641cc8760919f 0x27de03688da8ec3 0x1a524f7c9ef0edd 0x27e63cf86f7026e) (w 0x1e0c37d80d10dad 0x1c2c06886e693f7 0x21c44fc49fd8f26 0x242e44b890a93ff)) (q (w 0x1e62500c399071d 0x50c3644a038436 0x24f24ffc9ff0dee 0x14fc15a493d8ab2) (w 0x168229fc37d096a 0x146c16188ff91fe 0x1e6403686f6940b 0x28262b585aa940f)))) (q (q (q (w 0x243134a0b8362 0x2202506c813001a 0x22507c4bd0856 0x572508c22b0452) (w 0x1c62509c22b0452 0x28563c6800d0012 0x824103804712f9 0x25f60078a14808f)) (q (w 0x285615a89d1008d 0x1c14004800d0bb9 0x1c7250bc705001e 0x1e8c004800d001e) (w 0x286604b84288e3b 0x286e3d283310f35 0x81a50ec2610561 0x1d220cac199032a))) (q (q (w 0xdfc26a4a1f85c2 0x288e2a385451443 0x28960dc84d30969 0x23d60db88f50569) (w 0x1f3a50ec2591439 0x1baa513c39b0746 0xe3a514c4310866 0xd5c1c54a2b8cf6)) (q (w 0x10a448e836a945b 0x1b6c22187f4945f 0x92415c4a299452 0x28ce23987749463) (w 0xc2251ac3310ee9 0x7045104a3785ae 0x98c50e85470a8a 0xda60e083689443)))))) (q (q (q (q (q (w 0x22c251cc1c10975 0x28a421c48b187ea 0x28a6146830c8873 0x288616b8a210611) (w 0x82a51dc2870611 0x1092012c0250052 0xaa014c36701de 0x11ba00ac349002a)) (q (w 0xb8c4e340ef8732 0x28fe16e8306947b 0x2906386851f0dfd 0x151206ac52701a9) (w 0x28fa521c50505be 0xd5c37f4a45851a 0x29261ab8418948f 0x2162525c0f10845))) (q (q (w 0x12aa42cc553097e 0x10c437f4a4d8356 0x221e4438200949f 0x1522528c51b0aa1) (w 0x21542a84a538856 0x208a42ac51d08e6 0xfd44004a5586ae 0xbac1834a578d8e)) (q (w 0xb9450b4a598452 0x70c43a4a5b85d2 0xa341438a1690eb 0x156c11286cc94bb) (w 0x1a0e09386828d9b 0x297e21584230871 0x298614782db0611 0x21c4345814b0e01)))) (q (q (q (w 0x10ac47e84e28297 0x1de41cc876890e3 0x99e1ef826691fb 0x524fcc14b13f1) (w 0x5345304015830e 0x256622f8958830f 0x572484c5531211 0x146c4f8415d801e)) (q (w 0xdde2a9837693e3 0x25aa22dc45b12e9 0x1154235496b88ca 0x21be22f886e88d7) (w 0x1d624bac4631371 0x11644e7446388c6 0x1d8622b87608eb3 0x3ba475c15711d5))) (q (q (w 0x149452640ef8ab2 0x262e2ae898a9373 0x1d6a22ac4551271 0xfd4347475b8906) (w 0x142622e85088d1f 0x25e249cc1531415 0x5a45104979864e 0x24962918924939f)) (q (w 0x26ba399c4650e65 0x155c4e049af8ab2 0x24ae290892a9383 0xff2338c4650ce1) (w 0x156448943fd88ca 0x11ae2aa846a9227 0x3ba500c4571401 0x157422a40ef88ae))))) (q (q (q (q (w 0x276e00589da88ab 0x24924b6c55b12d9 0x155c4d5492588ba 0x28162ab8a049357) (w 0x135242cc51710b1 0x15f40374a0b83ca 0x1e344be4a218aca 0x2936215842292fb)) (q (w 0x1252530c4730925 0xcc440e4a638662 0x266c24f4a658fa6 0x1a741ce87c4893f) (w 0x12d41be84d694cf 0x566007815886fb 0x8a41158a11001a 0x1f9c22d87d69423))) (q (q (w 0xd5c2574a699002 0x29b60e08a1494d7 0x1e2278c3b309e1 0x8a4367485d90ba) (w 0x1a9c1ce87d08d9f 0x29c602e876894df 0x144a2ecc59d0bb1 0x8ac1834a738932)) (q (w 0x13c07b4a75851a 0xaca027c9d1056a 0x1d1a07bc0f31432 0x57c1be47478746) (w 0x29de07884249433 0x1a2a53cc1410d15 0x1d5c2fa4a7b828e 0x29fe112868a94fb)))) (q (q (q (w 0x1bea027c41f009d 0x12442f43838706 0xdf40f484b49503 0x2a1610e868a9507) (w 0x10a2543c3310df5 0xe9c5264a8986a2 0x29e653c86c8949b 0x3cc0234a8b85b6)) (q (w 0x26561988994951b 0xe642ba85150e19 0x225c54586fb0aaa 0xb7438787010886) (w 0x2a2e38582db0d92 0xaca547c23d04e5 0x3c3574a9185be 0x1b0400486c1001a))) (q (q (w 0x3c004815a8d5f 0x34004872082b7 0x81a390c7c9001e 0x5dc3b44a9382fa) (w 0x34436d4a958f96 0x1f141ab87e68db7 0x1b6e06f86da952f 0x151254cc2dd0561)) (q (w 0x25c5174a9b85ba 0x2a7e02f87d0953b 0x2a86290851d0f21 0x2a8e05b80a70d75) (w 0x2a963b181ab0eed 0x3400780090e59 0x1bd40548784954f 0x2a43b54aa98d6a))))))) (q (q (q (q (q (q (w 0x1a72359caa30d66 0x42551c12f0266 0x1fe45534aab801a 0x3c004861a954f) (w 0xc2230dc807001a 0x3c506480785ce 0x12f41a884ac941b 0x27a64f485a0955b)) (q (w 0x212e077806d1095 0xe4a528c55314a1 0x9d2557c33100da 0xf44ec4ab1816e) (w 0xc12559c20103fa 0x15c4092827104f2 0xa7414d867f023e 0x344341429d8576))) (q (q (w 0x2ad610d83008d07 0x2ade13f813105fd 0x1f455cc23b04ed 0xa9402081b29577) (w 0xe0426b4abd8546 0x61412a81608703 0x1b446b4abf8906 0x200c2a987fe9583)) (q (w 0x2b1605386be9587 0x20fa534c61714d1 0x802563c21900b6 0xecc4f04ac982e6) (w 0x2b2e225854693c3 0x2b363f287d50db2 0x1bf444b80d11299 0x241441787a8959f)))) (q (q (q (w 0x241625f89b8905f 0x15e2568c3310721 0x10ec2f94ad38a2a 0x1cfe166873e95ab) (w 0x1f8a56bc1c11479 0xf40da4ad395a6 0x277e4ef890895b3 0x2b6e21f843b0be9)) (q (w 0x12ea56ec2250d31 0x2b64100436786ce 0x10fc56a4ad983fa 0x2b7e44b857895ab) (w 0x13841cf81d51059 0x1b43e04ae189ca 0x1f02572c6fd15c7 0x14c42374ae781de))) (q (q (w 0xde42664ae989c6 0x2bae32384aa899b 0x28024adc51712b5 0x110c36c4aed86a2) (w 0x2bbe15d82db06ee 0x2942578c0db0abd 0x2bce28d84bf15d6 0x1a324c4c9890b41)) (q (w 0x2812346c4590272 0x1a343eb4af5912e 0x2bde16185570a36 0x2b4c547811b0549) (w 0x155c28d85bf0b9a 0x46e3f1823d0586 0x2b4e4a681130bd1 0x73c2cd85a91579))))) (q (q (q (q (w 0x281409c85611356 0x1f6444b87d70b42 0xb0c2ab851b0e46 0x225c56982fe95f3) (w 0x155c28d811b0bbe 0x1f8c11e86fd0586 0x9ec57c411b8ed6 0x1bf40f9811b04fa)) (q (w 0x1e6c3b587e3047a 0x13ec30683ba8237 0x37c27984f70b3a 0x253432d81a701ae) (w 0x155c28d8945140a 0x9f413d88970586 0x1f643ee847315ee 0x8f437e879b0e46))) (q (q (w 0xbfa27dc76b0fc6 0x25342f485df0226 0x13ec08d41138af2 0x4e43eb411b8f0a) (w 0x2534135896e89f7 0x21b406f894c84d7 0x15a2306c6fd0faa 0xc2c18682e90516)) (q (w 0xb94142893290db 0x21b60a6886d050b 0xa1411582290ad1 0x16b40d94a0590da) (w 0x10fc1a384c70bea 0x139427182a30796 0x158442885751212 0x16841d180db11ba)))) (q (q (q (w 0x225c3eb894d14a2 0x154c28d87d90f62 0x7cc10787e10d32 0x1f8c3b586fd047a) (w 0x5c410245ad8f0a 0x1acc43c827700ae 0xa8c50281a10d76 0x216c2e285610db2)) (q (w 0x15544a685a101a2 0x8f428d88970fae 0x1bf42d6876b0fc6 0x221457442058f0a) (w 0x294443383a311ba 0x154c28d88970fae 0x16b610787e10d32 0x225c3eb85550bd1))) (q (q (w 0x1acc2d6830704f2 0xaec16486d9140a 0x8f437e851b040a 0x8163c2876b0fc6) (w 0x4cc36c8a050d75 0x110c2ba42c9825a 0x154c44b87d70746 0x2b4e059855e8b5b)) (q (w 0x1bf408d82c90409 0x8a412c85688237 0x81618583090456 0x15a208dc11b0fad) (w 0x294a574c2ef05e2 0x2214271846f097a 0x294e2f185e511ba 0x5fa53ec39f14f9)))))) (q (q (q (q (q (w 0x5fe1048207004e 0x1a6457bc96b0f81 0x2bee2ad87e095f3 0x225c3eb855d0cf1) (w 0x83c3f185210f36 0x2bfe1e4850095fb 0x1f8434c83a30d99 0x225c3eb8549097a)) (q (w 0xaec3f185210fca 0x15a2366cafd0f36 0x2cc13b4afd8a0a 0x159c3ee855f02f2) (w 0x35c06d82a3039e 0x25342e785c504f6 0x25142d086790226 0x148439187d90f62))) (q (q (w 0x2bec0c087e3047a 0x44c57485468227 0x13d41d384228227 0x25144a6865b019a) (w 0x1f8c11e85210c1a 0x44c57d84f90ed6 0x1f943cd88970dfa 0x44e3c2876b0236)) (q (w 0x21bc306c0570411 0x219c4a785950342 0x11cc3ee4ae981be 0x12c407580469603) (w 0x2ba43ea84210846 0xe9c2908b010fbe 0x251432d84f309ea 0x8f42a384f90a92)))) (q (q (q (w 0xaec3b587e30a42 0x1e6c08d87e515f6 0x225c36681130f0a 0x44e37e811b0f0a) (w 0x1f8c11e8521159d 0x2bec3cd82c10ed6 0x1e143cd81130db2 0x1e1411e87e28227)) (q (w 0xdb42f546cd8ed6 0x2cc01f8acf878a 0x105c236846f015a 0x2214498886f12b2) (w 0xa942e985950c42 0x1f5c29380df0aba 0x112c22687d50676 0x1f6c3ec87b1112e))) (q (q (w 0x2ba621586fd0e46 0x6cc05680b31411 0x14940e98039126a 0xa9415080ff0a9e) (w 0x17842c685cd0b12 0x157a01cc0d10bbe 0x47c05680b3006a 0x7642b380d1126a)) (q (w 0x174c2c5859501fe 0x9ec3f18521054a 0x1ec418082ff04fa 0x1e6c3b587230fb2) (w 0xe457d80d10856 0x1c8c3d88ae90db2 0x1bf43cd81f30ed6 0x2b3a01ac8970856))))) (q (q (q (q (w 0x11bc05680b3007a 0xaa44ac841708da 0x1874442811d023e 0x177c2f2858d0b9a) (w 0x256201cc0df0a4e 0xf401f82a9111e 0x47c05680b30abe 0x3fe06f8527023a)) (q (w 0x105c23683af07f5 0x163c2c688c90c52 0x5842fe87e301fe 0x1f643d8827d0ace) (w 0xcec05e876b0e46 0x1e6c2ae80df0a4e 0x159c110869883a7 0x1c8c3ec87b101fe))) (q (q (w 0x8841ab83a481ff 0x5843ab860b0366 0x17cc2fa859f0b56 0x11bc02283c506da) (w 0xaa44ac841708da 0x16342e788c90c52 0x74c18180ff0b1e 0x149c06f855d0072)) (q (w 0x11343ea833b0fae 0xb0415e86d90896 0x1f643d88035057e 0x7cc3b587230fb6) (w 0x225c21586fd0f36 0xafc1e286f0806b 0xdb420b826f08da 0x18a455b82810606)))) (q (q (q (w 0xe44d288c90ae2 0x15742c785910b1a 0x149c06f89310c3e 0x11343ea833b0fae) (w 0x1f6c3ec87b10896 0xe613f842b0e46 0x34434188990ced 0x9fc01c86d90582)) (q (w 0x225c01a86bb0d66 0x1dac3c286cd0226 0x1bf43cd811b0fca 0xd63cd86fd09f6) (w 0x1f5201cc52111ed 0x112c35d86b31296 0x14843f14045940a 0x44e2cb896a81ff))) (q (q (w 0x8a42b482e712fd 0x44c3e041d38456 0x3fc3eb8559112e 0x1f5c16487e10d32) (w 0x1e1417686d901a2 0x1bf401a811b0fca 0x148411e85e883b3 0x9e414787e30d66)) (q (w 0x1dac37e81d9060e 0x156444b878503a6 0x46c3f287e10fae 0x10cc2ba41d3806a) (w 0x34457b41d98a4e 0x18cc42d80450db2 0x10ac34c83a308de 0xb243f08559112e))))))))) (q (q (q (q (q (q (q (q (w 0xd43c286fd0fae 0xd608d87e503a6 0x157c03380b30241 0x270c2ca80d701b6) (w 0x1a3433c875904d6 0x9ec34640458272 0x225c3eb8045808a 0x1dac39187d90f62)) (q (w 0xb0c2ab851b0e9e 0x1e1437e87e50f36 0x6ac23a411b806a 0x5c00f8203092e) (w 0x270c2f685830176 0x9d44f582330476 0x128200fc17704e2 0x2ee24984970682))) (q (q (w 0x171411d8abb1299 0x13f427941d38b42 0x15ac31c816102de 0x5d40b9807d0ada) (w 0x8f428d89eb151e 0x80c08c82768443 0x9ae06b8af08477 0xc142b3820f1591)) (q (w 0x2cc092828f0abe 0x48c08f86bb015a 0x1c8c3ec87b110f2 0xaec162829b15c6) (w 0xa06135856684df 0x8ec163817502e6 0x22a44a782a313e2 0x146c2d085610b8a)))) (q (q (q (w 0x804107886c8543 0xe406886d91152 0x1bf428d85a10ac2 0x18e455f898e8553) (w 0x5d411089070ad6 0x21e435d82a902ee 0x165401c80d715c6 0x16842b085c510ce)) (q (w 0x6a428d867f0cba 0x8f415081ab0346 0x1f6439186fd0aaa 0x6a40d1826f0f62) (w 0x16842ca88a90542 0x15543f1823d10ce 0x1f643d888970fae 0xd43a7876b0e46))) (q (q (w 0x46c3c287e50a36 0x2b4569411b8dfa 0x9be0d588fe8443 0x157417e898b003d) (w 0x80410d87e0803f 0x68c0b0856b002e 0x8f415182770352 0x7c13e827b0fc6)) (q (w 0x179c45485c50c7a 0x168433f81d30b9e 0x1f643d88945008a 0x1f5c2ae88970e46) (w 0x1e1407f876b02ee 0x7e3cd80350e9e 0x1162798aff09ed 0x15bc2f6866702de))))) (q (q (q (q (w 0x7c3ee41d38ace 0xf341e8888c803f 0x13d427c8501159a 0xa6c00b856b0102) (w 0x7f410086670352 0xbe417b81610ade 0x8f44f5827704fa 0x196c45485c50fc6)) (q (w 0x1ec40bb89450b42 0x225c29587230fb2 0xafc15d87d70aba 0x3fc3ee82c1057a) (w 0x1dac3c2879b003e 0x7e08d80350e9e 0x1a62154c1190df9 0x9dc1548201043a))) (q (q (w 0x17143f1823d0072 0x25142d085cf1152 0x1f842ac876b02ee 0x1d3c44b87850fba) (w 0x15aa160c7d7006a 0xb02162c06700c2 0x7f2160c78501fe 0xe960eb82c98346)) (q (w 0x22a44a782a90405 0x17c419c42a98b42 0x2b841cc83a10c92 0xebe2ac849509ca) (w 0x2acc2e580a30505 0x5c1d7849d0b3a 0x28e12881770402 0x83c0fb829d0df9)))) (q (q (q (w 0x9dc15481ab0146 0x18f432883a513d6 0x15e42ca88a90b8a 0x156443385a10cfe) (w 0x5dc3f1823d0fc2 0x1e1439187d90f62 0x14ac01a874f0ed6 0xbd43eb88970236)) (q (w 0x3fc3ee82c1003e 0x1acc37e401f8f0a 0x28e43481fe806b 0x46e2cf861907f5) (w 0xe2a14ec1ab0545 0x17d41b0832d072e 0x86c4d542a98bfe 0xcb623984f68583))) (q (q (w 0x12ba1b0c44f099d 0xe9623989450c8a 0xebe2b786430175 0xf3628b85190fdd) (w 0x1a921fdc5150fe5 0x1614073444d8732 0x21a410140e78aca 0xc541f6444f8242)) (q (w 0x82c08b44958622 0x83c02b817103f2 0x2dc4518668822f 0x13d62ec82d283f3) (w 0xfea202c4051235 0x145441043fb8a32 0xcc42bb44fb8a2e 0x15e613d85668a9f)))))) (q (q (q (q (q (w 0x160e031806901cd 0x209a2c2c05d11b5 0xca2c4c5550ab2 0x113434b4597869e) (w 0x7044b4444d944e 0x1fd428f88288b3f 0x145c3fe45cd87f6 0x17861cd87c28bb3)) (q (w 0x1ab22f6c9190de5 0x4822f8c6b30156 0x86c33c45fd80da 0x56e006815a8c17) (w 0x186628f85231041 0xfa230ec177114d 0x213c4b78617080e 0x148c3fe440790ce))) (q (q (w 0x1f3428e87d08c3f 0xac445c81c88cef 0x1a5e4098a0c8d1b 0x19aa35dc8490b25) (w 0x254a335c0510962 0x147440546cd8436 0x1b3431780ee8de3 0x3bc317893c8eb3)) (q (w 0x212610d8a068c5f 0x209a434ca4f0e1d 0x1f8a436c6e705a2 0xe6c33748798a2a) (w 0x7440c284f48cdf 0x1fa4311488d84a2 0x15742ac87a8911f 0x110421e85f49147)))) (q (q (q (w 0x5dc4438ad0914f 0x1f5405b876c910f 0x23de06c85ea9173 0x159a47fc59503d5) (w 0x10120c6c55f031a 0x18442084405881a 0x1046319862910b6 0x1016208840508d9)) (q (w 0x15d4464836d0831 0x1fca208c42f128a 0x186630c87ef0a3a 0x2aaa39fc73f15b5) (w 0x1d8a48cc009001e 0x14843e8491b81be 0x1d6e1a2875a9297 0x182a2e0c5c104ed))) (q (q (w 0x8f44a6460b8ab6 0x25a628e870c92a7 0x26524bfc9f303fd 0x298a4c7c67b0c22) (w 0x148c411499582ee 0x125a1e6c3cd0fea 0x14643f84a098662 0xf42b54a0d904e)) (q (w 0x1f3425f87ce949f 0x24007863494c7 0xbbc4be4635801a 0x112c2a442f185e2) (w 0x2400786309557 0x50c36b4631801a 0x8f41d984f69577 0x384071856a9593))))) (q (q (q (q (w 0x38e2e4828281c3 0x109e1a8842b084d 0x255a2e4c3ab0bd5 0xd7420d49578356) (w 0x1dfa1aec52301ba 0x7840ad4acd8a42 0x2b4e0bb8a60959f 0x2a843ca85251041)) (q (w 0x1f8c28e87de95c3 0x2ba628e882295c7 0x2bc6219888903d5 0x2bde09681370d11) (w 0x2bee0b482e71445 0x47c542ca850e15 0x2bfe454885b0402 0x207a581c1370d25))) (q (q (w 0x2732582c7930356 0x2bdc53c49cd85ce 0x1e0c03686f494f3 0x1c04068896a95ef) (w 0x2c1e092814d0dba 0x1c324a9c52112a5 0x146c4144b098a42 0x14543ca4b0b8a42)) (q (w 0x1fb2585cb0b0f2e 0x12f44314b0d8a32 0x4a436e48638342 0x147c2938794961f) (w 0x4e409986b69623 0x1e1c29087f29627 0x5243564b159622 0x147c3634b178272)))) (q (q (q (w 0xfd42024b198d7a 0x10161fa80a9080e 0x3c00680090e51 0x4dc0998686880f) (w 0x18c640786308e53 0x1c2258dc3311031 0x148c524496992d2 0x101e3f584069493)) (q (w 0x246258ec15b1531 0x29ec356469f8d3e 0x7a411647298e52 0x209c22186e683d3) (w 0x24661fa86c2845b 0x20a2531ca630fa5 0x24ea53dc4fb15d2 0x112c52582b312f2))) (q (q (w 0x40c0a7493b81e2 0x2c7e1cc885095d3 0x2c863cb80df0fe9 0x2c8e3e8839b0d4d) (w 0x28ae314839b1455 0x16ea4d6c9ad1445 0x84c0b045bb85d6 0x2c9e0698786964b)) (q (w 0x83c1824b298da6 0x2cb61d189089657 0x19d207fc0ff0f09 0x14543a14675897e) (w 0x21de43b81fe965f 0x1f9231ac6e10c69 0x2744d44b318a2a 0x1f82599c32306c6))))))) (q (q (q (q (q (q (w 0x1fc259ac6c507ea 0xfd43c24b3786ee 0x2a7c35347858d6a 0x7be0f78380953f) (w 0x2afa1c0c1f3105d 0xb8c178482f82a2 0x2afe2308ad085e3 0xd72516c45d1459)) (q (w 0x1184557435d88be 0x2abe2328ac088bf 0xa72432c55b10c9 0x11fc24f429d8a4a) (w 0x278628f89e0893f 0x1332137c52504dd 0x1ecc44744cd8902 0x223e09a8ac68f67))) (q (q (w 0x255a560c51f1591 0x12041b049578a46 0x116622c89a486c3 0x212a49fc559127d) (w 0x554452484b88ae 0x269623289f6914b 0x24ea229c45315e1 0x13c15a493b85c6)) (q (w 0x44e2328112809f 0x263a232c55914a5 0x1174524446188c2 0x1b362ad86cc88bb) (w 0x1d624adc55312b5 0x4b422947598ab6 0xe9628e83a488a7 0x257a154c4570551)))) (q (q (q (w 0xc8c4da404b8096 0xf5651783c107aa 0x2c7222bc1e502b5 0x7840e4498f82ba) (w 0x27de25f87fc936b 0x1c1a025c00b0095 0x14843494a49950e 0x148435a4a538d4e)) (q (w 0x181455f4a878d8e 0x4be0978688958f 0x1bac02d812903d5 0x7ae38786a90fea) (w 0x271a344c6ab0d59 0xb9455346ab85b6 0x1a24093812e8dd7 0x4be24a87b0824f))) (q (q (w 0x9020f6c1ed06f9 0x2c3c38042418006 0x22aa1beca790d3a 0x843a8449585d2) (w 0x145441340218926 0x1b2409d868a8ea3 0xa8a09dc1270d12 0x15b2344c2bb0342)) (q (w 0x2c2437a405980b2 0x25f429086969157 0x206c290878e92fb 0x1e242908800938f) (w 0x2b26290879294f3 0x8ac1864ad1904a 0x294050805895e3 0x1e2429287fc80b3))))) (q (q (q (q (w 0x2960b881ca8143 0x56a0e5c137116d 0xe6455f4b09836e 0x51e0a38694961f) (w 0x21260fe88490405 0x5263bf81490d69 0xacc0d082bb11dd 0x147c3e14b1d8572)) (q (w 0x1bc44094b398fa2 0x16be2d783008de3 0x10941d3842b0c55 0x252c3c1462b8852) (w 0x51e0a386b69297 0x1ade0778757114d 0x1eaa0e1c1c306cd 0x1bea1b3c7a70a3a))) (q (q (w 0x108a59dc7990272 0x4e43834b3d8896 0x5c5274b3f8f4a 0x55c27b4a4f82c2) (w 0xecc196415582aa 0x272e12f89ca865b 0x1f9250dca1b0f31 0x147440b487990f2)) (q (w 0x178434d4b419036 0x1c1409c87a28bc3 0x17261db85c89687 0x257e00580f512bd) (w 0xd961b280f50849 0x2d16432821b1129 0xd2539c27914e5 0xa4c28940358be2)))) (q (q (q (w 0x5b40b3848b090e 0x1ad409e86d28527 0x17c659b87ee827b 0x105e44b80df082d) (w 0x1c0235ac05d0d51 0x2a8e39486bf1546 0x1e9a59bcb3b0f89 0x1e7259dc7fd0272)) (q (w 0x1c225a3c6ff0272 0x4dc34d4b3b9676 0x1c2409b86a29693 0x2adc05388389697) (w 0x28ac2374839912e 0x28ae44b839b00be 0x2c5c35f81450d39 0x5dc2da8202828b))) (q (q (w 0x2d1c3f345b5912e 0xe6c444896a962f 0x27dc3ff4889912e 0x2bc61458af093ef) (w 0x1aa25a6c3571259 0x4ac3804b4f92d6 0x27fe4ff879f0dba 0x105a3aac31d0ea9)) (q (w 0x86c17e44178a4e 0x5140a3879e96a3 0x51e55d8798828b 0x1a42435c86b0f51) (w 0x257255dc6a102ee 0x1bd24aec8970736 0x2d4e3bf87890272 0x200a5aac399103d)))))) (q (q (q (q (q (w 0xa4406549f793ee 0x257609b895c96af 0xdfe1bf837b1181 0x2d6640c81770ef1) (w 0x1f122c4c5891585 0x50c3ff4147828e 0x225c4914ac38dce 0x291e52387089247)) (q (w 0x47241bc8371569 0x225c090411d912e 0xf9e44b83e68243 0x11b2238c89708e1) (w 0x225c08f446d912e 0x48e44b8122823f 0x105220cc8970831 0x225c2374415912e))) (q (q (w 0xfae44b83ea88df 0xfa21f6c89707d9 0x225c20d43e9912e 0xe3e44b838e8837) (w 0xe321c8c8970721 0x225c1c5438d912e 0xe4e44b83928717 0x236a43ec89710f9)) (q (w 0x225c46b48db912e 0x20fe44b883e91af 0x22da427c897109d 0x225c49a48b7912e) (w 0x17a644b85e8926b 0x16824bbc89712ed 0x225c33f45a1912e 0x251644b89448cff)))) (q (q (q (w 0x1542433c89710cd 0x225c4cb4551912e 0x264e44b8992932f 0x25ba4a7c897129d) (w 0x225c4c8496f912e 0x17ee44b85fa9323 0x26ba4dbc897136d 0x225c4d549af912e)) (q (w 0x214644b88509357 0x216206ac89701a9 0x225c42a4859912e 0xffe44b83fe90ab) (w 0x24fa2bac8970ae9 0x225c4a6493f912e 0x1a0e44b8682929b 0x2bca528c89714a1))) (q (q (w 0x225c1374af3912e 0x256e44b895a84df 0x19e2160c8970581 0x225c1504679912e) (w 0x76644b81d88543 0xe92232c89708c9 0x225c4f443a5912e 0x187644b861c93d3)) (q (w 0x45a443c897110d 0x225c2084117912e 0x262644b89888823 0x1612447c897111d) (w 0x225c57f4585912e 0x101644b840495ff 0x182a4c0c8971301 0x225c4a9460b912e))))) (q (q (q (q (w 0x21de44b887692a7 0x113a33ac8970ce9 0x225c4a3444f912e 0x4be44b812e928f) (w 0x250a58fc897163d 0x225c2fe4943912e 0x18ae44b862a8bfb 0x219a0e5c8970395)) (q (w 0x1564412489791fe 0x2d6e0bb88d691ff 0x1bca5aec61707d5 0xfb201ac6b3006a) (w 0x5dc55746b39142 0x1dac5ad87dc9143 0xa1c3a44b5b8dfa 0x2d8651f8b5f85ba))) (q (q (w 0x2d8414388bb1611 0x2c2651f82dd148a 0x4825b1c05d0241 0x8943534b6580b6) (w 0x174112887c96cf 0xfdc1fc85f496d3 0xfe61078a2887ef 0x1944237837909c5)) (q (w 0xe425b5c39f0c52 0x10bc2374b6d80da 0xe8c03c4b6f872a 0x2dce1d186a696e3) (w 0xdda5bac05d0fa1 0x232c1c84b778856 0x2dee232830296f3 0x4825bec0d1023d)))) (q (q (q (w 0x2dfe02d80a38146 0x2e061e380850bd5 0xdc0ee80130319 0x1dc03c811f00fa) (w 0x4e128805b0242 0x10400e818513b1 0x47c10081ff00fa 0x94442d88a90242)) (q (w 0xde463846e803b 0x20a203cc18f093d 0xaec25e85310a92 0x74180407d8856) (w 0xbf200ec5e70606 0x15ac0b0827b057a 0x5cc0ba81a30352 0x179c454820103fe))) (q (q (w 0x1c3409b86a6831b 0xbf642d85a083bb 0x292c2e6449f8246 0x22cc4a248c79616) (w 0x7760ee880093b3 0x1f44525c7330d4d 0xd44066870d104a 0x77440988af167a)) (q (w 0x2e0e1e988c7063e 0x2e0c58a82e30a8d 0xf761e988c707ba 0xe6449783311035) (w 0xfbc0ee87d1104a 0x20043f183510a9a 0x2c2c53b85cc918f 0x2e0e2868546925f)))))))) (q (q (q (q (q (q (q (w 0x804181888d0601 0x164c2c688930bbe 0x86c036811f10ee 0xb8c5c1488d8a9a) (w 0xc3a497c8c7125e 0x26a458a4b8382be 0xf761ee88c7125e 0x173417181c50569)) (q (w 0xa60148b1501da 0x2002076c1ab129d 0x14a439241c58732 0x231e10c86a68a53) (w 0x20ca202c5590809 0x75c2b74833843a 0x2e160af84b4925f 0xe3a5bbc2bb16ed))) (q (q (w 0xecc49145d58baa 0x228c3cf49238a3e 0x3440fc48a39242 0xecc20d41f9847a) (w 0x2e1e13085469243 0x2e2600f89370ad1 0x2e2e304885b023d 0x3341c588cb0cd1)) (q (w 0x2e36210842306a2 0x566006800902b1 0x2de602e8b7916c5 0x1e4a50eca1d0e91) (w 0x1444af4b8f847a 0x7541534b918392 0x8f413b42a783be 0x2de605b8b789727)))) (q (q (q (w 0x28c600580511461 0xd440668b8b071d 0x71a5c5c42113a6 0x2b7c4d341c79722) (w 0x2e4602d811e934f 0xfb25cac8570a8d 0x51c2d74b978766 0x2e663cc88a30576)) (q (w 0x1f140a3844d1189 0x22145cc85490856 0x2a5410d81fd0b6e 0x24ec0d081c10e9a) (w 0x1e6445187c1096a 0x1f0c29087830f9e 0x231633b87d10a3e 0x151a49dc41f0975))) (q (q (w 0x274449d8b9993aa 0x226a49dc2b50562 0x1e0a44dc0a70262 0x147c3e185211276) (w 0x11343e2493b8fa2 0xc042f188dd09c6 0x22fa5cdc7cf0436 0x654289819d032e)) (q (w 0x1c840a38b9b0e9a 0xaec29e82e305be 0x1e0c3cc88a31276 0x134c25e87d10a42) (w 0x10920cac677118a 0x26a20cbc541055a 0x1f0c390c5470a06 0x138245fc7d10a3e))))) (q (q (q (q (w 0x177c328830314e6 0x210c54a81fc9277 0x14ec22581471276 0x1d3410d8197117e) (w 0x6540d084b10382 0x1f0c3c188c5097a 0x228c3e8851f0a42 0x57c33b87cf0f32)) (q (w 0x6560988838828f 0x15420cbcb0d1039 0x185c1f6474d91ba 0x22fe4f389449073) (w 0x10d420d835d11ed 0xccc19588c9086e 0xd5c3388945124a 0x120c23e83fe8657))) (q (q (w 0x54c0ab84ae8667 0xccc188832a86bb 0x19141ae83b30ce2 0xcae28c8357128a) (w 0x106c091838907d9 0x1c00580708667 0xd764b885a080e3 0x10d637e8ae5023d)) (q (w 0x1a643eb81370df9 0x231616d82b4886f 0x6dc16c82291429 0x24ee323855091ef) (w 0x12fc2a98adf1281 0xe8c3eb49418a2e 0x219403683ce92e3 0x2bbc3eb43cf8436)))) (q (q (q (w 0x226e10d889a93cf 0x88250acae50e9d 0x2d6c08f80cf819e 0x10dc3d887230dfa) (w 0xd2c0154a738ed6 0xe8c5b885b90322 0x87410085b70b02 0x29cc2bd87d70ab2)) (q (w 0x5dc10085b70b2a 0x28545ad80a70166 0x10dc3a78699043a 0x4a015c6fd0ed6) (w 0x1e6c5a288c312e2 0xac36c89491146 0x7c37e8b5b006a 0x10dc3d887230fb2))) (q (q (w 0x8042db85950b02 0x1dac0bb8699043a 0x4e3ee8a150e9e 0x11ba015c0970491) (w 0x545b841918746 0x8842bd87d70396 0x20cc5a28041014e 0x1bf45728435111e)) (q (w 0x156c3b587b10e46 0x177c421858d0436 0x179444285e30afe 0x1d3c009827910ca) (w 0x2d6a00ac699086e 0x1a6410e8ae5086e 0xa3c01a434b8e9e 0x543cd80130696)))))) (q (q (q (q (q (w 0x561cc84708027 0xd2e21b83ef0fae 0x15a45c482df009d 0x2b5c42f82090326) (w 0x7c0e0815f0976 0x15c50087d6886b 0x57c25d8351086a 0x1f540e08b8509a6)) (q (w 0x4c56f851f15c6 0x10d600f867b1146 0x1f022bdcae315bd 0x21e456f4435886a) (w 0x5fa21ac8a3086a 0x5a40b1874903ce 0x4c2bfc1c11432 0x23ec4f245b9803e))) (q (q (w 0x1f5a2f1c5130fba 0x13840b0834515aa 0x14d417b82cf09c6 0x18f42f184f90cea) (w 0x16e43ef84bf0cfe 0x228c3d887230fb2 0x1dac13d827d04f2 0x10d433986510f36)) (q (w 0x16e63f188790fca 0x228c2dc834b0f81 0xd2e3f184350c52 0x193441688550fb9) (w 0x24f427281db0eae 0x11c408d8347067e 0x10f422087c10732 0x10dc3d887230fb2)))) (q (q (q (w 0xd2c295865104f6 0x9fc3f184350c52 0x2b9c451879b0ed6 0x10d431484370fae) (w 0x138a08dc6d90fc6 0x13d40ef87d70746 0x3e434c82250602 0x19441a5852b0236)) (q (w 0x9f413d84350bbe 0x1dac21b87230fb2 0x1e6c451801f052a 0x704472411b8fc6) (w 0xd2e2df857b04e2 0x10dc2ef8add0605 0x10d6451879b0236 0x217a2dcc51f15bd))) (q (q (w 0x1bf40c9811f00ae 0x3342dc87d5151a 0xb7c118856904a6 0xd2c13881c105c2) (w 0x10d42c685bf0af6 0x7c009876b086e 0xd2e08d87e31146 0xd2c43c8add134d)) (q (w 0x10dc451879b0236 0xd2e50280348237 0x10d621b85ad0d31 0xe8c0c88a0f09c5) (w 0x28fc10786990b5b 0x1f9454c81b70caa 0x1b6401a87d7086a 0x9c413a82310696))))) (q (q (q (q (w 0x4c3b58437003e 0x237433f85710236 0x147443388850aa2 0x8ac57e434b8fbe) (w 0x1b3c16e8a3f1446 0x83c4ef443584f2 0x10d43f28aef060e 0xd2c3eb82790fbe)) (q (w 0x15442bd88dd0ce6 0x147408d801f0026 0x15643eb434b8fbe 0xd2e3f1834b086b) (w 0x23dc0e082dd1431 0x70447b8a188b73 0x46c00f80130696 0x57c02784ba8b7f))) (q (q (w 0x8142df89cb0206 0x16e44e482b10e92 0x4c08d834b0382 0x12f454d411b803e) (w 0xe7408984e310f2 0x47c2c987c111ba 0x247c06686fd086a 0x22d42b489c90d32)) (q (w 0x81c02b820f0456 0x10dc0e0885f11ee 0x7c00981f3052a 0x2be2102c11b02e2) (w 0x2b8c21a88670b2a 0x33410284370dfa 0x97c53a815a8697 0x12aa2dcc1b71446)))) (q (q (q (w 0x16e43f284bf1602 0x2b8c21a85510c8e 0xacc15a81a10fc6 0x7c00987db0696) (w 0x1f921a5c2050fbe 0x8143ef82dd13ce 0x154c4ec801f0696 0xd2c16e87e50a2e)) (q (w 0x81610287df003e 0x10dc15d8add0601 0x81445185df0f36 0x5a42828a228697) (w 0xe8c4388190886b 0x228c21b8699044a 0x194431482050f36 0x894596434b8696))) (q (q (w 0x1e6c1a587e50d32 0x15ec3eb8651040a 0xd2e10288a3094e 0x1c408f89a10b3d) (w 0xc042ef858d0dfa 0x10dc49b87490576 0x15c102879b1146 0x704103820f10be)) (q (w 0x1f7c08d8171003e 0x2a0a038c0130696 0x7c0e0820702be 0xd2c3ef811b02e2) (w 0x107c1b442058026 0x12ec54085411392 0x1c40af81c1096a 0x5c400f8013040a))))))) (q (q (q (q (q (q (w 0x4e1a587df0236 0x1c616f891f0a89 0x2ea08dc97b0a25 0x181c43340bb84d2) (w 0x4e00987e0840b 0x1ddc1d983570835 0xd2e3bd876d0ed2 0x1bca28bc9d90a71)) (q (w 0xfc2f54553826e 0x3544ac8081078a 0x47c00b86210822 0x3444b788670b2a) (w 0x3562ba884f0686 0x15ee3d5851f0f39 0x167e1f883f30be9 0xc2c1848199159d))) (q (q (w 0x155422185748b7f 0x17ae5ae88668bc7 0x264c2ff464d8662 0xf9c18c83ad132e) (w 0x149433d861108c2 0x11c442886290a4e 0x146c28b43198662 0x147c44b43ad8586)) (q (w 0x145e451894488c3 0x118a2ffc93b095d 0x19d63bd870d03ba 0x1a663f880df0f25) (w 0x1682367cb130f3d 0x8f44a746d992a2 0x1d3e10d81fc8e47 0xc4c18b84a90f75)))) (q (q (q (w 0xfb41e283bc8f37 0xf4427f47c187d6 0x19cc16183ad0a6a 0x15cc36644ff95be) (w 0xafc140811e8ae7 0x216c059827b04fa 0x168446d89a70cf2 0x159a140c2f51146)) (q (w 0x46411082a5057a 0x17a413585788fab 0x158445287d512de 0x15e617a88a30b42) (w 0xafc13e806300d2 0x177c18083030502 0xa0617a88a315be 0x47a3eac8ff1001))) (q (q (w 0x1f5e02d83a30d76 0x28ba2eac5d509c5 0x1f6e00580f30d0a 0xc240cc82630d2d) (w 0x15cc55a47e58616 0x20b62258a768ae7 0x21c6570815f0975 0x654363802d16ad)) (q (w 0x40422b87ab0ef6 0x150c15d82ed05de 0xf74409854d0a8e 0xf041ec8871019a) (w 0x1c34313842111f2 0x2c542258425012a 0x182442d8674805b 0x1a9c02e87e3071e))))) (q (q (q (q (w 0xb41a8870d0fa2 0xb40e28824805b 0xe6c53c402d8fa2 0xd8c4d4409594a6) (w 0x2543c141c58646 0x6642818512812b 0x2112177c2f1033a 0x22ac32b8a79110a)) (q (w 0xfbc48784bd09c6 0x21fc2a6820f05de 0x233a177c7930a56 0x29e40238139111a) (w 0x3ac45788ab0962 0x243c1ed83d3019a 0x1e0c38b878b01f2 0xbbc3c9852b10fe))) (q (q (w 0x2b840e28329012a 0xd8e58a844b0f1a 0x30c52987850cd9 0x5f4012820b0046) (w 0x22ac09c888d119e 0x153406680e9020a 0x1c5c3c58b1101f2 0xf64085402390fe)) (q (w 0x2c542258023167a 0x148417887930a56 0x1ccc5294023805a 0xbbc0118782804b) (w 0x2b840e28329012a 0x14841b18a790f1a 0x8e58a844b005a 0x12c42b98a93119d)))) (q (q (q (w 0xefc2a18719097a 0x40459e842507ae 0xbbc53c8023024a 0xaec43f82f10f26) (w 0x714194852b0a9a 0x1e0c04a844b0f1a 0xb42908b1515c2 0x4e4185877e8047)) (q (w 0x233c57b8b8b024a 0x11e3c1878d008e 0x1b4061c20d119d 0x83c0c985d500ae) (w 0xd442588a79008e 0x22bc4be87931156 0xf5c28384bd01d6 0x8c2a3854912f2))) (q (q (w 0x71419480950f06 0x112c570854d0cfa 0xb4290878d162a 0x1d8c0ca8a868047) (w 0x150c287850d0196 0x414080802f1156 0x2c442a680cd01d2 0xaec58a844b0046)) (q (w 0x1484178852b10fe 0x943c9402f805a 0x14ac43f8a790272 0xbc212878306a2) (w 0xb42908b150896 0x24404680c6804b 0xc44bd82910782 0x482023c31f063a)))))) (q (q (q (q (q (w 0x22642c6823f0b06 0x2adc053827f0bbe 0x1d8c09885210a9a 0x1e345888047150e) (w 0x9429087170f02 0x21fc15d802301f2 0x1e0c59e82f10a56 0xb42908b15005e)) (q (w 0x2c5422585491156 0x1a3c198878e804b 0x1e4c1cc854d01fe 0x29e43c18a870a42) (w 0xbe455802d0a42 0x24cc5c681390efd 0x1d8c07f88ab0662 0xbc02382910f1e))) (q (q (w 0x25f453c87830732 0x19f43c6853d0a0a 0x1e4c58a844b0046 0xb42908ae1004a) (w 0xbc5658b14805f 0x87c13d8078811b 0x259c49e830105fe 0x1e0c46e86050bbe)) (q (w 0x19a41a885930b1a 0x3343b180ff1352 0xcec18f87170a9a 0x112c53c81390576) (w 0x246295887f162a 0xbc404880471679 0x8c3c68b15011a 0x14840128793097a)))) (q (q (q (w 0x2da45294023805a 0x21fc0988aa90f06 0x1e4c295854d0576 0x8c543802d0a42) (w 0xbc58a844b0a8e 0x147c20340239156 0x22e45bf40258d2e 0x2a6a016c69b0dfe)) (q (w 0x74319402f93aa 0x1b42a6821b01de 0x47c2098a00811b 0x18cc314885b0cf6) (w 0x1b428f882501de 0x29c41f40919672 0x64c42f409584fe 0x1d22065c1c10412))) (q (q (w 0xe8c22986e905c6 0x17342a688250d4e 0x18640e088010fe6 0x57c51240e9962a) (w 0x173449b80e88203 0x24dc2e640e9962a 0x4040ac4105962a 0x3a402b80cb020a)) (q (w 0x2c5430c88130b9a 0x138c41240e98e1a 0x10cc0484101897a 0x4e407488cf0fe6) (w 0x402082c8010e1a 0x1f5c353410b8a9a 0x15342a484bd104a 0x4e407488cf118e))))) (q (q (q (q (w 0x1ba417188010e1a 0x103458a85cd020a 0x233c3f980910fe6 0x2004386813901d2) (w 0x47402c83f681d3 0x290458c86a7023e 0x10bc21986e9029a 0x22142378471081a)) (q (w 0x1cf42a6810b0cae 0x20043f988110f7e 0x24043f281251102 0x3a42bd873705ba) (w 0x2dcc58a85cd0c32 0x138a02cc8251002 0x1642c988dd16e6 0x220425e88010a9a))) (q (q (w 0x1734074857b104a 0x291434b4059962a 0x164107830704c6 0x15ec16e89010e6e) (w 0x18642e68b1501d2 0x3a62a08b8480b3 0x1a9a082c1c114da 0x4144678825043a)) (q (w 0x18642e68b15041e 0x2374085410580b2 0x20042a6846f0c5a 0x41608280590856) (w 0x10ac40080910fe5 0x1663868059119e 0x2e12048c3ef0a25 0x2dcc082410b8382)))) (q (q (q (w 0x2c5402c88250216 0x1660ee88010c32 0x147c3f382f5168d 0x2874184410580b2) (w 0x494082857b05ba 0x2c5430c81c10b9a 0x1f9c3a38190820b 0x272c038842b097a)) (q (w 0x1fc41078a130d36 0xb7454c8a6d13a2 0x1c60e087eb0a9a 0x13d41ef80f908a1) (w 0x12f40ef818f0a8a 0x18b446e84e309ca 0x1534215837f0322 0x2e6412883a3052a))) (q (q (w 0xe8c2328b7b0602 0x1c9c3f483fb0a9a 0x173408280710af6 0x83c0e089d10562) (w 0x2c5430c8a6d0fe2 0x147c3f380590a3e 0x16428f869b00b2 0x57c024836880e3)) (q (w 0xb7c17080250196 0x2c5430c85cd00e2 0x1264de8248804b 0x2c52038c8151265) (w 0x56a082c5cd16be 0x16428f87eb051a 0xa1c30c8b15037a 0x21f413688c28217)))))))))) (q (q (q (q (q (w 0x64e09a869a82fb 0xac406681a110ed 0x47a0cac54d163a 0x65406682bb106e) (w 0x65610d854d163a 0x233a0bec54d02f9 0x83c0d08025005a 0x42c1848125147e)) (q (w 0x147c2e68b1505ba 0x94024402d80b2 0xb7401689d10562 0x412085cb150b9a) (w 0x42c51f402d805a 0xb62e68b15005a 0x235a082c06d0725 0x134408d410b80b6))) (q (q (w 0x46e1448a430a0a 0x86402d889511bd 0x2abc59c41c58a9a 0x1db43f681771172) (w 0x16428f87f10436 0x94467802d0af6 0x16428f81931482 0x96016857b1482)) (q (w 0xb605b86b308c5 0x1662ad813516d1 0x1c020c9c39912b5 0x1c2a106c70b0ab2) (w 0x156440c427f8ab2 0xbc646a87fa85df 0x184c4278a4d07d1 0x86c48443638cfe)))) (q (q (q (w 0xf4e1988b9686ff 0x1c2c1ebc21b0ded 0xf76451886687b7 0x1c421fbcb350ffd) (w 0x21b418043fb8646 0x86c3d6440d8f52 0x280c3e74413904e 0x1196434870088a3)) (q (w 0x141e2fe88cb0209 0x1fe2286c06d0e0d 0x299c3ff451f9686 0x86c4d3453d889a) (w 0x15ee0e084b48ae7 0x42a2e6c2fd10dd 0x42e34e882b1546 0x1a822eac34500f1))) (q (q (w 0x2ac1f5462d80b6 0x40c027465787ea 0xb7454c899d1396 0x10e621c8376809f) (w 0x19f63e785590f89 0x922347c2ad1519 0x5a450f46b39396 0x1cce07a86268e33)) (q (w 0x1cde505871909a9 0xe641ea80cd08b1 0x1c00286190a9a 0x774412842b0cee) (w 0xd640098801016e 0x1dec18f831d0c32 0x215c38843598e1a 0x29ec30c86f106b2))))) (q (w 0x33452589688e8f 0x26a433b83d506a2 0x77441287470646 0xd6442b8007000a) (w 0x1653d86190de2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,128651921154162),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80273610948624),(9,86),(10,106390195001530327132397600),(14,589390329183402365469699661432475378507790),(15,1523798),(16,487301631484064890391735115939970007236679),(17,1139512970843340923),(18,1785979),(20,1058466869248352379),(21,14161445043),(22,26297162157928485549760526),(23,9335115456924515459218),(26,1245207),(27,12359895043470191624224),(28,11585073225236054728730),(34,921139219441979310386612437042),(35,1026936727007469721),(36,98418170380434),(37,986391133067272331),(39,76472048338016765945921697),(44,34155069282443883503075345),(56,58337607614445271326597244),(60,31738066224965565326655522),(62,62679478411325),(68,534854176828936409132123234440),(70,1371649653956799156237780691129481582612840479),(72,134155989352537),(74,316932297130984126582695862286),(78,1135036313882042570),(80,128655343706208),(81,14508844018487257410486286),(82,8633913992243559088167),(93,7302553856236453104770742550421544),(97,93469629595694),(100,2150183021712667094620374800023562),(101,1058448728514699406),(103,963137299869344482792659181591),(106,1427413767118334867879931445728785172833493021),(112,122407096840672632358789126),(113,247607352773352924822072737816),(115,1825580289944514897476308764278790),(116,1139539913173606570),(118,38690127715139717798682650),(119,12987016787981905813536),(123,986399381686542483),(126,212523165492200682788326650029407069528578917757329434),(127,12483256406),(128,13577871061738312040496),(130,12322780866295170981919),(133,430849077021854223637193941014),(137,38690127589024083550093329),(139,3288653839),(141,76473229105300409215787161),(142,1288047087694594070),(143,1288047087694594062),(144,1288047087694561294),(145,1288046537603203086),(147,85772107784223),(151,22951780374),(157,10470228001),(158,6862891440529069260833),(162,12886147105),(163,1139529465866444878),(164,7084387477404552478753),(165,532513),(170,1666398940054568995),(172,8412526041763293757582),(173,1026919682631098536),(174,1026919683100868776),(175,227),(176,14905419600110310195234),(183,194620672491619),(189,10847144907794660253702),(190,20438198940387352841006778307613810702),(191,96768768688296),(195,106115422724249),(198,4828285576670432177931104467669742351640838158),(200,106390195001530327400448017),(201,4612194984015663063088),(202,3793251339715486174726322009661454),(203,138553095839846),(216,10994520702001000833034),(217,10994736874783114616842),(218,10994736881380184383498),(225,1058470171944280203),(226,304552896775019311680098394129),(227,1053962721006289067),(228,1053937981860438154),(229,12987016787981636984849),(233,4125806662055217741960492344610865374659149858),(236,38689205305889983759122461),(238,933921),(244,130304007585960),(245,10552672637125198315567),(246,9298226495469085237418),(247,16913375373),(252,284752505349182113926925770781),(258,22482518138),(262,1056798),(272,117570471175457090184601610),(275,2271877479334687806636249575604240),(278,1134992875521319005),(285,6288294709540321106910483858055195),(288,1338782651207984607975840436797446),(289,2312442300355490579888528234397714),(291,12483723443),(292,12081062034),(297,1058448728716075162),(307,16443482301),(309,117570471193471488694116358),(311,4722848401019082522671),(319,8657838110),(320,166074412009839068039427271965867809964063),(322,106115020071065),(329,125908578467992),(334,11585037196439035723823),(336,174245343079359018887799839951105105870879),(339,11585104777371481120794),(340,4549806655356813774617112663118893514687528970),(352,4612194960923368480800),(354,122406174417886809864421391),(356,11142099159290017587238),(375,8657879137),(376,128650578780256),(382,19261292666),(391,1139539913509396685),(396,11693284381335993437091556119155030637781149024279),(397,14794739153262386675778),(405,316950433232153379682829066271),(406,916112505551912728359462428722),(409,471007626116469870107112967513624864309270),(412,12027664488512367419398),(421,104580717454743714497216538),(425,2028466290842674116885172300431366),(430,4722915957762339307552),(431,262466865186225991416331493382),(432,307042983687456028022492430370),(433,4442229027421943390088783888384022),(434,990912328303599755),(435,128655746359360),(436,8670987648018593210506),(443,14020088508102268911676),(446,1277985),(447,111225787599529898595065903),(448,12885303343),(449,44535254671390),(453,1504246261309063238),(454,12322785372643846045710),(455,1504246261309063182),(456,1504246261309030414),(457,1504245711217672206),(466,4722884455657577725994),(468,2028466291749516060052333485178886),(470,4722929492202868973627),(471,59485224696296469153607600217912557602),(477,12470404365078758055954),(478,12470512453668838203410),(486,138554170359931),(487,279798327561762288056119066655),(489,103367400792108542871592982),(491,864753254150823966),(493,105556404985886),(494,28724166778),(499,1540279456911474758),(500,1540279456911474710),(501,1540279456911376406),(502,1540278906820018198),(507,10201464921),(508,106114214789169),(509,9335106468968929075400),(510,31243321878943707634555287773012210295862385197087),(511,4722915985803577147474),(514,34155733482338970832723993),(515,981883686357368922),(518,792357794553531453796044374048),(520,38690127670121315522838554),(521,1135012667535532079),(522,12765696388745191374922),(523,12765561280206010277919),(524,12765696388745191309338),(525,12765696388194831515674),(531,986403777450582091),(538,139103925928117),(539,704545),(540,940910600227007776967636115516),(550,794705),(551,14206428078128464511811598),(552,105558351159343),(553,38689205305889981880049678),(554,29319661219450040407744537),(555,1067478468093370536),(556,316941969902744220258676195350),(557,12618090910408166268950),(558,12765628834750780792858),(559,100949106358957323512569887),(560,38689869388650247144841230),(561,10551929453568162258958),(562,138553095594014),(565,12987070831177098764368),(566,12987084341976316444704),(567,12987084341976316379168),(568,12987084341976047943712),(570,194621209395299),(571,11806479192865622130736),(572,129207784136843),(586,869290946961080477),(591,4722915939068359655438),(592,1621357445551554600),(594,15638003880),(604,1062978719843696715),(614,307042076882487431396084695084),(615,13429788193594314162220),(618,130307833036972),(619,138554371571884),(632,111830139842387969061904471),(634,2515266397298923014271456770277404),(637,15704498299),(639,7545373322991911837039634005057588),(640,1675407238955171892),(643,23879015370789649801011222),(644,38689869442725882091987023),(646,56080395001871),(651,27918860410),(655,15369502753),(660,168800493185677839290464912911126164422714),(665,4237315833064344087779009381475393138711920706),(670,81),(671,9298217483319410770074),(679,108202661326189092844003375),(680,28455207034),(681,53329938096145),(687,14351864145614343323654),(688,3547451),(689,14499438098204019736582),(690,14647012050793696149510),(691,14315123789751604543522),(692,98967590600790),(693,14942159955973048975366),(694,15089733908562725388294),(695,15089887040847405711394),(696,3449143),(697,38690127742164614500442144),(698,4722915975356673032224),(699,13208332681418425950255),(700,91300373395483912796995860484942934075223104395755526),(701,1062978719843836079),(703,138554237214895),(704,3514641),(705,14955417426364607916704153666395979791),(706,38690127589024083550060561),(708,2064513),(709,3514653),(710,3383583),(714,3514655),(715,128104380047494),(716,921139219441979310386612699218),(717,14647165183078376472610),(718,14794739135668052885538),(719,123314123386405015691821122),(720,28992077946),(721,1139516821147631770),(723,3186987),(726,500954135271363485617536906121851770765329),(727,316932297315451575566866890784),(730,38690127697123120064577550),(732,5132029054578151183253168507445419),(733,1139544861915488429),(734,13651396825956295131218),(735,8412584595705812050080),(736,16624574905800796888285198),(738,3547447),(740,19109680895795185690677187267669344262),(742,38690127643082122552664078),(743,3416379),(746,31738066265497961972989986),(748,128651250065504),(750,80273610948638),(752,119853277724753),(753,4612235510913610022941),(755,3547457),(756,4722915952814201389078),(757,4722915970408535080982),(758,3624263695),(759,14647165200672710262850),(760,114856586921469712085499964),(761,14942313105852063088706),(762,15052993570294320398402),(763,3318091),(765,454634856505781752285016908601761049657410),(766,10551893420373096783894),(767,4722915980854633775146),(768,1139540462862344349),(770,3481935),(771,3514703),(773,4501514496481178279968),(774,96768768688143),(776,3383639),(777,3449175),(779,3514711),(780,15705260155),(781,98967590600806),(782,38690127697123120131727374),(783,128651115626587),(784,3514715),(785,2515266406971510306941989988876316),(787,80273610948722),(789,4442347877523953975019148354519062),(790,56078247387151),(791,34156139369260889183739936),(792,98967590600816),(794,810742502202245148),(797,316946806196426614562297086022),(798,3449191),(799,3481959),(802,3416427),(803,3481963),(806,38690127697141264691093526),(807,1053922586415644778),(809,65288783458239154064924822),(810,9334921798841869369497),(811,12618009843414642122777),(813,3416435),(814,3449203),(820,10551929453568162258970),(821,15906463915),(822,38689205292378633242099729),(823,37782510941178460310331409),(824,2596450514143271946092567857774623),(826,157237813895182),(827,15704481870),(828,4722915957762339242016),(829,3383631),(830,1056846),(831,28186771578),(832,70729097265498520244568235),(833,10551803352778528759833),(834,1053958323832209555),(836,11585406552635603378226),(838,8633923006042299809964),(839,8080525187430506422427),(843,98967590600818),(844,981886980864598043),(847,98967590600720),(853,986394433816969373),(855,810742502202212376),(856,130306826453197),(857,139102986330258),(858,1134975281120141327),(859,32154296149512646441001482581962825534671677554717),(861,10589007621191241433136),(870,111225344855148633803726895),(871,864774695634083871),(876,4722915952264109932566),(877,981870484633411611),(885,7121294487350735511648),(887,316946806196318507277968867360),(888,15705350267),(904,9335106468968929001672),(905,9335115476168116633800),(908,139100771688618),(910,864790096045736000),(912,1139531666702287036),(913,38690127751168515153149978),(914,14315123807345938333762),(916,10201341985),(918,80273610948704),(921,8080516162637052035186),(923,1139541013557772475),(925,1139544861848600780),(927,20771215915288153484462613428554760226),(929,1135006073687965820),(930,127557845844085),(932,103366643843242),(934,24764219514),(935,11142342363015744405542),(936,138546720432240),(938,121510666248348),(939,123616834470152191827386402),(940,279807093454708262015361998880),(941,289712427452832603640900894772),(942,86441553801713007995387935),(944,34156139369260888915304480),(962,837753100084912186),(973,1630431716156735555),(985,539779337260333621221463228444),(992,846853145309220564801958363154),(1002,1056882),(1005,1053962721878720659),(1027,1139516820946329760),(1046,1139531115805499549),(1047,1819518574713471015),(1048,12322934001327489499206),(1049,11142342353119804121105),(1050,3383655),(1052,1932092074401251350),(1053,13208332681419164295238),(1054,837755299443515453),(1056,837722313356206107),(1057,3383599),(1058,12986944725439260139551),(1059,981886980193509403),(1060,11142698173774585741350),(1061,279803768724178316658479456278),(1062,12507189738243388162054),(1063,4722915975356673097760),(1064,4722915975356404596768),(1065,6510223390),(1066,4722884455657577693222),(1067,1139536064883155144),(1068,563012083009781840),(1069,3547423),(1070,111526358554691710335696904),(1071,1058448728514674830),(1072,11142297321521979711530),(1073,586835264922934209310628372494),(1074,11806425149669892284448),(1075,28723642490),(1076,1135026959375114270),(1077,864776897878794299),(1081,145657470096019569166547312004427082432546),(1082,1062978716488294539),(1083,14508844018487257410519054),(1085,139104596893867),(1086,316932297315451567319791353870),(1088,1139540462862344379),(1089,1139513522008596634),(1090,3514721),(1091,255041945181199821217651351566),(1092,316941969902739716659048824849),(1093,109412288162616966606446603),(1096,1139531664957218976),(1097,3481903),(1101,316946804609785917051181981721),(1102,1292563332980850710),(1103,16980418780),(1104,255039526407083772286255489046),(1105,1572993),(1106,2028404386284037923462673126735878),(1107,123314123386407213708361757),(1108,3547439),(1109,12483256350),(1110,1139516820342284448),(1112,316941969902775771846964092950),(1113,3416445),(1115,12987016787981636993041),(1116,119852807479319),(1117,16980418748),(1118,1589797059895279630),(1119,4722915985803577016370),(1120,1062978718233223343),(1121,316932297315451575566598406158),(1122,869297543829495962),(1124,3416411),(1125,2744607),(1126,24181431293125797785845777),(1127,1425454),(1128,837755300248821821),(1129,1053905541636317214),(1131,14508844000472858901004302),(1132,102265051201563),(1133,4722915939618451013646),(1134,3481969),(1136,986391133537132696),(1137,119852807610407),(1139,102816753819802),(1140,869297544030929050),(1141,29922832695026112912244742),(1142,2170465435547780508135207559380998),(1143,316932297315451575566866841614),(1144,990912328639144083),(1145,139104060407989),(1146,842269349196808334),(1147,106115422871725),(1150,6510223414),(1151,8657977441),(1152,1139544860908855483),(1153,13577871088677286715472),(1154,109412398870107956040917039),(1155,123615100291544634567647238),(1156,13577366650333239574576),(1157,16926990841650492131688462),(1158,1053947873639292992),(1160,316941969755201819257287737366),(1161,13577312604388663763017),(1162,1139539913039519898),(1163,106390010462029247152390169),(1164,684603224963620951),(1165,837719562094108699),(1166,120410617782426),(1167,134702725243050),(1168,104576584920183399508426778),(1169,4722884447410435317786),(1170,4722848418613416312911),(1171,563003285842837578),(1172,11806479192865420607517),(1173,7505387856700126030729720984199195),(1174,13356005721448725102666),(1175,123616354679158742884614178),(1176,10551947470165694996502),(1178,10551803340134145040406),(1179,139102986395829),(1180,163425616307353245215308726278),(1182,13577312604388730871887),(1183,34155991763778151360233489),(1184,563013732679901244),(1185,4722776342873476685846),(1186,27918336122),(1187,38690238463179047737491485),(1189,12483256398),(1190,4722915955013493080090),(1193,4722884429816101527578),(1194,106114683740217),(1195,94904624852840169098043423),(1196,12765561280205473407007),(1197,563012083009585200),(1198,38689205310393034637303825),(1199,120410080764043),(1200,11437373169657520209951),(1201,1062978719844090060),(1202,869297544366366874),(1203,100949475365906288218857546),(1204,15704481822),(1205,10551893412126692425745),(1206,96718234826095207838384153),(1207,4722915939618451046422),(1209,106115489857593),(1210,12618090908207934595091),(1211,316946806196426601916638249030),(1212,1139531116543705242),(1213,125358889861273),(1214,837768498281513083),(1215,166029477404714),(1216,16926990841650492131713038),(1217,106114684551321),(1218,10552235715936553009183),(1219,103366642786331),(1220,4722915955013493014554),(1221,11806353092076122865689),(1222,1950089428668301334),(1223,76472970675220451356410024),(1224,1504253408134668358),(1225,8296332496021207130562548075782162),(1226,108202698242195238399959087),(1227,827043686533867342118183862342),(1228,13355992207350704087117),(1229,13318999609771288756258),(1230,1139516821147566234),(1231,986391685037965469),(1232,12685041810),(1233,102815746965650),(1234,38690127589032329954451478),(1235,4722915957762070806560),(1236,120960977633482),(1237,562985691509030944),(1238,1139544861848338609),(1239,34156139337730741036646417),(1240,1058452027854921882),(1241,120960977158219),(1242,1053939631262097546),(1243,227057742012475),(1244,13355929156955920621615),(1245,96718788498638895130804256),(1246,12148154542),(1247,2150183023526277184971203076702218),(1248,940931148534693687421135396896),(1249,117269494144196338226946082),(1250,102816485294234),(1251,12483256422),(1252,1058449279075868826),(1254,1139516820744831129),(1255,9334921798841600958624),(1256,103366643761299),(1257,9335079442422691332250),(1258,16443138194),(1259,1950085030084952078),(1261,102816082509963),(1262,1053944573828915243),(1264,111829918476942290041921591),(1265,11031603344631304355874),(1268,4722915948415617941542),(1269,11437499272096421175334),(1270,14832787602),(1271,6442836007),(1272,11585118260682304167978),(1273,385039),(1274,42884107853839),(1275,138554169466976),(1276,1572897),(1277,102265051004955),(1278,102265051283483),(1279,12886179873),(1280,12322934001327489499150),(1283,105557411618831),(1284,13208332681419566997542),(1286,138553095839856),(1288,8412584591307564245134),(1291,98967590600734),(1293,12885483584),(1296,1582191371073917348503010435743750),(1297,1139544861848338604),(1299,6510223377),(1300,106114684625056),(1301,316941969902739739749866799121),(1302,12322906976431257542726),(1303,1053962723422060682),(1304,914333540774264971),(1305,63229100056630),(1306,47834057990198),(1307,869297544769216672),(1308,1058470170803527855),(1309,106115490029728),(1310,1139531114798727325),(1311,1139516821147680944),(1313,139104060137653),(1314,1139516821147615401),(1315,1053962164874338334),(1316,5839052830),(1319,16616688715104353277841031299877453839),(1320,233104854622267),(1321,12483256336),(1322,9298212923638247186507),(1323,83570534850647),(1324,1139516820946280621),(1325,869298643206905886),(1326,106115288629278),(1327,1135022565288525917),(1328,13208386729564038815782),(1329,138554169466958),(1330,138546787311687),(1331,7584088145),(1332,1932164093352542230),(1333,109412288162616967747461162),(1334,1058449279075877039),(1335,7651336273),(1336,29688894464015),(1338,106115489980585),(1339,990912328102273181),(1340,12483256416),(1341,16913350779),(1342,153824247165813226898073070772647151149090),(1343,62126769446942),(1345,1135036313881682090),(1346,3288719390),(1347,102264782938136),(1348,120410617364555),(1349,106115557187614),(1350,8080516174183870578843),(1351,11437499272096421175318),(1352,1139513522210095258),(1354,5234876455),(1355,119853948862539),(1356,1139516821147631786),(1357,1139544861982597307),(1358,8634062613231090950282),(1359,7650795535),(1360,128655343706227),(1361,1245217),(1362,1053944571010342955),(1363,98967590600800),(1365,1139540462795194525),(1366,13356510174086020554794),(1368,11437373169657520111647),(1369,3367548648892260790728930442054176270729756678),(1370,96718788444595699669393440),(1372,11437247068317056942099),(1373,3154436112),(1374,6369414464686187078001509626396716),(1375,12322888959833724805134),(1376,111829881506892948957519927),(1377,85769423691809),(1378,684599923609690135),(1379,15680196381248863199246),(1380,102262836715632),(1382,864793391291850816),(1383,1026919682966642856),(1384,12483256432),(1385,108203104088588605979025455),(1386,122408351372412926619615298),(1388,747805852612901954708832616486),(1389,123315045737123898500644930),(1391,27717009530),(1392,15704998011),(1393,15704481878),(1396,121506840666264),(1397,15680281961188467425322),(1398,12323339334091253866510),(1400,869290946692645017),(1401,4612194984015730008106),(1402,562985691509047338),(1405,1139544861848379573),(1407,15975092057907826737166),(1409,837722860897443871),(1410,1053944574902657067),(1411,708160039082574618359302152209),(1412,1139516821147615407),(1413,16912957563),(1415,100949475365906288218857486),(1416,12483256411),(1419,119859653066785),(1421,61578490273863),(1422,3793251349085214679062460162637838),(1423,38690127742182208834232352),(1424,9298140900131283918875),(1425,7651205201),(1426,1000289707586574404256400736290),(1427,8043618117555973234715),(1428,8043618171433854951451),(1429,869298094524858417),(1431,9297969755651815989363),(1432,138546720432214),(1433,1135036313882026189),(1435,12885540897),(1437,128655746220065),(1438,1139531116342124698),(1439,105559962165281),(1440,15704481894),(1444,981838051120783391),(1445,128649974784033),(1446,109412398870107956041179215),(1447,86447493819948922256482330),(1448,96718788444595699669467183),(1449,105565598990369),(1450,1053900593431191631),(1452,7516577831),(1456,1139516821147615402),(1457,10551893412126692392977),(1458,10551749296938616537105),(1459,62679746617393),(1461,124524082295749764014538784),(1462,12322785372643577421855),(1463,106390194929469433955590176),(1466,62674243297295),(1467,14020520895449146466411),(1468,215425748266949306274684330001),(1469,42040648776650256785112738020697964576),(1470,10551803340134145040398),(1471,14508844018487257410486289),(1472,16617236416925606785221221818539524102),(1473,139103993290957),(1474,15839617194),(1475,1139544860908789941),(1479,837732760126152755),(1480,10551749296938616569873),(1481,11437499272096353927190),(1482,9335151504965135564988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189a1acc06d0329 0x3cc39943d58fb6 0x189c30c8a9d0e67 0xb4a3a3cae1000a) (w 0x21dc47780a3019e 0xadc16285d70342 0xb840b085670b36 0x9f414a854d039a)) (q (w 0x19c47640cf84f6 0xadc15d817d0b5e 0x9f413d80cf0392 0x1cf427d8a7b0a9a) (w 0x77441088110f7e 0x7cc30c8ae10e66 0x1ec3bd88250436 0x1a9a067c0050c4e))) (q (q (w 0x7740bb80cf038a 0x25a43a38b410ef6 0x215c1b28710819f 0xb840dd82b682fb) (w 0x290c518895e838b 0xc74002873309aa 0x1bc457080cf02fa 0x7120bec61914f6)) (q (w 0x2c0be81690492 0x143998a7b019e 0xf52067c61915c2 0x1864570800503e6) (w 0x288c29d802e82fb 0x2c02881bb084a 0xb744ce82b302fa 0x1ccc53d80cf0f56)))) (q (q (q (w 0xbe30c8ae1000a 0x1864002873313b5 0x33e570802f119e 0x25a405b80590d4d) (w 0x1dec15d8ae3104a 0x189c21180970566 0x1439980cf0cee 0x167a02cc61915c2)) (q (w 0xf9c1f683551326 0x18a433d86110716 0x19dc1cc80ef0662 0x20443df873d074e) (w 0x1ec0ee88251042 0x10ac00280cf0c4e 0x2d0402c8ae31002 0x140678733145e))) (q (q (w 0x16657083670c32 0xb744ce85b90565 0x1ccc01788cf00b2 0x1bc453d8619000a) (w 0x140c5ca400595c2 0x1b400e402f863e 0x17435140598a9a 0x21f4112881e819f)) (q (w 0x15343518ae3016e 0x2b8416e83670576 0x1428e877714f6 0x1474067867682fb) (w 0x33e4b4817d000a 0x33c37281430ff9 0x147416e82e306ce 0x33e53d8ae1000a))))) (q (q (q (q (w 0x8940bec6bb12d5 0xe6435181bb8a9a 0x12f43fe881f0cee 0x3340678a7b0a92) (w 0x147407886e50256 0x18645708969000a 0x73605b8012838b 0x2d5433b42d38eee)) (q (w 0x334169c2d308b2 0x25a407886e50256 0x7143fe842b15c2 0x1534002851d0c32) (w 0x6dc4ea8a228257 0x4ac00382b50566 0x71653d8ae1019e 0x233c046c08d103d))) (q (q (w 0x1eec39a8809038a 0x1b943fe81430856 0x19dc002851d0896 0x71630c8a7b12d2) (w 0xacc39b89d50a89 0xacc54e864e863b 0x2344b4435593b6 0x10ac3dd87351012)) (q (w 0x112c37287fd0286 0xd54467867714f6 0x1474067812b038a 0x23630c8ae1000a) (w 0x108c15980970d65 0x29ec30c812b011a 0x108a046c0cf15c2 0x722095c2b30056)))) (q (q (q (w 0x115c09580f514ea 0x4ae440874903ca 0x1a8c33b839d02f9 0x207c107812512d2) (w 0xacc51f8309019a 0x12f4095825f04c6 0x18642a688811202 0x1e9c06786f114f6)) (q (w 0x2b84002851d011a 0x4b421582d2811b 0x112c37287fd12d2 0x147430c8a7b011a) (w 0x16066854d000a 0x1415982450639 0x2342248ae1019e 0x3da095ca7b0c32))) (q (q (w 0xacc124800b06d6 0x29ec30c808d0892 0x1457080cf0256 0x2362448456800b) (w 0x267a067c21b1609 0x187c3f3412b85c6 0x7162ab89ba82fb 0x642122c55b1569)) (q (w 0xc9c01741918ab2 0x562ac8014805f 0x2daa169c52314d5 0xb6c038431d8ab2) (w 0x256098809480e3 0x2222098c30f1665 0x54c06442db826e 0xc3e2ad889a8193)))))) (q (q (q (q (q (w 0x46a023c167008d 0x148c196411b82da 0xd562aa8946865b 0xd2a1b2c3151701) (w 0xc542e4434b804a 0xd9e451840c862b 0x2dea0ddc39d0375 0x228c180436b8aba)) (q (w 0x16342ef83d585ea 0x704104440d8242 0xeb62ab83ac8413 0x2c7a025c0f50095) (w 0x4cc20240f58ab2 0x6ee09a81ba880b 0x1126227806d0fa5 0x263a22bc5d91005))) (q (q (w 0x2c9a22cc2dd1176 0x17434e44d58db6 0x155635a870e89f7 0x1db22abc8690ae9) (w 0x12522adc6bd014e 0x6e40bf455d829a 0x446088814e82ff 0x1fd217ec2fd023d)) (q (w 0x29c4b7459b94aa 0x15d22dcc76f0d7e 0x1a422e4c1370736 0x1bcc3b6877d0cde) (w 0x43c4ff45d78ed2 0x240c183410f824a 0x10cc06a45d98a92 0x173629385cc81ab)))) (q (q (q (w 0x18661c78a0114cd 0x1c2a30fcb630d25 0x14642ab464f94fe 0x155e38086ff0e1e) (w 0x6421b5c22506d5 0x1bbc2f2852d110a 0x179611286790602 0x19be385806d0f9d)) (q (w 0x10a21f3c33107cd 0xdf233bc42513da 0x12ea35acaa3050a 0x1f3a046c4b3011a) (w 0x2dc38346bb9636 0x5dc06146bd8eea 0x2ac54346f182e2 0x1cce1f7897b07d6))) (q (q (w 0x9844be828d05e5 0x1d8c290877a8e6f 0x18144188ad08e8f 0x4c4399861514f2) (w 0xcc41a8874702be 0x4c01280051296 0x5ac4be47bb938e 0x5223ebc16d02ce)) (q (w 0x2444271812507f2 0x18541cc80ab11ba 0x25ec3998a79150e 0x4c41f7854d0f26) (w 0x12cc25e8747004a 0x140af87d70f76 0x5264e380130662 0x29e430886290029))))) (q (q (q (q (w 0x148441281dd0e66 0xfbc198814907f3 0x1d1c4e380250262 0x140af87d70026) (w 0x1dfc09288068293 0xe6405584551222 0x1e4c4bd8a79150e 0x4c428883ef0a9a)) (q (w 0xcc45858747004a 0x52404689c70026 0x1eec002815f1296 0x252c19883f90fae) (w 0x4c44e387470026 0x1f5c002802502be 0xa4011414987de 0x2c2c00280250896))) (q (q (w 0x945c18b0a8047 0xe643c94029800a 0x2a1c4e6877e87f3 0x1484369813f0286) (w 0x8c585812503ba 0x1264317894a827f 0x1e1427683e88a23 0x1eaa30ac0ff0f2a)) (q (w 0x185454782991316 0x179c2e2861104e6 0x2ac48b86330c52 0x9e41438289150e) (w 0x12f456885110a26 0x14142a385450856 0x4fc07f81490e8e 0xdc437742739616)))) (q (q (q (w 0x17dc4b38757132e 0x124423a86370c72 0xcc42a6867b106a 0x1adc18042898732) (w 0xa2414cc5df0c52 0x1cf440887ab0dd2 0x14253854d0f7e 0xa662a682988513)) (q (w 0x20d41f684e90921 0x31c04f82990c22 0x1b4c3bf8455150e 0x148438b87810f16) (w 0xe6419d834f0512 0x252c1988ad1094a 0x99413085130932 0x4fc13982bb05ce))) (q (q (w 0x92c0b280231622 0x52458587470a0a 0x4fe53c80ff138e 0xc4c23e867b0bf5) (w 0x18ec1f9865106de 0x1d8449e862f12ee 0x4944a583310732 0x6744e3830d01fe)) (q (w 0x134c39b897d05e6 0x1c4c1e1802f097a 0x2c44012854d0652 0x1f5c5858005094e) (w 0x2b4409f80230052 0x12d2017ca790932 0x25f4269850b10f6 0x1401784a302be))))))) (q (q (q (q (q (q (w 0x22c2017c13f1616 0x2122130c54d0156 0xd444b386091152 0x3fc1838177011a) (w 0x57c28789c70e8e 0x2b3c0d08ad11296 0x6e4467887b0fae 0x4fc4be81e314f2)) (q (w 0x29e2046cb0b000a 0x78e4a5835112ce 0x9963bf85210f55 0x25f4269808d1709) (w 0x23609f8b0b000a 0x2c2c52983a306d5 0x148409e427394f2 0x2b4209ec02303ba))) (q (q (w 0x58c39b827904e6 0xa34132813d0046 0x22209ec08d0522 0x3bc54381250062) (w 0xe64198862904c2 0x12cc0f1894b0cf6 0x14215853b14f2 0x22aa130c0231616)) (q (w 0x22406681250cd2 0x8c02380310846 0x26a40f1860910b6 0x1f5c014832904c2) (w 0x4fc046874702be 0x271c01285130a06 0x2b44017813d01fe 0x29e2018cb0b0292)))) (q (q (q (w 0x184c0188a870cae 0x78c4a586030662 0x3fc19482611352 0x144c0af8503138e) (w 0xbc0468747027a 0x1f5c585802515a2 0xa609f80290292 0xbe3f585270f19)) (q (w 0xc63d483990f31 0xe2c1b783130bf5 0x23605b89348113 0x3fe3e788871031) (w 0x11b4238839715b5 0x1040e780c8827b 0x3f2064c2a50546 0x193c33c40fd8686))) (q (q (w 0x17c10e8886827f 0x78e1ab838e8293 0x2622130c6db1651 0x255401c42658356) (w 0x15c42c785cf151e 0x246c3b642738b22 0x228c09f86f68513 0xa4610d84e2827f)) (q (w 0xecc4918987117d 0x8601084908533 0x2e1a1a1c00510a1 0xfcc453426384c6) (w 0x17d21a7c46f108a 0xb242b3436b867e 0xb2613d827d1386 0x6a60d480650b69))))) (q (q (q (q (w 0x12a21e1c0b11571 0x13921b6c36d06ea 0xd261a3834910ba 0x22140c880fb00ed) (w 0x1e3a03bc3a30b02 0x1dda07dc79108e6 0x2b1c2c944559466 0xe6e5b1839b00ba)) (q (w 0xe4a238c1ab10c1 0x16ac0da44a38c0e 0x169c00081b4894b 0x12ea000c5670486) (w 0x165a121c4b310c6 0x4d4385419f833e 0x140e3d484e98d4a 0x72285c74d09c9))) (q (q (w 0x1f62288c21900b6 0x11f43f4881109e2 0x29a2278c0250906 0x14ee012886710a2) (w 0x16822c0c3a30bc9 0xb04401458f8a22 0x24ba2cbc7890ffe 0x179629a84e304a2)) (q (w 0x24c20f6c1ed0969 0x24643fd45f7814e 0x67e0cf85128c23 0x54c0ab82d30e69) (w 0x139c33384fe8c2b 0x27c42558af50eae 0x15845288647097e 0x13fe16189410b42)))) (q (q (q (w 0x13fc273875b09c1 0x23744f884ab15ea 0x16842b08a510c8e 0xdcc161894107a2) (w 0x21ca273c4bf075a 0x9f41b984e7068a 0x237423b895b09c2 0xf442d085e714a2)) (q (w 0x12fc1d682c31282 0x7b45418a6c868b 0x23c401243d18382 0x139e42589a50856) (w 0x10a4215835112b9 0x1ba422987f30846 0x139c05386c7029a 0x23fc092805b0ef6))) (q (q (w 0x1d7c3e88a6f1002 0x1a9c04b80930e1a 0x5dc40d4453904a 0x16442b8827709cf) (w 0x13fe3bd80a70bfa 0xd34019819b0619 0x1b1c14780c1018a 0x114c3e881dd09fe)) (q (w 0x1c38682310ebe 0x16da019c08b011e 0x874419887700ee 0xcc024407780b6) (w 0x26841248259060e 0x22f40c840338066 0x206c0bb8825043a 0x1dec16e88290886)))))) (q (q (q (q (q (w 0x126386805b0252 0x209403b81a10561 0x1c3409488010092 0x1d7c0c386e90d4e) (w 0x93400040338066 0x9dc13a8213042e 0x204439e88d7089e 0x139c09085910ae2)) (q (w 0x29c46d8005094e 0x1c3436382950ef6 0x63af88250066 0x2dfa019ca3b0b7d) (w 0x1f540004049843a 0x63af8a9f03ba 0x25ca060c0f112c9 0xcfc39240c58576))) (q (q (w 0x3bc5b683cb06de 0x1b41cc80f51402 0x2cc08f826b104a 0x236c2ca8607110a) (w 0x1b40ee802910ce 0x1efc39e88ff0e1a 0x43ca877b1022 0x63e888010ebe)) (q (w 0x4a621589b31401 0x3644b780810835 0xe3a0cdc8670c42 0x108c1a8842b006e) (w 0x10f429440378852 0x129c40887bf0886 0x9360128403000a 0x1efc39e80050b1d)))) (q (q (q (w 0x774451875f1022 0xd3635380010f56 0x133431181d500ed 0xd241e5852d06f2) (w 0xe8c45b81910522 0x1964412805b0432 0x1cf4288858f0c66 0x228c3af88110f7e)) (q (w 0x43d581dd1002 0xd3420184a70d4e 0x1dc012858e80ef 0x20443df873d0d4e) (w 0x1eac0ee88a30ebe 0x162c07e40018002 0x219c1aa85e306ba 0x8c46840778886))) (q (q (w 0x6000870c8047 0x23fc328807d09c5 0x1f440dd86a680fb 0x27242bd80cd097a) (w 0x8e00082bb0046 0x28e43a4804f139d 0x1eac014804f8382 0x1c3441282bb0046)) (q (w 0x1c82011c00102be 0x1f8c3ae87f30896 0x228c2d0885b03ba 0x28e43ca88d10ef6) (w 0x57c38682bb0002 0x152207ec0230f56 0x9dc22586f10cd6 0x23443ae82970fe6))))) (q (q (q (q (w 0x33402b89c90f2a 0x1dec05b86690cea 0x216c2e280fd0fc6 0x445187ab0b42) (w 0x1c3401182bb03ba 0xe642f140239036 0x7045b0857e81fb 0x2bc19941bb8002)) (q (w 0xf8c1c84219876a 0xc0403e846e8667 0x1f647f85df0c52 0xc0607a83990665) (w 0x18c034819b0ad9 0x1544302835703c6 0x15443028a2d06d6 0xd261718a6c8667))) (q (q (w 0x17321a6ca570fc5 0xd243ca870d16ea 0x1ba421888290002 0x23fc0ee85750866) (w 0x1cf419987d08693 0x21441e588110f7e 0x23fc0ee8575085e 0x1c3435383491042)) (q (w 0x26a418f83fa8667 0x1f8c3e8896706a2 0x154430288131036 0x23fc0ee85750856) (w 0x1792199c3330fe6 0x45c13a82790e8a 0x1dec3868675016e 0x15c4408873d0fc6)))) (q (q (q (w 0x2b7c33986510cfe 0x21441f788670b2a 0x12fc08bc1dd11fe 0x21441a38adb0932) (w 0x21640c587bf0aea 0x20a456f86511212 0x77447f88210666 0x127440d43339022)) (q (w 0x1e5455e82330ade 0x14c4263857f0ef6 0x7cc408873d09c6 0x173c56f86510002) (w 0xd2641484a7128a 0xd240c584db022d 0x16ac56d83330932 0x7742ba87bf15aa))) (q (q (w 0x45e414881111fe 0x1dec3ca82331579 0x129c00081f30afe 0x206a119c9450b9e) (w 0x8cc2b781830926 0x137c272853103b6 0x18dc2d58475022e 0x1efc39e8ad515b6)) (q (w 0x194433f863d1022 0x23fc0ee857515be 0x45e4148333094e 0x214408b83f30fc5) (w 0x19e208bc8ff03ba 0x8ce0ee88ff16ce 0x534374808d0e19 0x7740dd89830f2a)))))))) (q (q (q (q (q (q (q (w 0x1eac0118232811b 0xd343f1877b011a 0x219c2ca8333022e 0x20940ee88ff10a2) (w 0xd2448488208047 0x17d447985a71052 0xc741a384bd0e4a 0x209434b84e509c6)) (q (w 0x20443df82290456 0x10ac56f86510002 0x23fc42885750796 0x236011820f03ba) (w 0x1cfc41481010a91 0x1f8c1f9877b04fa 0x23fc40887bf0e7a 0x269c15d820f0856))) (q (q (w 0x83c04687ab0cf2 0x77442885750046 0x2c8c47f8adf0ca2 0xda046c0290047) (w 0x189c3e880971646 0x15c10382b9004e 0x8240e0804b151a 0x9447f81dd011a)) (q (w 0x9e0008023000a 0x79c0b282d7045d 0x19ec57688c0806f 0x15c377807d097a) (w 0x1a5c11580cb0f56 0x23fc0ee8001006e 0xaec1078023000a 0x20940138b2303ce)))) (q (q (q (w 0xcfc12640278fa2 0xb6c466866d0882 0x33414a88ff03ba 0x272407886e90e1a) (w 0x940008005004e 0x1f443538b230046 0x17a2000c0230052 0x228c4b7835d052e)) (q (w 0x4400402385ea 0x9e1a8892a8003 0x6842128b770569 0x12fc49684ab06a2) (w 0x8e41d884f6806f 0x1924325855f0bde 0x62c26d84cf06c2 0xd0401f801b03b6))) (q (q (w 0x22a4530820313d2 0x196c2a8863f0b42 0x11cc2ff8371128a 0x1f61028a2c8097) (w 0x1c92046c4731699 0xa8a080c42d085e 0x45e11e89eb03ea 0x1b120ddc1ab0541)) (q (w 0x18a42d641db8ab2 0x29c434841dd8ca2 0x57c16e804e83cf 0x116428282dd1446) (w 0x1c62027cb090456 0x1c02027c04f036e 0x233c2ac89ef0216 0x8165ac85c08217))))) (q (q (q (q (w 0x233c085866f0ef2 0x1de42ac876e8217 0xc1c287887a8413 0x78616e871903c2) (w 0x1a6a0edc1db0d7d 0x12637f87f10092 0x124118810b0531 0x40c22585a3004a)) (q (w 0x10ac00082dd029e 0xd40098125119e 0x16fc0d084f9009e 0x141416e88bb0e92) (w 0x42c29e853a8207 0x144c09283ef01ee 0x6740d085bf0962 0x1d241248a450332))) (q (q (w 0xd402788bb08b2 0x7840818a231536 0x28fa07bc23105ba 0x3dc0b2825903d2) (w 0x3de0818a9b009e 0xacc1588ae90065 0xce16e88bb01ee 0x3de3f885590fcd)) (q (w 0x40e34e8b7f0e01 0x1ab438583f5135d 0x1014345410b96fe 0x12408586870d4a) (w 0x68444084bd0206 0x1d2445d85bf024a 0x238446782dd126e 0x13c00982b3006a)))) (q (q (q (w 0xb743a488bb0b7e 0x24dc22c8a45041e 0x1f12024c1e10066 0x1dbc34e87ff0292) (w 0x40e29e87530ff6 0x72426880550221 0x2754157800b0116 0x24dc3a485bf0092)) (q (w 0x22ec01989011102 0xce0f0804f05ba 0x12636280ab0ef1 0x12c443b82430e15) (w 0x21dc13f410b8342 0x14f44f981030216 0x1d240d0804d136a 0x33410788cf0026))) (q (q (w 0xc240928a3f137a 0x13c16e81e10caa 0x24c4ea404d8066 0xdec3aa83288217) (w 0x42c34684b3083e 0x134440854507be 0x78429580711176 0x57c019804f05ba)) (q (w 0x20cc42181dc809b 0x27cc05140718ab2 0x25fa085c691016e 0x1c042ac81dd1086) (w 0x26740d0868b0e16 0x233c038810a8223 0x812038c99d0342 0x1c43bc866f016e)))))) (q (q (q (q (q (w 0x8c44ce81a1119e 0x2dc5bf40718b46 0x444038876f0d3a 0x26740d0820f119e) (w 0x28fc1848125009a 0x13c0f080330caa 0x2772019c01305ba 0x1a92026cb050ab2)) (q (w 0x207a027c69d0ab2 0x3fa038c7fd0ab2 0x3fe3bc86a500be 0x162416e84350e91) (w 0x1360d088a3009a 0x42e45180330b11 0x13dc24b83e50025 0x16c432d854d08e6))) (q (q (w 0x16cc2b882770c7a 0x26d2088c17710c2 0x10d43a489d50016 0x26f41234199935a) (w 0x6662c481f30332 0xc1c12c8033048d 0x6662c481991146 0x228c2c482dd048d)) (q (w 0x1a320ccc19904b6 0x1a0454c419d85ba 0x1e4c2ac87888393 0x1b9c2ac86dc83bb) (w 0x7a6277800083c3 0x8163188559154d 0x7fc55d821d16b1 0x10d2117c04d0406)))) (q (q (q (w 0x1564337423385ce 0x8e6106805b0d3a 0x28a418582eb0409 0x442121c5891146) (w 0xbbc3fd4111847a 0x936068820c848f 0x1340ee8111048d 0x6640e48001041e)) (q (w 0x228a088c8a303e6 0x9cc2fb41998066 0x72645180a701be 0x411e82391215) (w 0x77400980ab041a 0x9e414781db0332 0x4441858307024a 0x1c610480711146))) (q (q (w 0x17444498239045d 0x40ee823d0546 0xb7415d804d0a9a 0x162410488a300e2) (w 0xa341438204809b 0x3fc3e740719146 0x83c29e81030ab2 0x83207fc01303e6)) (q (w 0xc2c13c812503f2 0x4c10480ff060e 0x784000803303ba 0x13426985490896) (w 0x3fe2c488a305d6 0x197c31084170419 0x3fc07b83b313c2 0x13e42a480010856))))) (q (q (q (q (w 0x82417585bb09a6 0xcc0ee8013009a 0x118a026c8a30b12 0x4c104820d0472) (w 0xc24176837c81ff 0x170c2ca80ff024a 0x4c10680b704ee 0x411e804d00e2)) (q (w 0x8242c4803303ba 0x82412381771146 0x29d421a8204809b 0x228c02688cf0452) (w 0x72458481dc81ff 0x228c104804d119e 0xc1c14781db0002 0x228c07f830b024a))) (q (q (w 0x344139800081ff 0x29c11481dd0d06 0x81452c828f03b6 0x1344678a750466) (w 0x2602053c8a30412 0x40f2823d0c1a 0x29c0f0844b0a92 0xa3c0ed810b03ba)) (q (w 0x8a452c812504f2 0x3dc1198205115a 0x233c53a80ff0412 0x29e10688a3009a) (w 0x4941068b790f9d 0x11342ac80130412 0x3de00985590d76 0x19f41988b790419)))) (q (q (q (w 0x13c07b87ff14ce 0x4941048013048e 0x13e45180710612 0x1524083837b00a5) (w 0x134c0f88875096e 0x13c45682290372 0x228c02688cf014e 0x233c1158204809f)) (q (w 0x13c17382eb009a 0x19a4009404d9146 0x174c2ca820d00a7 0x90c09282bb0072) (w 0x13c1738001009a 0xbb40f0824d1146 0x77410488a3009e 0x1624451804f05ba))) (q (q (w 0x1f4c1ce81488073 0xddc213892c809b 0x17bc41d807c809f 0x6c449c85a9066a) (w 0x19fc31e83570bfe 0x2b0c33c40718072 0xe43c987a910d6 0xe403682fc814f)) (q (w 0x1b3c24a812681ef 0xe45a840ff824a 0x41e01c850a8207 0x322085c0d90431) (w 0x3260c4823d04f6 0x1c8c11e81fb0db1 0x17c54a41118072 0xa1c51b405f9576))))))) (q (q (q (q (q (q (w 0x52601c8302824f 0x138a0ccc03908d9 0xe426f41b98072 0x76e01c85388393) (w 0x14d20eec03909c1 0xe423741e18072 0x7c601c853683cb 0x13920fcc03905fd)) (q (w 0xe446d42058072 0x83601c884e8413 0x19c210cc0390bd1 0xe456f422f8072) (w 0x8e601c85a08467 0x2512121c0390cfd 0xe443342478072 0x96601c8550849b))) (q (q (w 0x25ba12dc0391249 0xe429942738072 0xa5e01c850884ff 0x214214cc039136d) (w 0xe442a42a18072 0xb6e01c83fe855f 0x2532175c0390ae9 0xe413742ef8072)) (q (w 0xbf601c867884df 0x44a0ecc03903b1 0xe41d241138072 0xc0e01c89e885ff) (w 0x269218ec0390c39 0xe420843338072 0xd3601c89888693 0x230a1aac0390b09)))) (q (q (q (w 0xe44a943618072 0xde601c8b1c86d7 0x250a1bdc0390b5d 0xe4315439d8072) (w 0xec601c8a2a874b 0x2dba1dac0390b69 0xe400e43df8072 0xfee01c8922803b)) (q (w 0x6321ffc039134d 0xe4391418d8072 0x25601c8094880b 0xcaa208c0390c99) (w 0xe4230432b8072 0x109e01c85fe882f 0xc6206ac03901a9 0xe41b143198072))) (q (q (w 0x10b601c849e86c7 0x22fa217c0390bd5 0xe42c044338072 0xd7601c835c887b) (w 0x1732076c03901d9 0xe409e44438072 0xd0e01c8342827b 0x155a1a7c039069d)) (q (w 0xe42dc444d8072 0x118601c85d888a7 0x163a0d4c0390351 0xe4132446d8072) (w 0x11be01c857284cb 0xd1223ac0390b91 0xe414843458072 0x1de01c80768523))))) (q (q (q (q (w 0x66a249c0390a75 0xe4025419b8072 0x1f601c807c8097 0x1e4a01cc0390375) (w 0x165c3cf41bb90d6 0x12c623982d2893f 0x12ce12c847315d5 0x1e3a25bc7cb0f9a)) (q (w 0x48a263c791055e 0x17540ee4123913a 0x2b4c3b144cf8372 0x29f2268c7910f1e) (w 0x2b4c3b244d38742 0x1386331804489bf 0x137e3d284df0f4d 0x1e4c3c480f50f05))) (q (q (w 0x3b611e80ec89c7 0x90a272c0f50ef1 0x1dba22dc45b0c26 0xbaa273c6910aa6) (w 0xc72277c4310a32 0x2ec022405b80b6 0x16742b786630c86 0xeba05dc27b04fa)) (q (w 0x10ac23044ff842a 0x118612c82eb11ba 0x1bca0edc4cb03b5 0x132e3b1876d0886) (w 0x42282c6b513f1 0x285a008c72d026e 0x2974184450995e2 0x446088842c8a17)))) (q (q (q (w 0x50634f81410c69 0x13ca173c2e7154d 0x17ea287c16f105e 0x93417586071322) (w 0xc641f883f30052 0x139c3b387150ee2 0xe643b180130806 0x1dbc3bc84a70eea)) (q (w 0x140218cc013146a 0x22c124450184ae 0x976159810d04ba 0x139c3b484e50edd) (w 0x14461f9835289cb 0xdac1fd852f0865 0x14a611e83b30a2a 0x1fe41fa84110c35))) (q (q (w 0x1b040b5816702da 0x5b40008b2f0f92 0x1b04055816b02ce 0x122c2438513051e) (w 0x116e012845a8157 0xaec1b580d10e09 0x122c2a282ed0dc2 0x1e3400087730912)) (q (w 0xc9424289628a5b 0x256438243258912 0x91c46487c906ae 0x1e343f583251016) (w 0xbcc225802f0856 0x15140b5816d0a5a 0xbe44f84890916 0x242179c21b101d)))))) (q (q (q (q (q (w 0x121c1ae820d04f2 0x50c44f842b0576 0x122c2a282e30dc2 0x116438e87f90912) (w 0x5ac0b68167005e 0xdea048c0010a3a 0x186c3b9817705e6 0x12d42bd81a1119e)) (q (w 0x1b840a180911016 0xbc22c82e30e3a 0x12140b685450576 0x12240b5848b02ce) (w 0x10ec269402f8ff2 0xfbc40781990542 0x18a413c827b0a26 0x122c119835d05fa))) (q (q (w 0x1edc397848708f6 0x459787430ff2 0x5ac0b3816d005e 0x12fc25940918ee6) (w 0x233c10d88608333 0x203c0cc880b0af6 0xb0c3c687490342 0x8e404888a90576)) (q (w 0x2cbc3a18489090a 0x5ac30d802f0002 0x2463b9816d02ce 0x1fe415083ef0155) (w 0x15a40178001165e 0x1dcc0b3816d02d6 0x1f22048c0910f46 0x2443fc880f0732)))) (q (q (q (w 0x2440a087f88123 0x5060b5816702da 0x1fac1d3804f101d 0x202c239832d09ee) (w 0xa8c06681a1096a 0x61c3c6823d06d6 0xa3c18482bb0282 0x4943a18489090a)) (q (w 0x1dcc2b4861b0122 0x90c32e82390ac2 0x2cbc12388b30c8a 0x59c0b6802f0002) (w 0x13e048851f02d6 0x13c20080ab0525 0x5b401785690ee6 0xc9c0b581670642))) (q (q (w 0x13e0ea81b4805f 0x1dfa02dc21d00b5 0x932048c79308de 0x2d9435140ab9072) (w 0x442ee41418e12 0x8e402f89d68023 0xbc194405f8606 0x3e017800e82cf)) (q (w 0x22006c02f0019 0xbc3884009805e 0x5b6017897a82d7 0x274a0aec02f02b9) (w 0xbc508421d805e 0x56e017815a8527 0x422017c02f02b1 0x8ac173409b8136))))) (q (q (q (q (w 0x42652c830d0612 0xc34184822b0dd5 0x3442294159892a 0xc2c36e82d90f12) (w 0x2a9c114849501fe 0xbd4143828f051a 0x1e24068836a85b3 0x1b7455382d70002)) (q (w 0x56411582290576 0x115c16c830d0612 0x2a9a0acc7010ede 0x4244568287051a) (w 0x17430c415982b2 0x2b1216cc7c50d3a 0x165434e8355160e 0x1dbc0508789049a))) (q (q (w 0xd5434e42e7824a 0x4c01980b708ae 0x56409287c505ce 0xef20acc76f0e02) (w 0x2ac1e28085109a 0xec03483310822 0x1422042c20904e6 0xa160a6855d050a)) (q (w 0x53c47b8a8b0a15 0x1bfc42984ee829f 0x3c44e442e78e1e 0x1c3c4ad844d0e12) (w 0xcc107870b10a6 0x23dc0a78a5d060e 0x53e5458aa30e02 0x1c3c00085150bc5)))) (q (q (q (w 0xc2409288530066 0xa3c14286c91516 0x53e38086f5029e 0x4ba179c26d07fd) (w 0x90a097c7b1016e 0xc442bb430b8c7a 0x7444df4321862e 0xc4408286f8864b)) (q (w 0xc843dc41058626 0x1eba190c6030c7a 0x4163a58321020a 0x1814190c8310f69) (w 0x1ebc189831104b2 0x1e6a193c0290f7a 0x5c402b84d910be 0x124424b83930716))) (q (q (w 0x96431e86050c8e 0xc5c18983110486 0x1ebc3de87b9020a 0x181c1904329864e) (w 0x1ebc3de83130622 0x184c09786f88643 0x217c02b83930c06 0xc9c3d781050626)) (q (w 0xc84320849702e2 0x143dc8311062e 0x111c0b541058652 0x4160828766825f) (w 0x5ae03180dd023d 0xba188c50d1529 0x70406588f5138a 0x32e0b1817e805f))))))))) (q (q (q (q (q (q (q (q (w 0x720b1c36507d1 0x8040a882f30ee2 0x224c11c833300da 0x157a0bfc10504b2) (w 0x196082806b00ca 0x5440ab8a090e61 0xc4e30887dc85e7 0x119c080833f00f9)) (q (w 0x3340174317820a 0xbe231866900ae 0x1ffc02483f70749 0x1c2c09687fe8093) (w 0x6ec1ae43218dce 0x293c5be43278f52 0x165411b81cf0312 0xbbc1a68327014e))) (q (q (w 0x203439c824d04e6 0x6ec37387930e16 0x41456487a91586 0x2dc0148272814f) (w 0x1c2c07980cd0fc2 0x3ae07583210ef2 0x6ee21783870541 0x934303853d157d)) (q (w 0x1a9402e87cf1032 0x1f843e780011592 0x5e42b5405d8e16 0x2dc4b08277105e) (w 0x4945954327820a 0x258423181ff04f2 0x224c2b8870b0cde 0x93412c82430b2a)))) (q (q (q (w 0x68415581c1119e 0x2c51787790462 0x822155c0eb012e 0xaac5c24329816e) (w 0x28bc48e89b109ae 0xaae07580970016 0x233c385866f0651 0x28bc3bc857f0653)) (q (w 0x1f8415587a909d2 0x3ac005809700ba 0x1f8419487788557 0x1b9c3d487ff0286) (w 0x27240e080e88653 0x2cf4019832901d3 0x2c51788f10556 0xaae02e80eb012e))) (q (q (w 0x233c194c3b10d49 0x1ffc3d4814301d2 0x1d4459e80330dce 0xd443e78a2f0556) (w 0x17447884290856 0x4075800b012e 0x10ac19487fe81d3 0x1412988cf11e2)) (q (w 0x3a43e7842906a2 0x11c024414381d6 0x19ac2a14049883a 0x59c3f08049084a) (w 0x18c40758915077e 0x3a415c8a91037a 0x1d4400280eb0286 0x1aec28340498002))))) (q (q (q (q (w 0x4ac56187a88287 0x3a407580490b46 0x1ea2024c0010ea2 0x1c2c19081390182) (w 0x29e4fe80a68257 0xaca155c12b0ffd 0x1de2194c0eb01d2 0x1c2c19987e1016e)) (q (w 0x28ba155c2ab0f9e 0x2c15588cf04a6 0xe041bc42ab81d6 0x1ffc3d4812b0cde) (w 0x1d4412982dd119e 0xca400082ab000a 0x2a40a1412b81d6 0x59c1a880470d8a))) (q (q (w 0x233c3f08b83084a 0x18c4385832104a6 0xb8c17082df04ce 0x3ac00287510092) (w 0xefc19487cf0002 0x1aec1f640498256 0xe9c3858779016e 0x93430b812b0fc2)) (q (w 0x174024c0e90092 0x2a6239881e80bb 0xe54198899105d5 0x15b42d2859f02f6) (w 0x36c03481bb0ad6 0x181c19982730412 0xa8a074c105049a 0x1a2418240eb8576)))) (q (q (q (w 0x25ac352412b840e 0x6ee08288ec8287 0xa103c1050ac9 0x4142b54003820a) (w 0xaae082856c84a7 0xc6a170c1050c45 0x4142f9431b820a 0xca608287248643)) (q (w 0x158a196c1050abd 0x4144c94355820a 0x9fe082827e86f3 0x17ea1c9c10507f9) (w 0x41448343a5820a 0xef608289388763 0x2aca1dfc10515a9 0x41456d43f7820a))) (q (q (w 0xaa608282a887fb 0x882162c1050589 0x4144524221820a 0x9ae082826a8803) (w 0x229a20ec1050999 0x4140734447820a 0x1136082858281cf 0x72070c10501c1)) (q (w 0x4140c6401d820a 0x114e0828578831b 0x167a140c1050501 0x41406a4457820a) (w 0x11660828a2081ab 0x4f202cc10500b1 0x4141a7413d820a 0x119e082846c869f)))))) (q (q (q (q (q (w 0x9021a2c1050689 0x41403b4241820a 0x12e082804a80ef 0x402038c10500e1) (w 0x41401c4101820a 0x21608280848073 0x233c5ac898d0471 0xe1408f41058ef2)) (q (w 0x35629380d488db 0x116a23dc0f909a9 0x4b406a445b8806 0x4b614d81fe81ab) (w 0x1c3a14dc44b06f9 0x121638086c90bc6 0xb82243c23f04ed 0x21144c883f307e2))) (q (q (w 0x18a412c860505d6 0xe1c1f542e18466 0x12260ea83bc870f 0xd5c29182d30952) (w 0xc2e1858a6085a7 0x115a1e8c3d1119d 0xf8c1bc848b9322 0xdcc1b244958162)) (q (w 0x25d42264365867a 0x222a226c3d30662 0x10415244cd86b6 0x1ca435f44d38546) (w 0xba4172869e89ab 0x1c3c09c87ac85cb 0x2a3c17c82a28273 0x90c11c85710ac2)))) (q (q (q (w 0x12c25942e9847a 0x103e20785bc89af 0xd4a1fdc46907f5 0x42c11783f307e2) (w 0x165419882970766 0x42e12686210c2e 0x1de168807705f9 0x8be19884a30499)) (q (w 0x1e2168cb8f0ef1 0x52400a8251068e 0x1e62ef862907aa 0xe541c7836f05d5) (w 0x1e21a9c24d0c0e 0x77e10281b903be 0x11a63ce80df0efd 0x6c19f832d0201))) (q (q (w 0x364205838b071e 0x13ec221410182d6 0x128e00e82388817 0x862274c5710485) (w 0x31611e836b018a 0x421aac3550bf1 0x1fea004c009001a 0x4e4401400d967e)) (q (w 0x4e612482b68023 0xa8a15bc21b0945 0x159c16481a304d2 0x9ec17c818d00ca) (w 0x19645482fb04fa 0x172c16381db0635 0x7c20c6c28301c6 0x6360c6825104aa))))) (q (q (q (q (w 0x1a8c40b839b0f99 0x1ddc3ef80b71696 0x1a41d841db8e12 0x15c052827683e3) (w 0x29611c82090b8a 0x9ca134c0050499 0x6c15742c781b2 0x10c213431b8032)) (q (w 0x6140fe439b8082 0xf8c1bc41fd8312 0x6dc4674379815e 0x1c9c04287ec836f) (w 0x128e22586dc87c7 0xe1a017c02f119d 0xa8412682090c2e 0xec1b98162870f))) (q (q (w 0x83430b833d0036 0x93421782730412 0x1c9c3f484930fce 0xd920b1c45b004a) (w 0x83415087c70e3e 0x82401d801b070e 0x93430b83e904e6 0x104430b87c507d6)) (q (w 0xe1c3fd433d849a 0x116219ec33d0f96 0xa5c37f401b8036 0xa5e37e87070df6) (w 0xd9619e8a49085d 0x1ff21f4c3891259 0x8a406543eb83b6 0x47c021822e8197)))) (q (q (q (w 0xe5c1f3831500c6 0x216c30986051322 0x96410682a1016a 0xcc420882390486) (w 0x5ec12985a4845f 0xf9e42087e682f7 0xd24490835f023d 0xd2612686210b2a)) (q (w 0x2a3c064c2f70191 0x104605b8b9286bf 0x3bc1cc836f0725 0xd7c140436f92ce) (w 0x1f143c4876f016e 0x173c3cf872b0fee 0xe4e11c85c5048e 0x2dc38a822f0ed1))) (q (q (w 0x2062217c0b70ee2 0x3ba22dc7cb01ea 0xd92245c3790916 0x11fc1944493885e) (w 0x11cc0348491065a 0x26444ba835b157e 0xcc44b3839906de 0x116a248c2f301de)) (q (w 0x7121b2c365085e 0x8cc2ef89ab0192 0xf4a064c2470b9e 0xb0406441c5816e) (w 0x54c0a88202885f 0x26007800889f7 0x1212007c6690695 0xc643b4434b90a6))))))) (q (q (q (q (q (q (w 0xde422b4319816e 0x80c067820086f3 0x1b4406a876c819f 0x3563b887150ec6) (w 0x106617583850831 0x86206ac0d50edd 0x141e11e836b05f2 0x1e61cc80790409)) (q (w 0x81623f848103b9 0x7961ca843f03c9 0x6cc21fc2530b55 0xe5c197838c8367) (w 0x18dc12983bf00d2 0xe9c1a884f702de 0x129c2158423084a 0xec40f28456865f))) (q (q (w 0x8cc13980690c52 0xe1e28d8209070e 0x88c031806908a5 0xe361408209043e) (w 0x24f209ec4570279 0x4821cbc47f0902 0x3341b141218166 0x1d3c39c43bf84e6)) (q (w 0x7c4139450982a2 0x2b415541f18412 0xada285c1f10166 0xe9c013450d80da) (w 0x144e031811e804f 0x1fa43f8842f0ed9 0x69c26284aa885f 0xdb426081c88957)))) (q (q (q (w 0x334212846886db 0x1b542258b3d004e 0x1dfc066846901a2 0x145c32282430cba) (w 0x4040774027959a 0x2cf436e451b8732 0x147e05b801e8a3b 0x18c111821f08a5)) (q (w 0x12040f0421f8502 0x188420c41e18906 0xa063cc8443049a 0x72626083730391) (w 0xdce45484fb0039 0x106631283530889 0xe3428583cb0232 0x1c9c3f482a105d6))) (q (q (w 0x11ec14480db01be 0x526111814888a7 0x522111c3f90f05 0x1a4090414984fa) (w 0x66c0b5832c8243 0xd5c2ca8317066a 0x9a41a1807d05d6 0x1e3c3c182230f22)) (q (w 0x1ae203ec78b0e2e 0x19a400f426982da 0x1d8c271851b066b 0x1c5c3c387830f26) (w 0x165411986290f16 0xd0e014824d0c0e 0x48410f8453023d 0x17843e1876d0fe2))))) (q (q (q (q (w 0x165421787270fd2 0x14443b4421f849a 0xd941f880af02aa 0x13c41d980b71242) (w 0x110c06f8017003e 0x19741a1821f073a 0xa412682430c42 0x7a10fc001094e)) (q (w 0x18842ca80df001e 0xe321fcc029049a 0x1f0c3b687f11172 0xd0c1fc87270fd2) (w 0x1f9a10fc21f0052 0x87c3c487c50816 0xd0e04e8424843f 0x79405a83b10279))) (q (q (w 0x1ce44068827070e 0x8be22b822e827b 0x93430383010411 0xec4406822e8603) (w 0x82408f8301016a 0xc06126859506a6 0x8bc07c839505c1 0xcc44ba880d014e)) (q (w 0x29e014824d0c2e 0xe641cb834f05c1 0x8cc3288629014e 0x8ba053c3310052) (w 0x29c16181e503c2 0xc0403480630556 0x19cc314833112ea 0xa412686170466)))) (q (q (q (w 0xe9c1f88598814f 0x9ac59e833d0cc2 0x1e0c06689fb0232 0x14ac121865d0e3e) (w 0x21424580f485c3 0x1e3c3c982230662 0x181c11986290f16 0x90c31e82f3049a)) (q (w 0xc541ca834e8603 0x2ac031844d0556 0x19a409083f312ea 0x124c19880b708c6) (w 0x1c5c3c787830ec6 0x165411986290f16 0x1121a7c24d0c2e 0x9ec33380e908fa))) (q (q (w 0x25840f880d7030a 0x8f405b86690822 0x19742b8824d0b2a 0x2bd440e40e98486) (w 0xb0c0f0838683e3 0x8cc33980b701d2 0xec428982aa81d3 0xe1c22b8975016a)) (q (w 0x1df4249833103ca 0xbcc07487750ee2 0x185c2ca82330c52 0x2d6121863d049a) (w 0x8cc32881df05f9 0x7861e5841883bf 0xe9c39d86b10a85 0xbce27984f709f2)))))) (q (q (q (q (q (w 0x1dd43b48715014d 0xd7c26481dc814f 0x11cc24788eb08ae 0x1f2c3e387cf152a) (w 0x9ec15580e905c2 0x35c0a881850032 0x19a420880230076 0xd3c05380b708c6)) (q (w 0x15c42b0801f06ca 0x90c11c86510b2a 0x100c0148233049a 0x2bcc3a04023843e) (w 0x29e0a981570e6a 0x23f41c381e506f1 0x1d8c38a877d09ca 0x8cc31487690ee2))) (q (q (w 0x1162074c24d0c0e 0xec06b82c3087a 0x1f4c3e78019152a 0x104423186690e3e) (w 0x7c1a780e9016a 0x93412185950ae2 0x5ea05ac0290046 0x233a0abc18502a2)) (q (w 0x76c050417b82b2 0x35c0ab82768143 0x220abc23d151e 0xc3411582290a0a) (w 0x3ac18241db824a 0x10ca075c20f03ea 0x18e428741f589f2 0x35c1d881a304a6)))) (q (q (q (w 0xdac14e84d30546 0x1584121865d047a 0x5d40a885210472 0x44408a812c8453) (w 0x22a409280eb0452 0x86413c82390ac2 0x15c4208823d016e 0x139c21b85210486)) (q (w 0x4465a587fc81d7 0xf9a050c5250141 0x4aa08ac0df1692 0x86413b827902e2) (w 0x8e42b082430ae2 0x2a94579877c8257 0x4b622a87770ef2 0x5dc40280391039))) (q (q (w 0x8f4076823b02a2 0x90c2b881ab025a 0x180201cc2391152 0x12f4368812d8896) (w 0x1dd42f684b316fa 0x1b40f042298356 0x2a54285845b01de 0x5444f78b5902ee)) (q (w 0x3b411d80d101b6 0x18a40d58229047a 0x15c412685950532 0x14ac11c88a90486) (w 0x100c05083eb0072 0x3ac0bb841083c3 0x176a075c43709ce 0x1fc11b82d504a6))))) (q (q (q (q (w 0x994153806700c2 0x12cc07c839d12ae 0x3543b682890996 0x6ac17a87750e2a) (w 0x15c407582390ac2 0x238c11d40d58486 0x35411e80ed12ae 0xe429580eb03c2)) (q (w 0x8e42b888a90ac2 0xfac0d580a10486 0x35641986908073 0x112c0968aad0849) (w 0x85c1098400825b 0x233c01c800083c3 0x564074801e8073 0x2074c0a10072))) (q (q (w 0xe9c14f84f90866 0xbb459e812d0a8e 0x34436882138896 0x85e1238645019a) (w 0xaac21584570419 0xdc415d803f0a92 0x12cc1a682ff097a 0x13cc1d585008453)) (q (w 0x116211dc2a509ee 0x60c1178457127e 0x159c24e830b06da 0xaac330823b046e) (w 0x8a40d781a7065a 0x19741198651015e 0x191411c85610486 0x47c00b852b048e)))) (q (q (q (w 0x7c139824d0b2a 0x1dc43ba81f308aa 0x3a410b80010e2a 0xe40ac83eb0142) (w 0x79c26540e98ef2 0xf241dd40e981d2 0x12ca0c1c4f709e6 0x13cc41784c3034e)) (q (w 0x64129815708e6 0x147c1048a8f04ee 0x19742b881f3014e 0x8f406b80db0486) (w 0x13cc193801e814f 0x1ce441384730956 0x15c411e80a71032 0x91c32282430cba))) (q (q (w 0xfac00080d701b6 0x29e05080e90072 0xff4077819100dd 0x1be10382ab0afa) (w 0x9342ca80a70669 0x2362053c0a101d2 0x33412386450426 0x1364193802082af)) (q (w 0xbac07781a706ea 0xd4421584af0952 0x10a421186cb0676 0x120c1e48b3d043a) (w 0x11cc27b84f3074e 0x15c41198629047a 0x1914121865d0c7a 0x12340e44021848e)))))))) (q (q (q (q (q (q (w 0x6443e084451332 0xec422c860f0c4a 0x185c11986510c52 0x3441238645049a) (w 0x37c04280d701b6 0x125c0f480aa810b 0x15c40bc833704ee 0x1b2a0bcc2430c7a)) (q (w 0x212096c153025a 0x118c1b1817907e2 0x1654010801f016e 0x35c06d852b049a) (w 0x191406680d1025a 0x84c4fe4021848e 0x19140f981570042 0x2010c0cd048e))) (q (q (w 0x244c3d9899908e6 0x10ac1e58549097a 0xbb434d81910396 0x84423869904c2) (w 0x194431480d101be 0x14ac12386450466 0x95c33080448043 0x54c0d784f30442)) (q (w 0xdac11e840508e6 0x21613982430cba 0x165405380210669 0xfac05080e9049a) (w 0xbfa010c03902b2 0x2dc06240a186a2 0xa1c07f86ae814f 0x76c17a828f051a)))) (q (q (q (w 0x840ac8133018b 0xcbc07740218072 0x36c066823d0f96 0x2064398880501ae) (w 0x93430382330c52 0xe640e82430cba 0x3a62a383a703e9 0xe4176844b167a)) (q (w 0x23640668001047a 0x843fd88470eea 0x1f1c1f9806e8073 0x124c0a880190fa6) (w 0x7c231841112ce 0xe406b80db03e6 0x181c2ca82990c52 0xd441218571049a))) (q (q (w 0x840af80cd0686 0x1f3c09e801e8073 0xe614c86290072 0x10441f9801900dd) (w 0x7c45c816308c6 0x1a6459087270fd2 0x36c06f81f30072 0x165414c862901ae)) (q (w 0xe61218571049a 0x1a4418833f00dd 0xd443b484e51402 0x1de4144877d0686) (w 0x181c01c87710e2a 0x57c14c824d0c52 0x36c066802103e6 0xa0a01cc00101ae))))) (q (q (q (q (w 0x9ac14985c70496 0x640c283f50416 0xefc02b817102a2 0x2dc231841112c2) (w 0x165417a823d003e 0x661218571049a 0xe8c3b481e7071d 0x112c212869106a2)) (q (w 0x33400c87790da2 0xe4126860701a2 0x101c145855a8033 0x10ac13c8263151e) (w 0x1a6c1d1819108c2 0x1db434c826105da 0x18a406f80cb0032 0xe412185710466))) (q (q (w 0xb6200cc0010042 0xe6066834306a2 0xbb407440698ffe 0x8f403484a30a3a) (w 0x1b743b780cd02be 0x4126860701a2 0x66010801907ce 0x54c01e81d10365)) (q (w 0x5c1b58405015a 0x1dac1b7876880d3 0x1a43ba87150ef2 0x16543038617023e) (w 0xa6412682730c52 0x6401081f3094e 0x9ca068c0010806 0x64068876f0a3e)))) (q (q (q (w 0x2bc085834881a3 0x1c543b7876d003e 0x5c03487750ee2 0x9341398595023e) (w 0x640f98021094e 0x66014800101a2 0x1a61998a9504ed 0x1f3c14f81e110c1)) (q (w 0x19c03487cb0f8e 0x36c28f82090666 0x8e445482430ae2 0x233c1268595066a) (w 0x4a407740af8032 0x33414487690bda 0x3dc3b440d1919e 0x18a430380d101d3))) (q (q (w 0x1de44678299049a 0x1da418c833281a3 0x233a07fc289003e 0x34446780ff01d2) (w 0x2bc01080190ede 0x15404d40198052 0x13541be82e50012 0x49409581250456)) (q (w 0x29a004c0cb09ce 0x70c0988009019a 0x4dc21b80b7024a 0x139c11e815f0266) (w 0x233c27480ea8013 0x8400c80010012 0x29c08480388013 0x3ac54788cf04f2)))))) (q (q (q (q (q (w 0x10dc05b812502be 0x93430387ff09ce 0x2400082430ae2 0x29a004c0190042) (w 0x139c21b8125022a 0xa400080190012 0xf141e3820c8013 0x58412a84330776)) (q (w 0xc744f581a30312 0x11f40b78177076a 0x94c31c860f0306 0x2cc08c84fb0762) (w 0x35c06d80df047a 0x22a4121865d0ae2 0x1a446740198472 0x8405b80188043))) (q (q (w 0x233c25382430ae2 0xcfc2234019847a 0x138c07780e70722 0x1e2c3c1807d0446) (w 0x181c11986290f12 0xaac08c8793049a 0xe6c3b180ad0166 0x8638b879101f6)) (q (w 0x109c254823f0911 0x10941d3835109ee 0x3bc3c3842b0846 0x1e243b1878300fa) (w 0x90c32e82330c52 0x3ec3c982470c8a 0x1e3c3c882090636 0x3ec1cd80210012)))) (q (q (q (w 0x3340f980090f22 0x146c180801e8043 0x1c5c3c5878301ea 0x181c2ca82330c52) (w 0x1e240108793049a 0x44c34940218012 0x2401080398f06 0x2b41aa83388043)) (q (w 0x135a02ac0b70166 0x8d40dd40698332 0x9dc033807d847e 0x26e12185710412) (w 0x1d8c3c7805b0d25 0x243c98021119e 0x1a419b81ba8043 0x131c24e823f046a))) (q (q (w 0x1e2c0bb84d104ee 0x1e443b1878f0e2e 0x1a6121863d0ae2 0x243c48b030041) (w 0x73c12984a48043 0x4641da831d0082 0xaa2020c0ad0166 0x146c1e580430556)) (q (w 0x138c0778a0106a6 0x1c5c3c581190f06 0x8425387890f1e 0x165411986290f26) (w 0x2b4059824d0c0e 0x2401c80090ec6 0x47c0218a008043 0x187c3c1403980c6))))) (w 0x2412685950042 0xa400487891606 0x13 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,1805962143481282566),(2,1917051),(4,12953534495),(6,12885737505),(7,856740954015643655261925924890),(8,138551351017505),(9,86),(10,12987016787981637378080),(12,39049601817545068939083899798003376155),(13,193140106259071069617402273802),(14,8782530966035846037480816169443342),(15,1523798),(17,626455695180450684007119847455),(18,1785979),(19,5131925054918252048440466153398299),(20,1523835),(21,14161445043),(22,26297162157928485549760526),(23,708172733762614003680923615263),(24,105559626489920),(25,16980123835),(26,1245207),(27,63145672574334286038848040321772511330),(28,827030388608137522873677111307),(32,20272877126171133685374280814479761431),(34,921139219441979310386612437042),(35,116011966996633),(36,120409073803376),(37,1382812279213819539750650301376113544635138082),(38,623959260669667791305999507473),(39,10994750418568285085706),(41,1288059732145463322),(42,193140409412957761349448032266),(44,71946960255851707316687074760767832095),(45,36876406926307849530499089),(46,14698045552),(47,67073430904874),(50,39555389443338141541557032239039399818724769013778),(52,4746544397825585799003652841922582),(55,32154429971679019530210918059777461275238670090246),(56,91301013215061677251924779344540967694669515770183690),(59,2535603288052768887249180442206234),(60,560846487465677548217813907633216331989024),(62,2332742053813524032056022133964806),(66,20605508673396393135407907357124190234),(68,55497419007054343473973257905663180870),(70,896306371617738378730550288463),(72,58035302079768664473985056),(74,2398324453952106733582),(77,1360502004779604464098097720454240170311671830),(78,1135036313882042570),(80,914293953456300074),(81,14508844018487257410486286),(82,38883691838215794685048291077734522902),(84,1053905542240329827),(85,549486988798509078),(90,58035302048264908162990111),(93,276899572657913806991181239232938856001824483575169058),(96,986394433817034909),(97,93469629595694),(98,869290937564782616),(100,20771662172869205277412538938439352352),(103,91282533294836266733715470),(106,11142342356968430452767),(112,14942272559708702466054),(113,247607352773352924822072737816),(115,222846737750257574251306500102),(116,4501248774205679591450),(118,36876480731300742438445082),(119,12987016787981905813536),(122,4501514514075243634720),(123,4501361364196363853850),(125,1053944575104409658),(126,37783433377471236348837917),(128,30512035821975053840924863109280808301809214152731),(129,11806425149670160793647),(130,783693412888412182),(131,549501283926147120),(135,8117432186925086769185),(136,15704342561),(139,52178486683627208446127590441239322671),(141,9335110974765364846745),(142,1288047087694594070),(143,1288047087694594062),(144,10551893424771143294983),(145,16624574865262352122691598),(147,106115422920864),(151,9335106464020656914632),(156,6936818043812565958802),(157,10470228001),(159,864758202691223582),(160,10552591510751938871318),(161,10552042056752986054682),(162,12886147105),(163,1139529465866444878),(164,11806425149669825126432),(165,532513),(167,106114616606750),(170,1666398940054568995),(172,128655813894240),(173,98967590625448),(174,98968060395688),(175,227),(176,14905419600110310195234),(179,14228750536),(181,10551947481160811274251),(182,14564294809),(183,194620672491619),(189,128655813247022),(190,128657491189856),(191,36875152376570203150221343),(193,7505328437694155664711705086541842),(195,106115422724249),(198,34712057849258264744838821603521693192185832554520),(201,4612194984015663063088),(202,3793251339715486174726322009661454),(203,138553095839846),(204,37783433386487233576230954),(205,4501415422235299274771),(206,76473192036149335736828076),(207,1098997068683354246),(212,36876037883342183842832395),(216,10994520702001000833034),(218,10994736881380184383498),(219,102815948431406),(220,1657386792527724592),(221,264949393471234821048244518918),(226,846785747288953183204089978911),(227,1053962721006289067),(230,3691241495),(233,4125806662055217741960492344610865374659149858),(236,3579078221850168524829),(237,106115221544993),(238,1657386792527921200),(239,20273019100574267117719066447018475552),(241,12322906976431257542670),(242,12987070831176561827872),(245,10552672637125198315567),(246,1135036313881780394),(247,16913375373),(248,9297618416049693540394),(252,1441187618913452064),(254,1360118426701742121),(258,202317723639856),(260,549456748805799950),(268,549469944556175382),(271,981886977710489631),(275,2271877479334687806636249575604240),(278,1134992875521319005),(281,3383418),(284,3539066),(288,143617366974359995321851920390),(289,3440762),(290,11806425149670160719904),(291,3407994),(292,12081062034),(294,3506298),(300,3473530),(301,481935743771099215),(302,8117414171977224265882),(307,16443482301),(308,119310702460952),(311,481918149437308975),(313,549456748805832726),(319,63140865403075788378172763244100943944),(320,31903946592997802726293685041864368154),(322,869290945887281182),(328,13577312604387119996975),(331,119854485667870),(332,27716902971),(333,139103053766689),(336,549492486759383072),(340,555396320233986056471815510634630555992074),(341,1841990940500246534),(343,517972787932479526),(347,2474733776319926066446879800156174),(352,4612194960923368480800),(354,14942074387581001416719),(355,4501415399145487908883),(356,64473683330876377718920003313610309666),(360,102262299820083),(361,60149737269758787654810196241998233606),(365,549502933931933778),(371,1135026959374614558),(372,302092128601289179863804289046),(373,549492487027818528),(375,549472143847866394),(376,128650578780256),(377,7505118021741274460483217177460786),(382,549474892694028320),(383,517972787932512298),(385,549465545972727846),(389,4501523526773130453030),(391,34154552728566677006180377),(392,56078247452687),(393,10201383001),(394,2332724718724998253256490438705158),(395,7869877015928889217684978472263759),(397,517972787932028935),(398,4501469454986541129742),(400,1824012830304206920),(402,2150183024433192946639856491315210),(403,421969577030705656456758333513648002187274),(404,1747451636638908488),(405,37783175096029308653264927),(406,1751918947952836614),(414,4501401918583242743830),(418,170161456479582186305338748896350872928290),(421,9297861641768202928158),(428,3793251339715486237786613404139551),(430,549474892694093856),(432,19647258394225192422604814),(434,36876480686280691230703647),(435,96723363592960381469196320),(436,8670987648018593210506),(437,517946946456313882),(439,263428914408203592401110826309308451886705307153596447),(441,1072086299564922611997035716622),(443,14020088508102268911676),(445,19647258394225192691089440),(446,1277985),(447,111225787599529898595065903),(448,12885303343),(449,44535254671390),(453,1504246261309063238),(455,1504246261309063182),(457,31905244729116390274479068322122170399),(459,1657386792058101839),(461,549497984988176395),(466,55497419007053436558229603100800909382),(468,2028466291749516060052333485178886),(470,563009333223759931),(471,59485224696296469153607600217912557602),(474,4501469454986473979918),(478,17531121683048928624328710),(481,11437373171306787553299),(486,138554170359931),(487,279798327561762288056119066655),(488,1135036313881763886),(489,103367400792108542871592982),(490,1441187618913386528),(491,864753254150823966),(493,105556404985886),(494,28724166778),(495,12986944727088460570656),(497,4421867385423356450014375803346966),(500,896306371543924375888534757391),(501,1917034),(502,1540278906820018198),(507,411077715827796721407849408258558233034758),(509,34760196392147388622708762),(510,15053106169082507141192),(511,549474892425592864),(518,19647258394216945615552526),(519,916129733003132679905375510555),(520,93695994163116321102151711),(521,1135012667535532079),(522,12765696388745191374922),(523,4243160982113554243598),(525,12765696388194831515674),(526,37480722275694266527842348),(531,549497984988561450),(534,549456198714441742),(538,139103925928117),(539,704545),(540,940910600227007776967636115516),(543,1346594981489491974),(548,623959258234422827059490578454),(551,14206428078128464511811598),(552,105558351159343),(554,128650578780214),(557,549495236142497824),(558,12765628834750780792858),(559,100949106358957323512569887),(561,10551929453568162258958),(562,138553095594014),(563,302087595129411570263327498257),(564,8043645209524696244251),(565,12987070831177098764368),(566,86441184830811531334901786),(567,4501514496480909844512),(568,91277847448039477437923375),(570,4501442453731822264337),(571,11806479192865622130736),(572,129207784136843),(578,9297861641767062077470),(579,11437499269896189689875),(584,2194797043434361048761553992843465852236606992293883543583),(586,454633859523945113938808465196839636058135),(591,9298023806539093368864),(592,1621357445551554600),(597,109412398910640352687251501),(600,109412029908202684592807978),(601,4501523527323087593514),(603,8633625728879776350250),(604,1062978719843696715),(614,109412288162616966941990923),(615,7464206541237453734074509424951330),(616,108207494769468566795665455),(617,11585104750433446281227),(619,168800327052463252566774282149446663061538),(623,108207494796490164559937583),(624,990463861641960605780963393586),(627,442401),(631,563003285842821152),(632,24832065637),(634,2515266397298923014271456770277404),(637,166029410197518),(639,3991985854153201052113576856492454261295464482),(641,12885819425),(643,302092128601289179863200251926),(644,1360122824748253219),(645,8295807609141580737087798440615946),(646,2474733776320442656352883920076831),(651,27918860410),(653,32156760635029823946020915162649754534525299580955),(660,37783175023969513712836634),(670,81),(671,9298217483319410770074),(679,108202661326189092844003375),(682,138546787246095),(688,3547451),(691,14315123789751604543522),(696,3449143),(699,13208332681418425950255),(701,1062978719843836079),(710,3383583),(714,3514655),(717,9298212975317508284491),(718,14794739135668052885538),(723,3186987),(738,3547447),(747,1135026959374794784),(753,4612235510913610022941),(755,3547457),(758,3624263695),(760,114856586921469712085499964),(766,10551893420373096783894),(770,3481935),(771,3514703),(773,4501514496481178279968),(777,3449175),(778,1630431714076123171),(779,3514711),(784,3514715),(790,56078247387151),(798,3449191),(799,3481959),(802,3416427),(803,3481963),(809,65288783458239154064924822),(811,12618009843414642122777),(813,3416435),(814,3449203),(820,10551929453568162258970),(823,7516577807),(827,120410080493714),(829,3383631),(834,1053958323832209555),(839,8080525187430506422427),(853,986394433816969373),(857,139102986330258),(862,6845816855),(870,111225344855148633803726895),(908,139100771688618),(932,103366643843242),(935,11142342363015744405542),(936,138546720432240),(940,279807093454708262015361998880),(942,86441553801713007995387935),(1046,1139531115805499549),(1048,12322934001327489499206),(1049,11142342353119804121105),(1054,837755299443515453),(1057,3383599),(1065,6510223390),(1069,3547423),(1072,11142297321521979711530),(1074,11806425149669892284448),(1089,1139513522008596634),(1090,3514721),(1096,1139531664957218976),(1097,3481903),(1104,255039526407083772286255489046),(1108,3547439),(1109,12483256350),(1110,1139516820342284448),(1122,869297543829495962),(1125,2744607),(1127,1425454),(1129,1053905541636317214),(1131,14508844000472858901004302),(1134,3481969),(1137,119852807610407),(1139,102816753819802),(1140,869297544030929050),(1144,990912328639144083),(1154,109412398870107956040917039),(1158,1053947873639292992),(1161,13577312604388663763017),(1162,1139539913039519898),(1166,120410617782426),(1167,134702725243050),(1171,563003285842837578),(1172,11806479192865420607517),(1174,13356005721448725102666),(1179,139102986395829),(1200,11437373169657520209951),(1203,100949475365906288218857546),(1206,96718234826095207838384153),(1212,1139531116543705242),(1218,10552235715936553009183),(1226,108202698242195238399959087),(1228,13355992207350704087117),(1229,13318999609771288756258),(1230,1139516821147566234),(1233,102815746965650),(1236,120960977633482),(1244,13355929156955920621615),(1246,12148154542),(1248,940931148534693687421135396896),(1250,102816485294234),(1256,103366643761299),(1261,102816082509963),(1265,11031603344631304355874),(1269,11437499272096421175334),(1271,6442836007),(1273,385039),(1274,42884107853839),(1275,138554169466976),(1276,1572897),(1279,12886179873),(1280,12322934001327489499150),(1283,105557411618831),(1286,138553095839856),(1291,98967590600734),(1293,12885483584),(1297,1139544861848338604),(1299,6510223377),(1303,1053962723422060682),(1310,1139531114798727325),(1311,1139516821147680944),(1313,139104060137653),(1315,1053962164874338334),(1316,5839052830),(1325,869298643206905886),(1326,106115288629278),(1327,1135022565288525917),(1329,138554169466958),(1330,138546787311687),(1339,990912328102273181),(1346,3288719390),(1348,120410617364555),(1349,106115557187614),(1354,5234876455),(1355,119853948862539),(1356,1139516821147631786),(1360,128655343706227),(1361,1245217),(1365,1139540462795194525),(1368,11437373169657520111647),(1373,3154436112),(1376,111829881506892948957519927),(1385,108203104088588605979025455),(1388,747805852612901954708832616486),(1402,562985691509047338),(1405,1139544861848379573),(1407,15975092057907826737166),(1415,100949475365906288218857486),(1419,119859653066785),(1426,1000289707586574404256400736290),(1432,138546720432214),(1435,12885540897),(1437,128655746220065),(1438,1139531116342124698),(1447,86447493819948922256482330),(1449,105565598990369),(1452,7516577831),(1480,10551749296938616569873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15da010c3f5003d 0xd1c20e40438096 0xa8c08381b903aa 0xc2418682bb041e) (w 0x1584295889114ba 0xbac1e5842b0472 0x84356404b81ea 0x18e00482850043)) (q (w 0xc34356865314b5 0x27c13c80bf0612 0x233c0bb827713d6 0x171437a823d00c6) (w 0xfbc00488ab0472 0x3d4328804b090a 0x1c2c11e829910a6 0x1c0445586fb0e0e))) (q (q (w 0x12e25380090dea 0x3bc19883970111 0x18e1f983f10732 0x226429846505d5) (w 0x2c3c1f9831b0629 0x13344cc84f7003e 0x8f407a80ef11a6 0x1bd437d87070e16)) (q (w 0x221430387030dda 0x1914121865d049a 0x2404fc005048e 0x26e2053c04b07d6) (w 0x27bc0d589050086 0x5643fd82f1119e 0x1fdc3c4872b0ffe 0x1914121863d07d6)))) (q (q (q (w 0x12c0538005048e 0x10e00486f30002 0x13da025c31308b5 0xe9431b83e102de) (w 0x7c03183f30642 0x53436481d90882 0x221430386f50e06 0x19741198651049a)) (q (w 0x214c17583cb0486 0x1bec38588ab01ea 0x8f401084a70012 0x1c2c45580f50dea) (w 0x1c0402180090df6 0x27c1f5401f8012 0x24380801f0043 0x10e00282f2803f))) (q (q (w 0x109a00fc01f0001 0x197427b83a71512 0x27cc18e409f8486 0x12f425c40a7950a) (w 0x2fe0e088ce815f 0x1a12065c1bf119d 0x276c46740d183e6 0x3ae1b488ce81af)) (q (w 0x233a07fc1f31379 0x7cc0e34107915a 0x42e2bd88ce8213 0x672089c68f119d) (w 0x53c467411583e6 0x4160f981048233 0x62052c0a5119d 0x314467401983e6))))) (q (q (q (q (w 0x4a60ed88ce818b 0x1ce03a80730401 0x4940838a5d0251 0x1c1c01480a680eb) (w 0x2400f80750012 0xaac1fe818c80eb 0x27ac1e1849d0936 0x4a40bb899500d6)) (q (w 0x11ac01f86ad051e 0x214c58789670cae 0x1bb417a86fb1492 0x19cc31487070e06) (w 0x184c11c85c50466 0x93430382430c7a 0x1c3c38584370e02 0x2437a80750002))) (q (q (w 0x243798029003e 0x7e15d82fc8013 0xdba01fc3c300c9 0x1e6400080130eba) (w 0x1c6c37b877f094e 0x18a43d4879f0f4a 0x181c11c885b0466 0xa4004824d0c2e)) (q (w 0xe4a032c00913f2 0xf4a011c0090046 0x3d40778063092a 0x1c1c38586fb10a6) (w 0x8c37687030e02 0x18a403284a70026 0x185c30382330ca2 0x27e40008029049a)))) (q (q (q (w 0x2e41fb40238012 0x218413b83c302a6 0xf4192406582ee 0x1c5c3c7831d10c2) (w 0x19439881d280d7 0x944035823d057e 0x86c305814908de 0x171445482330bbe)) (q (w 0x196121865d0472 0x3bc13b84950025 0xc411e817701ea 0x1e943cf87a90f32) (w 0x243bf871b0f42 0x8e42e282330c52 0x1d6014824d0c0e 0x29e241847d09e5))) (q (q (w 0x11fc40289950f8d 0x18f4295801300ca 0x41e03a80290486 0xf0c094c0b90659) (w 0x9dc16481a90026 0x2d643e782d113d6 0x1ce440688190f26 0x17144548075020e)) (q (w 0x129c00080290472 0x1fc21f40758046 0x5c0a981d1036a 0x27ac1388275007a) (w 0x41e0bb831d10c2 0x27ac15e817303a5 0x1e3c398823d057e 0x4ae10d8103020e)))))) (q (q (q (q (q (w 0x4b615181a303a5 0x1ea43cc8a07161d 0x181c00487a50f3e 0x40a098c029049a) (w 0x259a081c21b020e 0x1e243c186cd015e 0x9dc0948566820f 0x8f41e181a3014e)) (q (w 0x40c13e827b020e 0x218401e81530342 0xa42538177063a 0x4b2083c21b02be) (w 0x4ac17c827d04f6 0x1e3c3988805047a 0x14ac01484a7020e 0xfc4f54107886e))) (q (q (w 0x20343c98b590f9e 0x177c09881070e72 0x171445482330ca2 0x93430382390ac2) (w 0xa401182430cba 0x8e0008075086e 0x182c0a4827b00d5 0x1dfc3c980910436)) (q (w 0x8cc2ef80090f16 0xcb201fc2391152 0xc741e18277002e 0x68c0e9856702ee) (w 0x9ec26982a302a6 0x86c09582f904fa 0x1ae11e80a7086e 0x1dfc3c480b50de9)))) (q (q (q (w 0x142c15440758012 0x3bc01c84ef0876 0x1bdc3cc803103ca 0x1e943cf87a90f5a) (w 0x8c25380090e36 0x8e442d82330c52 0x1974053824d0c0e 0xa403a823d0486)) (q (w 0x1c3c05a8802820f 0x197405381070192 0xa425380090486 0x32603a823d0046) (w 0x1bdc3cc801901ed 0x1c3a00cc0290012 0x6405a870b0582 0xfc0118009093e))) (q (q (w 0x6625380290192 0xb0401fc0650025 0x8f4121865d014e 0x68405740658052) (w 0x119457a8927075a 0x14a406f86f70e02 0x4421b8b170766 0xe9c21040af847a)) (q (w 0x2dc1a880ab013a 0x1e7c3d486f71062 0x43a04ec24d0c0e 0x12f40f783ad0856) (w 0x68406684b503da 0x2741618af506d6 0x10dc0578b370662 0x345a9823d0022))))) (q (q (q (q (w 0x57c01180290012 0x134c19640198032 0xb2413b83c30172 0x6600c80008047) (w 0xa610f80890e01 0xa0204ec00913f1 0x1e7423487ad0862 0x2ae004879f0dee)) (q (w 0x2e407280030b0d 0x86417784d30162 0x9da001c2390ac2 0x45c23b40af82ee) (w 0xb0c2f385c50ac2 0x37e10d81dc8193 0x1d60048b5300e9 0x292072c00916a5))) (q (q (w 0xc7c09740a5816e 0x6455080a4820f 0x640108700814b 0x19dc02880c28043) (w 0x15c06681710016 0x8243348411014a 0x1d411e8021016e 0x8e42e2885b0026)) (q (w 0x212005c0191542 0x1e943d3890d004e 0x14ac00c8aa10012 0x8603a8021043e) (w 0x1d401080290155 0x2e00c8aa10016 0xc9c07180db0a0d 0x10444b08151030a)))) (q (q (q (w 0x10dc11c85c5016e 0x90c32e823d014e 0xd1417d80028043 0x1bdc38586ed0586) (w 0x191425584fd0042 0x29c2798ac1048e 0x197423984f7076e 0xe21b823d0486)) (q (w 0xc008829b0085 0x3e405e8ac1162e 0x27fc0a28473047a 0x10dc59d800d01ca) (w 0x90c32e80090016 0x2062001c0191542 0x7c2a5400b8152 0x11741c7842b09ba))) (q (q (w 0x13e4038839b007a 0x13dc27983c90772 0x197412686210c0e 0x130c25e84b10486) (w 0x19141ab84a90982 0x8fc270401f848e 0xc6c010c1bb0b3a 0x9ec067874f03a2)) (q (w 0x2440bb849d048a 0x13443c8877f0f26 0x1c5c3c5878f01f6 0x22a411985df0012) (w 0x90c32e863d0472 0x9e00180191542 0x137c23884db1371 0x1e943d487a7121a))))))) (q (q (q (q (q (q (w 0x29c01f881e8053 0x9c014865d047a 0x18f412386450006 0x2a8411c88a90486) (w 0x27aa01fc0090032 0x9bc0bb847105ee 0x2aac4714043847a 0x5840ba84bd01c2)) (q (w 0x11bc0a4874f099e 0x10c40c883d0436 0x142415d82bd057e 0xfc0d580ed04de) (w 0x9c11e80a70052 0x8cc32885df0012 0x18f411c85c51152 0x91c32282430cba))) (q (q (w 0x14ac00180191542 0x24014877e804f 0x90c31e82391152 0x6455082470c8a) (w 0x93c16d40298006 0x1d3c1f281bb09ee 0x15dc24e80b90162 0x1e443c9806902ee)) (q (w 0x1e2c3c780fb09a2 0x197431e82391152 0xc00c8aa10486 0x1ac40f403f8052) (w 0x171445482330bbe 0x90c32e82390ac2 0xa400180191542 0x9c21b803f0a56)))) (q (q (q (w 0x10c35e82e880a3 0x10dc01f80510356 0x8e42e288a9004e 0xa400180191542) (w 0x33c1c48782804f 0x1e5c0bb8577125a 0x1e3c07d87910f26 0x90c31e82391152)) (q (w 0x6455082470c8a 0xfe01380290006 0xc00c8065103d 0x7c2028c03f0052) (w 0x10e11e81ab0086 0xb0c0bb8023086d 0x208c40b80510192 0x8f405380430e6a))) (q (q (w 0xc0148027007e 0x22a42e285610cba 0x6455082390486 0x660a985088007) (w 0x8e25f82cf099d 0x4341ec80990781 0x2013c44b167a 0x194426740038006)) (q (w 0x182c119827b059e 0x13d2014c21b08de 0x266c250403f846a 0x75c10a803e8087) (w 0x17141ae83ff04e2 0x844430403f8472 0xb3427f4051834a 0x8cc2ef81f907fe))))) (q (q (q (q (w 0xeba02bc2430c7a 0xc8c083406584fa 0x904332804480d3 0x1160338061058a) (w 0x1dba011c2510045 0x243b286f3016a 0x1c02001c0010006 0xa004c45f12ce)) (q (w 0x1ae14a8003813a 0x24c038c41f0d65 0x1d6001899d1532 0x259a019c0330005) (w 0x1e7c3d2802f1196 0x1e643b287a90dee 0xbc37d40858006 0x268a048c0030ed2))) (q (q (w 0x23c2038c00300e2 0x1c44e880970a82 0x14f41c540718006 0x292435e811c8127) (w 0x19ec04880930662 0x83c1ea85df0b1a 0xae415d8113019a 0x4c04280710562)) (q (w 0x28f41a8807513fe 0x57c08583d10976 0x12ca038c003017e 0x1d600287fb13ee) (w 0x27a042c6ab0005 0x304118804b08e6 0x12e00180f1030e 0x12a048c1330189)))) (q (q (q (w 0x6840bd83eb000a 0x10940668b4e8097 0x11cc215842706a2 0x18a43e9881d01de) (w 0x24e11c885b0466 0x3f437140978342 0x25c04cc1990f96 0x14f42f140978342)) (q (w 0x12c04b88270dce 0x2441f580050066 0x1ac08c807102f6 0x25e04c80928097) (w 0xae406b802b145d 0x1f4a015c003138a 0x2b403740998aaa 0x5c36886df00df))) (q (q (w 0x1da43e3806e813b 0x1be00b809d01fa 0x244c1d085e30dc5 0x54c01e84bf00de) (w 0x8cc3288629012e 0x2760a187ce80df 0x47c139809900de 0x214019802b019a)) (q (w 0xfac0bd80910096 0x1411c885b0232 0x19da025c06b00e2 0xc02488190142) (w 0x1be0cc870e8093 0x1ff2042c70b0e0e 0xb5c001407580ea 0x28616f80028133)))))) (q (q (q (q (q (w 0xa052c1bd0005 0x3c400140a981e6 0x2c615a80028157 0xa05ac2b30005) (w 0xae400140b985c6 0x2fe03581b4817b 0xa060c06b0361 0x32c00140c3836e)) (q (w 0x32616e8002818b 0xa065c2ad0005 0x34400140cf923e 0x36e49b800281a3) (w 0xa070c8f10005 0x35c00140e38a7e 0x3964ce800281af 0xa076c06b0779))) (q (q (w 0x23a400140f1947e 0x3ae075800281e7 0xa07dca430005 0x239c0014107947a) (w 0x4360c380028217 0xa087c06b15b1 0x1ac07341139516 0x45e53b800281cf)) (q (w 0xa08ec7490005 0x268c0014129918a 0x46e08d80028257 0xa096c1950005) (w 0x1c64001412f86b2 0x4ce1e880028263 0xa01bc0370005 0x27140014127824e)))) (q (q (q (w 0x45608a8002826f 0x13a09ec25d0005 0x1ac08c404f80d6 0x50e41680028233) (w 0xb4a017c02f0005 0x220c001414d80d6 0xe09c8002829f 0x7a020c06b0081)) (q (w 0x1ac01f401f80d6 0x1160358044807f 0x1f3440b836f0fbd 0x1ff440f87350e12) (w 0x181411986290806 0x14126861704b2 0x9ec1ff406b80e2 0x1da438f84dd02c2))) (q (q (w 0x3bc17583210f32 0xd9421583f307e2 0x56c0c080131352 0x1304261835101f6) (w 0x12cc21384bd0902 0x684119862908e6 0x77c11286a08273 0x1e9439887cb0732)) (q (w 0x30c02580050272 0x1a6038806900d6 0xd442a480cb0849 0x12cc2158427097a) (w 0x1bec38380ef08e6 0x14119862900d2 0x1a603581a100e2 0x1c2c00989850091))))) (q (q (q (q (w 0x1411c885b0ef2 0xe9c51740498342 0x2dc19880cd07da 0x1fec3e280130cd2) (w 0x124034876f0e02 0x93430b823910b6 0x1ac0628071000a 0xd4421581168093)) (q (w 0x12fc25b84ad01de 0x8cc31480970126 0x1a600282590c8e 0x8fc17580e708d9) (w 0x2ac08b809f0856 0x216c090840301f2 0x109c1ad83510472 0x11d413e82268127))) (q (q (w 0x8b41b389291382 0x12cc26280930dce 0x1f3c40c88270016 0x1de439c880d0f52) (w 0x8cc33985df00d2 0x12403a8085000a 0x12c038800500d6 0x50c00840498342)) (q (w 0x3417f819906a2 0x124281811113fe 0x12c03880050342 0xfc424887688093) (w 0xd9433486bd07e6 0x8e442d82330c52 0x185c12c863f0c0a 0xc2035c273049a)))) (q (q (q (w 0x73c0e881b905fa 0xc611986510986 0x1fc040845509ed 0x3b203ac005015a) (w 0x4a03fc03d0062 0xac066840300d6 0x1ae002810713fe 0x8e442d80530edd)) (q (w 0x1ac04e4053800a 0x1411c885b00a6 0x41c4ff802b019a 0x47415d813e80d7) (w 0x1c04077842b01b6 0x27fc035870b0df6 0x141198629020e 0x1b9407e87cc80d7))) (q (q (w 0xf407640859046 0x21403f80688127 0x2ac0358053000a 0x8e442d811f002e) (w 0xac066827300ea 0x14e00282430cba 0x1ffc41380770dcd 0x1a639c880d0f52)) (q (w 0x1a4029834b0e01 0x1401580cd0156 0x1c4025804900d6 0x2ac23980368057) (w 0x4444ff800d0022 0x124035802b0a06 0x96433986470096 0x403880050466)))))))) (q (q (q (q (q (q (q (w 0x1dd40cc877c8057 0x1261cb87c6806f 0x20643f884b10f9d 0x14e23c80ea8097) (w 0x57c02980d701d5 0x53c207842680a7 0x19743e686d708e6 0x185408040698486)) (q (w 0x216c1cc80f501de 0x181c11986290472 0x1ae12c8647049a 0x2c43e581a100d1) (w 0x1aa034c6d70172 0x1ae11986510092 0x1f0c3f884910fd9 0x20640e2877880e3))) (q (q (w 0x34c0aa80690a36 0xfcc1f880710766 0x4c2788365001e 0x185c310863f0cba) (w 0x90c42d86290c0e 0x8e4119824d04b2 0x302034c00100a6 0x169c0f1803d0062)) (q (w 0xc5c30386470962 0xbac12682590002 0x214c38486ff0542 0x1c2c38186fb0e0e) (w 0x14c012803300d2 0x3c00940318056 0x188411c885b019a 0x130c0494069849a)))) (q (q (q (w 0x109c00f831b010e 0x234c500841b0952 0x46438486f70dfe 0x1c0c37d8a470e0e) (w 0x188432380690e16 0x14c12682590c0e 0x940188001019a 0x66c0a6401f8056)) (q (w 0x166c23980390242 0x1fd440e88230fa6 0x216c0af8133104e 0x191c12686070472) (w 0x302018c02504b2 0x244c0e783290b4e 0x66425f81930876 0x1fbc0f280ef0072))) (q (q (w 0x1f0c3f487f10fda 0x1944314823910b6 0x9412686070466 0x1a653184b68073) (w 0x1a41cc804b103d 0xe1400d404b804a 0x36406e841507da 0x3c1d980b708c6)) (q (w 0x289c02581530026 0xc401c84ef0862 0x216c30b86210c8e 0x8e412682590bae) (w 0x940af80890266 0x1f0c0318014801f 0x3bc2048966802b 0x65c00a85190fa6))))) (q (q (q (q (w 0x1814314824d141a 0x164c2c6859511ba 0xac2eb8013005e 0xc5a00ac4a7003e) (w 0x484077819b065a 0x1f4c2cd80f502d6 0x8e442d87411046 0x8cc32880490c52)) (q (w 0x298c13f401b879a 0xf8c3e1402f873e 0x13bc218802e8063 0x1944024801b00d6) (w 0x6e1e682330ce6 0xf7c21883a904b5 0x1f3c413881f0242 0xc400d8739101a))) (q (q (w 0x118c19e803b07e6 0x18a40098669016e 0x175c11c823310b6 0x3c1738015079a) (w 0x27e2007c02b003e 0x46437b40158122 0x3e00780150296 0x200ac02b00a5)) (q (w 0x4840cd814d05e2 0x191c3e28a9702d6 0x5f411c825910b6 0x1c043b780150ffa) (w 0x6e015800f0fce 0x6c00a817b13f1 0x67c063400f801e 0x1c1c0378708802b)))) (q (q (q (w 0x1fd40cc87ee8037 0x7e3f880250fda 0x143bb80370ef1 0x1400d870a8057) (w 0x4740678a228037 0x205c195881c805f 0x9400f806907a6 0x47c00b8272803f)) (q (w 0x57200bc24d0b2a 0xc605e8131026e 0x2aea01bc287060d 0x80c5428b591066) (w 0x96444989f300be 0x207402686a88073 0x2cc428a87510efa 0xcc0d0800f0072))) (q (q (w 0xee21c83ea8073 0x126072815f01c5 0x1df440e8035015d 0x52025c05d06ee) (w 0xd40a0401582da 0x99c00a813b0096 0x1654070891d0856 0x15c41198673049a)) (q (w 0xaec00780050486 0x105c3734007800e 0x297c01d85f10cde 0x1c0f5811306fa) (w 0x8c4045808f051a 0x2f40ae82bb01a2 0x4a4079811d0256 0x19cc126859501ca)))))) (q (q (q (q (q (w 0xe402480050466 0xb43b24007801e 0x4c5038a1b0dee 0x7fc4308310802b) (w 0x47a01ac21b0e9e 0x1a5201cc2090082 0x1e943b2803b80b6 0x10600780070dee)) (q (w 0xfda024c035001d 0x7ec025c00300f6 0x524024804d8342 0x11bc12882bb0bbe) (w 0x8e400e80670c16 0x81412c88930032 0x10411986510436 0x5fc3b48049801e))) (q (q (w 0x14e00780410436 0x74402dc9e3021d 0x5dc430814900bf 0x129c02987070de6) (w 0x96444980190bbe 0x814305846f04a2 0x8cc32880410436 0x20c04f4053801e)) (q (w 0xc139876d0342 0x11403d8075058e 0x7402484550eee 0x145c32d82390a56) (w 0x9644498019000e 0x182c23782510576 0x1944020821b040a 0x116029800f0466)))) (q (q (q (w 0x5240d0831b0095 0x1c240bb8861063a 0x14c02287070de6 0x6415d8251040a) (w 0x104305846f0436 0x9642ef86511126 0x113a020c00f0466 0x7343b24045839a)) (q (w 0x9dc27680148093 0x1242fe85910ae2 0x1e943b281770f32 0x56003800f0dee) (w 0x3c024c1cd11ad 0x1b413481468097 0x9448a830f0096 0x12e007821b000a))) (q (q (w 0x86c1e7826d0145 0x1e44f7405380da 0x2dc2c6840d03a2 0x1964029801308c6) (w 0x5dc036880506e6 0x1c0258151152a 0x3c02080150436 0x14e15d80b08097)) (q (w 0x18240098b0f0edd 0x1dd43b485ed00b2 0x86c02587150ee2 0x12e0078041002a) (w 0x10a437d83510011 0x59c35680470026 0x181c2ef897912da 0x285c2db88430576))))) (q (q (q (q (w 0x684052886106f6 0x86c0028025122a 0x1c1c0bb8041002a 0x26007804b0de6) (w 0x3c10d805306c1 0x7544f1804e808f 0x244f98046809f 0x12c38386f302ee)) (q (w 0x260078041002a 0xf742ca866f0071 0x20643bc870b0e72 0x129c0038009001e) (w 0x6843378044802b 0x3c5ac87790e16 0x9402e812b0012 0x6ea00ac009002a))) (q (q (w 0x85403a80b30596 0xfc1ff810506ba 0x18fc26b80510176 0x964157865b1126) (w 0x14005881f0a2e 0x20645ac87a9002a 0x1ce4406870b0ef2 0x1c007852b0012)) (q (w 0x5601d87a48013 0xd612c88930069 0x9ec15b8067009a 0x640a482050576) (w 0x5410d860b08de 0x224c11986510bbe 0x119c348403b84b2 0x1c543b8803f8eca)))) (q (q (q (w 0x169c05f403b8076 0xb342b3803d0083 0x5243a78201059e 0x1bdc0bb821b0c16) (w 0x1c0c38386f30e1e 0x177c449803b0dda 0xee253823304b2 0x20743e980b71141)) (q (w 0x14543be84130e1e 0x60a01dc03b1662 0xaac04682350c1e 0x2cc05b80550376) (w 0x12740d6809b00ea 0x5dc0cc82af0936 0x1eb43d384df121a 0x18fc3d2871b0f42))) (q (q (w 0x2072022c00504b2 0xa011c8170046 0x21841fb81a100f6 0x9ec033802302ee) (w 0x524102801d0576 0x86c305846f0032 0x19442ef8239008a 0x1412c88930466)) (q (w 0x1d942f682b68007 0xc38a8771003b 0x1428b865b0c8a 0xdfc1c1892c8007) (w 0x1bdc0bb88d3055e 0x1c1c37987090e1e 0x8cc32286510006 0xe01d80050a2e))))))) (q (q (q (q (q (q (w 0xee11a827b04e1 0x1c2c39c84670d49 0x19402b4047901a 0x2e005881f00a2) (w 0x1d44023c0470f51 0x1c00780090006 0x2dc1e98b368007 0x341ee8617086e)) (q (w 0x27fc05c8027162e 0x2c92004c125028a 0xed418181fd058a 0x9e0bb82591126) (w 0x9c025c1a10179 0x9dc118823f046a 0x1c6c3d081771562 0x2dc12185710f4a))) (q (q (w 0x14655d800e809b 0x9dc3a782310095 0x2dc026813500a2 0x96444984e7086e) (w 0x12e00782430ae2 0x13c14880730d15 0x1d3c100827d007a 0x5dc081821b0076)) (q (w 0x1bb438187070dee 0x140c27384a70096 0x224c11986510bbe 0x3c121857104b2) (w 0x9dc19b807c807b 0x5dc0cc82af093a 0x1e843d687a709be 0x6ec59d404b8f4a)))) (q (q (q (w 0x80413e823f00ce 0x2ac401d874f04ee 0x86c09a820500a2 0x10dc00780b70096) (w 0x224c119865109ce 0x90c2b882590c7e 0x5dc52482ae8097 0x27e4001404d8e12)) (q (w 0x11fc0dd4003800e 0x1d405982150616 0x1654104831d0072 0x15c401d865d049a) (w 0xe2003c1530486 0x224c126859509f6 0x694021403984b2 0x10e18e83b50316))) (q (q (w 0x2b43e7871f004d 0x5dc036827104ee 0x9e12185710072 0x9c40c88330d41) (w 0x29c12c88930496 0x2182013c2430cba 0x8c40138707150a 0x26409b80b50342)) (q (w 0x3c12c88930006 0x126408d4027894e 0x5201cc0df0d86 0x4dc0d08047006a) (w 0x56013800f0006 0x1d3a020c0410acd 0x182c432827d00be 0x1c2c37b81770436))))) (q (q (q (q (w 0x5437687030e0e 0x177c001824b004e 0x3c12c88930466 0x68406a4015894e) (w 0x1de412c8893026e 0x3c00180150de6 0x45412f8afa802b 0x3fc01b402782d2)) (q (w 0xd0402a40378132 0x1460508434808f 0x127428680550135 0x90c32e8647008a) (w 0xd0423f81ad02a6 0xabc12c863f15a6 0x184020405382ee 0x1c10281d100a6))) (q (q (w 0x219400c827d0e9e 0x177c022821b0c16 0x191c44982330ca2 0x5dc121865d04b2) (w 0x209c00587a8800f 0x1440038739101a 0x18fc449824b02ee 0x10d4011400784b2)) (q (w 0x86c30588650576 0x1c39888190f4a 0x8cc32885df006e 0x9dc04084f6800f) (w 0xc7418d81bb047e 0xdc37b821b0e9e 0x234c0bb8ad3093a 0x1c0c383870b0e12)))) (q (q (q (w 0x18fc449824b000e 0x90c32e857104b2 0xac0d080b0800f 0x1de400e8099004e) (w 0x1c38a87710de6 0x1e001800f002a 0x121a005c1770605 0x196401c4015815a)) (q (w 0x1e9425e8373012a 0x2014007803301f6 0x3fc18340199032 0x76050800f0216) (w 0x1c1c00c862d001d 0x9e08580f08047 0x83c40c821b0f4a 0x8e007881d0046))) (q (q (w 0xae00781770091 0x3c015806d13e9 0x10ac3ac87008057 0x1bdc07d80db097a) (w 0x1c2c38780330df6 0x1454011800f0056 0xae0018007000a 0x4dc05b81a10891)) (q (w 0xe0201cc5151662 0xe4007820f004e 0x1428a802302ee 0xac0078003000e) (w 0x1c3c01383da8047 0x3c015820f0046 0x8e00385150006 0x3ec25e86cd0edd)))))) (q (q (q (q (q (w 0xdcc32c87790ed2 0x17b4007402b8ee2 0x7401587648073 0x7628a877d001e) (w 0x83c10d80270ec9 0x1df43bc8039003a 0x1c28a80230de6 0x42003c00f0006)) (q (w 0xc093803d0a2a 0x32008c007024a 0x594018401d8066 0xf5a011c0110006) (w 0x68400585030012 0xcc273800f0046 0x260038011003a 0x9414d813d13fd))) (q (q (w 0x4405080330012 0x2600381250006 0x7a008c0990161 0x684084801b016e) (w 0x34008c1690022 0x24002824d0c2e 0xc003843709ce 0x44025400d801e)) (q (w 0xc21b824d0c2e 0x24002800709ce 0x44281804d001e 0xc21b824d0c2e) (w 0x3c0048005001a 0x24028800709ce 0x27cc08f40038006 0xc066824d0b2a)))) (q (q (q (w 0xdc0074007801e 0xb427681228013 0x29940bb80b700da 0x2074006c77d0fa6) (w 0x3c00385151662 0x2a008c003019a 0x145438381a1150a 0x44c08e400b8e1e)) (q (w 0x2400886f30016 0xb340274009801e 0x182c01480350292 0x201440e87a51032) (w 0x8cc2ef84a70e62 0x86c0a483f68017 0x1f1c38f803b048a 0x2c0bb8a070cde))) (q (q (w 0x5c08f80ad00c2 0xc06680f704e6 0x177c00483dd0b2a 0x15c412c88930466) (w 0x16a005c00f0486 0x91410d8149059e 0x1bdc38581770076 0x1bb438187070e1e)) (q (w 0x177c00484a70016 0x15c412c88930466 0x1bca005c00f0486 0x2c38a8771007e) (w 0x1c3a004c009001e 0x1454598881d001a 0xc066800f0012 0xec00a83f68013))))) (q (q (q (q (w 0x1c7c122821b0292 0x19bc5038a950f8e 0x922005c06d00ce 0x1e94097821b0032) (w 0x2a400788190f96 0x2400380250066 0x13ac2a7400d8006 0x5dc100812308a2)) (q (w 0x1c019800f001a 0x164431e80b70012 0x33433485931126 0x224c2ef800b0006) (w 0x16442c9858d0ae2 0xcc066800f0cd2 0x1e00980030012 0x1c02005c0330011))) (q (q (w 0x16dc3038013161e 0x86c37d81770402 0x1c2c4f9800f0dee 0x3c00387070016) (w 0x1bcc06680e8800f 0x2e0038003001e 0x86c01582490259 0x1d942f6800f0ef2)) (q (w 0x2c01280a90066 0x3c00480070de6 0x3dc3e540078006 0xaba004c0cd001e) (w 0x1f3438f8ad3008e 0x18fc004800b82ee 0x18413980f704b2 0x141268595023e)))) (q (q (q (w 0x3c00180cd000e 0xc0668afe8013 0x1c00281770472 0xfa400780090e0e) (w 0x96432386fb0e16 0xabc38788d3000a 0x1c1c0bb80070e12 0xaba004c00f0012)) (q (w 0x2c3e5400d89ae 0x9cc07b811f00c2 0x18f411c885b019a 0x2e002800f0486) (w 0x7dc1ff818f0041 0x18f4569865d0636 0xec00681a50486 0x4611c85c502ee))) (q (q (w 0x44100821b0085 0x8e42e288a90076 0x90c31e8ad30682 0xba008c177055e) (w 0x4437b80c90262 0x234c0bb800d0342 0x1c1c37687030e12 0xc004852b0016)) (q (w 0x260038005001e 0x243798b910d21 0x334002823910b6 0x160078003000e) (w 0x1e1be810d1545 0x1400180ab06f9 0x944f9842c8013 0x10dc27380b70012))))))))) (q (w 0xc066800f000a 0x1bfc1fd82968013 0xc21b80cd0156 0x2400289ff0e02) (w 0x8005000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  intro h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4138 u112 112) u121 121),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2271 u107 107) u112 112),Z3680⟩,⟨(R u1 Z421 1),Z1406,(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨Z700,(R Z1630 u31 31),(R Z2991 u60 60),(R (R Z3972 u79 79) u112 112)⟩,⟨Z970,(R u98 Z1950 98),Z3397,Z4051⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4159 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z513,(R Z1468 u31 31),(R Z2673 u60 60),(R (R Z3912 u72 72) u115 115)⟩,⟨(R Z749 u31 31),(R u98 Z1737 98),(R u63 Z3137 63),(R Z3994 u103 103)⟩,⟨Z1023,Z2028,Z3495,Z4071⟩⟩,⟨⟨(R u1 Z211 1),Z1256,Z2344,Z3791⟩,⟨Z612,Z1503,Z2756,Z3933⟩,⟨Z792,(R u34 Z1802 34),Z3223,Z4015⟩,⟨Z1064,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3575,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨Z314,(R u82 Z1325 82),(R u63 Z2399 63),Z3842⟩,⟨Z637,Z1535,(R Z2881 u55 55),Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,Z3318,Z4033⟩,⟨(R u82 Z1103 82),Z2172,Z3615,(R (R Z4120 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1179 u95 95) u119 119),Z2284,Z3688⟩,⟨(R u65 Z434 65),(R u124 Z1436 124),(R u98 (R u82 Z2586 82) 98),(R Z3896 u72 72)⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),(R Z3016 u121 121),(R Z3976 u79 79)⟩,⟨(R u18 Z981 18),Z1971,Z3452,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4166 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1210,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z519,(R Z1473 u31 31),(R Z2721 u55 55),(R Z3917 u72 72)⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3149,Z3998⟩,⟨Z1037,Z2065,Z3521,(R Z4075 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1285 u91 91) u121 121),Z2363,Z3810⟩,⟨Z616,Z1510,Z2769,(R Z3940 u79 79)⟩,⟨Z796,(R u34 Z1814 34),(R (R Z3227 u125 125) u128 128),Z4019⟩,⟨Z1072,(R u34 Z2125 34),Z3582,(R Z4107 u103 103)⟩⟩,⟨⟨Z318,Z1343,Z2448,Z3854⟩,⟨Z650,Z1540,Z2929,(R Z3958 u121 121)⟩,⟨(R u82 Z910 82),(R (R Z1900 u97 97) u103 103),Z3324,(R (R Z4038 u91 91) u103 103)⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),Z3620,Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4147 u121 121),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1184,Z2295,Z3716⟩,⟨(R u65 Z447 65),(R u124 Z1440 124),(R (R Z2615 u55 55) u59 59),(R (R Z3901 u72 72) u91 91)⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R u124 (R u123 Z3107 123) 124),Z3981⟩,⟨(R u18 Z986 18),(R Z1983 u55 55),Z3463,Z4060⟩⟩,⟨⟨Z187,Z1235,Z2332,Z3763⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),Z2736,Z3922⟩,⟨Z783,Z1763,Z3197,(R Z4005 u115 115)⟩,⟨Z1044,Z2074,Z3538,(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),(R Z2377 u112 112),Z3826⟩,⟨Z621,Z1516,Z2787,(R Z3944 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),Z4024⟩,⟨(R u18 Z1081 18),(R u34 Z2134 34),Z3594,(R (R Z4111 u103 103) u121 121)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z1363 u31 31) u59 59),Z2460,Z3868⟩,⟨Z654,Z1546,(R Z2933 u59 59),(R Z3963 u79 79)⟩,⟨Z917,(R u34 Z1911 34),Z3333,(R Z4042 u91 91)⟩,⟨Z1126,Z2224,Z3637,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4154 u115 115) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1190,Z2300,Z3726⟩,⟨Z486,Z1454,Z2647,(R (R Z3907 u72 72) u107 107)⟩,⟨Z735,(R u34 Z1723 34),(R u63 Z3127 63),Z3986⟩,⟨(R u82 Z1007 82),Z2019,Z3488,(R Z4067 u103 103)⟩⟩,⟨⟨(R u1 Z200 1),Z1245,Z2339,Z3774⟩,⟨Z532,(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),(R Z3928 u103 103)⟩,⟨Z787,Z1768,Z3201,(R Z4009 u120 120)⟩,⟨Z1053,Z2083,Z3543,(R Z4091 u115 115)⟩⟩,⟨⟨Z302,(R u82 Z1316 82),(R u63 Z2392 63),Z3832⟩,⟨Z631,Z1528,Z2871,(R Z3950 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,(R u63 Z3272 63),(R Z4028 u115 115)⟩,⟨(R u18 Z1088 18),(R u98 Z2152 98),Z3602,(R Z4116 u107 107)⟩⟩,⟨⟨Z378,Z1394,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3880⟩,⟨Z671,Z1618,Z2965,(R Z3967 u79 79)⟩,⟨Z937,(R u34 Z1922 34),Z3341,(R (R Z4046 u91 91) u120 120)⟩,⟨Z1135,Z2241,Z3644,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4140 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1155 u31 31) u55 55),Z2276,Z3683⟩,⟨(R u1 Z423 1),(R Z1420 u60 60),(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨Z701,(R Z1631 u31 31),(R u124 Z3003 124),(R Z3973 u79 79)⟩,⟨(R u18 Z971 18),Z1959,Z3422,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4161,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1200,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨Z515,(R Z1469 u31 31),(R u124 Z2693 124),(R Z3913 u72 72)⟩,⟨(R Z750 u31 31),(R u98 Z1739 98),(R u63 Z3138 63),(R Z3995 u107 107)⟩,⟨Z1025,Z2031,Z3496,Z4072⟩⟩,⟨⟨(R u1 Z212 1),Z1260,Z2345,Z3800⟩,⟨Z613,Z1504,Z2757,(R Z3934 u115 115)⟩,⟨Z793,(R u34 Z1810 34),(R (R Z3224 u125 125) u128 128),Z4016⟩,⟨Z1065,Z2117,Z3578,(R Z4104 u103 103)⟩⟩,⟨⟨Z315,(R u82 Z1329 82),(R u63 Z2401 63),Z3847⟩,⟨Z638,Z1536,(R Z2883 u55 55),(R Z3955 u115 115)⟩,⟨(R u82 Z906 82),Z1886,Z3319,(R Z4034 u91 91)⟩,⟨(R u82 Z1107 82),Z2179,Z3617,(R (R Z4121 u107 107) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4144,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1180 u95 95) u119 119),Z2285,Z3690⟩,⟨(R u65 Z440 65),Z1437,(R u98 (R u82 Z2587 82) 98),(R (R Z3897 u72 72) u79 79)⟩,⟨Z719,(R (R Z1656 u95 95) u128 128),(R u124 (R u123 Z3099 123) 124),(R (R Z3977 u79 79) u120 120)⟩,⟨(R u18 Z983 18),(R Z1979 u55 55),Z3456,Z4057⟩⟩,⟨⟨(R Z165 u2 2),Z1213,Z2329,Z3760⟩,⟨Z522,Z1478,(R Z2722 u55 55),Z3918⟩,⟨Z780,Z1751,Z3177,(R Z3999 u112 112)⟩,⟨Z1038,Z2067,Z3524,(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),Z1288,Z2365,Z3813⟩,⟨Z617,Z1512,Z2773,Z3941⟩,⟨Z797,(R u34 Z1815 34),(R Z3228 u125 125),Z4020⟩,⟨Z1074,(R u34 Z2128 34),Z3585,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨Z319,Z1344,Z2456,Z3861⟩,⟨Z651,Z1541,Z2930,Z3960⟩,⟨(R u82 Z912 82),(R (R Z1901 u97 97) u103 103),Z3325,(R (R Z4039 u91 91) u107 107)⟩,⟨(R u82 Z1119 82),(R Z2195 u59 59),Z3632,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4148 u121 121),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1186,Z2296,Z3719⟩,⟨(R u65 Z449 65),(R Z1441 u91 91),(R (R Z2616 u55 55) u59 59),(R Z3902 u72 72)⟩,⟨Z725,(R u34 (R u1 Z1666 1) 34),(R (R u124 Z3123 124) u128 128),Z3982⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),Z3464,(R Z4061 u120 120)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1236,Z2333,Z3764⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z3923 u91 91)⟩,⟨Z784,Z1764,Z3198,(R Z4006 u115 115)⟩,⟨Z1046,Z2076,Z3539,Z4083⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u18 Z1302 18),(R u63 Z2385 63),Z3829⟩,⟨Z622,Z1525,Z2788,Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R u63 Z3266 63),(R Z4025 u112 112)⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),Z3595,(R Z4113 u103 103)⟩⟩,⟨⟨Z362,(R (R Z1364 u31 31) u59 59),Z2499,Z3873⟩,⟨Z663,Z1547,(R Z2934 u59 59),(R (R Z3964 u79 79) u91 91)⟩,⟨Z922,(R u34 Z1916 34),Z3335,(R Z4043 u91 91)⟩,⟨Z1129,Z2228,Z3639,(R Z4130 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4155 u115 115) u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1191,Z2302,Z3730⟩,⟨Z497,Z1455,Z2653,(R Z3908 u72 72)⟩,⟨Z737,(R u34 (R Z1729 u2 2) 34),(R u63 Z3128 63),Z3987⟩,⟨(R u82 Z1008 82),Z2020,Z3489,(R Z4068 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,Z2341,Z3784⟩,⟨Z534,Z1500,(R (R Z2752 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨Z788,Z1799,Z3220,(R Z4010 u120 120)⟩,⟨Z1057,Z2086,Z3546,Z4093⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R u63 Z2394 63),Z3835⟩,⟨Z632,Z1529,Z2872,Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,(R u63 Z3273 63),Z4029⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3603,(R Z4117 u107 107)⟩⟩,⟨⟨Z406,Z1395,Z2541,Z3881⟩,⟨Z680,Z1623,Z2971,(R (R Z3969 u79 79) u103 103)⟩,⟨Z940,(R u98 Z1936 98),Z3351,(R (R Z4047 u91 91) u121 121)⟩,⟨Z1141,(R Z2247 u60 60),Z3661,(R (R Z4135 u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4141 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),Z2282,Z3684⟩,⟨(R u1 Z424 1),Z1432,(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨Z703,(R Z1653 u95 95),(R u124 Z3004 124),(R Z3974 u79 79)⟩,⟨(R u18 Z972 18),Z1962,Z3445,(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4162 u120 120) u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,(R (R Z2326 u111 111) u125 125),Z3749⟩,⟨Z517,(R Z1470 u31 31),(R (R Z2696 u115 115) u120 120),(R (R Z3914 u72 72) u120 120)⟩,⟨Z777,(R u98 Z1740 98),(R u63 Z3139 63),(R Z3996 u107 107)⟩,⟨Z1027,Z2034,Z3505,(R Z4073 u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z1267,Z2354,Z3803⟩,⟨Z614,Z1507,Z2762,(R Z3936 u120 120)⟩,⟨Z794,(R u34 Z1811 34),(R (R Z3225 u125 125) u128 128),(R Z4017 u91 91)⟩,⟨Z1069,(R u34 Z2119 34),Z3579,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z316,(R u82 Z1331 82),(R u63 Z2402 63),Z3848⟩,⟨Z640,Z1538,(R Z2884 u55 55),Z3956⟩,⟨(R u82 Z907 82),Z1887,Z3321,(R Z4035 u91 91)⟩,⟨(R u82 Z1109 82),Z2185,Z3618,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4145 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1181 u95 95) u119 119),Z2286,Z3703⟩,⟨(R u65 Z441 65),(R u124 Z1438 124),Z2597,(R Z3899 u72 72)⟩,⟨Z720,(R (R Z1657 u95 95) u128 128),(R u124 (R u123 Z3100 123) 124),(R (R Z3978 u79 79) u121 121)⟩,⟨(R u18 Z984 18),Z1980,Z3460,Z4058⟩⟩,⟨⟨Z175,(R (R Z1231 u72 72) u120 120),Z2330,Z3761⟩,⟨Z524,Z1481,(R Z2724 u55 55),(R Z3919 u79 79)⟩,⟨Z781,Z1752,Z3185,(R Z4000 u112 112)⟩,⟨Z1039,Z2068,Z3525,Z4078⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1290 18),Z2374,Z3817⟩,⟨Z618,Z1513,Z2778,Z3942⟩,⟨Z815,(R u98 Z1840 98),(R u63 Z3232 63),(R Z4022 u103 103)⟩,⟨Z1076,(R u34 Z2131 34),Z3589,(R Z4109 u103 103)⟩⟩,⟨⟨Z320,Z1349,Z2458,Z3865⟩,⟨Z652,Z1542,Z2931,(R Z3961 u79 79)⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),Z3327,(R Z4040 u91 91)⟩,⟨(R u82 Z1120 82),(R Z2196 u59 59),Z3633,(R Z4127 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,Z2297,Z3721⟩,⟨(R u65 Z450 65),Z1447,(R (R Z2619 u55 55) u59 59),(R Z3903 u72 72)⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),(R u63 Z3125 63),(R Z3983 u91 91)⟩,⟨(R u82 Z998 82),Z2013,Z3465,(R Z4062 u121 121)⟩⟩,⟨⟨(R u1 Z195 1),Z1239,Z2335,Z3765⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨Z785,Z1765,Z3199,Z4007⟩,⟨Z1048,Z2077,Z3540,(R Z4085 u112 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u18 Z1303 18),(R u63 Z2388 63),Z3830⟩,⟨Z628,Z1526,(R Z2802 u120 120),Z3946⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,(R u63 Z3267 63),Z4026⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3596,(R Z4114 u107 107)⟩⟩,⟨⟨Z373,(R (R Z1366 u31 31) u59 59),Z2511,Z3874⟩,⟨Z664,Z1606,(R Z2935 u59 59),(R Z3965 u79 79)⟩,⟨Z934,(R u34 Z1917 34),Z3337,(R (R Z4044 u91 91) u115 115)⟩,⟨Z1130,Z2230,Z3641,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4157 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1192,Z2307,Z3733⟩,⟨(R Z510 u66 66),Z1456,Z2654,(R (R Z3909 u72 72) u112 112)⟩,⟨(R Z747 u31 31),(R u98 Z1735 98),(R u63 Z3135 63),Z3988⟩,⟨(R u82 Z1009 82),Z2021,Z3491,Z4069⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2342,Z3787⟩,⟨Z565,Z1501,Z2753,Z3930⟩,⟨Z789,(R u34 Z1800 34),Z3221,(R Z4011 u121 121)⟩,⟨Z1058,Z2089,Z3559,(R Z4095 u120 120)⟩⟩,⟨⟨Z309,(R u82 Z1322 82),(R u63 Z2396 63),Z3837⟩,⟨Z633,Z1530,Z2875,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,(R u63 Z3274 63),(R Z4030 u120 120)⟩,⟨(R u18 Z1093 18),(R u98 Z2157 98),Z3613,(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨(R u1 Z417 1),Z1399,(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z694,(R Z1628 u31 31),Z2972,(R (R Z3970 u79 79) u107 107)⟩,⟨Z949,(R u98 Z1937 98),Z3385,(R Z4049 u91 91)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u124 Z2265 124),Z3668,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4142 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1177 u95 95) u119 119),Z2283,Z3686⟩,⟨(R u1 Z426 1),(R u124 Z1433 124),(R u98 (R u82 Z2583 82) 98),(R Z3895 u72 72)⟩,⟨Z712,(R (R Z1654 u95 95) u128 128),Z3010,(R (R Z3975 u79 79) u115 115)⟩,⟨(R u18 Z973 18),Z1965,Z3446,Z4055⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4164 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1205,(R Z2327 u125 125),Z3756⟩,⟨Z518,(R Z1471 u31 31),Z2700,(R (R Z3915 u72 72) u121 121)⟩,⟨Z778,(R u98 Z1742 98),(R u63 Z3140 63),Z3997⟩,⟨Z1032,Z2064,Z3517,Z4074⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1283 u91 91) u121 121),Z2361,Z3806⟩,⟨Z615,Z1509,Z2768,(R Z3937 u121 121)⟩,⟨Z795,(R u34 Z1813 34),(R (R Z3226 u125 125) u128 128),Z4018⟩,⟨Z1071,(R u34 Z2122 34),Z3581,(R Z4106 u103 103)⟩⟩,⟨⟨Z317,(R u82 Z1332 82),Z2446,Z3849⟩,⟨Z643,Z1539,Z2921,(R Z3957 u120 120)⟩,⟨(R u82 Z909 82),Z1898,Z3323,(R Z4036 u91 91)⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),Z3619,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4146 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2294,Z3706⟩,⟨(R u65 Z446 65),(R u124 Z1439 124),Z2598,(R Z3900 u72 72)⟩,⟨Z721,(R Z1658 u128 128),(R u124 (R u123 Z3101 123) 124),(R Z3980 u79 79)⟩,⟨(R u18 Z985 18),(R Z1982 u55 55),Z3462,(R Z4059 u115 115)⟩⟩,⟨⟨Z177,(R (R Z1234 u72 72) u120 120),Z2331,Z3762⟩,⟨Z525,Z1490,(R Z2726 u55 55),Z3921⟩,⟨Z782,Z1753,Z3196,Z4002⟩,⟨Z1043,Z2070,Z3536,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),Z2375,Z3823⟩,⟨Z620,Z1515,Z2779,Z3943⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u98 Z1841 98),(R u63 Z3239 63),(R Z4023 u107 107)⟩,⟨(R u18 Z1077 18),(R u34 Z2132 34),Z3591,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨Z323,(R Z1362 u31 31),Z2459,Z3866⟩,⟨Z653,Z1545,Z2932,(R Z3962 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z3328,(R (R Z4041 u91 91) u112 112)⟩,⟨(R u82 Z1121 82),Z2223,Z3635,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4153 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1189,Z2299,Z3722⟩,⟨(R u65 Z452 65),Z1453,(R (R Z2620 u55 55) u59 59),(R (R Z3906 u72 72) u103 103)⟩,⟨Z729,(R u34 (R u1 Z1669 1) 34),(R u63 Z3126 63),Z3985⟩,⟨(R u82 Z1000 82),Z2016,Z3467,Z4064⟩⟩,⟨⟨(R u1 Z199 1),Z1242,Z2337,Z3773⟩,⟨Z531,(R Z1498 u125 125),(R (R Z2750 u119 119) u125 125),Z3925⟩,⟨Z786,Z1766,Z3200,Z4008⟩,⟨Z1051,Z2080,Z3542,Z4088⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R u63 Z2390 63),Z3831⟩,⟨Z630,Z1527,(R Z2805 u120 120),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,(R u63 Z3268 63),Z4027⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3601,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z377,(R (R Z1367 u31 31) u59 59),Z2513,Z3875⟩,⟨(R Z666 u79 79),Z1617,(R Z2938 u59 59),(R Z3966 u79 79)⟩,⟨Z935,(R u34 Z1918 34),Z3339,(R Z4045 u91 91)⟩,⟨Z1132,Z2236,Z3642,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4158 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,Z2311,Z3735⟩,⟨Z512,Z1464,(R Z2671 u60 60),(R Z3911 u72 72)⟩,⟨(R Z748 u31 31),(R u98 Z1736 98),(R u63 Z3136 63),(R Z3993 u103 103)⟩,⟨(R u82 Z1012 82),Z2025,Z3493,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z1251,Z2343,Z3789⟩,⟨Z575,Z1502,Z2755,(R Z3931 u112 112)⟩,⟨Z790,(R u34 Z1801 34),Z3222,(R Z4012 u121 121)⟩,⟨Z1063,Z2097,Z3572,(R Z4097 u121 121)⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R u63 Z2398 63),Z3840⟩,⟨Z634,Z1533,(R Z2880 u55 55),Z3953⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z3317,(R Z4031 u121 121)⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3614,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z420 1),Z1400,(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨Z695,(R Z1629 u31 31),(R Z2989 u60 60),(R Z3971 u79 79)⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1948 98),Z3395,Z4050⟩,⟨(R (R Z1153 u31 31) u55 55),(R u124 Z2269 124),Z3670,(R (R Z4137 u112 112) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
