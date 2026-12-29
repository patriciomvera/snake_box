import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2568486 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 117660629778496) (lf 155659) (lf 155659)) (lf 15637815465) (lf 62127843434573) (lf 3285391)) (node (node (lf 43432789794827) (lf 16107044965) (lf 43432789794827) (lf 43432789794827)) (lf 92487031319405306755432466) (lf 53332287332377) (lf 3211591)) (node (lf 819738705199775878) (lf 106115288604825) (lf 2007269) (lf 3375485)) (node (lf 35736342749213) (lf 1876173) (lf 132506990543024) (lf 639011))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 133605361361107) (lf 3522845)) (node (node (lf 936845489046913160) (lf 16107143280) (lf 936845489046913160) (lf 936845489046913160)) (lf 4094107701) (lf 6241869907) (lf 3490135)) (node (lf 119309428007061) (lf 12550758555) (lf 66527500755017) (lf 128653061865496)) (node (lf 811043) (lf 7047028807) (lf 133605831098546) (lf 1335420))) (node (node (node (lf 11342651529) (lf 1015886) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 7852499029) (lf 3326247)) (node (lf 10403111059) (lf 1499191) (lf 53332555817037) (lf 3359079)) (node (lf 102814874558603) (lf 106115557187757) (lf 9150666052578913616040) (lf 131951865233436)) (node (lf 1368103) (lf 129207314784459) (lf 1693419988130267224) (lf 11677958190))) (node (node (node (lf 11476787339) (lf 131956025983066) (lf 11476787339) (lf 11476787339)) (lf 62126769446953) (lf 119311441748167) (lf 3522871)) (node (lf 30238247673863) (lf 35737953558553) (lf 1585320401323098144) (lf 3539313)) (node (lf 103914386137229) (lf 1441187618913452064) (lf 110016824868412175078228012) (lf 1875998)) (node (lf 127005875298439) (lf 14832738507) (lf 942171) (lf 105565599039546)))) (node (node (node (node (lf 1204359) (lf 15369502784) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 62128917192777) (lf 3449251)) (node (node (lf 43433863536647) (lf 1876092) (lf 43433863536647) (lf 43433863536647)) (lf 133602810945683) (lf 103972048137830297449857048) (lf 3359055)) (node (lf 84628054252200188107210772) (lf 7084382990303170461848) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 53330676293663) (lf 47834058006599) (lf 64329148424243) (lf 14630469667))) (node (node (node (lf 10134610055) (lf 16643981379) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 133605092909203) (lf 3473695)) (node (lf 1204243) (lf 7852236853) (lf 6107586587) (lf 3375457)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 108807751488355205353373736) (lf 10201563160)) (node (lf 1859747) (lf 14027399367) (lf 112434528969722038816768052) (lf 11677491246))) (node (node (node (lf 1006739467) (lf 15369683030) (lf 1006739467) (lf 1006739467)) (lf 1360113478899384334) (lf 14832836821) (lf 3440943)) (node (lf 14161240211) (lf 1396146124410372118) (lf 68725987057749) (lf 3539303)) (node (lf 120409073868939) (lf 106115557138589) (lf 7181262891) (lf 286750)) (node (lf 56628540203047) (lf 119860459298954) (lf 136905641238745) (lf 12214452278))) (node (node (node (lf 13624500363) (lf 827488) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 118761685926038) (lf 3408193)) (node (lf 47832446984211) (lf 66524279136281) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 132507057627309) (lf 16241279006)) (node (lf 3288670247) (lf 15906513101) (lf 745531) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 133053792796736) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 1728595) (lf 3326217)) (node (node (lf 11745222791) (lf 136354877866086) (lf 11745222791) (lf 11745222791)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3539279)) (node (lf 119307280507029) (lf 4094124075) (lf 127558852821190) (lf 100065759117336)) (node (lf 10805813401) (lf 127008023060679) (lf 134706483716307) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 786510) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 1089990970819895442) (lf 3195173)) (node (lf 3422740499) (lf 16443154611) (lf 121510733373595) (lf 3490145)) (node (lf 17044376608787) (lf 68723570860061) (lf 136904835915977) (lf 102265050841116)) (node (lf 1482915) (lf 14564335817) (lf 134706483601589) (lf 11677728814))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 11745452199) (lf 16443416725) (lf 3162419)) (node (lf 99516339658901) (lf 12416639127) (lf 68725987057693) (lf 3342697)) (node (lf 981886983751221386) (lf 1581239) (lf 129758144512202) (lf 12482723870)) (node (lf 88859811084653856798556166) (lf 5436448843) (lf 1121530463204868280) (lf 12214640694))) (node (node (node (lf 95118293049483) (lf 16107044960) (lf 95118293049483) (lf 95118293049483)) (lf 12953460905) (lf 53332287348821) (lf 3522881)) (node (lf 47832446984199) (lf 66524816023577) (lf 1089999767986790562) (lf 3449251)) (node (lf 17044242358287) (lf 811075) (lf 1974385) (lf 11678277678)) (node (lf 3288670217) (lf 15906480269) (lf 8389566525) (lf 126456320278586)))) (node (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 63227757748243) (lf 3162395)) (node (node (lf 11879440521) (lf 136355146301546) (lf 11879440521) (lf 11879440521)) (lf 1482805) (lf 1117012018962530504) (lf 3342675)) (node (lf 119309428007063) (lf 3959775259) (lf 1908841) (lf 117657945423896)) (node (lf 105563922071704) (lf 117661167575174) (lf 134156727894226) (lf 16107462768))) (node (node (node (lf 10268778631) (lf 15704342606) (lf 10268778631) (lf 10268778631)) (lf 15906250925) (lf 7852433491) (lf 3326245)) (node (lf 5570453523) (lf 12685058197) (lf 120960977551514) (lf 3228003)) (node (lf 32437673615371) (lf 68723839311917) (lf 132506789159081) (lf 119857237147676)) (node (lf 1482925) (lf 15638012041) (lf 1117027413064843444) (lf 128654538260526))) (node (node (node (lf 10403029131) (lf 14630559834) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 1540279456911474758) (lf 3359031)) (node (lf 17044108140563) (lf 35737953558581) (lf 121510263619740) (lf 3441009)) (node (lf 85837127663781805736280076) (lf 1499311) (lf 129207784521898) (lf 14362001438)) (node (lf 127005875314855) (lf 7315529805) (lf 1024107) (lf 131953610063926))) (node (node (node (lf 13758603405) (lf 15435874405) (lf 13758603405) (lf 13758603405)) (lf 1466419) (lf 53332287348761) (lf 3227973)) (node (lf 118207768879239) (lf 136901614297241) (lf 958565) (lf 3162491)) (node (lf 1288047087694561294) (lf 1679561) (lf 1657386792259289136) (lf 12483584058)) (node (lf 12416524455) (lf 1504246261309030414) (lf 14020088509751603462204) (lf 136351925076026))))) (node (node (node (node (node (lf 548875) (lf 119859653066816) (lf 548875) (lf 548875)) (lf 15637881001) (lf 53331750412361) (lf 3293443)) (node (node (lf 43433863536651) (lf 16241279077) (lf 43433863536651) (lf 43433863536651)) (lf 133602945179827) (lf 66526963769417) (lf 3162443)) (node (lf 963870385950048390) (lf 136902151184553) (lf 1892455) (lf 3391869)) (node (lf 53328528793629) (lf 1876181) (lf 132506722107568) (lf 1335374))) (node (node (node (lf 10134560903) (lf 15704342595) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 120410819158163) (lf 3359007)) (node (node (lf 936845490254889100) (lf 136355683172466) (lf 936845490254889100) (lf 936845490254889100)) (lf 3825639445) (lf 6241869899) (lf 3539287)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 66527500754985) (lf 131951596797976)) (node (lf 1368227) (lf 5973352521) (lf 2007157) (lf 100067235512366))) (node (node (node (lf 13490135177) (lf 119861129461846) (lf 13490135177) (lf 13490135177)) (lf 26941189316623) (lf 14564368595) (lf 3162411)) (node (lf 12013723795) (lf 1396146674501828646) (lf 68725987057755) (lf 3424615)) (node (lf 120407060603019) (lf 106115557187741) (lf 1925227) (lf 133051376877596)) (node (lf 30239724216359) (lf 120410282221707) (lf 1693419988130267192) (lf 102266795671606))) (node (node (node (lf 13624270987) (lf 133055537627226) (lf 13624270987) (lf 13624270987)) (lf 11879702701) (lf 118211661586583) (lf 3277117)) (node (lf 47832447000599) (lf 66524816023607) (lf 1585320401323032608) (lf 3178869)) (node (lf 121508719730837) (lf 1441187618913386528) (lf 132507057873101) (lf 15435874334)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 942139) (lf 12482797626)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 25841543503883) (lf 16174948557) (lf 3482023)) (node (node (lf 43433863667727) (lf 128658296356966) (lf 43433863667727) (lf 43433863667727)) (lf 133603213631667) (lf 136903762043093) (lf 3440975)) (node (lf 84628054252200188107210760) (lf 9150449853405433594024) (lf 1612345848116068390) (lf 10200793112)) (node (lf 53328528777241) (lf 56630151028807) (lf 7718330419) (lf 14631067738))) (node (node (node (lf 11208351879) (lf 1015875) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 133605361344659) (lf 3490079)) (node (lf 1812111379) (lf 12416622771) (lf 6107521051) (lf 3408225)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 136905372803303) (lf 10469228572)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 112434676543674628493180980) (lf 11677581358))) (node (node (node (lf 1812062219) (lf 126458199326806) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 16443449557) (lf 3457327)) (node (lf 14161436819) (lf 12416639155) (lf 53332555767837) (lf 3178857)) (node (lf 837755303000948874) (lf 106115557073053) (lf 130307900334283) (lf 1335326)) (node (lf 56628003266567) (lf 128656552321162) (lf 136905574121688) (lf 117659958689846))) (node (node (node (lf 7453250302387237781643) (lf 1876064) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174686383) (lf 118761685827734) (lf 3440961)) (node (lf 30238650327047) (lf 35737953542169) (lf 133606435250403) (lf 3252619)) (node (lf 8117414157133615939724) (lf 581699) (lf 1080994218402152620) (lf 16643981342)) (node (lf 3825541159) (lf 14027432077) (lf 13946297028757492023354) (lf 12483035194)))) (node (node (node (node (lf 89070240874630) (lf 136352327729216) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 63227757764691) (lf 3293455)) (node (node (lf 95667109314694) (lf 15436054630) (lf 95667109314694) (lf 95667109314694)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3162451)) (node (lf 101715631349911) (lf 4094124059) (lf 127558852821158) (lf 102264782405656)) (node (lf 106113677893785) (lf 118210990497927) (lf 134706483716275) (lf 15704342563))) (node (node (node (lf 13356032135) (lf 827470) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 1744981) (lf 3227941)) (node (lf 5570224147) (lf 12685090997) (lf 120410684874907) (lf 3514795)) (node (lf 17044376608779) (lf 35738221977629) (lf 136904835915945) (lf 105563585773596)) (node (lf 1417385) (lf 15638077641) (lf 136905641074869) (lf 11677769774))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 9003002018649834406036) (lf 3277107)) (node (lf 117108525703317) (lf 12282388631) (lf 121510733455517) (lf 3244397)) (node (lf 1286173) (lf 1581231) (lf 129758144512170) (lf 12885426206)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 136904768684216) (lf 15369420854))) (node (node (node (lf 112710479093899) (lf 16241279072) (lf 112710479093899) (lf 112710479093899)) (lf 16174686377) (lf 66526426882133) (lf 3547567)) (node (lf 100615582834835) (lf 101717107974297) (lf 827491) (lf 3473785)) (node (lf 10551681742394114621454) (lf 696393) (lf 1657386792527921232) (lf 12214255651)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 8389501021) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 14630469699) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 102158438020455122562727954) (lf 3244315)) (node (node (lf 11879424137) (lf 15704490090) (lf 11879424137) (lf 11879424137)) (lf 3825639475) (lf 977398781112287384) (lf 3359063)) (node (lf 119307817394325) (lf 12685107371) (lf 66528037642343) (lf 119856968712216)) (node (lf 319523) (lf 126457260597382) (lf 134156727894194) (lf 16241279011))) (node (node (node (lf 13490004103) (lf 16107044942) (lf 13490004103) (lf 13490004103)) (lf 15906349229) (lf 6241853525) (lf 3162407)) (node (lf 10403094675) (lf 16443220149) (lf 120410617757850) (lf 3260771)) (node (lf 85232590957988797898440714) (lf 68723839311901) (lf 136904835670185) (lf 10469769244)) (node (lf 1876141) (lf 8560262142083443769480) (lf 2039929) (lf 131953073193006))) (node (node (node (lf 11476770955) (lf 15369715802) (lf 11476770955) (lf 11476770955)) (lf 62125695688745) (lf 1540279456911474710) (lf 3424567)) (node (lf 30238247673875) (lf 31339772813337) (lf 53332555800609) (lf 3457393)) (node (lf 88521223397525) (lf 105565600006318) (lf 1941613) (lf 14630469662)) (node (lf 127004935774343) (lf 5436448781) (lf 1024091) (lf 133053121708086))) (node (node (node (lf 112711552966797) (lf 15436914790) (lf 112711552966797) (lf 112711552966797)) (lf 32439284441139) (lf 66526426882121) (lf 3260741)) (node (lf 118209782161559) (lf 106115288703129) (lf 1876195) (lf 3187075)) (node (lf 1288046537603203086) (lf 1745097) (lf 132507057856689) (lf 12885426211)) (node (lf 11342766217) (lf 1504245711217672206) (lf 3162371) (lf 12483264570))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885688384) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 62128917192783) (lf 3326211)) (node (node (lf 25840603750407) (lf 16242221170) (lf 25840603750407) (lf 25840603750407)) (lf 102816485367955) (lf 53332287234073) (lf 3244363)) (node (lf 1253401) (lf 136902151184537) (lf 57731273252903) (lf 3416479)) (node (lf 35736342749209) (lf 125358554317000) (lf 1990771) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 133605361377491) (lf 3408159)) (node (node (lf 936845490254889096) (lf 16241361010) (lf 936845490254889096) (lf 936845490254889096)) (lf 7852204085) (lf 6241869851) (lf 3293529)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 108807456308923179341512744) (lf 133051108442136)) (node (lf 1400995) (lf 7047094345) (lf 68727597867061) (lf 102266258800686))) (node (node (node (lf 13490266249) (lf 14362083414) (lf 13490266249) (lf 13490266249)) (lf 1360113478899417126) (lf 14832804051) (lf 3309867)) (node (lf 14161207443) (lf 1396146674501828630) (lf 53332555816989) (lf 3457383)) (node (lf 120409073885339) (lf 103916399665309) (lf 7315742795) (lf 136349911810076)) (node (lf 56628003282983) (lf 129206375243915) (lf 1693419988130136120) (lf 105565330604086))) (node (node (node (lf 11476885643) (lf 136354072559706) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 118761685926086) (lf 3350935)) (node (lf 30238650327059) (lf 31339772715033) (lf 1585320401054597152) (lf 3277173)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 132507057873069) (lf 15704342558)) (node (lf 8486322021408760414342) (lf 13758980237) (lf 876635) (lf 12482887738)))) (node (node (node (node (lf 1204363) (lf 128655746220096) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 16174948553) (lf 3514795)) (node (node (lf 9961448981879698046982) (lf 131956831289446) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 133602945163411) (lf 119311441764505) (lf 3457359)) (node (lf 84122774184073) (lf 1531963) (lf 1612345298024710182) (lf 10939990040)) (node (lf 53330676293661) (lf 56630687948871) (lf 7718199347) (lf 786467))) (node (node (node (lf 13355835527) (lf 14362001486) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 981902380739747986) (lf 3522847)) (node (lf 3422724115) (lf 12685058227) (lf 121510733439179) (lf 3440993)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 132506789404873) (lf 95667980976156)) (node (lf 1384611) (lf 15638012103) (lf 136905641320661) (lf 117659421818926))) (node (node (node (lf 2885804043) (lf 128657222615126) (lf 2885804043) (lf 2885804043)) (lf 11879702699) (lf 16443482325) (lf 3506479)) (node (lf 7748434236364146507923) (lf 101717107957911) (lf 68725987057741) (lf 3211625)) (node (lf 981886983818403986) (lf 864795044787683500) (lf 130307900137643) (lf 11677319198)) (node (lf 56628540137479) (lf 128657491845258) (lf 136905574121656) (lf 119858981978166))) (node (node (node (lf 1155085) (lf 15435874400) (lf 1155085) (lf 1155085)) (lf 12953460909) (lf 118211594469526) (lf 3473729)) (node (lf 47830836371463) (lf 66524816023605) (lf 1053968771944571042) (lf 3375481)) (node (lf 8117414155484147122316) (lf 614467) (lf 1067481769849749676) (lf 1015838)) (node (lf 7046766631) (lf 15906611405) (lf 8389566573) (lf 12483076154)))) (node (node (node (node (lf 1105927) (lf 12885917760) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 47834460741651) (lf 3424537)) (node (node (lf 9597722761) (lf 131957099724906) (lf 9597722761) (lf 9597722761)) (lf 8929061900174174208146) (lf 136903762026649) (lf 3277139)) (node (lf 101715094462601) (lf 3959840811) (lf 127558852591782) (lf 105563317338136)) (node (lf 12953329821) (lf 127007083520135) (lf 134706483585203) (lf 15704809578))) (node (node (node (lf 7305658333200028598407) (lf 1876046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 5973385299) (lf 3260709)) (node (lf 3422773267) (lf 12416622741) (lf 120960977617098) (lf 3539297)) (node (lf 32437673631771) (lf 68723839311925) (lf 136905372803273) (lf 10469621788)) (node (lf 1482921) (lf 14027399305) (lf 1117027414004498644) (lf 15369355310))) (node (node (node (lf 5033517067) (lf 14362312790) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 1761367) (lf 3309875)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 121510733389981) (lf 3285391)) (node (lf 51131384569877) (lf 1532087) (lf 129758144315562) (lf 548894)) (node (lf 96218610196615) (lf 7315497035) (lf 1121530463204868280) (lf 126456051843126))) (node (node (node (lf 112711552835723) (lf 16643981408) (lf 112711552835723) (lf 112711552835723)) (lf 16174817457) (lf 53332287348809) (lf 3178821)) (node (lf 118207768879251) (lf 136901614297269) (lf 860261) (lf 3506553)) (node (lf 1288047087694594070) (lf 696397) (lf 1657386792527921200) (lf 12215148598)) (node (lf 7046897705) (lf 1504246261309063238) (lf 8389500989) (lf 131953878499386)))) (node (node (node (node (lf 2617434119) (lf 786499) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 120410953392339) (lf 3326235)) (node (node (lf 792721504878035080) (lf 133057014022256) (lf 792721504878035080) (lf 792721504878035080)) (lf 4094074931) (lf 1117012018828214424) (lf 3424599)) (node (lf 101715094446217) (lf 12550824107) (lf 62129454243913) (lf 10201333784)) (node (lf 352291) (lf 1646665) (lf 134156727763122) (lf 16241680498))) (node (node (node (lf 92919001325703) (lf 16241279054) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 7852466261) (lf 3211559)) (node (lf 12013707411) (lf 16443154581) (lf 1810525) (lf 3309923)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 8855486620552901755048) (lf 126454307012636)) (node (lf 1876149) (lf 1663051) (lf 66528305946681) (lf 133052584837166))) (node (node (node (lf 13624254603) (lf 126458467762266) (lf 13624254603) (lf 13624254603)) (lf 62126769446959) (lf 1540279456911376406) (lf 3473719)) (node (lf 30238650343447) (lf 66524279136309) (lf 53332287299617) (lf 3482023)) (node (lf 103914386186389) (lf 1581121) (lf 68727060930637) (lf 786462)) (node (lf 127005875364007) (lf 7315628109) (lf 1024059) (lf 136351656640566))) (node (node (node (lf 1171471) (lf 15704342629) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 66526426882073) (lf 3293509)) (node (lf 118209782145171) (lf 136902151184565) (lf 1908965) (lf 3219847)) (node (lf 1318945) (lf 1876169) (lf 132506990739664) (lf 12886237248)) (node (lf 15637749927) (lf 1712209) (lf 3187075) (lf 12885450816))))) (node (node (node (node (node (lf 1138823) (lf 12885729344) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 62128917192781) (lf 3350935)) (node (node (lf 43432789794823) (lf 1015909) (lf 43432789794823) (lf 43432789794823)) (lf 133603213615283) (lf 66526963769369) (lf 3342667)) (node (lf 31338296188951) (lf 136901614182553) (lf 1612345848116297798) (lf 3383707)) (node (lf 53328528793625) (lf 1630279) (lf 7852679219) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 16241279043) (lf 13355786375) (lf 13355786375)) (lf 4094009387) (lf 120410953375891) (lf 3440927)) (node (node (lf 936845490254872712) (lf 16644014200) (lf 936845490254872712) (lf 936845490254872712)) (lf 4094074901) (lf 6107586635) (lf 3318163)) (node (lf 7969822190145161576596) (lf 1548349) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 1466531) (lf 7047159881) (lf 66528305913909) (lf 105564793733166))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 16443416787) (lf 3359023)) (node (lf 12013756563) (lf 1396146674501730326) (lf 68725718605853) (lf 3506535)) (node (lf 120409073868947) (lf 103916399599773) (lf 7315742763) (lf 10469998620)) (node (lf 56628540153895) (lf 129207314768011) (lf 1693419987324829752) (lf 12214362166))) (node (node (node (lf 13624369291) (lf 14630748250) (lf 13624369291) (lf 13624369291)) (lf 11879702697) (lf 972895731106496662) (lf 3375425)) (node (lf 47830836371475) (lf 66524279136297) (lf 1859683) (lf 3309941)) (node (lf 8117288054694580748428) (lf 12953526449) (lf 130307900154029) (lf 16107044894)) (node (lf 1384489) (lf 14832771277) (lf 876603) (lf 117660227125306)))) (node (node (node (node (lf 1335435) (lf 131954281152576) (lf 1335435) (lf 1335435)) (lf 90068884532266470469812234) (lf 131955422757064) (lf 3547567)) (node (node (lf 11745222795) (lf 133056342933606) (lf 11745222795) (lf 11745222795)) (lf 133603213598867) (lf 136903762043081) (lf 3490127)) (node (lf 101715094462613) (lf 4094124083) (lf 128108608643271) (lf 95667712540696)) (node (lf 53330676293657) (lf 98531217821732469624815622) (lf 63228563054643) (lf 1335392))) (node (node (node (lf 11208417415) (lf 14630469710) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 1089988771796639890) (lf 3178789)) (node (lf 1812127763) (lf 12148170901) (lf 121510733439131) (lf 3473761)) (node (lf 1269787) (lf 68723839311931) (lf 132506789404841) (lf 100066027552796)) (node (lf 1417379) (lf 13490512009) (lf 136905641320629) (lf 119858445107246))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 11879702695) (lf 14832803989) (lf 3522863)) (node (lf 86321931657363) (lf 12416639143) (lf 53332555702301) (lf 3309929)) (node (lf 981886983818403978) (lf 1581243) (lf 129207851638955) (lf 12214255646)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 136905573990584) (lf 12214599734))) (node (node (node (lf 10537246859) (lf 15704342624) (lf 10537246859) (lf 10537246859)) (lf 16174686381) (lf 1777753) (lf 3506497)) (node (lf 47832447049751) (lf 66524816023593) (lf 1089997568963535010) (lf 3424633)) (node (lf 8117414157133615890572) (lf 680003) (lf 1080994217999302828) (lf 11677319203)) (node (lf 3825606697) (lf 14832738445) (lf 8389566557) (lf 15369453626)))) (node (node (node (node (lf 1006706695) (lf 639043) (lf 1006706695) (lf 1006706695)) (lf 129204227498123) (lf 63228026216531) (lf 3522841)) (node (node (lf 14026924173) (lf 133056611369066) (lf 14026924173) (lf 14026924173)) (lf 8929061901273685835922) (lf 136903761928345) (lf 3293523)) (node (lf 119307280507017) (lf 3959840795) (lf 127008761233574) (lf 10201186328)) (node (lf 12953329817) (lf 127008023044231) (lf 133605898215603) (lf 16107044899))) (node (node (node (lf 1188989886728839174) (lf 15435874382) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 12685025453) (lf 6241820755) (lf 3309861)) (node (lf 5570256915) (lf 16443187381) (lf 120960977617050) (lf 3162467)) (node (lf 32437673615379) (lf 35738221912093) (lf 136905372803241) (lf 117658213859356)) (node (lf 1876137) (lf 15638143177) (lf 1103514964915290292) (lf 126455514972206))) (node (node (node (lf 9597722763) (lf 14630518874) (lf 9597722763) (lf 9597722763)) (lf 35737416622125) (lf 48934106587159) (lf 3326259)) (node (lf 1237015) (lf 1515577) (lf 121510666338508) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 1532079) (lf 1062978719843958954) (lf 639006)) (node (lf 127005338443943) (lf 6241787981) (lf 1024115) (lf 128655075131446))) (node (node (node (lf 11611119757) (lf 1015904) (lf 11611119757) (lf 11611119757)) (lf 8855301943827497320616) (lf 66526963769431) (lf 3195205)) (node (lf 100615582834823) (lf 136901614297257) (lf 893029) (lf 3539321)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 12482723875)) (node (lf 11879653543) (lf 1504246261309063182) (lf 8389369917) (lf 133053390143546)))) (node (node (node (node (lf 4765048839) (lf 827459) (lf 4765048839) (lf 4765048839)) (lf 6862972516324592599178) (lf 133605092925651) (lf 3391773)) (node (node (lf 936836692953890952) (lf 136355548954736) (lf 936836692953890952) (lf 936836692953890952)) (lf 7852171315) (lf 1794139) (lf 3473751)) (node (lf 119307280490633) (lf 12550824091) (lf 62129454243881) (lf 126454038577176)) (node (lf 417827) (lf 5436416071) (lf 1099011914909499570) (lf 1015843))) (node (node (node (lf 110511187370119) (lf 16643981390) (lf 110511187370119) (lf 110511187370119)) (lf 8707709976289488486540) (lf 5973385237) (lf 3309863)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 53332555817045) (lf 3342691)) (node (lf 120407060603027) (lf 106115557187765) (lf 9150634525732254580904) (lf 128653330300956)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 66527500640313) (lf 136351119769646))) (node (node (node (lf 10403045515) (lf 128657491050586) (lf 10403045515) (lf 10403045515)) (lf 62126769446957) (lf 1540278906820018198) (lf 3506487)) (node (lf 47830836387863) (lf 35737953558569) (lf 1585320401323098192) (lf 3506545)) (node (lf 103914654638221) (lf 35738222010417) (lf 68727060930605) (lf 827422)) (node (lf 127005338427527) (lf 14027432139) (lf 942187) (lf 12214829110))) (node (node (node (lf 25840603750411) (lf 15705350250) (lf 25840603750411) (lf 25840603750411)) (lf 32439284424723) (lf 66526963769429) (lf 3342661)) (node (lf 118209782145159) (lf 136901614280857) (lf 1941733) (lf 3342715)) (node (lf 18144022470681) (lf 1745101) (lf 132506990739632) (lf 548899)) (node (lf 12416589993) (lf 53331750412365) (lf 3227907) (lf 12885540928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd22b0c4f70ac1 0xec41c248a9880a 0x22b638386c09157 0x1c1c31148af8cce) (w 0x5d4458c6670c47 0x22d637886489167 0x1c1c33348b78d86 0x170c30586f29173)) (q (w 0x183c33846f38d8a 0x189a45dc3650ce3 0x19ba45ec6c30de2 0x22fe31583650c1a) (w 0x19ac460c6f10ddd 0x1b62462c5c31187 0x1442463c6ef0de2 0x12441c248c989d6))) (q (q (w 0x233638386469197 0x233e37786f10d59 0x234e2e288d189ca 0x170246ac18909c9) (w 0x188c35448d78a36 0x1bb246dc17911b3 0x1bbc2e248dd8e0e 0x1c1c35446ef8c12)) (q (w 0x238645686ec91bf 0x238e28d88d70a0e 0x191a472c60b0d89 0x237432c46479172) (w 0x239e0fe85409173 0x1b5a474c3df1155 0x183c31648eb8e0e 0x23be0e4824491db)))) (q (q (q (w 0xd92478c8cd0dad 0x1b7431448f384ba 0x8643a848f58c96 0x3e423548f78e9a) (w 0x13942df857891f3 0x199c35486d706ca 0x69c147801291f7 0x194637d865091fb)) (q (w 0x16e247fc2e30585 0xec42354901856e 0x23ac36049038752 0x241e1d4839a920b) (w 0x5e2484c8f502ed 0xa42485c18701ba 0x124c2e9490d8556 0xd8c4588178921f))) (q (q (w 0x20541a187fa9223 0x24561a9874c9227 0x1ac248bc7870025 0x246e33789198d66) (w 0x247e1b1891d89c6 0x1a3a490c6dd0d19 0x248e326868f8d66 0x138a304c6090cb5)) (q (w 0x50c009492591b2 0x176c3fd4927827e 0x249c3f449298fd2 0x1e2c00949278ef2) (w 0x51409e81410f17 0x1e840094927924e 0x1df63be80129257 0x4a3c7c78f0025))))) (q (q (q (q (w 0x181c33f47798ef2 0x232a496c63906ee 0x109423248cb891a 0x192e305864a925f) (w 0x532498c66d0492 0x19620a6c14f001a 0x230c2e2414f8e0e 0x24d60a786669267)) (q (w 0x183432f4937858e 0x24ee31582c71273 0x189c49ec6f10d39 0x1a6a4a0c45d127f) (w 0x251637689438e0e 0x1b824a3c6090c4d 0xb224a4c5790c1e 0x4a4a5c62b1272))) (q (q (w 0x183c32747758eea 0x253649e868a8c1f 0x20043e582e310a5 0x1f2c23b87dc929f) (w 0x250c35449518f9e 0x1c0e382870292a7 0x1d72306c60d0c55 0x21d2315c753123e)) (q (w 0x247e3e7880505c6 0x18d414086010ca5 0x21243c381be8c03 0x255633a83768f0f) (w 0x1e8644487a1037d 0x181e0d586070c71 0xa8e1bb82a30cfe 0x18e627d85010b35)))) (q (q (q (w 0xd8a4abc8cd0d51 0x109c23449599236 0x257610c855492b7 0xd8a4afc4eb0aa5) (w 0x1c1c34449619262 0xfe44b2c6a912c7 0x5ce4a3817292cf 0x25a6449852b1141)) (q (w 0x212a4b5c9210c51 0x1a7a4b6c84f0a56 0x22d432d496f91ca 0x113c0b180d48cb7) (w 0x25040bc42b98572 0x22d6378868a889f 0x17743b4828b0ea1 0x1d1a4b8c76d0bae))) (q (q (w 0x1f02197c32f065a 0x142a4b9c72d0676 0x22fc0bc49758a36 0x25de3b88012917f) (w 0x59a3c1c7830025 0x14042cc497989aa 0x23d40bc497b89f6 0x7f42c1497d8492)) (q (w 0xedc2c1497f83ee 0x182c36d49818762 0x1eb423b87be8db7 0x21dc26388569307) (w 0x8ec2aa44c78e76 0xfa42b749858466 0x104425d498789fe 0x6e41854989877a)))))) (q (q (q (q (q (w 0x72442e498b8366 0x232c233498d8f9a 0x264610183ba931f 0x92a4c9c4ff0ad9) (w 0x1bec2fd49958cb6 0x265e0d580050c5e 0x20324ccc4870b89 0xd8a4cdc89905c6)) (q (w 0x124cec2470c8e 0x171a2fdc5fd0bf6 0x13622fec2c71172 0xc9c1b048b9888a) (w 0xb841718726933f 0x1e8c17187a69343 0x269617485c49347 0x14324ccc2e91331))) (q (q (w 0x13ec27749a78392 0x182c32e44ef8352 0x19403385588c17 0x18403185589353) (w 0x23ae47586889357 0x91a4d6c2e30ea5 0x109c25d49af80fa 0x24d416249b1828e)) (q (w 0x5cc16249b386c2 0x12da0b9c2e901ba 0x182c36249b5828e 0x26de296857c8c17) (w 0xb0a478c8f1048d 0x1bec34949b98392 0x168c2e246938cea 0x1a0e37d86829377)))) (q (q (q (w 0x12ea4dec2e91025 0x1bc436149bf884a 0x270e19887329383 0x2716017803308d9) (w 0x1a224e3c4490709 0x80429f48dd91ba 0x16da4e4c57d0b02 0x272e2e585d3056e)) (q (w 0x182e285860b058d 0x172c2e782030a79 0x23c64788576939b 0x4a327c9490c9d) (w 0x1824162470d8e1a 0x9ec13f89969293 0x1c41a5816484ff 0x6b60d6801280e3))) (q (q (w 0x166a4e7c3b30709 0x14642e649d189ce 0x24b649681aa93a7 0xe12276c4fb09d9) (w 0x1382022c1b7008a 0x1acc36f495992b2 0x275e212846893ab 0x166247cc8cb11f1)) (q (w 0x108425b89d9889a 0x277623c84e093b7 0x277e2e582030b9d 0x278623683ab08d1) (w 0x161c300c6010355 0x24fc22d49e3853e 0x12da4f3c17513cb 0x5d24f4c4bb07c2))))) (q (q (q (q (w 0xea428a49eb81be 0x13ac2cc49ed8766 0x12d403383ca93df 0x251c0bc49f1896e) (w 0xcec1b049f3858a 0x24ce499836093eb 0x160a2b6c3ed0ad9 0x254c27249f78a56)) (q (w 0x147c0e749f988ba 0x160a4fdc50d0a0e 0xd942e382550a32 0x236427249fd85e2) (w 0x171a500c17713ff 0x234628d848711a2 0x27ac06f84791281 0xe1420e83c89407))) (q (q (w 0x27564ea86b0940b 0x102628e84090ae5 0x16642d082b10b71 0x281e2ed87c08a3b) (w 0x25941fa4a098f5e 0x24e43504a0b89ca 0x2836069872c9273 0x27aa507c9470589)) (q (w 0x116a508c6b511da 0x18b434d81750952 0x1ad435486730e0e 0x28564ff81749427) (w 0x5d250bc4050ae5 0x286607789419282 0x144a50dc0ef0e99 0x100c2724a1d8a5e)))) (q (q (q (w 0x28862ee87c0943f 0x60c3964a238f4a 0x289e0c3870e944b 0x51c514c5dd0f49) (w 0x28b647e8a289457 0x1c3a33fc67f06ed 0xe40914a2f824e 0x51451281749463)) (q (w 0x76c50e4a25825e 0x196250ec1bf0ade 0x2414283465991be 0x1acc35049058ae6) (w 0x28ce10e88fc8d43 0x1192506ca0d08a5 0x5245144a358736 0x28de3b880c70026))) (q (q (w 0x167246cc8d902e9 0x12d422687c1146e 0x27d251bca090976 0x198251cc6b50ce2) (w 0x28b42cf46618ce6 0x28ac25b4a2d889a 0x1f043b88013145a 0x28dc2a58a09078e)) (q (w 0x119401884689457 0x28de51c84e0945b 0x24003831f0295 0x28ee50d82c49473) (w 0x134c2268a390b39 0x282451584bb096a 0x28e618f8a289457 0x152c2d089db0f82))))))) (q (q (q (q (q (q (w 0x137a515ca091456 0x87a51ec57313aa 0x23ac2b94a3f8646 0x28d2520c4051152) (w 0x9540514a35945a 0x15da521c07d02fa 0x19451f4a45880a 0x281c25a87ae947f)) (q (w 0x28ac1c283ed07c6 0x6243a64a2b8f6a 0x28ba524c4e3148f 0x290c1fc4107820e) (w 0x1b5c34584e50aee 0x1a7438386f10d52 0x1a6e20284590d36 0x27ec34ec0ef02e9))) (q (q (w 0x1acc33986c70c5a 0x60c27186b10d6a 0x1d34396801509a2 0x1e940a481450026) (w 0x1af431f84e90bba 0x11c41bb867d0d4e 0x10141c6869b08ea 0x1dc43b787a90f56)) (q (w 0x156c2a185850f66 0x1eb43db842b0822 0xfc41f483cf084a 0x12e409785630f76) (w 0xe143e083ed07c6 0x28ac50387af0842 0x19d2316c7b10f6a 0x19d61bb86b70df6)))) (q (q (q (w 0x16ac33e86a70dcd 0x146c28346b186ee 0x1ab449e845a8d67 0x144c0fc85d293f7) (w 0x159c0df4a2f8a66 0x290e22385af070a 0x166a525c21f0ab1 0x7642894a4d8596)) (q (w 0xa0c2cd4a4f8a66 0x5f40534a518b5e 0x156451f84b894a7 0xe141f183ed0ace) (w 0xdda51fc4eb0842 0x76c00946798cf2 0x12e429980650a26 0xf8c1f68a430ab2))) (q (q (w 0x10ac51f83850b36 0x1dc450387af0842 0x18b42758a2b0f6a 0x144c0198398947f) (w 0x145a52ac5111487 0x1eaa473c51111ce 0xe141f483f10d36 0x109421087ad1306)) (q (w 0x10442ad8a070f5e 0x239c1c387bb1456 0x1ed431684eb147e 0x14ac2e5469b8f62) (w 0x292e1e48a4a947f 0x1c1cc81e30a2d 0x6fc14182871496 0x166c2758a550a5e))))) (q (q (q (q (w 0xe14210841f088e 0x1dc434d85650ac6 0x18b42758a2b0f6a 0x1a6e513874c8c5b) (w 0x1dc63b8801301ea 0x28a2513c3bd0aa9 0xf043e085550642 0x18b450387af13d2)) (q (w 0x1e9a515c7b5070a 0xd545144915922a 0x16bc141859c9497 0x2966273850694af) (w 0x254e22e895309bd 0x12d233ec67d06ed 0x60c2704a5b8782 0x14340f6852894bb))) (q (q (w 0x259427141ed8a0e 0x298625183f694bf 0x1392349c69306ed 0x122c51a496792ce) (w 0x299624a85ce94c7 0x1d32533c1490975 0x28e425b4a6981be 0x28ea535c4491473)) (q (w 0x1e8c36286dd0cba 0x146416b82cb0a0e 0x9e453585cb0b9e 0x298c3d687ab071a) (w 0xc8c51446c58f6e 0x28a62aa84bb0647 0x281c3d786c50f81 0x16b42cc84e70b3a)))) (q (q (q (w 0x61c4fc46c59456 0x14642834a3b81be 0x29ae07782c494c7 0x237645488dd11ad) (w 0x117416b80d7020d 0x1b74376869f0b8a 0x1a24346817d0e0e 0x27241fe83f51416)) (q (w 0x260c1c688dd0f76 0xef43d58a350f5a 0x1ed450387af096a 0x1edc36287bf0c5a) (w 0x1134228844b0b46 0x2452083c7b11456 0x1eba228c187031e 0x1f042ce85db1472))) (q (q (w 0x1a360838a2b0892 0x238a229c0d308a5 0x146c20289050bda 0x283236ec7b70f76) (w 0x1aa426f84bd09a2 0x1144344870f0e0e 0x27241fe8a0b07ea 0xe3451483bd0dba)) (q (w 0x1eb43db87bf0f6a 0x28d43e087b11306 0x1a3450387af0f56 0x16743628a2b0c5a) (w 0x41e083859909ce 0x154c2a880690791 0x1edc35987ba88a3 0x1a361fe8a0a8d13)))))) (q (q (q (q (q (w 0x22a4359c8b50d85 0x1b02344c7bb0d12 0xe3445446c191be 0x168419189da8d87) (w 0xdfc03483c90f82 0x18b4275855112be 0xf045044323820e 0x15443da8323070a)) (q (w 0x41e083862d09d6 0xd92191c52b0af9 0x6a427646c585c2 0xa560d3829489db) (w 0x16d20f1c1a303c5 0x14042db45b58a02 0x13c60d484f08b6f 0x87a149c1a70525))) (q (q (w 0x694110421f834a 0x7960d181e48443 0xa4214bc1a7052d 0x14044804291834e) (w 0x16e628085b88dbb 0x150229ec4fd0a79 0x13fc2b7454189fa 0x15ae27f856a8adf)) (q (w 0x243229fc4fd0a7d 0x13d42924707834e 0x16ae27c85aa8a4b 0xefa1c7c36b071d) (w 0x67410743bf86da 0x149e27a8526841f 0x16a2294c4f50a51 0x67c14045a989f2)))) (q (q (q (w 0x73e0cd81ce8503 0x74a20dc36f0835 0x66c0e841d38336 0x13a60d084e883a3) (w 0x287245ac4f913c5 0x180c00248dd8016 0x181630280048c07 0x6aa002c5ff0009)) (q (w 0x18c40d545ff8c5e 0x18c631981aa8c5f 0x6aa319c6350355 0x19dc1bb41ab8c6e) (w 0xdde33d83768c6b 0x17aa31bc6ff0bd5 0x1c1430f45eb8df2 0x185637886148c3f))) (q (q (w 0x188230bc6730c2d 0x1bec35b46218ce6 0x186637d86188ce7 0x190a31dc6fb0c75) (w 0x1bec2f546438df6 0x18be37e862e8bd7 0x1ae231ac6fd0c69 0x1bac00246778dd6)) (q (w 0x18c63758630800b 0x1aea33cc6eb0cf1 0x1b54319467b8daa 0xdde36a83768c67) (w 0x1a5a309c6a70c25 0x1a9c35246978d4e 0x180e35386028d4b 0x184233ec6a70cf9))))) (q (q (q (q (w 0x199430e46118cca 0x190633286408c3b 0x181232bc6650cad 0x68c00946058cca) (w 0x6c60d880128347 0x4a0d4c1a90025 0x69c00941a5834a 0x6be0d78012834f)) (q (w 0x4a332c74b0025 0x1e7400946a78f22 0x1ae63cc80128d6f 0x6fa009c7950025) (w 0x3c0df400b8016 0x4600881be801f 0x6fe279837109d1 0x22d2274c4fb09e1))) (q (q (w 0x61c50144f1833e 0x1aee27f88dc89e7 0xa4236ac96f0a0d 0xe5c21646eb83c2) (w 0x1c1a378c0cb034e 0x2c0d342cd859a 0xcb41b046f9801e 0x1bee1f68580865b)) (q (w 0x148629085231259 0x116a37ec6030ca9 0x276237fc5c5128a 0x111c2d04705888a) (w 0x25ac0bb474b8b36 0x264a3cac3fb0f23 0x1e662be85830472 0x28fa3cec3390c0d)))) (q (q (q (w 0x32c21648b58b5a 0xd9446185c691bb 0x15f412a85191187 0x2c4bb48df8b02) (w 0x2742471c00f0022 0x38c37f490184f2 0x243611a856e8dff 0x35c23549158ab2)) (q (w 0x1bfe17486fe92df 0x14924e8c67d0d9d 0x25da4ecc62f0d9a 0x278e2348a2d0182) (w 0x12dc060806712ed 0x280e2348a2d096a 0x188c460866713f9 0x157449649fd8c4e))) (q (q (w 0x14ac52a455f8abe 0x2836016846c925b 0x1492471c7b511c5 0xd843d34a1d83ea) (w 0x28ae13788e29453 0x28e61c8852d0a21 0x28e2536c3910a21 0xea42be4a3989d6)) (q (w 0x1a5c35e4a6f875a 0x29ce13a858294e3 0x154253ac4eb0a39 0xa942d54a7789d6) (w 0x1c3a152c5c10b8e 0x10342be4a6994d2 0x73e0e7850c94f3 0xfd402780190c09)))))))) (q (q (q (q (q (q (q (w 0x2cc20d4a7b87f2 0x1a6253ec45908ba 0x1174059841b14f6 0x14b446440b388b2) (w 0xe741bb4a7f8c5a 0x29f42088695020e 0x1ef43d487b308b2 0xe1421081069503)) (q (w 0xe544bb4a838f6a 0x170450e85c4950b 0x158c1e08550943b 0x2a261a4800e950f) (w 0xfe41fa804f077d 0x2a361f2809e9517 0x1a6e3b880f90d35 0x1b423b8c4251405))) (q (q (w 0xf045414a038c0e 0x29fc2968a77151f 0x18404f4a919192 0x13844bb817d00b6) (w 0x1ab41d783a9072a 0x29dc2ac893d0c5a 0x104421584ad08b2 0x1362030c38709d6)) (q (w 0x1382549c9bf0286 0x41a54ac3611236 0x2a5e3da8a7506f6 0xe4446483b708c9) (w 0xdec5494a99820e 0x109408383c706f2 0x2a6e0a189be9527 0x2a760a483c70971)))) (q (q (q (w 0xfda53dca7b0d0d 0x28943a64a9f877a 0x286c22d8411096e 0x1ad435488ed1286) (w 0x1ef42eb87c09437 0x18b410e8a84944b 0x2a862758a770ab2 0xf041e38a851505)) (q (w 0x177421587a51542 0x2a1654887c1152e 0x18b411a83790add 0x2a462758a770ab2) (w 0x17bc22d89450b81 0x286c3a684df01de 0x145c28c81e10f46 0x2a0c4bb83951192))) (q (q (w 0x1e9454883c1078e 0x2a5c2ee84110856 0x260c3d687bf0f82 0x2a143dd840509d6) (w 0x29fc54841e1944a 0x2a5c256806114ee 0x18625e89830f5a 0x251628b83ad0a25)) (q (w 0x186512806103c1 0x1f020f0c9fb09c1 0x1844bbc7b90bb2 0xd5450c87a280c3) (w 0x514396874d0306 0x1edc1c684b7025e 0x1eb44c180611446 0x286e034822093f7))))) (q (q (q (q (w 0x2cc22c843911ad 0x1ab44b189431182 0xe3420284df0d52 0x292e52587c09447) (w 0x1d340c4868d11bd 0x152c1a787a71346 0xdec3df87b50a3a 0x292c1c683bd020e)) (q (w 0x1edc25e8a230f76 0x260c24f858500c2 0x1ea43b787bf0f5a 0xdec26c81450976) (w 0x17643dc810706f2 0x17743d289fb144a 0xaec2dc468d8f82 0x1d342688a5c91bf))) (q (q (w 0x13824fdc1450e5a 0x1d342e281890bde 0x1ab41a787a71346 0x1e944a186ed127a) (w 0x146453949a38bba 0x1e941aa89a29447 0x104422c87c10bba 0x1843db838d0d1a)) (q (w 0x1864c187ad0f7e 0x13ac53b83e108a1 0x1860308a088d1b 0x27ea4c1c39708d5) (w 0x5d43e086230d52 0x41c1d5846d01ae 0x60c097877108de 0x12dc3a681450e5a)))) (q (q (q (w 0x28843d28977084a 0x5d24bbc061144a 0x161c1624925924a 0xec41db857c9347) (w 0x26fc2a58a6f08ca 0xdec28e84d9028a 0x17643dc810706f2 0x297621287b50f82)) (q (w 0x1a6c38782e911a1 0xe1c232846d0922 0x5144df83bd0d12 0x1edc28e84d909ce) (w 0x2a64549837906f6 0x17643d187b9020e 0x1efc3da87c11496 0x29743dd8405084a))) (q (q (w 0x25dc51087a5144a 0x10ba030ca0900c2 0x10b2344c4b90192 0x1eda3dac3c9001a) (w 0x8542b747bf9192 0x15ca468c5590aa2 0x12e24bbc4010aba 0x1843d84a09877a)) (q (w 0x1354269838480c3 0x15641f6890c9443 0x1a0c4aa490d8aa2 0xf4c525ca8b0d07) (w 0x10143618475071a 0xcc0f14a5d8876 0xb3c53fc5130a22 0xb3e2898a2f0ba6)))))) (q (q (q (q (q (w 0x28ae2bf81ff1455 0x2a161b282d70b99 0x2a5e2b1840b0af9 0xe1254cc5350709) (w 0x87a550c48f0916 0x15642b38aa380ca 0x14c45364aa58aa2 0x2a9e07f898294db)) (q (w 0x2aa6264847109bd 0x2aae28883ab14a9 0x2ab624b84950709 0x28fc557c44d1395) (w 0xf9c4554ab18a56 0x14d44e548ab8892 0x7fc4714ab386f6 0x1a2634484b4956b))) (q (q (w 0x1a1a55bc3050ba5 0x15944714ab98c0a 0x174a515ca2b060e 0x1040954abb85ee) (w 0x6d42db4abd860e 0x38c3d14abf8a7a 0x2b0617b83070e1e 0x41a561c3fd0b05)) (q (w 0x13ac1d58aab08c2 0xeb42324ac59192 0x28bc53f4ac7820e 0x2b1e2128ac69593) (w 0x2a3e2988a8f1521 0x160a565c42b0b41 0x3740ba4acd84e6 0xfb41f184b4959f)))) (q (q (q (w 0x2b4e06b846c95a3 0x1ee256ac3e70709 0x123c0838ad78bb2 0x176c3d78061084a) (w 0x139c2a84ad9944a 0x116434f88e50a0e 0xf0453b87b7071a 0x41c3168a830822)) (q (w 0xedc56b8adb8f5e 0x28942ed846f0a32 0x1d3256ecad90f5a 0x41c24b870f1476) (w 0x10243414adf88de 0x2aa41e985f31516 0x1b6c35686c309be 0x116434f893d1242))) (q (q (w 0x1ecc2028adf0822 0x176c23787b10f52 0x2b143db838d0a86 0x1eb4512806115ba) (w 0x125c534468395b2 0x116422e8411020e 0xa1c2ce4a6988de 0x12f45044adf8b5e)) (q (w 0x2b8623784df07ea 0x1c3c2d7818f1509 0x9cc24b87a711c6 0x18b42b2825514e6) (w 0x2b841fe857d0b06 0x1ab42ee87a513f6 0x1a7c49e86711242 0x1a0c3dd8a690d46))))) (q (q (q (q (w 0x18456287b7071a 0x176c3d7846f0f62 0x2b7456c87ad144a 0x27ee55480b28d07) (w 0x1a0e3e0868315ad 0x1efa534c2ff11c5 0x29ea3dfc387071a 0x2a045458459082a)) (q (w 0x1aa42ae89631286 0x1ea426f8953147a 0x29ee20287b90ede 0x184c00d81890119) (w 0x246435e850b09c6 0x1b5c36f81bf115a 0x292c2ae8977120a 0x1ecc36183f9009e))) (q (q (w 0x11c423a84050f52 0x6fa046c38d14f6 0x1b5c28389770cea 0x184e34589631382) (w 0x184c046834f0f4d 0xe3453d847508e2 0x1ecc2b88a8f0f6e 0x14643e085850f52)) (q (w 0x1ee43d78ac70f5a 0x85453485ce811b 0x11e42aa85910e1e 0x41c3168a870782) (w 0x14dc29a8a8315b6 0x1ebc56387ad0a32 0x246452e89fa8c27 0x1b5c36f89631286)))) (q (q (q (w 0x1edc2f9838d0ae6 0x1eec5478405011a 0x146456387ad0c26 0x16143b787a90f66) (w 0x1e942ec87b90f5e 0x22a2046c7c10bba 0x29bc3dd840514be 0x26fc2d083bd0a96)) (q (w 0x278c47e83870d36 0x28b4083846508d2 0x1ec43b884251526 0x105455c83be820f) (w 0x1164027801906ea 0x250c45483f90166 0x137c4a986a912c6 0x1dc04e4019880a))) (q (q (w 0x25cc0218191009f 0xc1418387a711c6 0x16bc2fc85d304aa 0x1c0c2bb85cb0b46) (w 0x1f0435786ab0db6 0x15745238a8309c6 0xfe4525807d079e 0x11c423a84050f66)) (q (w 0x11e43878ab70f4e 0x1dbc2c287bf0032 0x1e9408387ad0f52 0x1f042ec87b90bba) (w 0x1ec4503808d0f5e 0xdd60308a250d06 0xdd449086af1491 0x11e43878ab70f4e))))))) (q (q (q (q (q (q (w 0x1dbc3d484050032 0x41c3d687bf0b0a 0x1ee43d785dd0f4a 0x281c04687c10bb2) (w 0x289403087b10d06 0x159410a8a2686eb 0x2b044b188e307ea 0x105626f89530d52)) (q (w 0x15f42c185651569 0x11e4515870e8abb 0x16bc2ae83fd082a 0xdd43dd85cb0ba6) (w 0x1ebc08387ad0f7e 0x17743d285d90f72 0x1a0c503808d0f82 0x41e0308a250f62))) (q (q (w 0xef42048a910f6d 0x248436d88a91496 0x15c43dc87a90f66 0xb5c2e94375880a) (w 0x2adc3d383610813 0x2a0423c84db0e1e 0x16141ba866d0d3e 0x133426485f30bee)) (q (w 0x12f43b887ad0f7e 0x17643dc87af020e 0x1a0c503808d0f82 0xdd651280610f62) (w 0x1a7c4908a0907e9 0x28a220ac7af1502 0x1c3c3488ab70ce2 0x11d423c84db1496)))) (q (q (q (w 0xb5c2ae83fd082a 0x1eec2e585d30b5e 0x1eb40a287bf06ea 0x132426687710e5a) (w 0x41c25e85f709a2 0x17743dc87a5011a 0x1f0450387af0bb2 0x28942c287a90f66)) (q (w 0x18634187b100c2 0x2362cc88dd0b35 0xb3a083c4eb14d9 0x19cc2ff42cf89d6) (w 0xe1220ac1bf06eb 0x8d410f44db8ac6 0x184e22383848abb 0x1382316ca210971))) (q (q (w 0x16241624675919e 0x1a0e07781788b13 0x11a234dc3e1138d 0x1662355c42901fa) (w 0x1c3e20f86df8b5a 0x1cb621581470975 0x17ea167c52b059d 0x160a3b7c5ff016a)) (q (w 0xdfc24c477183fe 0xab414847a586f2 0x1b9e33e86e6855b 0x174a3d3c4430861) (w 0x15e23d8c533060e 0x1843d547b393aa 0x1eae06e89f280c3 0xe143dbc3ed0af9))))) (q (q (q (q (w 0x1eee275859a8f73 0x239a3dfc12102dd 0x6e42b747c189d6 0x3140d148cf8b72) (w 0x190c10748dd805e 0x13443ef48e38bfe 0xf6c21f82a291cf 0x5640ab81ef045a)) (q (w 0xa8e0c4874e845b 0x2562482c4d1146d 0x1f724b9c33b09a2 0x13ac2ac49e385e2) (w 0x281e04587c893f7 0x289624382f11529 0x289e09b81390c09 0x28a6176833506c1))) (q (q (w 0x28ae12b82590bfd 0x28de12b82590355 0x1f4c008800f0ee9 0x110c2cc4a478016) (w 0x29762758a498896 0x12d2221c4430859 0x113a534c4b90192 0x25941fb444f81be)) (q (w 0x1b9e37382a492cb 0x230a523c7d3148d 0x142a461c25d0a36 0x5ba470c5c711c2) (w 0x235a536c16b0176 0x1ab42f68a6f9182 0x28f628d84df147a 0x245253dc4050f91)))) (q (q (q (w 0xe1248aca7709d6 0x29745558a81876e 0x23f45654a8389d6 0x16bc2cd4a858eea) (w 0xf542b94a8f850e 0x1b1c347840107ea 0x1c721eac8ad0dae 0x1006170891f0926)) (q (w 0x172a2b9c9c10a11 0x2afc4e64a91955e 0x237423549cb9396 0x7042fe4a9388ca) (w 0x17f628885170a32 0x12da327c64f0491 0xd9254ac3850892 0x1e9c2354937926e))) (q (q (w 0x2aa606181a68f4f 0x12ec25c844515a9 0x16641588290955f 0xeac1cd4ab58b42) (w 0x109c55bc46d08d2 0x2afe21285a09573 0x10942cc82b10b41 0x2b1611389969583)) (q (w 0x109456082910b41 0x2a564f48a94958f 0x78a49bc2e1126d 0x2b56288851703fa) (w 0x1542200c4010f9d 0x2a522aec5590aba 0xe1256bc46913c2 0x7144cb4ad98722)))))) (q (q (q (q (q (w 0x190c2ff41c58396 0x1b1612e86c48397 0x11aa323c6470489 0xb0a56dc3b7075a) (w 0x155a56ec667029e 0x2b861e084b907da 0x2b8e015802d0a2d 0x11b423483911529)) (q (w 0x2b961c8846a952b 0x235a573c46f08d5 0x11142174ae988fa 0x2bae0e4886c885f) (w 0x136a576c52b0a25 0x298c2e544db9302 0x6f454085cc94c7 0x15ba540c2910e0e))) (q (q (w 0xc240d981ff0b06 0xe1447483b70b9a 0x154c2ac84ff155a 0x2a0418e8a8f069e) (w 0x29242cd85990196 0x154c1f185589503 0x2b54230839895df 0x282578c0070436)) (q (w 0x2b8c1268af3804e 0x87c0d281df0a2e 0x32c18e82910372 0xfc42b1853d15e2) (w 0xa440da837907d2 0x2bc60658aef063a 0x9442c085170a79 0x23410f8461049a)))) (q (q (q (w 0x15441e083c507be 0x6d40dc85cd15e2 0x2bbc18e82910e0e 0x16640658a8106f2) (w 0x2052128ca490b36 0x215a540c8030bb6 0x20ba578c8770bb6 0xfe257ac8410bb6)) (q (w 0x176c4304af7871a 0x2bac3e74af99142 0x10144b284e495d7 0x2bee077845a92cb) (w 0x1f7a57ec08b0eb1 0x2c063e68aff8bb6 0x2c0e42e85db1125 0x1cd2582c6db0ae9))) (q (q (w 0x2c1e3f28757026a 0x1fac584c5dd10ed 0x2c3626884e09617 0x2b52587c5650aa5) (w 0xd5c1e480070732 0x27341c2870f0842 0x8542ac8aef161e 0x173c15586f90e0e)) (q (w 0x9442e584fd13be 0x1c3e2cd85990196 0x1d74520c38d1481 0x1d643b387630eae) (w 0x1f64341884e9623 0x19b431186db0aea 0x27ca589c3650cce 0x1f644278b1581de))))) (q (q (q (q (w 0x28403e8b1304ba 0x294e529806105ae 0x1ffc4008a411009 0x2c44529880f1016) (w 0x1c1c13c8357069e 0xef42cd85990196 0x44c0534a418ab6 0xee41a78adb0612)) (q (w 0xee41d98a410766 0x8f411c870f0a62 0x2c3c28c85590aa6 0xaac37c8707042a) (w 0x172c27e89df0b9e 0x166c2cc80cb04a2 0x94620283f68227 0x1d4a387c07d0141))) (q (q (w 0x1ada520c7ff0116 0x294e442800f0016 0x1fbc007800b0ef1 0x2c4e3b0800e9623) (w 0x199258bc7610015 0x2c42589cb171626 0x445894b118022 0x443be4b138ec2)) (q (w 0x2026404800b001e 0x2c5e2cd874b0db9 0x160c4c9c3e91325 0x19d42e24b198afe) (w 0x2c6e4a283988ceb 0x200258ec4eb0a2d 0x144a58fc80b071a 0x22b42844b2189d6)))) (q (q (q (w 0x130c26287469647 0x14fe56d853e898b 0xf2a56dc429156d 0x219a1e5c4bb13d2) (w 0x1316262873909a2 0x254a39cc38d0f91 0x13142634b2588f2 0x11a45168100898b)) (q (w 0x2c9e11a8b12898f 0x17743b282150ea1 0x50c25c4b298bb2 0x10142714b2b878e) (w 0x2cbe28d8574965b 0x144c28883a912fd 0x9cc58945118a72 0x10c0924b3184de))) (q (q (w 0x1d2c1c24b33832e 0x1d443ad8a87050e 0x17742ed87650ed2 0x1db43b085d90bae) (w 0x2cde295857e966b 0x22ea59cc40d0709 0x51425b48bb84aa 0x173c55084429677)) (q (w 0x44c2cd80cb0596 0x44a1f1c54b07c6 0x1d42221c4eb149a 0xeac4644a4d8bba) (w 0x342ae4b3d876e 0x2cfe0ec81d70522 0x16842d78a331626 0x144a5a0c4eb0b32))))))))) (q (q (q (q (q (q (q (q (w 0x2cfc2894b438a66 0x8d45198b130a5e 0x13ac53b8559122a 0x2d162ed876c967f) (w 0xe642f48a950eb5 0x2c4c10f81d7128a 0x1d4403484eb0ec2 0xf241bf851c968f)) (q (w 0x29fc1d68399152a 0x30c5a381b30422 0x32c144828d018e 0x1a427587610012) (w 0xdfc378851c968f 0x13ac03487610792 0x16c44b882908793 0xf041c284210b32))) (q (q (w 0x2d1c33283950792 0xc7403484eb0ec2 0xe64004842c8793 0xe5c2148664885b) (w 0xe141e0842c8de3 0x1144215866492e3 0x1bc44b88379072a 0x1a41e485a10e96)) (q (w 0xf2627587610a9a 0x1ed421583c70cc9 0x1ed649182488a9b 0xe441ca854d0a39) (w 0xf24577876106f6 0x2a541cc492389d6 0x2d1e00480c70186 0x29540d98b0f0a81)))) (q (q (q (w 0x2d1c33283970d76 0xf1c21085990b62 0x248c1c2874b0aa6 0x13ac3b083c915de) (w 0x248e5a2875a8793 0x16c459f43c98792 0xdfc3a5841f0b32 0x6343154b3f89d6)) (q (w 0x1d4c198840504ba 0xd44395875d098a 0x166c15d82bd02da 0x6d42a08a7f0506) (w 0x1d9c3b683ed0e9a 0x80410280a082db 0x166c14881d90a26 0xfa40b685b91626))) (q (q (w 0x1d4459f83850ac6 0x19410e805b0732 0x1c00689ab0436 0x29dc11a87570ec2) (w 0x5b627583c90ab2 0xe5c3788b3f0a39 0x7661e484eb0ec2 0xcc6275842d0a39)) (q (w 0x1db435d82871499 0xdfc2ac8a77046a 0xe6419884eb0e96 0xf243b0816d03b2) (w 0x16642d886ba82db 0x282198c37f0842 0xfc41f485410402 0x9c1988385150e))))) (q (q (q (q (w 0x1d8452a839915c6 0xf242ac8a77046a 0x762198c16d09d6 0x5b419889bf00ca) (w 0x5b627583c90ab2 0x76612282550141 0xcc63a885dd0ed9 0x13ac1e48559043a)) (q (w 0x1316215851c885b 0x1d3c0ee83550ab9 0x4a4385847d0dfe 0x1b7420888dd017e) (w 0x131404685a30a3a 0x25143ac842d0cca 0xeac1c88395075e 0x1dac1e4816d06f6))) (q (q (w 0x2c4a046c4eb0ec2 0x29dc2ac8235145e 0xde41d583950a9a 0x2342d785ad09d6) (w 0x29dc2998b26817f 0xe144b88a5515de 0x13ac3b086f1017e 0x2fe04685af0b5a)) (q (w 0x14cc28980331681 0x13ac53b82351626 0x176c3ad4033811a 0x2bbc01983c102db) (w 0x16bc2d68761070a 0x2932019c4eb011a 0x1684019839511fa 0xce3b684eb017e)))) (q (q (q (w 0x2fe2758a8f1499 0x173c2ae8a5d12e1 0x32c14882cb06b2 0xf2627585990b36) (w 0x2fc1e4828b0225 0x1bc40658665072a 0x1db401985990b36 0xce04684eb0ec2)) (q (w 0xf1c3b083e30b31 0xcc10b85530ab2 0x28205fc4eb011a 0x16b41c283a9075e) (w 0x2bbc02e8239017e 0x2c4c10b85590aa6 0x26ac3b08283149e 0x2fe275808d0066))) (q (q (w 0xeac29883571591 0xa445198aef070a 0x13ac3b085ad0b5e 0x234019800d000e) (w 0x13ac05f8113017e 0x7ec05040bf811a 0x16c589898703ee 0xe442a6405b846a)) (q (w 0x1d842ac8aef070a 0x1d2c2d08033000e 0x16a1cac4eb017e 0x144c0348a771356) (w 0xe5410b8b130a66 0x2fc2cd85af0066 0x28ba02dc4eb011a 0x16c2b183851302)))))) (q (q (q (q (q (w 0x2c4c299851303ee 0xe54034821714ee 0x2fc2cd874b0b5e 0x13ac3b0808d0066) (w 0x158c29683848067 0x15041bc891480b7 0x166c3a585af00b6 0x29dc56a8b130506)) (q (w 0x1c034821b042e 0x13ac28b81fd0ec2 0x1992046c0331192 0x166c10f80cb03be) (w 0x2fe2d78a8f0b32 0xa1c33281df043d 0x85e2cc859b0196 0xa0e0ee8355043d))) (q (q (w 0xa043288a2b0489 0x198416382c30162 0xb8c2e186f70c1e 0x1d7c3a4834f0ea6) (w 0x16143a6821f061a 0x8240e088c90a32 0x1d3c3b585a30532 0x6e405f82170506)) (q (w 0x13ac0198517011a 0x9042ee88f6811b 0x1992046c76d011a 0x2ca458940bf8dd6) (w 0x13ac28b81fd011a 0x2b52046c0331192 0x145c05f8009051a 0x236046876c817f)))) (q (q (q (w 0x6e40ee83570521 0x2fc4d580a083bb 0x28205fc4eb0066 0x2fc1458ad515c6) (w 0xee42dc859b03ba 0x7f42a0837b0766 0x6e401988c90a2e 0x2bbc2b7823d0472)) (q (w 0x2fe275808d0aa6 0x16b42cc842102d9 0xcc4648531070a 0x1d84275808d15de) (w 0x2c4a05fc76d017e 0x2fc2968b0f166a 0xcc464851703fa 0x1d2a05fc4eb011a))) (q (q (w 0x2c3c02d8b130512 0x232428b81fd0ec2 0x13ac04685530066 0x16b43e0405b817e) (w 0x14c41c2416d86f6 0x32c2cc816d0a3a 0x2bbc01988c90ec2 0x16c05f84eb011a)) (q (w 0xe1429888ce817f 0x16c05f859b0e96 0x2324046855315de 0xce3b084eb0066) (w 0x16e23b847d0e39 0x16c393847910e9 0x2114243871880b7 0x16540658294811b))))) (q (q (q (q (w 0x23442940bf8562 0x11e4416405b80b6 0xeb451a408d8e2e 0xcc3b4416d88ca) (w 0x173422584da83bb 0x2c620fec5d31632 0x5fc56742178a6e 0x11941d685d2847b)) (q (w 0x1f0c2ee87de8507 0x1382145c34f0513 0xa4631186a911ce 0x5ea14aca7b0fb1) (w 0x9c452342b18116 0x344096439584da 0xf8e50381788793 0x1392216c0790709))) (q (q (w 0x22c4b2447d880a 0x2ab417f83c8898b 0xde41bf849a89b7 0xa2e1a8828a8a9b) (w 0x1be22b6c4ff0ad9 0xdf4559462b8022 0x10061ae84008d77 0x1472141c48f0505)) (q (w 0x11e451d451d92f6 0x1bae0c689728dbb 0x136a10bc1b3042d 0x13dc2af44db837a) (w 0x7160cd81c48abf 0x2892290c4f50a41 0x60c3a346f1831e 0x1fbc58846f990ee)))) (q (q (q (w 0x1d2c2dc859a8dff 0x1d360148a0c8e4f 0x1d8600380090295 0x233e46484eb1485) (w 0x2152473c38d0a15 0x13fc2bf48f78bba 0xe34449497189fa 0x25142a049739082)) (q (w 0x146c45349878a26 0x280c29349ab9126 0x154c577856e9407 0x289658d8516941b) (w 0x13a627485970975 0x6a2519c38d0fc9 0x13ec005800f0022 0x68e00881a29477))) (q (q (w 0x198a223c4470b6d 0x11344e545b78c66 0x272e21285988cc7 0x1812521c4251459) (w 0x12e2526c1330262 0xf1c5334a4f828a 0x29ee1c6875694ab 0x11a423683ab138d)) (q (w 0x2ace1d5849c938f 0x12ea564c38d08bd 0x17643b24acf877a 0x2ce1c680b29623) (w 0x17643b480330ec9 0xbdc51d4b1b8bae 0x1a44df42f585ea 0x2c0d242f780ca))))))) (q (q (q (q (q (q (w 0x2c3c14b278022 0x20d641a8011001e 0x2ca641b81c90f91 0x142259ac8b70491) (w 0x14ac53f48b7916e 0x27464e88528967f 0x2d0607780dd0e31 0x1e3a305c1c90c15)) (q (w 0x2d1600780110016 0x1c4c3a880df0fcd 0x1c4406f87ca968f 0x37438f4b419682) (w 0x21ac5a24b498392 0x4400586a690d7 0x294a43dc87b001e 0x7244be4a538022))) (q (q (w 0x1f740e48890968b 0x2d362128ad69697 0xeb61d683b7125d 0x2d3e1d483b1125d) (w 0x1c14497850f02d9 0x26fc1d683850d36 0x5b621284b713d2 0x2d46596808b11b5)) (q (w 0xe345a9c08b07f5 0x2d5e07782c696ab 0x924122804d1589 0x21bc2ec887696b3) (w 0x14242d1890096b7 0x18244e085c311fe 0x22c41849019182 0x8241224b5d8eba)))) (q (q (q (w 0x2d8612e836296bf 0xd825b1c3c10aa9 0x6925b2c2e1030a 0x25f25b3c0f501f2) (w 0x175c43b4b698116 0x16d622585b496d7 0x2db628084fd0b95 0x20d617f83071069)) (q (w 0x21425b7c4051059 0x297c1fa4b718bae 0x21140c4875896e7 0x10562d2841496eb) (w 0x1e725bbc4c90cf9 0x176442a479d866a 0x136026820e96f3 0x19fa5b8cb7110a9))) (q (q (w 0x922264c4cd0992 0x287a026c245009a 0x13345bb4a1f8906 0xb9c16e860696ef) (w 0x2bf657e882c96f7 0x23dc3f34b7d8492 0x2dfe2ec884c91ef 0x20b209ec13d122d)) (q (w 0x176c4214b818116 0x1bc0b24b83828a 0x2e1e4a28384970b 0x138a5c4c4210709) (w 0x19b436d85770be6 0x2df25c5c66f1232 0x2b8c1cc4b7d8392 0x17ea1ccc9450a2e))))) (q (q (q (q (w 0x14ac2e64b8d8272 0x75e0eb8b42971f 0x158c5b14b4389d6 0x2e4607585fa96c7) (w 0x40a3ddc7bb1095 0x1240ac4b93819e 0x188c18b81748093 0x189c1878948972b)) (q (w 0x14dc2ea494982ea 0xff419145d5860e 0x14341d085288647 0xfb41c245298a12) (w 0xda24c0c5811302 0x4dc5c64b97832a 0x2e460728b90971b 0x1d62294c1bf0a51))) (q (q (w 0x11244c04b999682 0x2e6e47a82469303 0x15525cec4eb1449 0x2a625cfc2310472) (w 0x15a62c085830ad2 0x15a454cc40b1671 0x9cc13787869673 0x28e03b80a29743)) (q (w 0x26da561c2551585 0x70428549b7881a 0x171c21e85aa9747 0x10342c1443d8b86) (w 0x125c2e945ab8a5a 0x15fa5d2c2f90a62 0x176445341fd83fa 0xb8c1b0457f9132)))) (q (q (q (w 0x17642ed885e974f 0x2ea62eb886290bf 0x219237ec6fd0501 0x13925d5c8a70986) (w 0x2f40944bad91b6 0x1430d813a817b 0x2ebe04588be8c37 0xf642fc85d70b51)) (q (w 0x28dc303867d0dd2 0x16a612b82df05b2 0x5e4374c8f50495 0x2ec6045884091eb) (w 0x21925d9c3fd0141 0x177c44d4bb58bb6 0x2ee64588176976f 0x1a625ddc5d70501))) (q (q (w 0x2dc20d813b0c3a 0xdac1b7845e8c3b 0x67c05a86fc977b 0x3bc507869c8dfb) (w 0xcf62db833c977f 0x1552250c4a113cd 0xb6451b45b78ace 0x2ea62ed8ba89783)) (q (w 0x2f0e2ec85d7112d 0x269a5e2c33b0e69 0x176c3e64bc7871a 0x204043861a9793) (w 0x16542cb81129797 0x11d420189f88b2b 0x1441254bcd8712 0x16de10a85b6979f)))))) (q (q (q (q (q (w 0x22925e8c47709c1 0x2ea65d488670bc2 0x1f7a32cc6590589 0x2edc4524bd38bb2) (w 0x281e503874e97ab 0x1c42588cb110ed9 0x1c524f1c9a113c6 0x1c2a4dec9a1137a)) (q (w 0x2f5e22a8b4101c6 0x5e25ecc5d70e49 0x2f7606f8bdb8116 0x2c9a5eccbd90e51) (w 0xbfc2e74b27801e 0x9bc139862a97bf 0x2f8e14f86fc97c3 0x2912529c88514a5))) (q (q (w 0x27545964a4584ba 0x1ecc59649d5948a 0xcec45047b3880a 0x246c4794be58e82) (w 0x1a445304be7965a 0x133c265867e94c3 0x92c32d88fe899f 0x2ed65da88a68cb7)) (q (w 0x2bda59acb350a15 0x21023dac1c90f6a 0x2e42784be98bba 0x2fb62ee881497d7) (w 0x17744334bef8fc2 0x2fce2ee88a697e3 0x13e627c84f50b81 0x2fd63f585e910ad)))) (q (q (q (w 0x2fde3a885e90eb5 0x2fe63f085e91005 0x2d5a5fdc52b0ba5 0x9bc0514935926a) (w 0x128625284a08147 0x2ff60c4893506c9 0x2ffe2fb85ef1265 0x128650984a109c1)) (q (w 0x2f9209ec1410279 0x20e2509c36111e6 0x17640094c018bb2 0x14430d40139256) (w 0x301626887429807 0x301e35b85d71255 0x1fd25e1cbc317a9 0x1f925eac8a10bba))) (q (q (w 0x34c0b34c0997d2 0x34409144d389a6 0x30362eb87f69817 0x138a5f8c5e917e1) (w 0x2f041b04a6194c2 0x303e06881269783 0xb22608c02f0255 0x1bc04f4995932a)) (q (w 0x8542b2823e9827 0x16bc2e74c1580ee 0x250c0594c1785fe 0x7244734c1992c6) (w 0x22842ec889491cf 0x219c2f2889a912b 0x11dc2e345e590be 0x19cc515485f85c6))))) (q (q (q (q (w 0x307645581669837 0x20fa1a2c3450f0d 0x2c4a60fc7c905c6 0x1cd2610c2ff060e) (w 0x10dc22c4c23831a 0x15e436b89431832 0x11dc202851b0032 0x176440a4019871a)) (q (w 0x16bc2e64c25901a 0x30a62eb8814984f 0x2c9a615c1830e65 0x30be1008c2d8462) (w 0x1d8a618c1830e61 0x20e2619c75715ee 0x175c5db4c358116 0x30de09a8176976f))) (q (q (w 0x30e63fc85e71131 0x30ee3b285e70ea1 0x1fea3f9c5dd0fe5 0x1db261ec5e70bb2) (w 0x179c3eb4c3f8df2 0x22c3a84c418f86 0x22c3b64c438fca 0x24a65f88928988b)) (q (w 0x1bfe37f85dd0f41 0x311e2f185dd1149 0x30366238c0d0ff5 0x23c6104855b11e1) (w 0x1cc258dcb1b0ed9 0x13bc5434c498bba 0x1d8c00c876a9897 0x1d243aa87670eb2)))) (q (q (q (w 0x63c4074c4d8eae 0x61c38a4c4f8e46 0x63c3854c518312 0x17a43e14c538312) (w 0x11e42504c558f9a 0x2c3c544a181be 0x280262bc011001e 0x1c4c0458405026a)) (q (w 0x316638487230e2e 0x142a62dc38d1119 0x31341c6851b0486 0x1da401987631866) (w 0x179c2f18963115a 0x101427286a91876 0x1dac3a887570ece 0x216c62b40338eb2))) (q (q (w 0x30ce24387f890b7 0x30ee4fd823514ed 0x31363948487114d 0x1db2619cc330e25) (w 0x1c4a62bc72917ba 0x315c2ee875117ba 0x27aa62bc6b511da 0x1d12583c717160e)) (q (w 0x1344420474589a2 0x1d144534c5d8e6a 0x317e2ec87208e8b 0x31860ca826d06d1) (w 0x226c3f9cc3d0fe5 0x292428e4c63987a 0x319e2f4882e98cb 0x2f52630c34b18c1)))))))) (q (q (q (q (q (q (q (w 0x14dc1034c69880a 0x12761bf849c98d7 0x31b63bc85dd1255 0x31be61985dd1899) (w 0x1fe2638c34b1511 0x101462e4c7397e6 0x310a62ec4e109ca 0x21025f4c08b17d2)) (q (w 0xc9c0b44c758bae 0x22c2028bac98ef 0x31e62eb87a0975b 0x21525cbc343172d) (w 0x8742ac4c7b8bae 0x3c00581a298fb 0x319e63387e48347 0x2ace2348ab308d9))) (q (q (w 0x1c4c63fc5dd0e51 0x210400c88929903 0x1e7c41588a1114e 0x295200cc5e90bba) (w 0x2ea45e18a9d085e 0x242648482469907 0x32161a1819306d1 0x321e38984790fcd)) (q (w 0x2f5a0b6c4fd02d9 0x9bc60a4bd78582 0x320e0068c82982b 0x9fa501c4f51405) (w 0x6ec2b4427f833e 0x2ce60dd8b388ad3 0x1b9a0fec97103f9 0xb8c2d446e789f2)))) (q (q (q (w 0x30561a38c148b53 0x2602641cc831819 0x9bc59c498192e2 0x24160c689049673) (w 0x1e9e3a6802d0f4d 0x1d8a644c235164d 0x28cc3f84a7b94f6 0x1db40bf87469467)) (q (w 0x2ef65de881882ff 0x20fc41b8ae90e2d 0x231c46b4ae99076 0x11dc3f548c7965e) (w 0x11dc5374b2f8fce 0x21dc23b885494df 0x1f9c5a3845a9917 0x32362eb88a08fcf))) (q (q (w 0x25ba647c5d7114d 0x313443b496f870e 0x324621284b4989b 0x227c427847710e1) (w 0x2cbe59787f89927 0x2aca64ac1a51419 0xa3407e859d0896 0x256a355c4290d56)) (q (w 0x101457b495b81fa 0x1c3417888c29567 0x1a9e353877d0d72 0x230e6288c530ea5) (w 0x57e052815f0141 0x1c4a64bc3551819 0x316264cc7e1031e 0x50c0198c5d1422))))) (q (q (q (q (w 0x23dc02d8929093e 0x1db2508c12f00c2 0x1f9c63f85dd01be 0x1384354894308b6) (w 0x12ec25c8411097a 0x24a447b8c63078e 0x2f54508805b06aa 0x315c57447e786aa)) (q (w 0x12f427086ad1182 0x10ac2ce85a3096e 0x23b45834a11851a 0x317401986b518ae) (w 0x1f9c3538a11027e 0x1845ea8929093e 0x325c1aa835111ee 0xd44461835900b6))) (q (q (w 0xb4c226859c8067 0x50c56889c709b2 0x25ec4df84b50aaa 0x318c21283c705ee) (w 0x1aac46186a71252 0xcc606835100c2 0xd54637835906aa 0xb4e58f87fe8067)) (q (w 0x1a9e2f885ef12b1 0x2562355c425156d 0x1fc446385f50be6 0x23da3f3c5dd0d4e) (w 0x30f407d80198032 0x161400c48c78ff6 0x1fec46386ab187a 0x2fbc12e85850fce)))) (q (q (q (w 0x325c1a8892900c2 0xcc200cc3550066 0x2fbc00c86ab8312 0x2f541ac835106aa) (w 0x1094494401986aa 0x11dc47b80fb08d2 0xd5464b801908de 0x191c1b140198066)) (q (w 0x104425e81e08067 0x1e2a0f0c4bb0972 0x48a323c7790bd2 0x1d4a3c5c0cf0322) (w 0x11a447b47e79856 0x1caa463c46f08ee 0x1f9e3f3818d0312 0x28463ff81890ead))) (q (q (w 0x2ba640581890ec5 0x1df63be81890cc9 0x2b2a583c18917f1 0xd546394acb851a) (w 0x6243b540198032 0x2fe6260867e963f 0x6a40d881a70e4d 0x315e1aa89289857)) (q (w 0x12ec07d83c70e19 0x23dc4ad8487118e 0x318a386c46f08ee 0x1141dd4c5986aa) (w 0x146453c40458a72 0x168c22685c1070a 0x23042d0859d0a96 0x138461586ad051a)))))) (q (q (q (q (q (w 0x12ec38684bd078e 0x316425b89e912f6 0x315c64b83550032 0x25cc2ee8a32851b) (w 0x1aa44a184590e1b 0x12e425e84e112f7 0x30ac47b83c708ee 0xa34208842b084a)) (q (w 0x316464b8c5706aa 0x20542688732851b 0x2ea40a38c068e67 0x2f0c277828d1352) (w 0x22ec35a4a33981a 0x31c06485a09177 0x104425e84b494f3 0x1aa422c84e1180f))) (q (q (w 0x5dc3138623127a 0x2fa65f4833098bb 0x11dc386833118ba 0x112451a4c5d91ee) (w 0x12d426c837b18df 0x15542b18c5d084a 0x30ac03380650286 0xa34097835500c2)) (q (w 0x315c5198c590032 0x106c1eb86928033 0x13941d2836f086e 0x13e42e0845909c2) (w 0x188c460893d0d52 0xcc45f481770c4e 0x168c030849f0e1a 0x16744638ab711ee)))) (q (q (q (w 0x31c06080c9028e 0xa3409780190152 0xd6462b8a330b0a 0x3265838bf68033) (w 0x641aa86ab17dd 0x1c1426b401986a2 0x13e600487a6851b 0x16021e1c3c30969)) (q (w 0x3f455c46938ada 0x23cc12e893081fb 0x231e21389b48f4f 0x15d21e1c3c313e1) (w 0x2f5c5cc493184ba 0x93c01281e2936b 0x160c28a83bb12fe 0x198c4e6424f8a5a))) (q (q (w 0x6a40d78c948cc7 0x27c656c892e92ff 0x85a519c52b1555 0x2cfc295851303ee) (w 0x85e10e81a483ef 0x49409582b501a9 0x2b664de87c49573 0x29044058b450f89)) (q (w 0xa42354b078ea6 0x28444184b3f805a 0x21bc0c4880c9423 0x1d6c0c488029733) (w 0x1d965cc876497af 0x22ca5ccc1890ed9 0x135a5fbcb6501ba 0x215a62ec37906f6))))) (q (q (q (q (w 0xfb41464c7f97ae 0x2c4a146c68d09d6 0x160c2c085370aca 0x1bee1f386fa8d1b) (w 0x27261f383ed1391 0x32561f08b9f0df5 0xb1a55dc5371575 0xb3264bc2e7038e)) (q (w 0x2db44e642cd8186 0x61c06e8b50939b 0x32761c988f89937 0x1d7264fc3e70af9) (w 0x1f9c402873b0302 0x328e49d81749943 0x32963ab84050ecd 0xd92611cc230ffd))) (q (q (w 0x10146274ca793c6 0x2f165e28840989f 0x32a639182e10fb1 0x1f843f581890ea1) (w 0x394075861a9957 0xc9c1048324995b 0xe5c0ef8516995f 0x32ce06e8bda9963)) (q (w 0x321265ac9191659 0xf844ae4c858602 0xd5c494495d87da 0x24061718900996f) (w 0x135a637c44518dd 0xa3462e8c6f1392 0x6243d949c98bca 0x21dc3b6825d1356)))) (q (q (q (w 0x176c57c8841102a 0x27242f2828d097a 0x24a41a78cb700c2 0xe041c184d69393) (w 0x9545af43819392 0xf841f686fb0aaa 0x1f7c0e488b70707 0x146427385db1126)) (q (w 0xfb41f3857d0aa2 0x135c4ae806107c2 0x22340e487d8916f 0x28d42c889cc9393) (w 0x24645cc8b2c96bf 0x155c10482450c9a 0x2d7e12e884116be 0x2e660c782e117cd))) (q (q (w 0x2e64394849316bd 0x224c43b87df0392 0x176c57c8841102a 0xfb41c084bd116e) (w 0x24a44ae806107c2 0x31741468c6f09ae 0xd3c49443818bca 0x255c59643818702)) (q (w 0xe0662b8380916f 0x192427385190ae5 0xf9c1c185510afa 0x25821c1c3e107da) (w 0x2f5c04589d50bea 0x15ce401825d0eb6 0x7242b9838310c1 0x1fa425e895d0f5e))))))) (q (q (q (q (q (q (w 0xe0c63784d68707 0x3174146885710ba 0x2fc4433882f0bca 0x1fa41a783810f9a) (w 0x1fa41aa8bf10702 0x2f6a146c38117e2 0x2c7c43a43819276 0xa8e15187ce8707)) (q (w 0x294a26bc5370af9 0x26d43a7457383fe 0x1b5422c475b9682 0x1c1e16587068dab) (w 0x113a3d7c1c91329 0x24fc22f482f8116 0xb401083ba90af 0x24ee37d838490bb))) (q (q (w 0x212a4abc1c916d1 0x25763ac87cb168a 0xfe227cc02909f1 0xadc22349b592de) (w 0x19fa223ca3f17f6 0xc224eac481090a 0xd640304b1f856e 0x2d161dc85d29683)) (q (w 0x1b5c27183dd0aed 0x184a203c4070d52 0x184e2e985cf0a6a 0x2fa5afc08b07f1) (w 0x2fe2e782d506aa 0x94216ac3df081d 0x2cb441e440f92d6 0x8c611885729733)))) (q (q (q (w 0x5e22b9c1890ed1 0x7ac5624b9b9736 0x91c0578051003a 0x183c0bc81770492) (w 0x1812562c2a111da 0x91c057801d00a2 0x23345ed81770492 0x280a00ec08b0c46)) (q (w 0x2b141b14a0383ea 0x5d2562c67106ca 0x2ae06c81090156 0x4340698a99013d) (w 0x59c455812c821b 0x1fde62387f697af 0x15cc408834f1819 0x2fc61f485548ae7))) (q (q (w 0x47e0b3811f014d 0x15cc4394c4780f2 0x315e47681788ae7 0x4bc25584b910c5) (w 0x225c2aa82091212 0x156c1de85730a8a 0x12ac18c86368a8b 0x7412381770a92)) (q (w 0x1b8436b860f11da 0x1e6c41385450aee 0x259a2a2c3f70ae6 0xcec5b04549880a) (w 0x17ae2f589548c6f 0x218e313860916ad 0xd941b081e90f39 0x259e42b817a912f))))) (q (q (q (q (w 0x317618382ff164d 0xfda56cc9e315b1 0xbc5c947918f22 0x243c103812d0256) (w 0x2aec13983070082 0xf7c2284abb8a6e 0x12f42714b938aa2 0x3740c2893698df)) (q (w 0x1fc5c88174996f 0x6145fb41818302 0x307e60f87fe97ef 0x210a65cc18513d5) (w 0x4bc1de84ab155e 0x23b44b1817707ee 0x62427186b50d52 0xd5c3d687590116))) (q (q (w 0x23da65dc3fd1092 0x2dd44008cbd869e 0x130e26184e096eb 0x29a5c1cb8311ed) (w 0x215265fc84f1742 0xd1c1a24b839706 0x25e04b8c1c868b 0xcf42ff86511775)) (q (w 0x199c1b0829d0456 0x22fc08186230152 0x35c014817913e6 0x211c096812505ae) (w 0xc343e58b750f0a 0xd3c40081e702a6 0x2eee03e875911ee 0x293c0bb84a51085)))) (q (q (q (w 0x2f9c47d84bd0c46 0xff454c884f04ba 0x29c41687ad10a6 0x18c16b830703fe) (w 0x6b4095806f011e 0x20045ba88490206 0x1f43ac88f7069e 0x1045dd80cf01a6)) (q (w 0x10b260ec191108a 0x300a216c0a70776 0x2f6c0bb80e5094a 0x23345f382470c46) (w 0x2a64427825d11f6 0x80c429842d07fa 0x4ac16b830703fe 0xa401687ad105a))) (q (q (w 0x34c60e80150122 0x212440c87851776 0x54c18687cb16ea 0x200402088450322) (w 0x1f43ac88f7069e 0x110400e867e885b 0x253c1b285c50cce 0x2e846238aad10a6)) (q (w 0x10141ff84bd109e 0x139427083fd0806 0x211c56286b50dee 0x2dd442488190f0a) (w 0x20040da88450322 0x11bc5c188f7069e 0x48c0698498803b 0x160a101c203076e)))))) (q (q (q (q (q (w 0x80c1038121012e 0x31aa24cc0410322 0x9744278499060e 0x1eb4416801d04aa) (w 0x212404880290056 0x23dc1a788010082 0x29a015c07d1706 0x2a62205c0790816)) (q (w 0x12660c8809701a6 0x171c06b8c570ded 0x12642c185190406 0x102c5568853129e) (w 0x1040c88b751092 0x1f45c188f7069e 0x80e3ac842d08de 0x1eb412e86a710a9))) (q (q (w 0x12665ba85c506ae 0x138419384bd02d1 0x1bd4338891906c2 0x214c4a784990dee) (w 0x1e40d68aad019e 0x6445ba884900ae 0x23dc1a78801108a 0x10b4015846f1706)) (q (w 0x15e101884f0eb2 0x19c40478b610f59 0x33c35a8327035a 0x22ac04b88d502d6) (w 0x213c02b80a707fa 0x6445ba88490406 0xd3c4008041108a 0xac2378b8311ee)))) (q (q (q (w 0x20b2015c759085a 0x95413387ad003a 0x1d6403e842d0056 0x2dd45b784e4803b) (w 0x2e04562402b908a 0x1e14423802b0d6a 0xd3c4008b751032 0x1eb412a875911ee)) (q (w 0x174c4a7402b84ce 0x15e4008b7511e6 0x23cc2bc82d70a32 0x23e4008b7504ba) (w 0x75401a810f040d 0xe140d683b30752 0x1bf204bc0d3019e 0x12c00d82a90b0e))) (q (q (w 0x5e446982c5058e 0x35c1b08853142a 0x4b409282d7060e 0x20640478061012e) (w 0xc343e58b751092 0x1ad433088ed0ce2 0xff446a86af0db6 0x23e47b834f1002)) (q (w 0x253c0698c7706c1 0x22ac1d88aad070a 0x235435a8671011e 0x2741fe806f00f2) (w 0x2dd4424802b014a 0x200402088450322 0x1d645c188f7069e 0x253c4cf402b803a))))) (q (q (q (q (w 0x21244558aad02d2 0x182047c80116ea 0x80e5ed809786ae 0x23b4047812501ae) (w 0x34c41686b50ce2 0x2941fe8a9911aa 0xac4278ba10816 0x21140c88b751092)) (q (w 0xd3c4008041036a 0x743ac8b8311ee 0x12c14e876e8057 0x5e416282c70036) (w 0x249435a88ed0cc2 0x8ac0b484bd09c6 0x23e1b28361064e 0x2d430d860517f1))) (q (q (w 0xb1c271801b0096 0x24640bc8175058a 0x199c3378623029e 0x120c23f83fd011e) (w 0x7fc06b8853014a 0x4b409282d7060e 0x2dd440c8785108e 0x6440a9830d0f96)) (q (w 0x200402081e7108a 0x1d645c188f7069e 0x10b6015846f003a 0x6b41c283a90069) (w 0x7e404e806f00f2 0x1040c8810f03fe 0x273a241c0cf01a6 0x126604e820700f2)))) (q (q (q (w 0x20b4333862317b5 0x99c10087ad00ae 0x35c081802f0932 0x2a6442784830256) (w 0xd3c0c88b751092 0x743ac804111ee 0x33c069802b08de 0xc41dd4057885a)) (q (w 0x1e409581ad070a 0x27c0ff820100de 0x34c0678057014a 0x74015846f085a) (w 0x7602081911092 0x2f9a015c35711ed 0x20b4095805785ae 0x27c54c88ab109e))) (q (q (w 0x20041f083850086 0x40c109834f00d6 0x34c06784bd122e 0x212403b816502d6) (w 0x741a2884516ea 0xac5c187ad11ee 0x22ec052406b8322 0x12f423788ab09c2)) (q (w 0x5d42f0861a8427 0x199c03f80850c46 0x20b2216c365117e 0x294427840d1976) (w 0x2144216825504ba 0x35c06282b70b3a 0x253c10981250792 0x212440c878509b6)))))))))) (q (w 0x21140a9830d16ea 0xfbc25e87ad0eb2 0xd3c40080a902d2 0x5940378917050a) (w 0x6445c1878701a2 0x1ac47b801d068a 0xc58056 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,128652659474566),(12,9150620989088540336225),(14,7896026211599139414102),(21,14362730582),(25,19647258394225192691089440),(34,596752388752168830615831494825),(36,703177749821700552591606407179),(38,747805852612901954708832616486),(39,6494033124652764741768),(43,458071970269077539887304269856),(45,136353804386393),(48,1425454),(53,529893349322215822051446407254),(56,58337054090517623562469515),(70,963853889651286094),(71,131648400238440227988659029111016712026833105227537438604968321046),(75,1531950),(81,8892267487368991449230),(85,708186330525489717430808944659),(89,3813882065134531181969828853543102339344777250),(94,65288783467237556555505800),(95,75263602214811197378969750),(98,529893348731901991246514667606),(100,981890284366077985),(126,8486488680434569994374),(131,9187573052624927908041),(134,4888625263500792456934719463997580),(137,9187577560622870315190),(143,4462667441651053942844626727805068),(158,7896048723000072126550),(166,119859250954395),(167,3383607),(175,7674696811760306995336),(182,1094502817254269082),(185,299598114081900267279946555406),(191,85770228736025),(192,529526884168629542562048714466003387629583),(209,1026919682631073959),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194621209395299),(226,2089335797133173826439968242941962),(229,11031603344631304355874),(231,7261830577983853547571568783458310),(232,10847144907794660253702),(233,10847144912192706764806),(235,1121523315976298665),(236,747778653110495542407445430310),(238,129208119345182),(240,542278793642921171429886263318),(241,819750800968704134),(242,1035927981128999046),(246,7302553858654636807934968194465862),(251,75264524655623515695136942),(254,9187564043773251289260),(257,10552379826725038841878),(263,10994736881380184383498),(265,37887480829706848719049677847243718688),(267,1058448728246075526),(271,837765199746654346),(272,1053937981860438154),(278,212523165492200682788326650029407069528578917757329434),(280,8929057396574412693618),(286,10551785325185745502233),(295,72846304000435343800713398),(296,12322934001327489499150),(319,2028404386284037923462673126735878),(320,11289920815357093109778),(321,1121514518809747640),(324,12483739702),(325,1581110),(326,133605495619799),(328,86747142609090019552657437),(329,1089971177462849682),(330,1080963972637270070),(331,1089973376620322962),(337,100059920646177),(338,931043344219167655751412547668),(342,851282596369686674),(344,10551893420373029634070),(348,121508719665298),(358,102266997989527),(359,75264598474127207284015278),(361,1035945574924869696),(362,131955422748872),(378,1121521114201645228),(379,1094495120404078731),(401,1121528814205984849),(406,11806208973589243494429),(407,85766269542459),(408,1523742),(414,2515266397298923014271456770277404),(418,7896057746692873887830),(442,13097638680886774136866),(443,14794739153262386675778),(448,195611453197918226425913270294),(449,136347495440417),(455,12027736550504451858438),(458,869294795721678902),(460,1040455773099180175),(470,1094502817254269129),(479,12175328519691929477130),(481,1053963273782313099),(484,65288783476248604570755208),(485,1053962723422060682),(490,13245271208861257801798),(497,86444910960509036817276950),(512,8006855301971831169081),(515,15200626076826045120544),(516,136904768684089),(517,8892253978219376779400),(519,10588940058398791647246),(522,20771641895413779856041442210100871202),(525,12470512453668838203410),(535,1089992620221554834),(542,931043344219167655751412285492),(545,9187577560622870356153),(547,9187568552323835429075),(551,26599578080260235488075790),(552,1062978719844090060),(553,73752592536779443454320793),(574,12987016787981637378080),(590,1117012018358452376),(592,3579078225696647274521),(609,12987070831177367224352),(610,279803768576604378913216659487),(611,7969961829223346929810),(612,123315045737123898500644930),(615,123314123386407213708361757),(617,66196547657538609962229900),(619,1121528814205796521),(621,75263159357832243644145800),(628,8634098664021563957402),(630,15705358563),(631,16242229475),(632,4316799350066922192914),(633,3579060201952221806617),(636,1089990971020664967),(648,1085494518957547689),(654,1117026313418997970),(656,2454431560583041301546289728946210),(658,13282160193960348811304),(659,13282196222757367775272),(660,59822521789457141373682874577469112358),(670,1080992019110232232),(671,9150634525731381903510),(672,1117024664621220008),(674,3724553878042078718229620873445212446706098190),(676,34155733468823776454246414),(678,119311374590104),(686,8670987639222433071242),(687,2535581007851665260734022372622370),(688,13429788191944845393964),(692,9187564032779745624237),(693,131957302050988),(694,130307833176236),(695,131957301805228),(697,16241279009),(703,16644915320),(708,93696068076206599713513494),(714,9187573052623585460403),(724,2329486767356351424437063343924869841002446768916767563810),(725,132506654941360),(730,136355885498585),(731,1058458625931436205),(732,136355885252788),(746,9187577559522083152025),(754,1917146),(757,20605346391834527115220600851666583610),(765,14351864145614343323654),(766,571996609764109550677930729494),(767,14315123789751604543522),(768,2312442300355490579888528234397714),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,3449143),(773,31435871654542306642878486),(774,3514655),(775,3547439),(776,3350793),(777,75264524628593670587252920),(778,3449113),(779,3547417),(780,3186971),(781,1825580289944514897476308764278790),(782,282277532887434866873424109578),(783,3416349),(784,3547421),(785,3383583),(789,1026919683100868776),(790,8412701696994047139994),(791,14499591230488700059682),(792,14647165183078376472610),(793,14794739135668052885538),(794,14499591248083033849922),(795,96718677764131256539545629),(796,16309330098),(797,3186983),(800,3350823),(801,3186987),(803,981886983147176070),(805,3481903),(807,34155991687194967395319822),(808,3186995),(811,3350835),(812,1589801458478759958),(813,299601136580997818180438376462),(816,3547447),(817,616567288431679170618871972040),(818,80273610948638),(824,3547457),(825,3187043),(826,36574286124867380446691360),(827,3252579),(828,14647165200672710262850),(829,3285347),(830,14942313105852063088706),(831,15052993570294320398402),(833,10551929453568162258958),(836,8929215044004330766538),(838,75264524660114467851730974),(839,3514703),(841,8892384607350803529900),(843,3318099),(845,1026942225639629000),(846,10551929453568162258970),(848,3514711),(850,3318105),(853,102261091475489),(856,2515308503280075497729613917339700),(857,2941263),(859,1089951383434608754),(860,1080944184179867760),(861,1121529364297220297),(864,2941281),(865,100949475365906288218857546),(866,96718234826095207838384153),(874,31435871780660690543067206),(877,3481969),(878,3579060207452397232153),(879,1121529913046376658),(883,62476231120297846563851675032787419202),(884,1292558934397468686),(885,4612122915974116933661),(887,1896081971361808440),(888,4464548965583463874585),(889,1616858794464968760),(892,85770228736031),(893,132505983885488),(894,282270278373146871828672757766),(895,102266662387880),(897,3416445),(898,133605831188693),(899,102266997989522),(902,126456320155719),(903,936845488912662543),(915,1117026313418735794),(918,1094495119531794579),(921,864776896872423488),(924,819711762869313590),(930,1116978477548707933),(933,133605831123122),(934,118211594018951),(941,117659959230487),(944,102265051635847),(946,128655746220065),(952,1085495067505270953),(954,819735405792378934),(956,837749804301860922),(958,7084207325725359611937),(961,80273610948686),(963,963869287847886934),(965,6789108968389319221384),(967,80273610948704),(968,24181431311140196295327758),(970,23879015370781403396653070),(972,1085496168627699916),(974,123617277192009961460531234),(976,98967590600828),(978,136354006221005),(979,34154552733070276633559054),(981,16926990841650492131713038),(983,31131869222130632009891854),(984,1121523315305160857),(985,34155991763780352463994912),(986,255041945181199821217651351566),(987,1085495068377874637),(988,72846340947973834312122568),(989,73753441172575774621614166),(991,544759208448090440205664985228),(992,614091710584585833374241325254),(1011,105563586043937),(1017,15704998013),(1019,16241868914),(1028,864790096045736000),(1047,217903743965704388027491803161),(1050,1121498023584800846),(1067,1292580927314640918),(1069,981883686357368922),(1070,8560262142083443318919),(1071,113643491624268673533354039),(1073,10588822942266880737311),(1077,98967590600800),(1085,1035926881885814886),(1098,16108044400),(1099,8296297847301297351307029557559328),(1108,12322934001327489499206),(1109,125359158403281),(1110,3383655),(1111,2941249),(1112,2629919),(1113,1445673074652561430),(1114,9187573055923462799573),(1115,11179235868758369755168),(1116,121510196510876),(1118,2941215),(1119,19647110820264355939139598),(1120,3449209),(1121,105563317608481),(1122,1445722008624889912),(1123,990912328974688403),(1124,1094503917638443206),(1125,1026940026482163865),(1126,3383599),(1127,8966176093294126874824),(1128,8855495625551522644155),(1131,13872496542763753201752),(1132,1589788262728417302),(1133,1589788262728384526),(1134,116009685147786),(1135,136355885252797),(1136,36573843430029008950460454),(1137,2150183023526277184971203076702218),(1138,3481959),(1139,108202698242195238399959087),(1140,1026940026280878283),(1141,3023183),(1142,3547423),(1143,11142297321521979711530),(1144,71635164107590728847581198),(1145,11806425149669892284448),(1146,14206428078128464511811598),(1147,14362820694),(1148,8412683683694915035271),(1150,1094477525801844870),(1151,11437526296992653131814),(1152,1042418959786412277015595376678),(1153,118211527385238),(1154,4612122915974116999197),(1155,126457864577158),(1156,14508844018487257410519054),(1157,10551974489564368805902),(1158,1080993118353596618),(1159,1121523864993988761),(1160,19647258394216945615552526),(1161,851266649557827642),(1162,8966198612941531087050),(1163,963850593868234838),(1164,3514721),(1165,2892097),(1166,1445708812874547232),(1167,1116998272918749241),(1168,3481935),(1169,1785886),(1170,29319845686869884500394006),(1171,707150362641645626),(1172,1786042),(1173,80273610948732),(1174,9187564043226314358984),(1175,1094495120471548102),(1176,13577312604388730609711),(1177,36574286084320138514333728),(1178,11843201539279130247199),(1179,19647073926779507122053142),(1180,2810167),(1181,8892357585753307938992),(1182,3449175),(1183,2810143),(1184,26599578080260235488083990),(1185,3383639),(1186,127008761258150),(1187,2547999),(1188,151046518514938761147261861910),(1189,1292563332980850710),(1190,2810191),(1191,9150548936445525671993),(1192,1117010367546597430),(1193,29319845722928921377816598),(1194,14315123807345938333762),(1195,255039526407083772286255489046),(1196,29319845722916825407553568),(1197,986407080079843475),(1198,4665484102185996188910452897660942),(1199,1094504467595583658),(1200,19647258394225192422604814),(1201,3383631),(1202,34155733468823776722681870),(1203,26297162157915291007500302),(1204,1121524408642306150),(1205,2744607),(1206,9187528005075795230806),(1207,118761684787223),(1208,16175112368),(1209,126452159406151),(1210,13208413754460270542886),(1211,13577366650333038239821),(1212,66196252509633430609363084),(1213,13024437246213726330962),(1214,14508844000472858901004302),(1215,1080993112984207494),(1216,1085489020795486384),(1217,1040450275608019079),(1218,129206173802669),(1219,9150666051479267508390),(1220,120406858686539),(1221,1116998273120780461),(1222,8486484158686758821927),(1223,68916704763853643288092822),(1224,65289669010057027776749704),(1225,130307833077932),(1226,16624574905800796888285198),(1227,2028404384168011861222355525255174),(1228,13872496542762679066649),(1229,9150639008432972570679),(1230,19647258394225192691040270),(1232,1116976274834137143),(1233,11437508310082001494038),(1234,13872496542762075086873),(1235,13208332681418425950255),(1236,129207784136843),(1237,1117019159747502185),(1238,864757652734271518),(1239,1360165705768886314),(1240,986406529451647123),(1241,19647258430258388293386262),(1242,100953275899579284265820174),(1243,132506990731465),(1244,11437445227251558137903),(1245,1693488158186602552),(1246,1116998270905163831),(1247,1094495120404332698),(1248,3449191),(1249,7084252354570109820987),(1250,118211594215559),(1251,8412710711340798935190),(1252,8855473083357954695207),(1253,1099011914909573335),(1254,9187577558973267247304),(1256,2434166482744992868098160277864488),(1257,136905573728361),(1258,123314123386405014953541657),(1259,1094495120471548054),(1260,2271889873848535090615370251567138),(1261,1094498968963555482),(1262,12986944727638752886809),(1263,136905573990569),(1264,118211594494102),(1265,1116992773347090489),(1266,1292581477406097430),(1267,26599578134303431016529942),(1268,120410617782426),(1269,10551929440923711389721),(1270,127007620407462),(1271,1099011915513651410),(1272,601708682971479263127449272524),(1273,16926990841650492131688462),(1274,11806479192865420607517),(1275,1121528813870252208),(1276,29319698144468883111936022),(1277,1094503917571096746),(1278,710650428004830577800832614425),(1279,1292586425275514912),(1280,29319698112917294823981070),(1281,297137347494716231541116469282),(1282,68916704768357243251392650),(1283,100059182391311),(1284,120960977158219),(1285,29319698112943136233275424),(1286,1080993118353195178),(1287,1292563883072307222),(1288,12885540897),(1289,96722920708922994317451296),(1290,29319698112917294823981078),(1291,13577312604388730871887),(1292,26599578080272879938953242),(1293,1053953924913266859),(1294,931039717331005828323848421448),(1295,12987052816778052313120),(1296,1026942225773822109),(1297,132505111371881),(1298,1040455773099180166),(1299,123615100291544634567647238),(1300,11806479223652350337056),(1301,117269494144196338226946082),(1302,118761685926023),(1303,1121523315976634537),(1304,6789122479188201341063),(1305,9187564043226314383574),(1306,1035946675981140168),(1307,122105197422654854925770786),(1308,8966203116541158547657),(1309,124806650757288),(1310,309521583996816496009782427728),(1311,1121530463808970968),(1312,105557411618831),(1313,1094495120471548039),(1314,111225344855148633803726895),(1315,819754099772031030),(1316,133605831155925),(1317,454634856505781752285016908601761049657410),(1318,123615100178952994481725446),(1319,990912328102273181),(1320,1121529913046130869),(1321,1089970077414260850),(1322,1058466323049701515),(1323,1121529911972389045),(1324,1612413468148555846),(1325,1058466873409683661),(1326,1094503917571219669),(1327,1508759207657734176),(1328,1069686582993772866731728175118),(1329,108208048433055081740124230),(1330,1121530461929537689),(1331,986403780672577675),(1332,120960977551507),(1333,11437373169657520209951),(1334,8117414157133615882380),(1335,127243907148985244444270679),(1336,2908499),(1337,132506722107585),(1338,74962366992199753001500882),(1339,1094504467595583690),(1340,133605830647955),(1341,126449676247070),(1342,846853145309220565352855535686),(1343,8560329705972183711912),(1344,14631305280),(1345,73450914551760238665187532),(1346,601707171482019217629267410998),(1347,1085496717980950733),(1348,68915893012521213693763723),(1349,827043686533867342118183862342),(1350,7674768884197953224840),(1351,1121529913046163637),(1352,9187568547375831818456),(1353,972895730300936330),(1354,69823878784448976383066262),(1355,132506923630797),(1356,132506453704913),(1357,8966104026352293486731),(1358,1058466873409495179),(1359,1504313881341321230),(1360,1121521666105204940),(1361,837765199746654363),(1362,71032730754029767500349595),(1363,1040450275608289415),(1364,98416425255046),(1365,1044962122311344342),(1366,1121521666105114777),(1367,8412701700842472407194),(1368,75264561580636860640370904),(1369,100949475365906288218857486),(1370,8966135548799832473746),(1371,1035946125889290374),(1372,534854175943384603354314457224),(1373,75264524574524633112617113),(1374,9187451419146339950742),(1375,1094498968963571890),(1376,1094498968963571893),(1377,132506721067057),(1378,71946493676246668789299004826024402958),(1379,73450582456316567458594962),(1380,12618036865013211848726),(1381,1094498968963309715),(1382,132506722107561),(1383,120410617364555),(1384,130306826453197),(1385,118211594469399),(1386,8523413684433464967302),(1387,8412701704141543784598),(1388,1116998272919207993),(1389,8966153565944704819334),(1390,1445686270402904102),(1391,1121529911972421813),(1392,8670987648569556943002),(1393,127008760782983),(1394,1040450275608436886),(1395,118210788769881),(1396,1035933474257379361),(1397,1035927976296177703),(1398,1121528813870399654),(1399,129207784546474),(1400,1785952),(1401,7674741847755574050951),(1402,1785934),(1403,12322888959833724805134),(1404,16107913328),(1405,12617969311018801094687),(1406,117653515919375),(1407,12214558774),(1408,14631223350),(1409,15436824678),(1410,1914091971288039472),(1411,569510453225519528251844984854),(1412,786491),(1413,1523808),(1414,12987070831177165439005),(1415,1085496717980573866),(1416,1916958),(1417,98967590600734),(1418,26296202859679909463449614),(1419,1117026313418776754),(1420,1085496168627437740),(1421,1892382),(1422,1094503917571063974),(1423,9039769388963176186008),(1424,1094503917638443174),(1425,1860043827621675046),(1426,29319845718421472788291606),(1427,1026919682631098536),(1428,1035927975088218151),(1429,1058466873409249419),(1430,12987016787981905813536),(1431,1117010367815032890),(1432,132503232192542),(1433,7969898769480768733332),(1434,31435871654537908059422734),(1435,1121528814205984944),(1436,136905372631213),(1437,990912328639144093),(1438,1094503917571219657),(1439,118761685377159),(1440,1499182),(1441,9187573052624927580329),(1442,1121515067961442441),(1443,963872585039691799),(1444,69518842685763405895426071),(1445,9150620988537844391975),(1446,8966144560948835467414),(1447,1094495120404390089),(1448,279803768724178316658479456278),(1449,12322780866295170981919),(1450,100949106358957323512569887),(1451,11437373169657520111647),(1452,3367548648892260790728930442054176270729756678),(1453,1917024),(1454,6442835983),(1455,12322785372643577421855),(1456,11806425149670160719904),(1457,1085496717511073962),(1458,11806208974138932191257),(1459,968367938397724810),(1460,23878056036510077672480790),(1461,942176),(1462,16711983320),(1464,16242098262),(1465,29319845686895725909688352),(1466,14362001441),(1467,122408351372412926619615298),(1468,14362173526),(1469,123617129618052973334986786),(1470,91281795051286094688944175),(1471,128657222770774),(1472,963817602411651087),(1473,117658281533526),(1474,6936696433977169445003),(1475,8523422707027896008870),(1476,8966144560948567441608),(1477,97020909219052508233990176),(1478,117570471193471488694116358),(1479,1121530463808970936),(1480,117570471175457090184601610),(1481,1062978719844090065),(1482,15237276345301798739990),(1483,869297544769175709),(1484,106394400863691529234645024),(1485,14508844018487257410486286),(1486,8966176092743229816966),(1487,129206173704365),(1488,1085485170021507158),(1489,1612380482799722566),(1490,1121523314298642585),(1491,11806461178467179749408),(1492,1982682),(1493,1117012562409168989),(1494,279803768576604364068803043350),(1495,195614173317910356036405157910),(1496,68172875292687),(1497,792711609139134545),(1498,16644784248),(1499,1917043),(1500,1445673074652561422),(1502,188030850195478),(1503,26296202859679909463449626),(1504,67132504405819075231679726134323593248),(1505,1982698),(1506,85767141990461),(1507,108202661326189092844003375),(1508,119858982264886),(1509,14955417426364607916704153666395979791),(1510,3579060206902842753046),(1511,11142045110595588571147),(1512,12987052816778924843040),(1513,12214689846),(1514,16107651184),(1515,37887237359087562859652910133361606792),(1516,16241590296),(1517,10551893420373096783894),(1518,86441406191725022686732313),(1519,1121530462130839705),(1520,1085492866602918065),(1521,289712426013869455805281026054),(1522,1080949679992610877),(1524,12482633743),(1525,4316911943906366947368),(1526,12885426235),(1527,12886425664),(1528,1058460825156141226),(1529,16643981371),(1530,14631256160),(1531,2398346975798534291481),(1533,1121528813870317752),(1534,240186664156269352916145717279),(1535,37783396393906147640672288),(1536,15704498254),(1538,8928926761944420720733),(1539,120410079993939),(1540,1523790),(1541,55617266144289887205113992),(1542,1982650),(1543,65288783476248604570755222),(1544,65288783413198209518993543),(1545,7674566196924746129544),(1546,1085496715363328157),(1547,1121529912375025817),(1548,562165413741641321675455296180960576946210),(1549,107295856132375647535620130),(1551,1116998272918601785),(1552,1121498023584800798),(1553,864776896872300577),(1554,15705047104),(1555,1121529913448792245),(1556,12885844032),(1557,1117026308049682566),(1558,1026919682966642856),(1559,1049464069583937707),(1560,6862891410292029530143),(1561,9150422813660022513722),(1562,1053900590075338767),(1563,10551803340134145040398),(1564,136355146842232),(1565,1094503917571096749),(1566,1523819),(1567,10469998625),(1568,128655344189494),(1569,102258474082319),(1570,68175022907407),(1572,102265051389980),(1573,8929309628393672368333),(1574,136349643407449),(1575,72542633411202530060918817),(1576,864774697848676383),(1577,83569393803297),(1578,119859251167286),(1580,1917111),(1581,8855473044873370263623),(1582,9187505471138766872729),(1583,128653062021144),(1584,106115221528733),(1585,1917114),(1586,1117026313419038930),(1587,14631256142),(1588,1080966171660525647),(1590,102264380407942),(1591,1585388571379499040),(1592,8412584596254762442891),(1593,16644522104),(1594,942158),(1596,98967590600819),(1597,14362239062),(1598,1058470170803527819),(1599,119859653066785),(1600,12483493912),(1601,16242098315),(1602,7121285482350571135129),(1603,7896044216647773003834),(1604,1067478468093370536),(1605,117656066662489),(1606,16107069552),(1607,16643981427),(1608,1094495670428688586),(1609,1117024663345430617),(1610,1085496717645291693),(1611,11437526317883373985814),(1612,7084387477404552478753),(1613,279803768724178321057532600345),(1614,8412683683695116361863),(1615,1085497268139434189),(1616,12886179873),(1617,16926990787607296603275286),(1618,131947905556510),(1619,96723215973969593341706272),(1620,8855256894083166642233),(1621,105565598990369),(1622,14955153735231813122057846981862285322),(1623,842270997188419627),(1624,1040455773166362759),(1625,86441110935733452277014553),(1626,15827815375333176762400),(1627,2398324453952576544793),(1628,10551929459065653248025),(1630,14362878038),(1631,529901207598311237824669417558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568486,get4 s2568486 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568486 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111415f81150199 0x3140218385089a 0xfbc0378917050a 0x1e1c068816902ca) (w 0x741a2884900d6 0x1ae0c88b8311ee 0x19c41b28259011d 0x20b2047c4e30d6a)) (q (w 0x29412a80c5975e 0xbec400808f07fa 0x20643c2884705ae 0x1eb43ac87cb16ea) (w 0x1dc3c384bd01ae 0x5940b4806b0072 0xd140c8802b1706 0x23e42288f7003a))) (q (q (w 0xd3c400894f0425 0x1e1c26d808f0792 0x5a40b283ef00ee 0xd144228b751092) (w 0x6445c188f7003a 0x20b2047c06b0072 0x43425e884f16a2 0x3443c3807702d6)) (q (w 0x2dd442480d7011e 0x741a28759108a 0xac5c187ad11ee 0x15c400408f8322) (w 0x9b4095884f105a 0x27425e88ab1532 0x1e1c03b816b013e 0x2dd442480d301a2)))) (q (q (q (w 0x84c40040cd8322 0x1dc16b878705f6 0x5a40b28123024a 0x1ac01c808f019a) (w 0xd144228b751092 0x2e0c3d688f7003a 0xa02015c1910056 0x7a42ff865118f6)) (q (w 0xd8416282c70456 0x136c400894f06ca 0x2543c3834f0532 0x5a40b283ef00ee) (w 0x2a406786090cce 0x4f408186270c46 0x211c06b802902f2 0xc343e58b750f0a))) (q (q (w 0x741a287590322 0xa6015807d11ee 0x8ac0f985f10679 0x23041b283610b8e) (w 0x19d435a86ad0ce2 0xb5c429880109c2 0xa6426d82fb08de 0x2543c381250246)) (q (w 0x59425e83ef00ee 0x2dd43c2884702d2 0x21140c88153061a 0xac47b801d068a) (w 0x101465f40298052 0x12ac1fb406b87fa 0x1aa4476896302ee 0x23e5ba84e30d6a))))) (q (q (q (q (w 0x9740538a99109d 0x138c35a8ac504aa 0x2443d6882d00d6 0x20643c288470072) (w 0x25603e8b751092 0x23b40bc8cad02ed 0x1e14271808f0d6a 0xc343e58b751032)) (q (w 0x10c49d408f91ee 0x1014035884f0132 0x245c023882d011e 0x12f41a78801012a) (w 0x3443c3807702d6 0x2e0c01480d3019e 0xd143ac802b00fa 0x54c0c88845003a))) (q (q (w 0x244200ec8f71092 0x5e431186671782 0xae00e87188053 0x9da035c01d0e6d) (w 0x309a047c1b50372 0xd043c3409585fa 0x2aac5174099867e 0x172c58f85d2819b)) (q (w 0x4565bc884c821b 0xcec170802b0e6d 0x4f612e8cb68057 0x2e42109cafd0f59) (w 0x1d644ae81770266 0x1f2c5ba88190f0a 0x7439b83370bfe 0xb6432687190c1a)))) (q (q (q (w 0x9244b082e105be 0x211c400825d0f4e 0x7242818b750f0a 0x23dc1a787ad0f96) (w 0xb8406242138426 0x1f2c5ba87190eb6 0x32f4400825d0eb2 0x2b845c340c58f5a)) (q (w 0x4bc0e0820913b6 0x2e040bb8249048e 0x2334421884d09d6 0x199c2ed85d90c46) (w 0x31400e87370c6e 0x212c4248b7516e2 0x200412e87590426 0xa4a062c7ad197a))) (q (q (w 0x31442a40cb8196 0x1d643ad8380818b 0x170a109c7cb16ea 0x23943768509082a) (w 0x31213bc65d029e 0x2762062c8f706ae 0x23144fa41f383e6 0x16ec5ba8801129e)) (q (w 0x314135884e850b 0xd8c015836484d7 0x213a015c7cb16ea 0x12e2149c0c504ea) (w 0x167a15bc3251436 0x9e42738a871712 0xb0c284884d1086 0x53c45685d90bb6)))))) (q (q (q (q (q (w 0x212c1b081c90cce 0x14dc2978539129e 0x2dc442487cb16ea 0x1464062884f10aa) (w 0x19ec329433f9002 0x14240588281037e 0xd060e482c3058e 0x16142ec884d0f76)) (q (w 0x2e2220ac8ad029e 0x14b427589ef150e 0x1e1c1198b0e885b 0xd04284829909ce) (w 0x210c216884b0392 0x14642c288490bb6 0x176442688ad029e 0xc345ba89f50cce))) (q (q (w 0xd1439b880110aa 0xc6c5b1884c8467 0x2ab42ed85d91086 0x253c17085cf0e32) (w 0x200419f823305ae 0x21545b888490f96 0xc9c47b80c5109e 0x170c2d283408467)) (q (w 0xcfe46086091382 0x2112119ccbd0465 0x253c2e7846f161a 0x25a216c85516ea) (w 0x1cda119c8f70466 0x214c04c8345050a 0x23dc425896d0a5e 0x146442a80c5109e)))) (q (q (q (w 0x19aa04cc2330b46 0x20044a78361067e 0x161418687cb16ea 0x214c47b885516e2) (w 0xc9c28c8cbd068b 0xf7c2b440998132 0x1e1c1c28237130a 0x26429b85350b5a)) (q (w 0x3144278849109a 0x2de411982bb16e2 0x26647b83570f5a 0x27d42d284150ccd) (w 0xc343e58b75050a 0x146447b885516e2 0x1aa119c06b1002 0x1ae28c8855050a))) (q (q (w 0x213442584eb161d 0x161433585d9067e 0x12c05a813a850b 0x19840ba8179058a) (w 0x17c42e186f711da 0x27d451586190bb6 0x4ee1b08a29194e 0x12c00d85a50df9)) (q (w 0x5e416282c70b86 0x188c0a788c102ea 0x1d6c09d86670cd6 0x2dd440c8785108e) (w 0x2dc42c2830d0f96 0x214c28c88f710aa 0x4ee3ac894f1002 0x21341b082150509))))) (q (q (q (q (w 0xa1c3c385d90be2 0x4ec03585a30466 0x2dc418687cb16ea 0x23dc062884f10aa) (w 0x253c40088530a32 0x23dc65e809700d7 0x9dc37983408277 0xd1419c83350be2)) (q (w 0x17641ab87ad0392 0x212c1a78801129e 0x214c09d81e70a5e 0xc343e58785108e) (w 0x213c42a8b710b0a 0x4ee28c88f7018a 0x19443388a2b06c9 0x2c41a082810d92))) (q (q (w 0x79e0e482c70586 0x2c3c33384e71645 0xcd43c38361042a 0x6fa119cb750532) (w 0x199c28483651836 0x79c32e814f11ca 0x2dd43c288470466 0x79e2a181c9061a)) (q (w 0x1bec119c3c1149d 0x173c2168aad0e6e 0x31442788f71092 0x176c36388431232) (w 0x72408984e70a12 0xb5c170871906ba 0x4ec29b896d03ce 0x2dc42c288550a32)))) (q (q (q (w 0x23dc3e580c5109e 0x15a41f5823e83cf 0x1e1c1c282150aca 0x8fe42485af0b5a) (w 0x8fc0f3834f1001 0x14dc04c88f716e2 0x31409d884f0a6a 0x23dc04b885516fe)) (q (w 0x155425983248277 0x9142ed82091086 0x13b428486c90c1e 0xa1c5478adf09ce) (w 0xd5c3d681c91742 0x2dc43e5852b12da 0x26428c88f710aa 0x213c09d857b04aa))) (q (q (w 0x9d40354099818a 0x4ec10080c5109e 0x1ae47b80970132 0x2dc442584eb14fd) (w 0x2df408a826b00d6 0x6d40158667119a 0x1eb412a88550f96 0xae149880104d6)) (q (w 0x3140158ba1109d 0x1c6417082128057 0x200400ec01d105a 0x138c2688737069e) (w 0x2dd435a858307fa 0x23dc062884f10aa 0x1f2c0e4802b00d6 0x72400e87ca8133))))))) (q (q (q (q (q (q (w 0x2a642c1401d8f96 0xb5c4a785cd0b5a 0x200400e873713ea 0x21545b8884916ea) (w 0xac03580c5109e 0x211465e80990ce2 0x16ac4678b7e803b 0x21545b8801d1096)) (q (w 0xac03580c5109e 0x741ab87ac803b 0x11d433f401d91ee 0xa9c4cb402b88e2) (w 0x4240f880170456 0x5e408583650156 0x1ae4b783fa802f 0xd8200bc01706c1))) (q (q (w 0x62443840999166 0x1fe417187e0818b 0x1da42b98682822b 0x3144402413b8fb6) (w 0x7c611d856c83cf 0x106a109c25d0489 0x8ee22e845f086a 0x267211fc4db14a5)) (q (w 0xd8a122c9090626 0x91418883191772 0x2045c842458116 0x9de12e824484d7) (w 0x326a142c3df1519 0xfc0944293897a 0x2cb456286b4854f 0x151215dc08b04ba)))) (q (q (q (w 0x1e6c0458ac50d22 0xc462b98883104e 0xcfe17081850f55 0x3741a0c2e1058d) (w 0x10560cb80a6868b 0x10b607788570d05 0x120e25c88b90975 0x260224ccaf71081)) (q (w 0xff40af44db9156 0xe340c3882e82bf 0x1d740c281e68a8b 0x2fc20f3c8c30e3a) (w 0x2f941b1456987be 0x199c2ba856d901e 0x15ee31486230db6 0x1866450825d1029))) (q (q (w 0x19ee5ed896b16a5 0x1db216ac3b305a9 0x1a9e3fd8747186e 0x224a357cb2d0fc9) (w 0xc22379c7f10bba 0x16b445a8b8f092a 0x6ce0d981b91672 0x1172184c3a51405)) (q (w 0x6921d2c47901c6 0x30044204719818e 0xbe455682a68e6f 0x1d6623b88d6854f) (w 0x23ca3b7cb450251 0x22c562478595ba 0x1eae29b85828f0f 0xda23d6c4ff1911))))) (q (q (q (q (w 0x318a3ddc2710602 0x62443b47cb869e 0x1f2c40a8b111003 0x20bc2ec8764905f) (w 0x1fda421c7cb105f 0x8545874845869e 0x65e0cb87ba908f 0x327207ec00901f9)) (q (w 0x25c426d47bb86f2 0x21265b68a9089b7 0x12820f9c4f503e5 0xdec02244a1830e) (w 0x212e0c88aba808b 0x225a331cb6d0cc5 0x62415d484d8336 0xd7e1af85a88577))) (q (q (w 0x1eea00cc5bb0031 0x103402245a986fa 0xa9e07b82a6808b 0x188c521869d0039) (w 0xd8c4ac866708de 0x1f40368bb28f77 0x24640bb815909c6 0x19a433786230c3e)) (q (w 0x6040bb406d8cce 0xe8c1ed867c8303 0x56427084e3087e 0x188c30f86a902ae) (w 0x6ac51581810c4a 0x964036836105b2 0xe43dd825504ae 0xd5c030886f09a2)))) (q (q (q (w 0x1c84411887d0f26 0x51439f833b17ee 0x13b2036c12f0fae 0x109455f846d072e) (w 0x1a740ba801d01ae 0x55e4218c591786 0x20e20acc4931485 0x1b444d4181871a)) (q (w 0x210c62c8bc3101a 0x318c0a481470026 0x25cc22f406d8bca 0x2f0c27685a10822) (w 0x4c0ab8627127a 0x4bc6318149028e 0xf6e3ef80ef0bca 0x10fe62c806d0bb2))) (q (q (w 0x18644b481b31631 0x140c1ab806104ba 0x318c62c8255087e 0x2f0c03685d9102a) (w 0x151c5d88908887f 0x29f22a3c5d90af6 0x149c1b983a1074e 0x2bec015887686e7)) (q (w 0x74416482810172 0x15e42bd854707b2 0x140c5fd889506e6 0x127c1868bc30b0a) (w 0x51c0098015025e 0x24f4304882b0292 0x16ec31486db0c4e 0x194c30382d701de)))))) (q (q (q (q (q (w 0x1b3431e86330d2a 0xd8c19b83330c5e 0x179463181450e8e 0xd9416f879f110e) (w 0x176440a86230cce 0xe8662c83da86e7 0x138450a839f099d 0xdcc237894110ee)) (q (w 0xccc16f86070742 0x10fc1b18365066e 0x210c0ac801d01de 0x5143a3882b102a) (w 0x1aa433388870f3e 0x17643ef81570c46 0x51c0098c5900da 0x17940978c630292))) (q (q (w 0x2b408443379786 0x194c521828108de 0x7a421f8633003a 0xb141b2822b0666) (w 0xb845b2834501ba 0x2f0c2c283370e52 0x1d1c40a830d1086 0x1854443879f028a)) (q (w 0x188c33386270c12 0x1b42ec87df02ae 0x5240a3801318b2 0x2b62f2812f18c6) (w 0x290c2ce846f1375 0x9740e84337884a 0x117c23d850503e6 0xa0421e80b915f6)))) (q (q (q (w 0x18bc32986e50c7a 0x2d5c5df81e90c66 0xccc19b801d01de 0xb8c1b283610456) (w 0x24f433380ad114e 0x189c31188c10c12 0x1f7c3cf888702ae 0x1b42ec88150e8e)) (q (w 0x210c5e1858518b2 0x540a2812f061a 0x318c0a481470026 0x1154645406d8bca) (w 0x55e3e5806c815b 0x7a622d8beb0b89 0x8ae18082fb0015 0x24ca199cbd30fad))) (q (q (w 0x168c45383271916 0x16e40dc8220866f 0x12dc25d844d00d2 0xb8c19b832506ae) (w 0x2f0c2ce834f102a 0xccc2f28c631086 0x2bea110c8a718b2 0x2f8a19bc4551916)) (q (w 0x2d5c53585c50036 0xd3c40a401b8096 0x2b400d82e306e7 0x1984376869d0d06) (w 0xcdc351894311da 0x161445382210822 0x318c18688431786 0x3164199815708aa))))) (q (q (q (q (w 0xef4454401b9056 0x8865d88b9a815b 0xf2a19bcbb111e9 0x17940ab84bb00d2) (w 0x18645d8891080d3 0xc9419381f1136e 0x13b42d6838500d2 0x16842ce89e9096e)) (q (w 0x3bc0ab85e51086 0x6c4448c590666 0x20541ab80611786 0x27da034cc63069e) (w 0x25cc12a86191532 0x2104045842d1222 0x18440a888901de 0x7c6631834f06ae))) (q (q (w 0x2ce454c8693056d 0x88444482550c32 0x7c419383250412 0x18403484110842) (w 0x2f0c00d8357069e 0x55c2f28c631086 0x6e62c833301de 0x30d44888caf1735)) (q (w 0x3bc0ab8c631086 0x6c2ec8c590666 0x27dc0d9899280d3 0x11ec2924157966e) (w 0x17c40f486d10b86 0xd845ab8a6b109a 0x140c0ab889905c6 0x3bc631830d1786)))) (q (q (q (w 0x1764406887d0666 0x24f430488c1112a 0x55e31186670c4e 0x168420881810859) (w 0x5e40ab84ed1116 0xccc07788431786 0x95c12c825518b2 0x1764406806904ba)) (q (w 0x6c2ec8c350036 0x318c04b8c63069e 0x26f433a886e8037 0x11bc4658aa11132) (w 0x12dc25e844d13e2 0x210c3e5806d13d2 0x2afc27686390666 0x1794212859d0b46))) (q (q (w 0x2f0c62c801b003a 0x26f433a887680d3 0x11bc4658aa1114e 0x12dc25e844d13e2) (w 0xccc421806d13d2 0x168c55f84ed0c72 0x742f284250b3a 0x17645e18c590036)) (q (w 0x2c44631834f00d2 0x1a623b86748037 0x5e2036c15b01a9 0x26b43a740d5881e) (w 0x60612b81f282af 0xd840d9c91b17a1 0x2b220f4c7530eba 0x56c09441f181de)))))))) (q (q (q (q (q (q (q (w 0x886174867482b7 0x141a15bc38d0cf5 0x282a1d0c8ad0e1a 0x32643f543db88f2) (w 0x10f62b78450881f 0x2e4c2c08c2f0af9 0x1f3221fcaef0ac6 0x5ba282c71b01ba)) (q (w 0x1660a8814d00b2 0x26ba0a6c2670e1d 0x176c28245278c1e 0x10a414785a08a8f) (w 0x18ce62f87288af7 0x204a31ec29b0df9 0x2a455a43838706 0x55e0ab876a8ca7))) (q (q (w 0x227a08ac1150f85 0x19a63ec880f05c6 0xe02349c0f50f15 0x22c41d46e581ba) (w 0xcec3fd470f8ece 0x2632197c32f0e62 0x1c8658181c915fe 0x167202cc05902d1)) (q (w 0x116239fc42b051e 0x10bc25d478b871a 0x1eb42ac442f8972 0x1acc4ba47938aa2) (w 0x24e422f47ad87f2 0x1aa427147bb8592 0x203662d883a8f9b 0x20e63ea80ef0ec5)))) (q (q (q (w 0x1bfa421c0e31649 0xdec59c840d159a 0x79c270484d8a6a 0x104422c89430d52) (w 0x2c2c47b859d0e1a 0x11bc24b848f0556 0x2542e585cd0886 0x14d4631884d0b5e)) (q (w 0x1362221c4bd181a 0x288445584490f6e 0x1ede0de85af0b96 0x1bfc0dd869b173d) (w 0x1edc2e684db03fe 0x1ede606892918c6 0x1ee622488ab0f71 0x327a280c7b70a02))) (q (q (w 0x28842d684d907da 0x30342808b6d0b96 0x325437f45019252 0x30342d685af070a) (w 0x140429b84fd18c6 0xbd4126835a8f6f 0x32545438b6306ce 0xd6e4948c630df6)) (q (w 0x308a1b3c2ab17c1 0x137c1fa808d060a 0xd9c2c046fb89c6 0x1b1c34786fb07fa) (w 0xe841de85070d52 0x159400e84830e1a 0x1c1c3158469018e 0x139c16682ab0596))))) (q (q (q (q (w 0xe1421086df0b3a 0x146425e85cf06b6 0x14ac3798a210a6e 0x24a428084fd1616) (w 0x110c6068c630f6e 0x1bcc38686d48557 0x27a420888f70597 0x93410f82f700ca)) (q (w 0x2e7c5438b6309ce 0x112426d869b070a 0x13f429582ab08de 0x24a463185010a32) (w 0x137a126c443181a 0x271a155c4e1189e 0x177464342cd884a 0x277427081910e52))) (q (q (w 0x1ffa1adc8f702fa 0xedc2e743678556 0x63c63083668887 0xcc21b3c47913ba) (w 0x250c22e84db81be 0x13641b384fd8d52 0xde412684bd08f2 0xeb447b870d06f6)) (q (w 0x16bc37f85311252 0x320429d8c0d0886 0x8ec208865286cf 0x1406606858508be) (w 0x19f428083d514b1 0xd9c58545018d2e 0x122621a848886cf 0x30b40d783c70aad)))) (q (q (q (w 0x4ac05380f70472 0x139c565819100ee 0x28421bec37d0a0e 0x5e422e84dd15ee) (w 0x24641ad812b01ae 0x1b1c476868f0d42 0xcc45f4837d0d92 0x1bfc47b8c631252)) (q (w 0x18426c8b0b06a2 0xdec1bc84bd06b2 0x14ec1dc83b70a32 0x23dc1d9870d0de6) (w 0x16bc2988929075a 0xd6e1b38443181a 0x2dc14d87ed0c01 0xb2422f819d0632))) (q (q (w 0x1984350824b02f6 0x1b1c0f7860f11da 0x182c2858b350d92 0xcc407781c917d2) (w 0x21041ea8376816f 0xa042ee88871142 0x8ec34a86990cae 0x2d5c164829b0172)) (q (w 0x117421a86c90cc2 0x3bc36386a108be 0xb6413d82c48173 0x210440a85010356) (w 0x24a424f85dd1142 0x117c22e84350512 0x292c2028b0a8477 0x1fec3fa87e512ee)))))) (q (q (q (q (q (w 0x24a424f8c3d0476 0x117c22e8435073a 0x221c2ee87ec8477 0x1a3c0e3823a84f7) (w 0x1b1c05c86d70cc2 0x6fc28383a10d92 0x210405cc5010d7a 0x30342c2879f1142)) (q (w 0x9ec494849f187a 0x117421a86f3073a 0xa24077870d08be 0x1fd405c87e48477) (w 0x10d411d85dd0eee 0x161422f8bbd08ba 0x24a424f8c3d181a 0x1c34379839d04f6))) (q (q (w 0x2e647b828901de 0x2ad42d080c30179 0x141c2738793095a 0xd4c05c869f11ca) (w 0xa2419880b700c2 0x1bfc111836706b6 0x23dc38684430b5e 0xee429d83ad0de6)) (q (w 0x161428c83b70a62 0x318c494824d181a 0x13ac28386f2816f 0x2fb205ccc6309ce) (w 0x2f6640840f031e 0x8ee40784050ffd 0x1c3447b848f125d 0x24a460683871192)))) (q (q (q (w 0xf1c54d435b98c6 0xdde05b85d286cf 0x2c2c47b8c691085 0xddc24b848f1902) (w 0x2dc1ad824d097a 0x13f447b43779812 0x125c24782ab1902 0x2c2c2e9835108de)) (q (w 0x2dc1ad824d097a 0x2de1bb82891812 0x2714286870d11ed 0x1a9a155c6f30382) (w 0x30fc59686b511da 0x30245858bd517d2 0x124c23443778bba 0x3bc64088f7084a))) (q (q (w 0xcbc4928bf701ae 0xcc46508815026a 0x1841ac83530512 0x10144948c0d06ee) (w 0x1d1c6048b0b17aa 0x17744448a210bba 0x93405b8929097a 0x147c12d87b286ef)) (q (w 0x4bc5a688f684b7 0x2d440bb868301ae 0xd4c03082891886 0x1fbc4948c0d06a2) (w 0x2c2c59686b511da 0x5e21bec3311812 0x4c45c88603010e 0x9ac0bb41338266))))) (q (q (q (q (w 0x6ac2ff8133124a 0x1841ac828905b2 0xaec1b0826104be 0xdf43f0832f06c6) (w 0x1f8c3bb840504f6 0x1ad447686710e62 0xcc46048b0b165a 0xcc212fcbd50267)) (q (w 0x2884398825f0306 0x12f458583770fde 0x97e05b8929049a 0x112422689ef1399) (w 0x318c60684d90842 0x22244948a21049a 0x9fc024824a84d7 0x38418a8317061e))) (q (q (w 0x96c11182c70586 0x18464087a10392 0xbf418283030512 0xcb440a835106a6) (w 0x19c430786210cc2 0x20ac13d8b2d0d6a 0x3202024c2d70bba 0x62c40a825b860a)) (q (w 0x1bcc6048049031a 0x9ac1e083ed14ee 0x28843a38b0b04be 0x318c49484bd181a) (w 0x1774444824d17aa 0x32040c383308093 0x1aac40a418b860a 0x32020c5cb0b0316)))) (q (q (q (w 0xa2406c818d85f2 0x2040438b910c06 0x17fc1988177124a 0xca419582610356) (w 0x9ec1b083650626 0xb5c2ee879f1056 0x1ad44768671080a 0x326c19840d9965a)) (q (w 0xc1414480611902 0x36440a835106a6 0x2c2c2ee8bd50316 0x12405b824d097a) (w 0x24bc47b40499812 0x2de49483870e1a 0x6240c3825b0fc1 0x2c2c198837d01b3))) (q (q (w 0x2d1c46d89dc8357 0x2b3c06a425b91ee 0x127c5168c09124e 0x123c6068929084a) (w 0x96c21289c701ae 0x9345ea84bd181a 0x2c2c12f833101b2 0x1243f78a2109aa)) (q (w 0x249212dcc811252 0x20404380a90c36 0x30243bc80d7080a 0x10941b389c7145a) (w 0x318c25e8c0d091e 0x1ddc1268bd5093e 0x97c19880d90fc6 0x288426a81531616))))))) (q (q (q (q (q (q (w 0x9ae49480490fde 0x185c4f5804b002d 0x277435a867111da 0x9ac47b8b47190e) (w 0x1ddc13d8c8104b6 0xcc406c82d70fc6 0x97c0d587e11616 0x12425e824d17aa)) (q (w 0x98405a860084b7 0xd841b282c5066a 0x23b40ba86710cc2 0x23dc07786af0d6a) (w 0x9ec606858504d6 0x36416b87fb0eee 0x6ac3f08b0b0662 0x12425e824d17aa))) (q (q (w 0x1bfc11182f90512 0x97c12d82ff060e 0x23dc06b82cc8357 0x1aba135c68302f2) (w 0x6ac13586230d52 0x135412d82f90512 0x2f5449484bd181a 0xcc406c87ef049a)) (q (w 0x4cc0248b0b04be 0x2c2c12f833101b2 0x1241268bd5097a 0x21342d785ca8093) (w 0x1fd2099cc0d0a6a 0x6ec37f41ab880a 0x2fb2126c1bd036e 0x3bc4f380d90312)))) (q (q (q (w 0x96e18282f90512 0x97e40a8c61187d 0x17743f08c610e61 0x2c2c0c1818904be) (w 0x9ae4bd84e484bf 0xfcc03d80750295 0x96c12f826b07fa 0x159c6068c3b1616)) (q (w 0x4bc25a841114d2 0x318c1e080490972 0x23dc23783311252 0x1d61268aad0926) (w 0x2f543f3840504d5 0x86c6048b6306a6 0x12d420888f71656 0x2d0c49483c10092))) (q (q (w 0x1ee37f8c63181a 0xb2c28c8267040d 0x2a2c3428677037e 0x1c343c5869f1242) (w 0x24a424f8c3d1812 0x161401e81d50de6 0x12d42088307079e 0x2d0c49480490782)) (q (w 0x1eaa0eacc63181a 0x10145ea821b84d2 0x6b40ea83fd1812 0x1bfc58588f700f6) (w 0x24a463183c114d2 0x158c26b407b8092 0x24845f48af683ab 0x30243c584050d3e))))) (q (q (q (q (w 0x87c12dc9fb0de6 0x318c1e088f7000e 0x96a10fc0611252 0x2f5410f81ad00ca) (w 0x29a447b8c0d03aa 0xf0425a84110972 0x184494804918c6 0x87e4e982ca83ab)) (q (w 0xfa4551855518c5 0x1bfc25c807b03aa 0x124c237804900ea 0x93455683c11616) (w 0x2a1a03ac92918c6 0x24a428c853d0172 0x1a7c47285cd18c6 0x6d4379870d0f16))) (q (q (w 0x12d42088c0d0b5e 0x24a40248c630782 0x29442ca407b9812 0x125c03d84eb0b36) (w 0xbfc25a8c0d0b5e 0x11bc24988f700ea 0x318c1268aad0782 0x44a03ac9290092)) (q (w 0x153203dc5af14a2 0x1b420dac07508aa 0x2f3401b81ed0c22 0xb5c05e847d0216) (w 0x71c0e685cd012a 0x1aa405c850d0a32 0x1a7c4a1861711ca 0x16ec07183a50d46)))) (q (q (q (w 0x16bc640846f04f6 0x2a0c38686f31812 0x6d4585807508aa 0x318c03d84e7049a) (w 0x104410f4037981a 0xdc1448a5705ea 0x16bc237807b09ce 0x318c0dc81b51506)) (q (w 0xde22a824d181a 0x25609784f30661 0x10845858c81096e 0x115424d8a5d0e1a) (w 0x1244948c6300ea 0x151419840e3981a 0x2c2c6048c8108de 0x38c59e86f300ea))) (q (q (w 0xcc2085cc0d18c6 0x320420281b58dba 0xedc1ad8b0b1812 0x1bfa03ac0e300ea) (w 0x2f5410d858304ca 0xec4085806100ea 0xde01b80e3076e 0x23dc64883c11541)) (q (w 0x24a40248c0d006e 0x168201bc24d18c6 0x12dc55480c10352 0x109451683c708d2) (w 0x177406c40759922 0xcc434e818b1616 0x23dc2e982d10512 0x3034631803700ea)))))) (q (q (q (q (q (w 0x24a402484b7025e 0xff41fa869111da 0xdc05b83bd0776 0xf1c0d480230062) (w 0x16b412683c1070a 0x302460684eb0b3a 0x1b0a011c92918c6 0x2e43638b0b0d1e)) (q (w 0x2f5401180d98a32 0xef403a88f7109a 0x2dc37980491812 0xe142d7803709d6) (w 0xf04606859d0b5a 0x8e126892918c6 0x12403a80d911ed 0x2dc3798c09077a))) (q (q (w 0x318c606803709d6 0x98c37f40d99252 0x1846408253060e 0x1d447b81c9074a) (w 0x1244948c63006e 0x3202071cb0b181a 0x38c14482f9036a 0x24f44e082ab0a1a)) (q (w 0x2c2c20286c30d16 0xef403a88f710ba 0x2dc37980491812 0xf042d683850b5e) (w 0x174c126892918c6 0xa22085c037181a 0x5ec07780df031a 0xaac01a807d0662)))) (q (q (q (w 0x1a4434588ed1382 0xff41da83a907ea 0x1d447b85d30216 0x12dc0978c09077a) (w 0xe1401b80b70092 0x318c1e08c0d0b5a 0x4aa01ac24d1252 0xd201fc03f00da)) (q (w 0x6a42a784e701b2 0x30342ce84eb078e 0x8e011892918c6 0xe14011884d17a9) (w 0x9342ce85ad0b5e 0x30344948c630782 0x320405e83da8047 0x164c38385ce806b))) (q (q (w 0x8e01b8c0d0046 0x2c2c036c13318d1 0x30241de803707ea 0x30241de8034817b) (w 0xbe401f40359616 0xd201fc2a701ee 0x1d447b8b0b00da 0x30246068049006e)) (q (w 0xd61a8892918c6 0x23dc386853106b5 0x24a4631803700ea 0xd4036cc0d0092) (w 0xe142d781a7007e 0x1b7c2cc85a1156a 0x303401b824d0046 0x12dc63183c70782))))) (q (q (q (q (w 0x2c2a011c9290092 0x1d447b8c8109e6 0x13ac05b8331025e 0x12425b802314f2) (w 0x303401b892918c6 0xd417c876e806b 0xe1405d80c1006e 0x8c063859d0b5a)) (q (w 0xf046068049096e 0xfe126892918c6 0x1f40e080e3024d 0x1a740bd850d02fa) (w 0x1a2c476893d1382 0x30409780bd0d22 0x16bc2a784e70176 0x29e427580b70de6))) (q (q (w 0x31c2ce85ad070a 0xa24077824d0782 0x12dc0118331007e 0x318c01b807511ee) (w 0xd460680491252 0x24f426d845e8047 0x1d447b80bd0d16 0x1b42088049006e)) (q (w 0x30340118421070a 0x24a4631824d0782 0x14645d140359902 0x2e942e980bf0de6) (w 0xcc201fc03705f2 0xfc14480bb81de 0x24f44e0845f01ae 0x1b401a80bd0d16)))) (q (q (q (w 0x8c2088421070a 0xdc03a88f7049a 0x318c1e08c0d0092 0x25425c40239252) (w 0x1cc42ee8746806b 0x23dc0118034807f 0x24a4631803700ea 0x32045858c0d0092)) (q (w 0x145c0ef81a4806b 0x27ec48a89a9154a 0x1b627588c90a56 0x25625c8a69016e) (w 0xdc01a83870046 0x3034024892918c6 0xdc1c38094806b 0x3034024892918c6))) (q (q (w 0xabc2cd40958046 0xc409486ff0b5e 0x69462e81d7004e 0x27ec03689a90aba) (w 0x318c60684eb1876 0x12e401a8037049a 0x124011892914d2 0x3174309856e8063)) (q (w 0x3bc4b3406d846a 0x174205bc33117d2 0x303437f853d0b5e 0x56c09540bd806e) (w 0x52c0a6896701ae 0xfc405e803d0662 0x31741bc83e9150e 0x15442ae823500da))))))))) (q (q (q (q (q (q (q (q (w 0xdc03a88f7049a 0x25401a8c0d18c6 0x104425c812f14d2 0x24a40248023096a) (w 0xdc2e7403d8062 0x12401184b50b22 0x182036cc0d1252 0x31741448211016e)) (q (w 0x93401e806d05f2 0x318c01b807511ee 0x4bc04a8035181a 0x8c25a84110972) (w 0x292a01ec9290092 0x2f61fa83d306da 0x23dc35080bb08bd 0x254631803700ea))) (q (q (w 0x12401184b50822 0xbe41448929181a 0x14642e540bb806a 0x1b405d86c70172) (w 0x12d42c88095006e 0x303449480490046 0x8c631803d0ab2 0x8c4948a6918da)) (q (w 0x305c606403d8092 0x318a05cc035006e 0x12e401e80650ab2 0x2ee49480230092) (w 0x2dc0308b9f04a5 0x1b417c828903ca 0x93405c800f0176 0x318c01b807511ee)))) (q (q (q (w 0x4bc04a8035181a 0x1c01884b50822 0x12e401e805f00ca 0xc601189290092) (w 0xc42ac859113bd 0x12e425a803d00ca 0x1244948c63006e 0x1e4a011c023181a)) (q (w 0x1ce441c403180f6 0x29ec22d845915f6 0x17a4432403588b2 0x132201bc0230ff2) (w 0xf627084e50806 0x23da024c3a30459 0x19623784771486 0x1b629587b91561))) (q (q (w 0x146c57b88eb0af1 0x4ac15a8124812b 0x2e64068a18816f 0x24f422f84a902f5) (w 0x2ee348868b11da 0xa3205fcb8b06c9 0x2456d40d9937e 0x38e2c286ba81bf)) (q (w 0x11a2085c4eb14f1 0x2512094c41f091a 0x13ac1c88b3d1526 0x52e543843e8267) (w 0x13820a6c4250e99 0x23b4354817908ae 0x12f41fd869112c6 0x104425d84b7077a))))) (q (q (q (q (w 0x1544478855882b7 0x297459e83848317 0x224c19d873c831b 0x73623b8458836b) (w 0x5a062c0c50ecd 0xbcc60541d580fe 0x1c6c2ed872883af 0x7966328a2c83bf)) (q (w 0x7b61dc82050a81 0x1ad433885f106c1 0x8462708675040b 0x86e29b87710ba5) (w 0xdec245841f1469 0x8b61ab87f6843f 0x37411e82e9141d 0x94e14c8a52846b))) (q (q (w 0x229212dcbff1149 0x19d4378825f8be2 0x63c178848704b6 0x96e42288110e4a) (w 0x242a131c3550045 0x1f6c3b480dd03aa 0x220c413879b04c6 0x2114408818f0f7a)) (q (w 0xb841aa87da83ab 0x8c422881103aa 0x1ad433888ed0c2e 0x2114408818f09c2) (w 0xd14121836483ab 0x1f6c3b482e11216 0x19c4476866106aa 0x2114408818f0f7a)))) (q (q (q (w 0xe0441e42438046 0x14ac06e888f0392 0x1f6c086876905c2 0x20443de83550436) (w 0x2272086c725108a 0x138c1fe810d1732 0x75423782430d6a 0x2044392818f0046)) (q (w 0x43612d88a3108a 0x30120eac3550fed 0x2cdc2a588a5149e 0x7040e4888f15da) (w 0x1b943b44243897a 0x1da43118cb284cb 0x90c12a83650cce 0xb840c787bd04ca))) (q (q (w 0x20f445188451022 0x98c3ed80231786 0x1c9412d88a3021a 0x120424285ea8487) (w 0x291423e80bf07ba 0x63c4418827080a 0x204412e8bc30a86 0x246441e87bd108a)) (q (w 0x1b14336866f0db6 0x1f6c1708243113a 0x434011830d04c6 0x1ef424f825b1146) (w 0x21144088725031e 0xc4205fc8731752 0x101415d84bd09a2 0x21cc44188270f36)))))) (q (q (q (q (q (w 0x1ef4422881104ba 0x2824128410d907a 0x1e1c15d8691097a 0x30340a2883d0116) (w 0x1e6c5d4810d0e86 0x15cc4398883104e 0x1ef4422881104ba 0x47e0c8811e821b)) (q (w 0xb403b804514a5 0x102c05280a7070a 0xb60c888850072 0x72442880ef11e9) (w 0x6425d87db084e 0x21cc3de8009028e 0x8244478ba90ae6 0x90e5e184ef0ab2))) (q (q (w 0x4ac05b82310059 0x10bc22281911196 0x221425d84830972 0x1382016c0bf0072) (w 0x1aa42fc83610b7a 0x134419d87030cce 0x5dc3a186250c46 0x1adc016812f028a)) (q (w 0x15642a8855b0486 0x20442b9887318fa 0x1ef441e808b108a 0x2ea45e184ef150e) (w 0x3034452810d113a 0xe344c78850805b 0x4bc2598795070e 0x22c05f8573110a)))) (q (q (q (w 0x13bc543888f0f7a 0x43444e8ba91786 0x23e435b4231877a 0x28d2121c0bf110a) (w 0x232c1218393140a 0x90e35b80bf110a 0x56c5aa894d0f15 0x56e045838d08ee)) (q (w 0x11fc1ff85210a0d 0x19cc01e84e3037e 0x28ac50f860716ee 0x28a412b8259146e) (w 0x258c33887870d52 0x209c3cd83fb0d22 0x20442b988731106 0x22c5e18543108a))) (q (q (w 0x109c121425b8f7a 0xfec359825a8487 0x232c1218467070e 0xf1c118815b10a2) (w 0x2214452802d077a 0x22c05f857310e6 0x2a1c44787bd107a 0x22745d48bc309de)) (q (w 0x11dc22e402d821a 0xf1c63e415b871a 0x3e407a86b70463 0x24f4606815b10a2) (w 0xb406b8bdb0c4e 0x21cc05f888f09de 0x20f45e18ba90ae6 0x7cc2e1402d8f7a))))) (q (q (q (q (w 0xd9412f829d04ae 0x1e6c17189f306c2 0xb4281808b021a 0x287c33386271182) (w 0x1ef45ed86230d52 0x20442b9883d10e6 0x320c35b4243908a 0x1f6c07b80f301f6)) (q (w 0x3ce05f80d70486 0x3ee12181d50fb5 0x8461718bff0421 0x1adc1c2821d16c5) (w 0x260c213841d0722 0x844237846908d6 0x21cc44288a5181a 0x20445d48bc30ae6))) (q (q (w 0x1f6c0778851108a 0x43444e80f303aa 0x10ba016c02d01f6 0x1aa40978963153e) (w 0x214423b84e51402 0x15cc439841d0846 0x221454c83fd1752 0x2274016883d0116)) (q (w 0xfda079c7bd021a 0x12dc1de84bd14be 0x13443e640fb8976 0x5140bb87430c46) (w 0x303407980fb025e 0xff441e808b114a 0x15cc43987bd005a 0x31bc25a402d9752)))) (q (q (q (w 0x1e4431183bd0d52 0x3ce07d812f02ee 0x209c26884cb0bd5 0x127c5e185431106) (w 0x1241b140fb9752 0x3ec270833b13ea 0x188c30f86670d52 0x5140bb87430c4a)) (q (w 0x220c413879b025e 0x2114408857310e6 0x8c452830d1752 0x28da024c02d1146) (w 0x258433e85d504a6 0x136419d8433089a 0x220c413879b0e86 0x211440885730f7a))) (q (q (w 0x221405f8aad114a 0x212c021823e81f7 0x211c07d81911442 0x2ac444784ef0392) (w 0x12425b89e9155a 0x22c07983ff0806 0x15cc43987bd110a 0x8c1aa87db1752)) (q (w 0xb445180bf1786 0x12641e810d113a 0x1aec2238c4b0709 0x22144288493083a) (w 0x11bc22340fb9146 0xe3449e888f15f6 0x3ec09d842d0c4e 0xd543ed8ba90ae6))))))) (q (q (q (q (q (q (w 0x228c05f8bc30046 0x1044086889d005a 0x1ef441e808b0092 0xe9c2df89d0805b) (w 0xb43b4404983ea 0x2fe17f82be805b 0x1672016c22d0059 0x2a0a07dc44d088a)) (q (w 0xb2086c4eb150e 0x314c38e413b963a 0x7d655f802c83ab 0x1d2108c34f1901) (w 0x84438a422d831a 0x7bc12441d583aa 0x189c30481c316ae 0xb20f7c6290c96))) (q (q (w 0x139c2c782118b42 0x23f45e1423f8822 0x90e00680090036 0x222a06fc0df0059) (w 0x66c4ca42538bb2 0x27ba0cfc19d033e 0xb212dca750b62 0x13ac03d425f92be)) (q (w 0x996212802c80f7 0xb2133c2870059 0x167401642698b36 0x9fe2cf802c84d7) (w 0xb2143c4eb0059 0x164c01642a791fa 0xabe2cb802c8557 0xb215ac5850861)))) (q (q (q (w 0x108401642cd883e 0xbc6215802c85a3 0xa5a179c4290059 0x16b401642978b0a) (w 0xa3e147802c85eb 0x13ba17cc9bf0059 0x276c01642fd8b0a 0xc1628e802c8607)) (q (w 0xb2187ca750059 0x232401643119472 0xcae382802c8653 0x2ac21a2c74b0059) (w 0x41c016435b8b0a 0xb3e167802c820f 0xb21bbca770059 0x1614344437d925e))) (q (q (w 0xe96396802c8743 0xb21d3c7c10059 0x2b1c01643a99492 0xec6560802c875b) (w 0xb2089c1130059 0x2a1401643b3951e 0xede2c28848876b 0xb21dcca830059)) (q (w 0x1c9c01643bb962e 0xf6e467802c87ab 0xb2207ca430059 0x2ad4016441f9396) (w 0xbde17b802c8843 0xb20b6c16d0059 0x2d340164423969e 0x10a64fd802c884b))))) (q (q (q (q (w 0x13e2215c5851819 0x30ac016442f8b0a 0x10ce53c802c8863 0xb2146c28d0059) (w 0x27c4016443f9922 0x1116480802c8887 0x111a224c5850cc5 0x2c8401644478b0a)) (q (w 0x120e2c285b488af 0xb2243c5851751 0x16145ec415982b2 0x126e31c802c8917) (w 0xb2254c6df0059 0x364016407580ea 0x196032802c81b3 0xb21b3c3670059))) (q (q (w 0x1cfc01644ad8af6 0xc6018802c8993 0x1b2099c1330059 0x42c016406d8b0a) (w 0x6360c6802c8217 0xb2265c9d70059 0x161406541298252 0x7960f2802c8197)) (q (w 0xb210fc21f0059 0x2e74016414d829a 0x3ee07d802c89b7 0xb2086c10d0059) (w 0x305c016422d845a 0x96e12d802c89bb 0x25e2016c07b0059 0x5440b5407b8322)))) (q (q (q (w 0x252c0bd415194da 0x15dc184857489d7 0x13be2028a0a8613 0x1272279c5d70fbd) (w 0xa2c3e2449d86f2 0x2f7423c89fe8517 0x8de11b834c89f3 0xc2a145c2a30515)) (q (w 0x2b6400b42a38566 0xbf446842b38f8a 0xc2e1db80e30a62 0x29a1a6c5a30b85) (w 0x3a137c26f00ee 0x1e3a1dbc2fb0602 0x27940bc44fd81f2 0x974582866c8a03))) (q (q (w 0x10e43c5451d96c2 0x147e4a184051832 0x7d421980c30849 0x2a8418240c3875a) (w 0x27a427683030fa6 0x2f8405043ad84ca 0x10ce3e984050fb2 0x1743e7828b16e6)) (q (w 0xe1c1d787c900c6 0xeb4207837d0eea 0xe1425e83bd0846 0xc0c25b82f913d2) (w 0x7d414783b104ca 0x1763e984ed0186 0x1d3c3ef88d91619 0x2cec25b872f025e)))))) (q (q (q (q (q (w 0x99423680d70516 0x30c1be87cf08de 0x295402e43ad8fa6 0x2a8420784430eea) (w 0x7d4147826513d2 0x66202ec7d30186 0x9c04f80a1072a 0x5dc06b807d08da)) (q (w 0x188c3a7828b02ea 0x56423784e10d52 0xed41f383ef081e 0x4bc0a2814909b2) (w 0x994145830500ba 0x12f43e980c30762 0x282a02ec7cf0656 0x1f243e783e50866))) (q (q (w 0x11bc1d488e9070a 0x5342078393004e 0xef40a48387076a 0x17421f84b7075a) (w 0xa2c0fa83b10186 0x2f6a013c2650fa6 0xd5c3e487a30522 0x1cbc237828b01ae)) (q (w 0x1f3c132874f1676 0x281c3ca405d881e 0xe1c3e483570f46 0xa2c3a7805d08da) (w 0x12dc097843f077a 0x1f3a02ec28904ca 0x143c2be87d909de 0xe1456887c90736)))) (q (q (q (w 0xeac237844b11d2 0x11b4265826b070e 0x1743ba80c1018e 0x10fc25b83bd00ce) (w 0x9c13287d30516 0x281c1ab87a280bb 0xa2c1c3854900cf 0x1d3c4928ad30f92)) (q (w 0x1a6c06c812f0512 0x1f3c20284bd04ca 0x11bc3e487d300ba 0x28f43ea40a18516) (w 0x1f7c2ec87d7031a 0x1f243e78405097a 0x1f4c02e837908de 0x1f64050848f0fba))) (q (q (w 0x12c53982b28143 0x35c388817502f2 0x5b42128aa11196 0x1dcc3e884b107c2) (w 0x23b433888ab0f8e 0x1f3c27086b50c2e 0x12f4237828b0fa6 0x286050874f00ba)) (q (w 0x364097806702ed 0x23b4144874f0142 0xa2c3e784e10d6a 0x19e02e84bd08de) (w 0x3043ba8a550511 0x99403384cb081e 0x20430289d48143 0xfec27083ff010e))))) (q (q (q (q (w 0x188c49086a907ea 0xd5c14440818c52 0x1f440408bdb0f46 0x12f414587c70ee6) (w 0x1f2406b838700ba 0x1c4405483bd06fa 0x9c0d4874f01ea 0x132c05082f9078e)) (q (w 0xccc3e78067081e 0x1762738a62804f 0x2872033c4370f15 0x23441840818d9e) (w 0x2865d58874811b 0x3064968a3301c5 0x36619789c31029 0x31e20ccc1b3174d))) (q (q (w 0x6ce0de81b70376 0x83a0ccc5f10331 0xc742a9428f8452 0x1e8412685d910fe) (w 0x13fc27d81b30936 0x6ce0dd81bd036e 0x229a0dbc77d0f1d 0xcbc3f041bb9916)) (q (w 0x64c0b340d981b2 0x1d440c3871282cf 0x9c45448058837b 0x318404f809d07ce) (w 0x5040a1805f00e6 0x6cc46581930366 0x3c138841480b3 0x5945eb83490696)))) (q (q (q (w 0x45c465807300b2 0x64c08181110232 0x6cc1a880070202 0x1c020810080b3) (w 0x6cc638407386a2 0x44615a828c8207 0x64c03981031709 0x1ce1a880070202)) (q (w 0x1cc0968071076d 0xd4400381010326 0x3a02cc1b300b2 0x3440878c61032e) (w 0xd44003810100b2 0x2cac49440718366 0xd0c15681630036 0x1661a8805900e2))) (q (q (w 0x1640a181411251 0x1c629b890e80b3 0x1ce0d98aa1098d 0x40e0ca82750815) (w 0x43e1bf84d50221 0x4465db8a87090d 0xe8208bc1b30295 0xe1208cc37f0782)) (q (w 0x6cc474412d8366 0x52e0d988ca8283 0x28120b1c1b311f1 0x6cc18741938366) (w 0x460d98010832b 0x2a007c1b3001d 0x6cc1ad400b8366 0xa460d98aa0849b)))))))) (q (q (q (q (q (w 0x2882156c1b31155 0x6cc55642b38366 0xc3e0d983a6856b 0x2aba197c1b315ad) (w 0x6cc54a435b8366 0xe560d983b8870b 0x10921cdc1b3138d 0x6cc59343a18366)) (q (w 0xea60d9862c874f 0x2a621d5c1b30885 0x6cc61643ad8366 0x68e0d981a2875f) (w 0x1b2115c1b30455 0x6cc0c6406d8366 0x8b60d9822c831b 0x43212dc1b304b5))) (q (q (w 0x6cc061410d8366 0x6ce2ec882a8187 0xdac1dacb53102d 0xede347875506da) (w 0x5a21dcc1891039 0x1f8a0b4c2b3027e 0xf9e41583570bba 0xed21fac5dd1055)) (q (w 0x1134116440b9242 0xc44543841f025a 0x176c415422d850e 0x105611683119036) (w 0x1054212c5d71055 0x1a7a20ac1b31046 0x20640778bbd0816 0xdac1f387a9082a)))) (q (q (q (w 0x1f8a205c75506da 0x14641a643f587ea 0x14341db86c6869b 0x1ea40e4836b06e2) (w 0xede205882107ce 0xdc61b8836b134d 0xee63fe83b90ea9 0xc8410884b30851)) (q (w 0x2062205c287063e 0x19ec21680d70742 0xdac20588170116 0x1d541dc836f06da) (w 0x10943d481b31046 0x102e41585db1036 0xb6416f822711c5 0x23bc1dc836506c6))) (q (q (w 0xdc436486710c1e 0x1dfc40f840b1042 0x1ff412e830d0006 0x1ea40d983b7104a) (w 0x732001c3f5069e 0xa0d9c36f06d6 0x30a001c3f506ae 0x15720e6c28706ae)) (q (w 0xd643d4436f8782 0x4bc3ca808b06e3 0x1d540c4836d06d6 0xc3e383510ffa) (w 0x19ec1b843b7903a 0x6241db83a101ae 0x1ff41b6836b0eaa 0x207400187c706a2))))) (q (q (q (q (w 0xed43d44371902e 0x6cc34f892107ce 0xdc440c836d06d6 0x1f1a0d9c81d0eaa) (w 0x6cc414800304c6 0x43608682ce8007 0xe21280030621 0x20b20d9c3ad0b01)) (q (w 0x4b2131c7171972 0x2a1c3d083118b66 0x174c17e8537108e 0x121c5fd80e30b9e) (w 0xdae2eb842b176e 0x23740c9852d0a29 0xdb651683971306 0x109c1c280f51899))) (q (q (w 0x175c6264371828e 0x24841c78a4a876b 0x242c31a86290d02 0x21dc20284850902) (w 0x17841e783b512d2 0x140c44384550bbe 0x122c2eb876d1082 0x268c2e1438f8006)) (q (w 0x31321dac8c10c12 0x22c1c7812d0a62 0xd5c07c851500c2 0x107446e876d0fbe) (w 0x28b41cb8aa71306 0x10ac243892b002a 0xe3e2eb846f1082 0x6e44c280cb0649)))) (q (q (w 0xfb421583550ade 0x78a065cbb70aaa 0x10ac0038357008a 0xd54022c52d0a2a) (w 0xfb409683910196 0x295454e8555083a 0xe3c10e8149078e 0x11bc5db842b090e)) (q (w 0x18464d887683c7 0x3234245876d06ae 0x12f43ef824d01ea 0x109c4ad8371070a) (w 0x21040f18147118e 0x11bc2eb842b090e 0x3c7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,128652659474566),(11,239478555724302879372056982676053456799775627191435274),(12,1035928528602734689),(13,1917106),(14,14362787926),(17,2039994),(19,986406528108871734),(20,549912921612689062071761653171611609776142),(21,123314123386405015691821122),(22,1121525515335147634),(24,9187537018878160076914),(25,19647258394225192691089440),(26,12618608874393092939858),(27,14631256184),(30,8276094665860160089353458796740640),(31,12483526684),(34,4888632708067723853962728854085747),(36,277330306792439746886575341625),(38,747805852612901954708832616486),(39,6494033124652764741768),(43,458071970269077539887304269856),(44,869281049879920779),(45,136353804386393),(46,108208048433061136637419590),(48,1425454),(50,66195551420748845068066905),(51,103366958025213128301256783),(52,36574286124867380379582496),(53,100953275899578734174461966),(54,9187564043225978699891),(56,9187564034427402395801),(57,75263565316830445381550226),(58,8670960626972531286130),(61,66196252496120982392701068),(64,1000369195234265582234898202696),(70,117657945448526),(71,1080969475833340078),(74,299615645461887276137289482254),(75,1531950),(76,19647258430245742634549270),(80,136354072559709),(81,8892267487368991449230),(85,708186330525489717430808944659),(86,12323339334091253866566),(89,3813882065134531181969828853543102339344777250),(91,7969808679346279465096),(92,4868347791147642144683789977378842),(93,101250895091998261088796686),(94,55497419007054343473973257905663180870),(95,75264635128894884081246356),(96,9187564043226314358899),(97,8338914727845095194738),(98,131948912058401),(100,981890284366077985),(101,72543703588128913563533427),(102,9187523510829668024489),(106,279803768244540444497489870862),(108,105565599793213),(111,1035946121862733938),(113,1121528812863561843),(121,542281209391555010140188172302),(125,121510330515570),(126,1035948325248360595),(129,1085480223091433608),(131,9187537021627811831922),(133,1058472916428152946),(134,616566986015761324875837718642),(135,8154429270511741804690),(136,132506319429747),(137,9187577556224219463794),(138,9150449853955188408377),(139,1085496717980836020),(140,8670960626972396986483),(143,544759209185919669107931947148),(148,968391028141899890),(150,14228750536),(153,8671010164368401842290),(157,1058472919313989746),(158,34154552728566677006180377),(160,119311240405195),(165,119311441690777),(166,986406525491798130),(167,3383607),(168,544759510679549847462585925770),(171,1116998272918429726),(172,9187464955233519591538),(173,103367622153040725921095702),(175,6973661979717821071441),(177,968386083359498375),(179,66498041229166870657138828),(180,66196068168295132548989075),(182,1049459124130234482),(185,299598114081900267279946555406),(191,85770228736025),(192,2271889873847502041422045460684834),(197,581900130225930512271197724686),(198,1058472920589369458),(201,7933050323380293140618),(202,9150643533480191475826),(203,106115489931417),(204,2535600817310625171477133848404000),(207,247723820377620494),(209,98967590600871),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,8855274878243026100282),(214,92918531571846),(215,95117554827398),(216,99515601338502),(217,132506990575792),(218,1035913683047817277),(219,864771402066083873),(221,136353804157017),(222,837753100084658209),(223,194621209395299),(226,2089335797133173826439968242941962),(229,11031603344631304355874),(230,71032915284528045936205938),(231,7261830577983853547571568783458310),(232,10847144907794660253702),(233,10847144912192706764806),(234,10200817688),(235,55315034689386229911437448),(236,747778653110495542407445430310),(238,129208119345182),(239,14630977560),(240,542278793642921171429886263318),(241,127008022356057),(242,9150602992287317287026),(243,12886147105),(244,475405548486222123813044486174),(246,136355549880457),(247,86743637538542289527496718),(248,103366957998188231465033759),(249,277330306866150144393750085666),(250,1017933926738837618),(251,75264524655623515695136942),(254,9187564043773251289260),(257,10552379826725038841878),(258,13023964330318157512736),(263,10994736881380184383498),(264,124258908258418),(265,11142342363015744405542),(267,1058448728246075526),(269,1121528812863619241),(271,1121522765482598514),(272,299616551934913580619228512281),(277,869296444452053127),(278,8892389116448727556210),(280,1058470171944378507),(281,8670960626971792859293),(282,36572035410387666330664985),(283,864795044787683505),(285,1080969470195408960),(286,10551785325185745502233),(287,97863179329587),(289,15705006227),(290,23878683279857277890461727),(294,9187564043225978830963),(295,72846304000435343800713398),(296,12322934001327489499150),(297,128658296512614),(301,9150643533480057020530),(303,1062978720179241074),(305,86446091993499562355712026),(306,120410953375858),(307,102816485367922),(308,134155586650226),(309,134154512908402),(311,8892267487368991449224),(315,34155069282443334821085215),(317,1523813),(319,1099002567986659442),(320,11289920815357093109778),(321,1121514518809747640),(322,923349534779752584),(323,129208120270962),(324,12483739702),(325,12214255649),(326,121510666362994),(327,10994750418568285085706),(328,136903762043084),(329,547203653097566359689537773593),(330,1080963972637270070),(331,837769598262722675),(337,9150449855604658192552),(338,931043344219167655751412547668),(339,842271545871089778),(341,134705409581170),(342,14832836817),(343,124808731189362),(344,10551893420373029634070),(345,121510733349021),(346,136903761952921),(347,255041945144283810672975011862),(348,121508719665298),(349,18777373921610477701906416211834716191),(357,69520097285064840721391698),(358,118211795902578),(359,75264524660127114651353202),(360,120410819158130),(361,1035945574924869696),(362,131957033410763),(376,120410684416114),(377,118211661160562),(378,136905641074802),(379,986406527370879090),(380,986406529451376754),(382,15436898419),(385,1017933926604423282),(386,1117016966630621298),(388,61146921975065661993044060364001869858),(389,5050901889928851510285560735817843),(391,74962256311735308865028210),(392,1121531011081502901),(401,1121528814205984849),(404,1058473471284658290),(405,124259646742642),(406,11806208973589243494429),(407,986406529988247702),(408,1523742),(409,15704965174),(411,37478434591168510331969558),(414,2515266397298923014271456770277404),(415,2398324455051618361358),(416,11437274089914821189654),(418,124259109585010),(422,1693488165703065656),(429,986403230916870298),(431,284361177655804617240852458975203837999482091549876258),(435,8670956121169920614514),(437,1121528812863422579),(438,596756922371597863262438375559),(439,71032730817081811550978186),(441,12550373440),(442,13097638680886774136866),(443,1062978720179503218),(446,986407080079966322),(448,195611453197918226425913270294),(449,136352327729185),(458,8671010165468786425970),(460,1040455773099180175),(461,995413729243398294),(464,986406526230118514),(466,986399381619105906),(467,98967590625448),(468,986399382491603098),(469,69823546729544850863652978),(470,16174973137),(471,98967926169768),(472,1017933926738862194),(473,1121520564580032626),(474,127243907144476693860114454),(477,1117016964818419826),(479,12175328519691929477130),(481,1053963273782313099),(484,65288783476248604570755208),(485,1053962723422060682),(490,1117016964482875506),(493,8671014676764995158130),(497,86444910960509036817276950),(512,8006855301971831169081),(515,15200626076826045120544),(516,136904768684089),(519,986407080079450226),(525,12470512453668838203410),(527,1099002568590942322),(528,8338874179505261527154),(529,986406529921523826),(533,1523827),(534,26297162157928485549760526),(535,981902925864427635),(536,1116972981198831730),(542,8855495625552462184620),(543,990912328974811250),(546,1042382087290659613793833115686),(547,9187564043225643245683),(548,75264487744115471537471603),(551,26599578080260235488075790),(552,1062978719844090060),(553,73752592536779443454320793),(555,1058473471284396146),(574,12987016787981637378080),(577,136355885293683),(579,1785971),(580,103972048137830297382748184),(581,10201489432),(588,12322983544222462377998),(590,136354006147224),(592,436899197472727065),(596,1121520566325100658),(598,1017931725836279922),(609,12987070831177367224352),(610,279803768576604378913216659487),(612,1098998718152204402),(613,986407080079573106),(615,123314123386407213708361757),(617,66196547657538609962229900),(619,1121528814205796521),(621,8671010163816297185394),(622,1121515066619011186),(628,8634098664021563957402),(629,16624574865262352122691598),(630,15705358563),(632,4316799350066922192914),(633,12214755382),(636,240186664709775253519741476889),(638,7932789085461021802592),(640,26599578134303431016497166),(642,8043600154838469697559),(648,1085494518957547689),(654,34156139369243294849949728),(655,4605263154588083785193258374979610622590205986),(658,13282160193960348811304),(659,1950137256954421290),(660,59822521789457141373682874577469112358),(671,9150634525731381903510),(674,255044967790932804961032200217),(675,8043600154840818507799),(686,8670987639222433071242),(687,2535581007851665260734022372622370),(688,13429788191944845393964),(692,129206643695786),(693,131957302050988),(694,96722920871102612439957536),(703,16644915320),(708,93696068076206599713513494),(724,118210990121095),(725,132506654941360),(731,1058458625931436205),(732,136355885252788),(754,1917146),(765,14351864145614343323654),(766,571996609764109550677930729494),(767,14315123789751604543522),(768,2312442300355490579888528234397714),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,3449143),(774,3514655),(775,3547439),(778,3449113),(779,3547417),(780,1080969472007086127),(781,1825580289944514897476308764278790),(782,282277532887434866873424109578),(785,3383583),(791,14499591230488700059682),(792,14647165183078376472610),(793,15704719384),(795,96718677764131256539545629),(797,3186983),(798,282270278373169389826809610246),(800,3350823),(801,3186987),(803,981886983147176070),(805,3481903),(807,34155991687194967395319822),(808,3186995),(812,1589801458478759958),(813,299601136580997818180438376462),(816,3547447),(818,80273610948638),(820,9150666030035837517881),(824,3547457),(826,36574286124867380446691360),(828,14647165200672710262850),(829,23879015370789649801011222),(830,14942313105852063088706),(831,15052993570294320398402),(833,10551929453568162258958),(838,75264524660114467851730974),(839,3514703),(841,7932928700348475007112),(846,10551929453568162258970),(848,3514711),(850,3318105),(856,2515308503280075497729613917339700),(860,1080944184179867760),(864,2941281),(865,100949475365906288218857546),(866,96718234826095207838384153),(877,3481969),(883,62476231120297846563851675032787419202),(884,1292558934397468686),(885,4612122915974116933661),(887,1896081971361808440),(888,4464548965583463874585),(889,15436562534),(892,85770228736031),(894,282270278373146871828672757766),(895,102266662387880),(902,126456320155719),(903,131948911910927),(908,806238351946498182),(912,1035947773276839975),(921,864776896872423488),(923,1917006),(930,1116978477548707933),(934,118211594018951),(940,113643491678320666228826199),(941,117659959230487),(944,102265051635847),(946,128655746220065),(956,837749804301860922),(961,80273610948686),(962,279794095989347741577211330592),(963,71946493708433412669367604883407241247),(965,12618036865563303231567),(968,24181431311140196295327758),(970,23879015370781403396653070),(972,1085496168627699916),(974,123617277192009961460531234),(976,98967590600828),(978,136354006221005),(979,34154552733070276633559054),(982,299615645461855750389538013198),(983,31131869222130632009891854),(984,1121523315305160857),(986,255041945181199821217651351566),(989,26297162157928486757777430),(991,544759208448090440205664985228),(997,1917121),(1017,15704998013),(1024,68174083268639),(1028,864790096045736000),(1030,1080990361923018823),(1047,15705047073),(1050,1121498023584800846),(1052,1035927976699158551),(1059,1085496717980688557),(1061,9187564034976151478425),(1069,981883686357368922),(1071,113643491624268673533354039),(1073,10588822942266880737311),(1077,98967590600800),(1085,1035926881885814886),(1098,16108044400),(1110,3383655),(1111,2941249),(1112,2629919),(1115,11179235868758369755168),(1118,2941215),(1119,19647110820264355939139598),(1120,3449209),(1123,990912328974688403),(1126,3383599),(1134,116009685147786),(1135,136355885252797),(1136,36573843430029008950460454),(1138,3481959),(1139,108202698242195238399959087),(1142,3547423),(1143,11142297321521979711530),(1145,11806425149669892284448),(1146,14206428078128464511811598),(1147,14362820694),(1151,11437526296992653131814),(1153,118211527385238),(1154,4612122915974116999197),(1155,126457864577158),(1157,10551974489564368805902),(1158,1080993118353596618),(1160,19647258394216945615552526),(1161,851266649557827642),(1164,3514721),(1166,1445708812874547232),(1167,1116998272918749241),(1168,3481935),(1169,1785886),(1171,707150362641645626),(1172,1786042),(1173,80273610948732),(1176,13577312604388730609711),(1177,36574286084320138514333728),(1178,11843201539279130247199),(1179,19647073926779507122053142),(1180,2810167),(1182,3449175),(1183,2810143),(1185,3383639),(1186,127008761258150),(1187,2547999),(1188,151046518514938761147261861910),(1192,1117010367546597430),(1193,29319845722928921377816598),(1194,14315123807345938333762),(1195,255039526407083772286255489046),(1196,29319845722916825407553568),(1200,19647258394225192422604814),(1201,3383631),(1202,34155733468823776722681870),(1203,26297162157915291007500302),(1204,1121524408642306150),(1209,126452159406151),(1214,14508844000472858901004302),(1215,1080993112984207494),(1217,1040450275608019079),(1219,9150666051479267508390),(1220,120406858686539),(1221,1116998273120780461),(1222,8486484158686758821927),(1224,65289669010057027776749704),(1228,13872496542762679066649),(1229,9150639008432972570679),(1230,19647258394225192691040270),(1232,1116976274834137143),(1234,13872496542762075086873),(1235,13208332681418425950255),(1236,129207784136843),(1237,1117019159747502185),(1240,986406529451647123),(1241,19647258430258388293386262),(1242,100953275899579284265820174),(1244,11437445227251558137903),(1248,3449191),(1252,8855473083357954695207),(1258,123314123386405014953541657),(1262,12986944727638752886809),(1264,118211594494102),(1265,1116992773347090489),(1268,120410617782426),(1270,127007620407462),(1274,11806479192865420607517),(1276,29319698144468883111936022),(1278,710650428004830577800832614425),(1280,29319698112917294823981070),(1281,297137347494716231541116469282),(1283,100059182391311),(1286,1080993118353195178),(1288,12885540897),(1289,96722920708922994317451296),(1290,29319698112917294823981078),(1291,13577312604388730871887),(1292,26599578080272879938953242),(1294,931039717331005828323848421448),(1295,12987052816778052313120),(1297,132505111371881),(1298,1040455773099180166),(1299,123615100291544634567647238),(1300,11806479223652350337056),(1301,117269494144196338226946082),(1302,118761685926023),(1303,1121523315976634537),(1304,6789122479188201341063),(1305,9187564043226314383574),(1307,122105197422654854925770786),(1309,124806650757288),(1311,1121530463808970968),(1312,105557411618831),(1315,819754099772031030),(1318,123615100178952994481725446),(1319,990912328102273181),(1322,1058466323049701515),(1325,1058466873409683661),(1328,1069686582993772866731728175118),(1330,1121530461929537689),(1331,986403780672577675),(1334,8117414157133615882380),(1335,127243907148985244444270679),(1336,2908499),(1341,126449676247070),(1343,8560329705972183711912),(1344,14631305280),(1347,1085496717980950733),(1349,827043686533867342118183862342),(1353,972895730300936330),(1355,132506923630797),(1358,1058466873409495179),(1364,98416425255046),(1369,100949475365906288218857486),(1371,1035946125889290374),(1372,534854175943384603354314457224),(1374,9187451419146339950742),(1377,132506721067057),(1378,71946493676246668789299004826024402958),(1385,118211594469399),(1386,8523413684433464967302),(1388,1116998272919207993),(1392,8670987648569556943002),(1393,127008760782983),(1394,1040450275608436886),(1395,118210788769881),(1396,1035933474257379361),(1397,1035927976296177703),(1399,129207784546474),(1400,1785952),(1401,7674741847755574050951),(1402,1785934),(1403,12322888959833724805134),(1404,16107913328),(1405,12617969311018801094687),(1407,12214558774),(1408,14631223350),(1409,15436824678),(1411,569510453225519528251844984854),(1412,786491),(1413,1523808),(1414,12987070831177165439005),(1416,1916958),(1417,98967590600734),(1418,26296202859679909463449614),(1421,1892382),(1428,1035927975088218151),(1430,12987016787981905813536),(1431,1117010367815032890),(1432,132503232192542),(1433,7969898769480768733332),(1436,136905372631213),(1439,118761685377159),(1440,1499182),(1444,69518842685763405895426071),(1445,9150620988537844391975),(1448,279803768724178316658479456278),(1449,12322780866295170981919),(1450,100949106358957323512569887),(1451,11437373169657520111647),(1452,3367548648892260790728930442054176270729756678),(1453,1917024),(1454,6442835983),(1455,12322785372643577421855),(1456,11806425149670160719904),(1457,1085496717511073962),(1458,11806208974138932191257),(1459,968367938397724810),(1460,23878056036510077672480790),(1461,942176),(1466,14362001441),(1467,122408351372412926619615298),(1469,123617129618052973334986786),(1478,117570471193471488694116358),(1481,1062978719844090065),(1482,15237276345301798739990),(1483,869297544769175709),(1485,14508844018487257410486286),(1491,11806461178467179749408),(1494,279803768576604364068803043350),(1496,68172875292687),(1498,16644784248),(1499,1917043),(1503,26296202859679909463449626),(1506,85767141990461),(1507,108202661326189092844003375),(1508,119858982264886),(1509,14955417426364607916704153666395979791),(1510,3579060206902842753046),(1511,11142045110595588571147),(1512,12987052816778924843040),(1514,16107651184),(1517,10551893420373096783894),(1519,1121530462130839705),(1524,12482633743),(1527,12886425664),(1529,16643981371),(1530,14631256160),(1531,2398346975798534291481),(1534,240186664156269352916145717279),(1535,37783396393906147640672288),(1539,120410079993939),(1540,1523790),(1541,55617266144289887205113992),(1543,65288783476248604570755222),(1544,65288783413198209518993543),(1545,7674566196924746129544),(1546,1085496715363328157),(1549,107295856132375647535620130),(1551,1116998272918601785),(1552,1121498023584800798),(1554,15705047104),(1556,12885844032),(1560,6862891410292029530143),(1561,9150422813660022513722),(1564,136355146842232),(1567,10469998625),(1568,128655344189494),(1569,102258474082319),(1570,68175022907407),(1572,102265051389980),(1578,119859251167286),(1580,1917111),(1585,1917114),(1587,14631256142),(1593,16644522104),(1594,942158),(1597,14362239062),(1598,1058470170803527819),(1599,119859653066785),(1600,12483493912),(1602,7121285482350571135129),(1606,16107069552),(1607,16643981427),(1609,1117024663345430617),(1611,11437526317883373985814),(1613,279803768724178321057532600345),(1616,12886179873),(1617,16926990787607296603275286),(1618,131947905556510),(1620,8855256894083166642233),(1621,105565598990369),(1624,1040455773166362759),(1625,86441110935733452277014553),(1626,15827815375333176762400),(1627,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568486 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21dc3b682930915 0xf0407c84b90527 0x1074213812d1256 0xdc62eb8bb7090e) (w 0xdca1c2c18710ed 0x3e43b6848b027a 0x175c3ef842b1256 0x3d4149438f991a)) (q (w 0x121c420838f118e 0xd5c03081c9191a 0x1f7c0f188930856 0x11bc23442938bae) (w 0x30fc45b824a871f 0xea41048877097a 0x4b41e08ae10972 0x1db4045846b0726))) (q (q (w 0xe3c20e8c8d08de 0xbf41ab80610392 0x78c449842b176e 0x210424385d70fbe) (w 0xa4c1c784271256 0x2ae2149c5d7090e 0x5dc394817d0072 0x2bca1c7c747047a)) (q (w 0x15a41f8846b167e 0x92410482550aae 0xe3c314864b0496 0xbf42378bb706fe) (w 0x175c0f188930392 0x10741c9812c86ff 0x11bc1bf846908d6 0x175c24388410116)))) (q (q (q (w 0xdfe215835700c2 0x119c1c386f90f29 0x11bc1bf83bd0966 0x22c0a38145025e) (w 0x1db41ab80611082 0xdfe2eb84870856 0xe0428c84091355 0x162c0bf89c10a12)) (q (w 0x5ec275848b0c4e 0x22c1bf80d701f2 0x51c495876d1082 0x724149812f028a) (w 0x121c646835700c2 0x78c449846f0856 0xdaa149c5d70fbe 0x11a21b5cc8f05ae))) (q (q (w 0x2b9c1c9812d083a 0x11bc0f182fd150e 0xe021bfc487176e 0xe3e1b9818505c2) (w 0x3e4245876d1082 0x1840e4837f01ae 0x224c215892b06ae 0x78c14985d70fbe)) (q (w 0x122c1c7876c86ff 0x10ac42080d701ea 0x224c0e4839b0bae 0xbf45db8a870bae) (w 0x10ac21388c703c6 0xa4c1bf8097090e 0x8c42eb87df0856 0xbf42158bb7090e))))) (q (q (q (q (w 0x78e215835503c6 0x4b2118c3550855 0xd5c21542938782 0x32cc4588b6486ff) (w 0x1ac5ed438f830a 0x1ae045862312c6 0x199c1b08ba706d5 0x1ca40a583bd00d6)) (q (w 0x8c43ef8841071e 0x175c5db84870782 0xd3c40a876d1002 0xdfc03085d70856) (w 0xdae2eb880080d7 0x175c1b58913187d 0x259443b43b78bc6 0xef40f1808b076e))) (q (q (w 0xdfc03085d71082 0x1db4193806b191a 0x23044d2406b8bae 0x5cc1dbc6270b0e) (w 0x122c647808b1966 0x52c1488061187e 0x12cc4958a2d06ae 0x78c0978145028e)) (q (w 0xf1c1e082310fbe 0x10ac3b68bb71082 0x64a0b9c5d7090e 0xcba0c9ca2d0b52) (w 0x64c4958aa9084e 0x22c19f87290296 0xc94030881504f2 0x1db40b9837f069e)))) (q (q (q (w 0xf041e3884100d6 0x1f7c2158bb7090e 0x112035c5d70462 0x156406582fd0722) (w 0x295454e841d025a 0x1ac1188bb70292 0x27f2022c4870856 0x32c0bc8c8f081a)) (q (w 0xd3c40a81850616 0x175c5db84870972 0x284a0b9c48b0856 0xbf417089ed049e) (w 0x2edc1a78559102a 0x199c2eb87df0856 0x514158817f0c46 0x1db40458173025e))) (q (q (w 0x210406b835700c2 0x16a42358a930916 0x28b420e812d0726 0x8c40f180451256) (w 0x10ac03589b10bae 0xedc11a4045890e 0x5143a3876d047a 0x10ac2eb8487025e)) (q (w 0x1db44fe8cb282e7 0x2054030818f0196 0x12e41a78357055a 0x122c64781730976) (w 0x52c148884110ee 0x8c43ef81e3008a 0x121c215806b0bae 0x28040458096808b)))))) (q (q (q (q (q (w 0x4bc43b8c3f080a 0x8cc25c88410eda 0x78c5b183ed191a 0x1ac5db85550bae) (w 0x11602284870856 0x19d427085870cb1 0x21dc17480dd030e 0x122c25c84bd03c6)) (q (w 0x12ec20e812d0b52 0x87424389b1034a 0x1f7c0228bb70856 0x1ae2eb876d0462) (w 0x1ac647848f0615 0x12ec25c841d025a 0xc845db842b090e 0x10aa035c0450856))) (q (q (w 0x121c25c80450642 0xdc44c184488197 0x18411887df191a 0x12bc42083790432) (w 0x121c4d881a5145a 0x2edc215821d0bae 0x32e03580cb008a 0x32c543844705f9)) (q (w 0x121c4d881a5145a 0x1145db842b043a 0x1b425c40cb80d6 0x121c54382fd0642) (w 0x1b61bc842b176e 0x19bc48c847d1081 0xd3c40a818f0d8a 0x18411887df03c6)))) (q (q (q (w 0x21dc5db842b0432 0x32c249848b0bae 0x114035806d191a 0x1b61a7842a80d7) (w 0x196c32485870ddd 0x78c62282e30496 0x18410482310fbe 0x2edc21580450432)) (q (w 0x1b440a806b191e 0x133c19e40cb8bae 0xdac2708a1f174e 0xa6430388770eda) (w 0x186412b852f1476 0x183c48c8c45048e 0x171c37b86f50ce2 0xe5c28a85170a32))) (q (q (w 0x7040e181c91126 0x221c3cf85e30196 0x18410a820903c6 0x121c4d881a50432) (w 0x1145db842b043a 0x1f7c036881505c6 0x1ac64785d70462 0x1ae2eb88410006)) (q (w 0x1ca4449814b06d9 0x23b41258cb30392 0x1b6420808b0c1e 0x7040e485171125) (w 0x3740b187288197 0xfec1c380cb11ea 0x1314646806d0d22 0x82411887df03c6))))) (q (q (q (q (w 0x153c1e083bd043a 0x11410c80610116 0x121c03588410856 0xdca036c5d7176e) (w 0x175c215806d0312 0x19ec1c380ca80db 0x1b443b40cb91ea 0x22c065406d8bae)) (q (w 0xe6a065c0dd070a 0x109c065872916ce 0x1f7c036892b118e 0x18410e82090462) (w 0xf041de842b0432 0x1ac42080450a9e 0x1db42eb8bb7090e 0x12c31e40458bae))) (q (q (w 0x1a7434182c916ae 0x1ae00188ed0cc2 0xc26084bf0d61 0x129c255896680db) (w 0x2ee04580bb07f6 0x318a065c3850ed9 0xd3413441638486 0x70400d828708ae)) (q (w 0x230416282c704f2 0x52463141738c12 0x11b40638397034e 0x179400d82650742) (w 0x4b40c68ae482ff 0x170405084e0831f 0x192432688c11232 0x5f41f28af103b2)))) (q (q (q (w 0xaf409183771726 0x9a41dd85630b46 0xecc133849d061e 0x1844948215074e) (w 0x11bc00381331962 0x704194851915c6 0x82409d81db004a 0xa1c4c1818d15de)) (q (w 0x961cb846d04ca 0x6340c782cd08d1 0xe8438c81f48143 0x12b410b413385ee) (w 0x28457781331252 0x1392050c287004a 0x251c0ba413388ee 0xe5c09d418f858a))) (q (q (w 0x7ca012c025005e 0x64e12b802f8552 0x1ae20e1c0c5101d 0x2f520ecc1470292) (w 0x57c0794147828e 0x954021887109b2 0xe3c39181c312c2 0x4b41a78327101e)) (q (w 0x1d9c4e483250e1e 0x18441d8093089a 0xd5c26482870a9e 0xd543ec84b713d2) (w 0x2f5400482a70422 0x340a382f10976 0xbc40a3800d0796 0x3d41cd4093991a))))))) (q (q (q (q (q (q (w 0x2e9c4588682828f 0x130c14f806c82bf 0x230435485c509c2 0x2efc3138623073e) (w 0x3bc34e8a19142a 0x220440786690312 0x11a2036c89f0fb2 0xc00241db81ea)) (q (w 0x78e0018602800b 0x19e20f9c0030c09 0xc33e42178006 0x8c600189548433) (w 0x17ea11ac0030cfd 0xc2af42438006 0x99e0018a26849f 0x712134c0030dcd))) (q (q (w 0xc52641c58006 0xa7e0018b768523 0x2ca154c00316b1 0xc5c640b38006) (w 0xb36001835e857b 0x1bf2174c0030c35 0xc5e542f18006 0xc2e0018ac485ef)) (q (w 0x5a187c00313a9 0xc15d40178006 0xae001802a8577 0xf2193c0030f0d) (w 0xc024403d8006 0xe001851e8093 0x5d2197c1d90741 0x185c00b890b0096)))) (q (q (q (w 0x268435a867111da 0x1cc3ec872309c2 0x35c07f80f9097a 0x22041d084b713d2) (w 0x11bc04982650f2e 0x1382039c189081e 0x1854354810902aa 0x2fdc11e86270c46)) (q (w 0x4260c482e101ba 0x56433489051141 0x5143a081090e46 0xd3c4078073025e) (w 0x1f64207846f10e2 0x25a039c76706aa 0x52c23283870cf6 0x20ec3b380c50202))) (q (q (w 0x27a406b83bd06aa 0x1cc0ec832f0976 0x24c132834f101e 0x3402c407395f2) (w 0x12627a804880b3 0x1512049c18709f1 0x7a43b540c588f2 0x18dc395410982ae)) (q (w 0x12da0aac7530eda 0x12b406141d984ca 0x24ac09f8c3e83d3 0x9941d0805f0e9a) (w 0x8f601c828480bf 0xacc09f843f1256 0x132c4f0814b187e 0x5f4132805f0742))))) (q (q (q (q (w 0x302a02fc0cb0e52 0x9c413687a10456 0x205401c8079013a 0x5f443b8c3f0312) (w 0x24ac2d4812d0eda 0x4fe06587290252 0x59c46f80c704d5 0x1e414680cf02de)) (q (w 0x21dc61f8189102a 0x2784234812d0926 0x5f409f816785e6 0x32c39481290eda) (w 0x5f40b3413f80be 0x32c39481290eda 0x244c3df8b9682cf 0x193c12a85e91252))) (q (q (w 0x9444989ab0392 0x1f7c45084050bca 0x40c0308841051a 0x2054048807906a2) (w 0x124c43b8c3f0312 0x24ac59f80210296 0x219c09f807d02ce 0x5f4065872900be)) (q (w 0x1e82010c0450eda 0x82419b405f9672 0xb8c2c485c48197 0x25a45d681d08207) (w 0xe2411a85150c82 0x6244208973071a 0xad443b83cf0eda 0x7c0f582e10e52)))) (q (q (q (w 0x221c16482c50382 0x7e1c3841308de 0x13845db84bd0231 0x62422a86230d52) (w 0xaf414882f68233 0x4640bc8175010e 0x6245e682350462 0x221c15a8877079e)) (q (w 0x1064209846f0f3e 0x18208cc41710ce 0x1f7a09fc08b06fe 0x1634304801f06aa) (w 0x113c28086270856 0x2104237813f02f2 0x140200fc729030a 0x46443b8189027e))) (q (q (w 0x7e2378841003e 0x205208cc2870841 0x3ca09fc76d0312 0x6160458167880a) (w 0x1fe461982210e25 0x7ae51b8b4083a3 0x13f2110c5630259 0xe405b422b81ea)) (q (w 0x30c43a8423181f2 0x61c1a7833084d7 0xd3c3f5418783aa 0x29fa0c3c1871612) (w 0x1640d641d5850e 0xd6c49441ad81f2 0x47c248814b07be 0x57409582b902c2)))))) (q (q (q (q (q (w 0x321434981ad0246 0x9c40cb80410602 0x1e82020c17d030e 0x8208fc3490696) (w 0x48459f412381ea 0x48603b81af02de 0xd4451d842b0185 0x28ec2eb80c282bb)) (q (w 0xd441a4834b023e 0x1040ae411f8082 0x5f408f836905f6 0xacc0904161830e) (w 0x6bc01c85a9009e 0x47448180a6809f 0x50c0b581650566 0x58403b804f00b2))) (q (q (w 0x5f408f8369030e 0x5a42488b32809f 0x47c02780f5019e 0xd3c494817d030e) (w 0x33e07c8a30809f 0x31c15f84830519 0x124c0b48a6d02ca 0x1a4c09380430136)) (q (w 0xafa04dc0d101ea 0x50c14682970906 0x49c0b2816f0926 0x26c0d8805900de) (w 0xd4417d80d1019e 0x440ae864680b3 0xd3c02c800f0016 0x9b4020817d030e)))) (q (q (q (w 0xd2437f4011809e 0x13c13680110686 0x177461f40118082 0x60c1a787eb0083) (w 0xd3c624404f8022 0x443a3804f0022 0x104135404f809e 0x13c3ae8011069e)) (q (w 0x1060a584ca8023 0x13e0d481a707a9 0x16605283eb0139 0x52a037c0a102fd) (w 0x5f421f81e7047a 0x26e0a6840f0022 0x26c159849103cd 0x26e0088ca1081e))) (q (q (w 0x79c65085a90565 0x514215409d8022 0x26e0088ca10136 0x8cc3b285d90041) (w 0x79c07c8ca1000e 0x5ac06882370022 0x1e4053809b00f6 0x328404e817d0296)) (q (w 0x1ee00881e70072 0x4b400583931321 0x27a04dc07900ee 0x34c04d809d967e) (w 0x1ec11881250256 0x79c65080f90072 0x27203dc01102fa 0x440f3817d0072))))) (q (q (q (q (w 0x31e00881e6813b 0x4ac09280d30135 0x31c07c80390462 0x44650817d013a) (w 0x276574886c8137 0x75c06782a302dd 0x9bc139800b01a2 0xe4053849301f2)) (q (w 0x32840a5807902fa 0x542063c0110136 0x23c0038355046e 0x5f404f8091014e) (w 0x1922047cca100f2 0x7245408249088a 0x15aa067c07d0a36 0x2841e683f30472))) (q (q (w 0x23c14580cf013a 0x10bc08780c70386 0x1ec00480070e9a 0x954249838301f2) (w 0x27c0488061014e 0x52c03c817d0072 0x79c04d80111942 0xe40f340098022)) (q (w 0x15543b240798022 0xa1400380210bb2 0x4ac0ff83af07d2 0x16a409680590462) (w 0x3e409280d3167e 0x2465081e700f2 0x24a202cc17d0022 0x5041568461096a)))) (q (q (q (w 0x240f38059091a 0x3e423640798022 0x24a203dc01103ce 0x1e403d842b04ca) (w 0x1ee0648bf480f3 0x293c01085db18fd 0x3e4650800700f2 0x1642468141055a)) (q (w 0x26008800903ce 0x440f3800d0245 0x8609f8876801b 0x37a02cc9e10259) (w 0xd9c0db407981ea 0x17742f3800d0eca 0x10ac6508cab00f6 0x304a006c0090022))) (q (q (w 0x6dc021842300c6 0xbe44f481470566 0x5f40a2826503b2 0x4465081e70012) (w 0x176c0104009801a 0x114008800918fe 0x10ac06186468013 0x1a141df400d8352)) (q (w 0x9e411f4005800a 0x460e48bc70592 0x1ab2031c5f100d1 0x2e54162407b82e6) (w 0x32944fc408f8cc2 0x23c354409194f6 0x40c22d408f8d6a 0x26e4608609127a)))))))) (q (q (q (q (q (q (q (w 0x1402053c2d10951 0xbfc60740c78822 0x6740cd824a8193 0x3463568bd0819f) (w 0x1a0a069c0ef0511 0x7cc35f40df90c6 0x28447b40f5837e 0x138a081c0d701de)) (q (w 0xf2087c3ff099a 0xbac303811d861e 0x134c1d6411f821e 0x1de0c880770146) (w 0x2f442f7829f0101 0x20635a86f7143e 0x18ec12181d3179d 0x96451580ed01ce))) (q (q (w 0xc9c5148bdb02ee 0x204338860f11da 0xb041ac80611886 0x1fe43bb87ed0a06) (w 0x342051c7fb0ae2 0x4540698bff02e6 0x2cbc3fd80a30f86 0x10ac494822d11ee)) (q (w 0x942051c7eb0ff2 0x62c18583bd0d22 0x1ddc3f68c4304ba 0x1ec09940d1880a) (w 0x1f0c08a88f70206 0x3440308359039a 0x1fac05187f5080a 0x10ac14389290ff2)))) (q (q (q (w 0x3b4063819480f7 0xa1c09782bd0606 0x28742208bd08147 0xffc46086a90432) (w 0x280431386230806 0x18bc36680a302ee 0x140c17681eb1456 0x95c12c84770116)) (q (w 0x230429282a4818f 0x4b433585a7073a 0x24cc36586e30bfe 0xc4c051830306c2) (w 0x1e7c1438503025e 0xbc1b040a38bba 0x230433385c50b8e 0x280431386230806))) (q (q (w 0x95c06380a302ee 0x1774122879f04b2 0x184045847704f6 0x1ec2818bf306b2) (w 0x23dc1438a870ae2 0xbe2158929045a 0x189c5d383130d39 0xa2417181730cd6)) (q (w 0x23dc01780d317e6 0x1ec2158929045a 0x18413b8bd4805f 0x28e017807b06b2) (w 0x2f54171808f08f9 0x34c5f984770512 0xbc05180c311ee 0x1ec21582871252))))) (q (q (q (q (w 0x26a017cc091616 0xbc5f7407b81de 0xb440858118805f 0x19aa047c2870606) (w 0x1774010409b82e6 0x31e0c48b0a8147 0x1faa017cbef005e 0x285a068c7f917a2)) (q (w 0xf2081c4f509ee 0x43c50f823508fe 0xbe0178c628243 0x48e045825d0615) (w 0x4960d381a903e9 0x23da093c0eb02f1 0x84c3cb413f8742 0x3fc00c41418336))) (q (q (w 0x51e3548bd08287 0x1e820a6c1430741 0xb5c28c81c1040e 0x141c286826f03ae) (w 0x22b407b819106c2 0x1aa412a87290ce2 0x1bc4206803b0d6a 0x12f41598bd112b2)) (q (w 0x23945aa81ce8077 0xb2c34f85231242 0x12e420883bd0f16 0x18fc0df803b096e) (w 0x99c0f1870d0d7e 0x53400a806511ee 0x4e42f3812f0032 0x224c1608313026e)))) (q (q (q (w 0x302409a87470f3e 0x2d0200ac8a710ee 0x544508c0904ee 0x1fec494842b005e) (w 0x35c077813e802b 0x229c14482e31366 0x1fec18b8313002a 0x56215812f1252)) (q (w 0x69a01dc9490131 0x1e5207bc2110786 0xacc1c3843f077a 0x50c3b089e108da) (w 0x4d61328019029a 0x1e2a09bcc0910ee 0x640328bd1180e 0x1e541de88770033))) (q (q (w 0x1aa409b88f7071a 0x5dc3138623127a 0x2d02032cc091126 0x229c032813797d2) (w 0x24a400a842b005e 0x4e6077815a80cb 0x2cb423784bd00e9 0x2efc47b413f88fa)) (q (w 0x3104061827905c6 0x50e2768c390036 0xfc35a86710659 0x10fc25e84d509c2) (w 0x11bc0a588770782 0x37447b87290996 0xb8c01d80d701de 0x50c3fd88a70fbe)))))) (q (q (q (q (q (w 0xbc00a892900ca 0x310c5a040158856 0x3fc1e387788077 0xfe1d082f901fa) (w 0xef44908b551681 0x1960ad81e10d3e 0x1aa41fd83bd0031 0x18a4311893d1242)) (q (w 0x28dc1b140198c4e 0x34450f85f7053e 0x1fb433386a91452 0x3f658587f90eee) (w 0x250c1fd89890f15 0xd6403080fd12c6 0x2c2c597806502e2 0x1c343f287f10ff2))) (q (q (w 0x1fcc097803f11ee 0xf440298004807f 0x4d2002caf707f6 0x1f9458587f90076) (w 0x10ac00a8929007e 0x640bb403b805e 0x1fc43fc8b0b026e 0xec47b870d0fca)) (q (w 0x10ac00a802f007e 0x3b400240199252 0x542ee8018800b 0x3e403c800c8033) (w 0x7442f886f0801b 0x1fe43f5800d1902 0x13b41e384bd0f86 0x30c1d082f903b2)))) (q (q (q (w 0x10ac4948015005e 0x19d2006c12f0032 0x1fac5978bff0332 0x3401dc8f70ff2) (w 0x6408a87c3002a 0x11bc2078430801b 0xd9c30085c50152 0xce42f881c71182)) (q (w 0x63c31380d9066a 0x540ba80991946 0x1fc43fc87770fda 0x13b400681150f86) (w 0x24a400c842b0186 0x1354398400d805e 0x1fac1e08905087e 0x132c389846f0296))) (q (q (w 0x13b400680d701ba 0x54215802f0186 0x6408a87c31252 0x543e181150076) (w 0x2fbc00a85dd0032 0x29ba00ac0c7001b 0x11dc36b86d90006 0x5405187e08007)) (q (w 0x15940d1400d801a 0x45c0c68451145e 0x14ac016828708ae 0x661308364802b) (w 0x62016c1ab0fc9 0x21c093401985be 0x23b44da8178805f 0xee35489630d6a))))) (q (q (q (q (w 0x1a141fc838b042d 0x35431483bf1242 0x243425c403f82f2 0x1961de8b5280a7) (w 0x23da043c5310259 0x10ac06b80ef00de 0x92c18a82c88133 0x4b4003836e8147)) (q (w 0x28c0e08945144a 0x1f2c143808f0186 0x318a003c06106a2 0x28e1a880c3050e) (w 0x10dc0408a2304d1 0x11f41eb83fd005a 0x2cbc068813308b6 0x1fac50f80a311ee))) (q (q (w 0x1aa400387ed0ff2 0x2304304893d0c96 0x189c314862311da 0xd4c0308bdb0116) (w 0x264494842b0a06 0xd4414480231812 0x26617a8a648103 0x28e296851103a9)) (q (w 0x292054c7a50319 0xea401c820105aa 0x28941cc8513130e 0x237409540a5928a) (w 0xb1c13c82d70422 0x251402181c10592 0xf1c1e08395025a 0x198400340c3850e)))) (q (q (q (w 0x104457d86a30c1e 0x3bc5f481bb060a 0x245ba83510516 0x8c030842b0102) (w 0xc5437440078bba 0x1a063c4eb02f6 0x10ac3e58287011e 0x1e1a9892906a2)) (q (w 0x4b2051c2870145 0x24a4143808f150e 0x30c49c8afa81a3 0x3bc0ca80530822) (w 0x12cc08c40c3850e 0x30c4d4810b0aba 0x5f40478023165e 0xd44145800916ea))) (q (q (w 0xa1c04087eb037a 0x23e003842b18c6 0x2b540f682d71821 0xe1c09d83290bfa) (w 0xdc05d8b2f0152 0x23c3f487e50046 0xd4414580ef02fa 0x1fac0de800916ea)) (q (w 0xa1c0308081000e 0x342003c42b18c6 0x318c00382750b56 0x1e1a9842b06a2) (w 0x1bcc639815b1811 0x68407a40378046 0x296c0a587288103 0x2ada047c2650566))))))) (q (q (q (q (q (q (w 0x23e4f0808f0ec2 0x1a1a05dc02318e5 0x8bc54585c716f6 0x254c1ee89210dda) (w 0x285c34f89430af2 0x302422e8003080a 0x9ec37984770e1a 0x2ec5ea879f1356)) (q (w 0x245ba80ef0a86 0x1c01183510516 0x2fa406340039616 0x14d411040bb8392) (w 0x26459c81fd0366 0x4bc1d089288187 0x34e06988f681a3 0x36606b835101a2))) (q (q (w 0x1bcc1448be90f5d 0x364030800706a2 0x3662f183170632 0x9c13280dd011d) (w 0x1c1a883a10996 0x178c2ee892901ae 0x1bca047c35101a6 0xd4401380bb8176)) (q (w 0x34e03085e3000e 0x319c4c6808b018d 0x23da063c5e918aa 0xd4406380d3006e) (w 0x5d4313893d000e 0xd4c06c8061011e 0xd4c06c40378f96 0x3bc00380ba811f)))) (q (q (q (w 0xdc145800916ea 0xd4c03083511616 0xa6c1784037811e 0x72404282c9058e) (w 0x12ac3f4404b8096 0x11bc13284c51402 0x1eb41c3846b08da 0x10ac3f2802d1886)) (q (w 0x1fac06b80ef11ee 0x7243fa80230ff2 0xd443e1835300c2 0x23e00380370fe2) (w 0x19840ba804b02f1 0x128c01f40bb91da 0x35421d83d300aa 0x310c5a88bad11ea))) (q (q (w 0x150c04787e5005a 0x7243fa87eb0fda 0xd443e1835300c2 0x318c00380370fe2) (w 0x17b42518002807f 0x1bb450b86c30eb2 0x250c4a986db1242 0xb40ad838d0d3e)) (q (w 0x1fc43fa851b0fca 0x8c59787f9000e 0x1f0c0048b7501de 0x1fac01f842b06a2) (w 0x102001cc63006e 0x92c104892916c6 0x310c0bb86290c96 0x3441a980610392))))) (q (q (q (q (w 0x37447b87130856 0x1c3f880d701de 0xdc00183510f86 0x83c00082808007) (w 0x182432186510592 0xb7417386270bfe 0xe045ed88f5044a 0x1840e48c4316d2)) (q (w 0x1f94001842b06a6 0x1c3f887770fda 0x8c3fc83510f86 0x1802000c543006e) (w 0xb1c11280b50536 0x9241588c970592 0x183c47686610496 0x1f94621815b0d46))) (q (q (w 0x3bc21580610392 0x40048b7506a6 0x1c3f887770fda 0x1fe43f583510f86) (w 0x663180370046 0x2cb41c681030179 0xe23a8471080a 0xcc2003c42703b5)) (q (w 0x14e409640018002 0xde12082ce805b 0x2b5201fc24114fd 0x9040fb40418482) (w 0x23e120810c80c3 0x28a05ac24103a9 0x245ba40a38482 0x31e29a812c817b)))) (q (q (q (w 0x137c05e80670165 0x258c4a1891908fa 0x146c2e386ed0dea 0x4006833080cf) (w 0x3628d84448003 0xb1c4d3838715a5 0x2ce0e4814f115a 0x3a421c8a710835)) (q (w 0x117422c85c5037e 0x239435086ed178e 0x34632e865f029e 0x3260648abd1625) (w 0x202ec05d0225 0x31c2e940018046 0x122011c2b50132 0x30c38b40c788e2))) (q (q (w 0x125407d84528187 0x138a069c2f505a2 0x1aa43808363059a 0x7ec01f40d98cce) (w 0xfe14381ed08ae 0x2dc4c581f90345 0x14cc06640b78256 0x111c12684b4819b)) (q (w 0x3ee15a8bde81eb 0x1a07ec55b0611 0x43c08e40078926 0x40e2b1858081ff) (w 0x2085c30d0001 0xd3c0004097812e 0x43e10a8000821b 0x208ac21d0001)))))) (q (q (q (q (q (w 0x5240004117854e 0x4760a280008233 0x83a093c3250001 0x42c140412b8216) (w 0x4d61aa80008267 0x209bc31d0001 0xc84000413b863e 0x51618d80008287)) (q (w 0x249a0a4c3470001 0x42c278414d8216 0x5761d2800082a3 0x20b0ca670001) (w 0x295400041658766 0x136085804c82d3 0x20b5c10b0679 0x42c174416f8b6e))) (q (q (w 0x5d6085861c82e3 0x20bccc150001 0x31f4000417b949e 0x60e085860082ff) (w 0x20c3c8470001 0x42c147418b895a 0x63e1198000831b 0x2035c10b00d5)) (q (w 0x80c000407380e6 0x12e085804a8003 0x5ea05dc10b0175 0x2052085c3bd097a) (w 0x13a0cbc5d905c6 0x9940f483b103ca 0x55c23b8066809f 0x1d5c3b1876b194a)))) (q (q (q (w 0xf0a033c7670e92 0x99402785b90656 0x20fa0ccc3b1083e 0x11dc3b5889103e2) (w 0x68600e803512a2 0x202a001c00308f9 0x204c3e287ff0272 0x1ac0178c1e8273)) (q (w 0xbe077866116ae 0xd82035c1971335 0xb8c06f4197926a 0x199c2bc856c8347) (w 0x69e31486230db6 0x6a63ef89b91125 0xb4c3a9842d0f89 0x1e420d5c01d1482))) (q (q (w 0x132028c05500a2 0x6320d6c2270396 0x255a0c6c2290396 0x1db4449884101de) (w 0x31ec2eb87df0c32 0x6be0868097008a 0x6bc0d8c5d70041 0xc1c03841af821a)) (q (w 0x18a4490849880e3 0x68c64741b38d06 0x175c0228c7b102a 0x6de2eb80971762) (w 0x6cc29b8ac312f9 0x11463d87a101de 0x7245db81870bae 0x4340db8bb1012e))))) (q (q (q (q (w 0xbf42eb80970392 0x13cc3b685d71126 0x6c20d7c1af0bae 0x6be0d781b3821a) (w 0xc420dbc1b91419 0x122c15a80fb01c6 0x37c0d182e1114e 0x2ec40228c7b0bae)) (q (w 0x4342eb8097102a 0x3bc06540e38222 0x2edc0228c7b036e 0x224c0e480e30bae) (w 0x25c17e81af0bae 0x175c3ef85d70eda 0x4422f40cb8366 0x84c0d68b608023))) (q (q (w 0xa00cc25d0032 0xe34789190dae 0x38e0ce81410ef5 0x3ee2eb810d1029) (w 0x6342b083d900a1 0x89c31883090da6 0x23cc5b0824705b2 0x199c44388410c32)) (q (w 0x175c64686db0c96 0x67c314862303de 0x1461ae80ef0d06 0x3ec02880450039) (w 0x25c2a185030b76 0x2dac0dd847c80a3 0x175c64686a91082 0x11400e86830c46)))) (q (q (q (w 0x32c58d80cb00a2 0x152c19183f680a3 0x210400f80f5077a 0x18a449085d7090e) (w 0x7406080ef0d06 0x7e0868c29008a 0xed423d827d0301 0xb8c03d8b15117e)) (q (w 0x1a0c0cf8627191e 0x25c022801d01de 0x3ec00f85710a06 0x32c58d80510196) (w 0x7c0458c74803f 0x2edc0658b1b012e 0x11623880d8803f 0xef425e817b0e5d))) (q (q (w 0x1a441288b2d09a2 0x7c27940518d6a 0x1e741b0401f826a 0x3fc12b8259023e) (w 0x30633386a900f7 0x56a065c12b0495 0x1206ccbdb127e 0x32a002c0af071a)) (q (w 0x95c51581c50c86 0x2be30780cf0616 0x13d427b89311101 0xd740d8801e8197) (w 0x524093401f81f6 0x32d459440f5821e 0x2d84019866f15d6 0x18404b403384ba))))))))) (q (q (q (q (q (q (q (q (w 0x2ca41a0871680c3 0x4461c6801081f7 0xa1c050818b0201 0x23b401783e28203) (w 0x7041c3845d0d46 0xa1c0ee84db0082 0xbe00e801f012e 0xe02080c0250201)) (q (w 0x1ffc40580dd0392 0x4f208fc7530f8a 0x1c52093ccb31652 0x22c07d411f823e) (w 0x199c45f814f140e 0x24a07dc8f304ba 0x20143ff87150476 0x2ac48281708127))) (q (q (w 0x23442084a104c6 0x188c30a87810e2e 0x1fc042808b16ba 0x23cc45f86670cd6) (w 0x2363ad801d04ba 0x1a0c45f86230181 0x22043cb88a10fb2 0x1c3c438883b0e46)) (q (w 0x2363ad801d011a 0xa8436d80fd04bd 0x18a40cd8209044e 0x2f6c5b48b9b1222) (w 0x974281801f0116 0xb843e440ab812e 0x2ac65440fd8e2e 0x25c049808d01fa)))) (q (q (q (w 0x4043ad801d03ba 0xda055c1e7003e 0x25c2dd80ab1466 0xde00f8101050e) (w 0x79c00e808d0125 0x40b98626811b 0x7743e287ff1026 0x14bc1ed4093803e)) (q (w 0xc1412d837b0016 0x1c5a005c287030e 0x185c4198781002e 0x1fc045867111da) (w 0x104422d85010d46 0xbc04680930016 0x79c01b8ad900b6 0x1d6c00e81dd012e))) (q (q (w 0xa4a00bc01f0202 0x33405a80310a62 0x227c0b987d8806f 0x2f6c45f862704ba) (w 0x16e00f80970116 0x1f2441f809b11e5 0x25c049805b1076 0x1f7a02dc01f03ba)) (q (w 0x2d243908aeb00a2 0x23cc338808b0f4e 0x1c5c09387c8811b 0x23cc3338623011a) (w 0x4fc491408d81f6 0x246404687570eba 0x5c08f88f30cde 0x7c03981e7012e))))) (q (q (q (q (w 0x2a0408e81d8811b 0x1c5464d84bd0e66 0x1d4c40287c50ffe 0x24e00f8073012e) (w 0x1c8457586a9027d 0x25c5ed8b690c46 0x59c200409b803e 0x2bfa055c2650996)) (q (w 0x3ee0ef850505c2 0x7c04d80d70156 0x1cc04b808b04ba 0x1d3a04dc0fd003e) (w 0x26c055c70b05c2 0x79c00b808d0126 0x89430380fe811b 0x188c58388f50d52))) (q (q (w 0xb9416d80dd0392 0x2904405811f1216 0x1f143ff8715102a 0x1d4c3bd8807100a) (w 0x1ec449409383ce 0x2bac0e4871f10f2 0x199c04588bf0702 0x26e5ed86230d52)) (q (w 0x1f3c388807b0fbd 0x1aa4067809b0fa2 0x18a4311864b0cce 0x1ee04588bf17b6) (w 0x11bc08e89050e11 0x1ca40ef84cb0742 0x35c00f80dd0e3a 0x1f7c01385468137)))) (q (q (q (w 0x25c03d801f0136 0x1b444cc85288137 0xd843ce85f10d7e 0x96436486f70cce) (w 0xb1c65b80bb029e 0x2ca441b884101ba 0x1e0441887170f92 0x150c00f809b1066)) (q (w 0x30204dc571012e 0x33e49b82c7029e 0x9e405984e703e9 0x53c49182c304ca) (w 0x1d7c3a4801f0182 0x2ce04b81c90eda 0x92407f808303e5 0x199c33788cd1232))) (q (q (w 0x36c07080b306ca 0x1d8c3b681c9019e 0x1c2c3ab875d0e9e 0x25c04d87490ebe) (w 0x8245b1812c8137 0x72413288f50506 0x25c170871f03be 0x2f22059c2d7003e)) (q (w 0x7c05987df004e 0x2ce04b808b13c6 0xe8402c814316c5 0x35c07d805984ca) (w 0x87c055801f0166 0x23404d89e301fa 0x5c04981e7003e 0x17dc4ee408d812e)))))) (q (q (q (q (q (w 0x210405d81970d6a 0x1c5c3e48b29106e 0x25c00f807b1062 0x1db40e480ce80f7) (w 0x1d5c3ae874f0ec6 0x1ec3a4875f0e16 0x44438f407b812e 0x24f4304809705c2)) (q (w 0x3143ea409b9382 0x189c04d87cf0e22 0x3f4055809717b6 0x23400e875b00f6) (w 0x5c04b81e70126 0x20c0404017826a 0x23600b8c2480f7 0x6c3198279067d))) (q (q (w 0x25c39b808b0666 0x2c42046c08d002e 0x5c62c808d002e 0xde429983da802f) (w 0x594087843d074e 0x614436408d850e 0x24e04b8763106e 0x25a00bc10d002d)) (q (w 0x94c449409b8222 0xeac1f0890c8157 0x5c2498075045a 0xdc00f8287014e) (w 0xa1c09a8097014e 0x5a408b4037803e 0xa1c13281f5004a 0x11dc3a240b3803e)))) (q (q (q (w 0x247c60f8bad16a2 0x77404b805b0cd2 0x4ec1a240c1803e 0x97437540c58606) (w 0x1f3c3ef89510fb2 0x30407787c50e5e 0x7400f81dd012e 0x28c09640c18166)) (q (w 0xa1c0628097150e 0x64405b40a3803e 0xf04096894511ba 0x65408e8053078e) (w 0x314051803f0182 0xa1c01b80b30152 0x5c00f8097026a 0x19945a8878280a7))) (q (q (w 0x2ce06b822b097a 0x1c039807502d2 0x56424982650996 0x30600f8017012e) (w 0x1d9c0aa88af134d 0x33e077883914f6 0x2d74438825d12f9 0x36e3ae880515d6)) (q (w 0x3763ff873316a1 0x2ff445f808b1651 0x1a0c45e89a681c3 0x1d9c387880d111a) (w 0x1cd4375884081f7 0x3f606e8bad04ba 0x199c2028bc516c1 0x3fe12e8623034e))))) (q (q (q (q (w 0x21045e2824f0a39 0x146407f8bdb0f02 0xb5c16f82d90ba6 0x97423a847101c2) (w 0x247206ec0dd01fa 0x1cac0aa8ca509a2 0x306a06ec0dd0eda 0x37c4be81bf05b2)) (q (w 0x1e5c4e4888101f6 0x3743b3880f0e1e 0x37604b801f01b6 0x20412e80830f69) (w 0x1d743b38757194a 0x3a407880cf0ea6 0x7c04b80ef1072 0x24407e80b8819f))) (q (q (w 0xad41e081e1025e 0x33c06d80dd08de 0x742a18017012e 0xaea048c0530182) (w 0x1f7c3ec87c909a2 0x1f443e2872f0f9e 0x25c048874f0ee6 0x6ac20881668123)) (q (w 0x2e604b8a410ffe 0x101431486db0af1 0x63401940cf8002 0x1b842ba85f30bea) (w 0x21044be80bb00fe 0x2ca441b88330f02 0xb642e98519019e 0x97407082d705be)))) (q (q (q (w 0x7c2a180970172 0xa019c053003a 0x15a001c6c7115a 0x146435e85d3053e) (w 0xc5e388e7037e 0x1db43b18757179a 0x36c019875f0ea6 0x25c00f849f0a86)) (q (w 0xce02980c1003a 0xc3da807b178d 0x1d743ab8ca504ba 0x20e407480f10ea6) (w 0x150c00f803301de 0x740298097093e 0xb641ba40038182 0x2da41c081bf044a))) (q (q (w 0x3bc34181ef11ea 0x20ec4e4888101f6 0x1d9c407870f0f2e 0x63a019c097003e) (w 0xc019405789aa 0x14c060801d0a86 0x5c0488057056a 0x1f2409180508007)) (q (w 0x1f3c3ef87d9140e 0x1d3c3b987d10f8a 0x1552001c0970006 0x125c1f4835b0286) (w 0x492028c017056a 0x564132800702d2 0x42003c01f002e 0x189c35186c90c12))))))) (q (q (q (q (q (q (w 0x202c16986830176 0x7c04b8a410ffe 0x1144fa407b81de 0x1cf40da84d1161a) (w 0x1aa404d88791126 0x182449e89c10cce 0x40cf86270c46 0x3bc04b808b179a)) (q (w 0x9cc1d78b628003 0x65c16b80c30046 0x7c0008b29178a 0x7404b8017020a) (w 0x5e443d4001800e 0x1f403b40458392 0x1141c080df106a 0x15c01182d7060e))) (q (q (w 0x5c00f8097023a 0x116003801d01de 0x2d7c35283a30911 0x1a44351842d08ba) (w 0xcec05d838d0052 0x21dc4368b5d1062 0x4434878d0e76 0x25c077807b008a)) (q (w 0x16ec00b8105003e 0x172000c007003a 0x138c17a86a9115a 0x2cc434683fd075a) (w 0x7c00b84dd09a2 0xc1c0bc8b128053 0xa439580570046 0x29ec3b6875d0ec6)))) (q (q (q (w 0x5c00f84dd0002 0x4d4003801d0006 0x149c04f400180a6 0x2fc01a811b0d46) (w 0x172420883ef0072 0x27a425c8a3b04aa 0x69426b85810afa 0x45409b8143028a)) (q (w 0x5bc0ae80510412 0x2a1c2b183c116c6 0x7c00b846f056a 0x4d4003801d012e) (w 0x17445789f48053 0x5c04c82f505ae 0x86c5234039803e 0x137401c8b39075a))) (q (q (w 0x291a01cc01f002e 0x15c011830702f2 0x1f7c1c680390e5e 0x43e287c90faa) (w 0x1c00e802909ba 0x5c00f81350006 0x2cc03a400180a6 0x5c04b84cb081e)) (q (w 0xe00f826502d2 0x5540bb84e116b9 0x1b1c33888ed1232 0x11b41c389a70d92) (w 0x13c21884e701f2 0x296c4f484bd025e 0xc237814b00ae 0x1cc03c81690126))))) (q (q (q (q (w 0x400b801f04ca 0x2da2001c053012e 0x38460f82e31696 0x3bc06d80b904ba) (w 0x1d72003c01d012e 0x74019800700ce 0x127c2a1801f0006 0x72001c00100a6)) (q (w 0x281c12e8295012a 0x1f743ec87c90faa 0xc3e287cf004e 0x4029801f012e) (w 0x3e424680588007 0x1e40b48431081e 0x1e00b801f04ca 0x1ffc40980d91015))) (q (q (w 0x3840c985c48047 0xb8c23b815f10be 0x22c0cf8bcd1122 0x3bc5ed86271182) (w 0xe04063845c804f 0x9c0e4838d11ce 0x68420880f307fe 0x2f6c313893d1382)) (q (w 0x7407780970116 0x11742f88972804f 0x11dc35186f70b8a 0x20dc41f81970176) (w 0x8c0138c1f1652 0x3bc2b8801f012e 0x40018007003a 0xe04418402380a6)))) (q (q (q (w 0x3bc011891f15d6 0xc003801d012e 0x422011c0530002 0x11dc3b68bff00c6) (w 0x1d4c0ab875d0ed6 0xc003801d0046 0x1a2011c0530002 0x9e5ff84e1040a)) (q (w 0x23b44b1800502ed 0x2672002c6b50d52 0x7cc3038a370416 0x2f4401e829f0bee) (w 0xbbc1768005143e 0x39c07687df004e 0x1f243ea8a0701b2 0x1f143e787dd12a2))) (q (q (w 0x8c3a787730fa2 0x150c04b8007003a 0xc0008053093e 0x89c5014001826a) (w 0x24445cd87b50007 0x10145e680cf033e 0xb6412e80ef0116 0x1e025869c800b)) (q (w 0x7c04b8623029e 0xac270402381de 0x101c5b085f70f3a 0x2ec35a80230cce) (w 0x20cc3c0884112fa 0xb7c0028b29106e 0x1ec06d825d01c2 0x150c00f80ef0066)))))) (q (q (q (q (q (w 0x1600e85bb012e 0xbc28084110015 0x9e23b80268017 0x7400f800b03b9) (w 0xae1e3817e8017 0x4b44bf83c50061 0x41c012818b0f62 0x7c14380170926)) (q (w 0x2bbc04380b4805f 0xbc04b808d019a 0x7c143811305ea 0x2982018c001005f) (w 0x22c20283270076 0x221c3cf88671082 0x17dc4b0403384ba 0x101401d8721165a))) (q (q (w 0xcc57a825d0116 0x2a0400b8493012e 0x248c578801f00e6 0xcc0028b008067) (w 0x1601880011246 0xa1c012818b12fd 0x18340034031803e 0x25c324864d0c12)) (q (w 0x352003c0ef003e 0x28406b8b510946 0x2eb2019c01f012e 0xcc00e80ef08ee) (w 0x77404b8a410ffe 0x204c40187c5003e 0x140008805101e 0x2bd41de867a8067)))) (q (q (q (w 0x35c020817f070e 0x25c05080250062 0x2ed2018c01f050e 0x74077805b05c6) (w 0x7c0ee80330062 0x45808001000a 0x129401181468063 0x272400e806d01be)) (q (w 0x21844388669111a 0x1cc3ec889f1926 0xce04b801f0ece 0x1c84581800d0cd5) (w 0x25c5da82e311e6 0xcc5808a81003e 0x4d400080050062 0x3600f8014800b))) (q (q (w 0x17a00acb3910b5 0x87c03880150bb6 0x5c24984dd001a 0x560008005003e) (w 0x142c1e884350091 0x1b2457b842d08ba 0xe0415b86910d46 0x2bd405d808b071a)) (q (w 0x7407787211606 0x25c2b8801f002a 0x2c040008005001a 0x5600089230002) (w 0x19744908b5315e9 0x14bc22b81c10592 0x8441de800f04f2 0xe1c231817f04b6))))) (q (q (q (q (w 0x62c06b80410862 0x61c04b80a1004a 0x2a007c01f050e 0x2ed457a84770116) (w 0x14000809715e2 0x74077801d002a 0x540028001001e 0xb2005c0011602)) (q (w 0x482007c5830206 0x2040f9850d0d82 0x16a41c38431008e 0x150c0a5812d08d6) (w 0x9600f80170252 0x2bc5d3829d0351 0x143436486710cc2 0xe1c21880470102))) (q (q (w 0x52c096846b0b52 0x4a41718543012e 0xb6443801f002e 0x4a41d68273001d) (w 0x7c00b838101ae 0x3e04b872105c6 0x176c3c488590049 0x3c29f8a97005a)) (q (w 0xe0406b80e501d6 0x1c845818af50116 0x5c00f807915e2 0x3e04b8bb505c6) (w 0x2ed458180d915e9 0x3c00e80ef15e2 0x404b8a811602 0x248c00a800b000a)))) (q (q (q (w 0x26a000c1350002 0x1b243518bdb128e 0x7c04b80ef0176 0x2e01b8a80800b) (w 0x2da006c08f0019 0x314052819511ba 0xa1c00b811d0056 0x7c04b803f0152)) (q (w 0x240be8a81001f 0x2e000800b1942 0x2e00580a31501 0x4649e89c10021) (w 0x2acc348868b0cc2 0x25c5088a4105a6 0x27440280bd0012 0xa2c00580bd01de))) (q (q (w 0x137440440158002 0x9600b801f1096 0x5e401280291501 0x465080150386) (w 0x139c2ac40158016 0x2d545e38209077a 0x183c49088e50496 0x4e452086a30d3e)) (q (w 0xa2c0e480bd1422 0x27400a80970002 0x2e00088050016 0x25c0068037005d) (w 0x360008009003e 0x32840be800f15e1 0x2c0c4800d0012 0x28c57840098002)))))))) (q (q (q (q (q (w 0x400581890012 0x192430480108013 0x28445ae838d0492 0x3bc12e8097017a) (w 0x624575828b017a 0x4004809d0016 0x1374435400d812e 0x3e00b801f1096)) (q (w 0x5e4007802915e1 0x624650800d0386 0x3600080090016 0x117c02a847302e9) (w 0x2d54158824b08ba 0x176c5088b5d071a 0x192c490860d0d42 0x247c5ab865d0cbe))) (q (q (w 0x274575800d0706 0x3bc00581890012 0x7c6508153012e 0x401080bd0516) (w 0x2c4c29d85d28013 0x3d409680430792 0x15c15a811d01a6 0x12ea005c01f002e)) (q (w 0x19742088921015a 0x2a006c2c90f76 0x3413c80f51842 0x25c3b181c9002e) (w 0x7c0ee8a7b023a 0x1b24307804c8017 0x78c1118bc70c8a 0x35c07480c90102)))) (q (q (q (w 0x1ed404180890016 0x150c0e18ca504ba 0x1d4c3a480bd02fa 0xa2c0ee87630392) (w 0x328402b82b5012e 0x2e00b801f0002 0x5e442584dd1625 0x15c15a8a110016)) (q (w 0x400f8ca1002e 0x2449180090eba 0x139c4568bc68017 0xa642e283d50dda) (w 0x92412b818302a2 0x9e404b81c9003e 0x1044273827e801b 0x171401a8bc70b46))) (q (q (w 0x25c460893d1382 0x16942e2400f803e 0x195445681330dda 0x25c04081e3178e) (w 0x20c0064011803e 0x3c400786490022 0x23fc16382790162 0x29ec47080d10a46)) (q (w 0x842a1849f1422 0x7243a9875f0e92 0xa2c00f81dd0ec6 0xe0c23b8157012e) (w 0x1d7400080bd0016 0x4d400489230012 0x72004cc250003 0x2e06b80ef0742))))) (w 0x1cc39b8185012d 0x6c01f04ca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925312),(1,2434149150676715386801973941854242),(2,3800421135786149412895),(3,91579931256930750450360335),(4,1572928),(5,66195403932360796061032471),(6,72544183239510768956473375),(9,128652659474566),(11,152),(12,3568530311641635819797157393001582385713922080),(13,1917106),(14,14362787926),(15,115),(17,124825391296333052754780175),(19,37783396411919996394340384),(48,9187564044875917443254),(50,12323339315397743992863),(53,9150639008433979203639),(55,127008022642802),(75,46),(83,1121520566727778418),(85,15705358438),(93,1072090532207275337998464704534),(101,1657456611046203439),(106,279803768244540444497489870862),(108,2454426607009606124568040807063574),(113,1360219041746509859),(123,579424250811919991410277793906),(126,3894608915349111228849822491729942),(133,120407060095051),(134,193),(140,14698111115),(142,14698127515),(157,1466523),(166,86322065752154),(172,9187464955233519591538),(176,120410617757835),(177,1917075),(181,307039355139001662269479469084),(182,1049459124130234482),(204,74962034910267431640809586),(207,247723820377620494),(211,710650125183237498568891039776),(306,120410953375858),(340,411077715827796721407849408258558233034758),(341,134705409581170),(343,124808731189362),(346,136903761952921),(380,986406529451376754),(409,15704965174),(446,986407080079966322),(628,8634098664021563957402),(630,15705358563),(703,16644915320),(754,1917146),(772,3449143),(774,3514655),(829,23879015370789649801011222),(846,10551929453568162258970),(923,1917006),(962,279794095989347741577211330592),(972,1085496168627699916),(1047,15705047073),(1098,16108044400),(1143,11142297321521979711530),(1155,126457864577158),(1160,19647258394216945615552526),(1168,3481935),(1214,14508844000472858901004302),(1268,120410617782426),(1311,1121530463808970968),(1416,1916958),(1418,26296202859679909463449614),(1448,279803768724178316658479456278),(1453,1917024),(1456,11806425149670160719904),(1485,14508844018487257410486286),(1517,10551893420373096783894),(1554,15705047104),(1580,1917111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568486 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2e6c0d382d90005 0x2f6c0cf8b151222 0x1cdc23a808b080a 0x6c13c80ef01fa) (w 0x140c2dd889504ba 0x2d6c006801d012e 0x28fc4f482b48007 0x5c15582af0276)) (q (w 0x36030801b003e 0x42c06a40038006 0x225439b808b16a2 0x4740058b5b012e) (w 0xe0068003003e 0x3dc0b083e109b1 0x5c0ac82650026 0x360b1801f014e))) (q (q (w 0x176434e813102d5 0x18345b082a9041a 0x199c07188ef0032 0x8c003865f0196) (w 0x25f416486e1010a 0x3400e80ef0176 0x9743c282df05b2 0x2ac44a82790392)) (q (w 0x25c276801f0036 0x19ec39b400f8006 0xdf417c8387077a 0x7c04b80170926) (w 0x8342ec816a8023 0x38c477801916c2 0x8c00380cb0cce 0x25f437082df05b2)))) (q (q (q (w 0x72405d825d0f0a 0x6c055889504f2 0x4400e8097003e 0x3c0a9811d0016) (w 0x1e62003c003003e 0x5344f4890702da 0x124c132837d001a 0x13b424f801702b2)) (q (w 0x1439b400b803e 0x1c005801d0156 0xccc00080090006 0x42f240038002) (w 0xe0008b110006 0x13a2002c0011621 0x1454289838700ca 0x182449082c90382))) (q (q (w 0x9e45ed86270c52 0x4c39b811902da 0x25c03780d701f2 0x58c00d801f002e) (w 0x26035857e800f 0x2458a808b0e6d 0x6c13c8007003a 0xccc0018001012e)) (q (w 0x1e00085e50002 0x2406c80271081 0x3bc2bf8b5b0156 0x741998097184a) (w 0x4276801f0332 0x42f28003000e 0x462c4003800a 0x441740038006))))) (w 0x10d0006 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h72 h79 h95 h97 h103 h112 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568486 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4068,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1009 82),Z2014,Z3324⟩,⟨⟨Z315,Z4145,Z315,Z315⟩,Z1260,Z2236,Z3644⟩,⟨(R Z559 u79 79),Z1437,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨Z780,(R u98 Z1740 98),(R (R Z2909 u119 119) u128 128),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,Z2096,Z3458⟩,⟨⟨(R u72 Z402 72),(R Z4164 u126 126),(R u72 Z402 72),(R u72 Z402 72)⟩,(R u18 Z1299 18),(R u61 Z2282 61),Z3722⟩,⟨Z607,(R u95 Z1487 95),Z2655,Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z4113 u103 103) u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1129,(R u34 Z2134 34),Z3506⟩,⟨(R u65 Z443 65),Z1341,Z2331,Z3784⟩,⟨Z652,Z1528,Z2699,Z3957⟩,⟨Z917,Z1886,(R (R Z3092 u59 59) u64 64),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4129,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1200,Z2198,Z3579⟩,⟨Z520,Z1400,(R (R Z2458 u47 47) u64 64),Z3832⟩,⟨Z714,(R (R Z1629 u31 31) u64 64),Z2778,(R Z3974 u79 79)⟩,⟨Z963,(R u98 Z1936 98),(R u63 (R u61 Z3136 61) 63),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2028,Z3333⟩,⟨⟨Z319,(R Z4152 u126 126),Z319,Z319⟩,Z1271,Z2249,Z3680⟩,⟨Z588,Z1441,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z787,Z1751,Z2922,Z3997⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4099,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),Z2106,Z3464⟩,⟨Z406,(R u18 Z1306 18),(R u61 Z2295 61),Z3758⟩,⟨Z615,Z1501,Z2673,(R Z3939 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z2989,Z4020⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4117,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3539⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),Z2341,Z3792⟩,⟨Z664,Z1538,(R u61 Z2720 61),(R Z3961 u79 79)⟩,⟨Z935,(R (R Z1900 u97 97) u103 103),Z3111,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4133 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨Z528,Z1404,Z2513,Z3849⟩,⟨Z720,(R Z1658 u128 128),Z2795,(R Z3978 u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R u63 (R u61 Z3140 61) 63),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z2064,Z3359⟩,⟨⟨(R u72 Z332 72),Z4156,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1282,Z2258,Z3688⟩,⟨Z595,(R u61 Z1456 61),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R u72 Z814 72),Z1780,Z2946,Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4105 u103 103) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),(R Z2115 u97 97),Z3489⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2311,Z3762⟩,⟨Z619,Z1510,Z2681,Z3945⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z3001,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1166 95),(R u98 Z2163 98),Z3553⟩,⟨Z497,(R u95 Z1373 95),Z2345,Z3800⟩,⟨(R Z670 u79 79),(R u127 (R u95 Z1586 95) 127),(R (R Z2747 u119 119) u125 125),(R Z3965 u79 79)⟩,⟨Z940,(R u34 Z1906 34),(R Z3121 u123 123),Z4042⟩⟩,⟨⟨⟨Z281,(R Z4137 u112 112),Z281,Z281⟩,(R u72 Z1225 72),Z2224,Z3619⟩,⟨Z532,Z1413,(R Z2539 u97 97),Z3861⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),Z2859,Z3982⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),(R u61 Z3184 61),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z2080,Z3441⟩,⟨⟨(R u72 Z385 72),Z4160,(R u72 Z385 72),(R u72 Z385 72)⟩,Z1288,(R Z2270 u112 112),Z3706⟩,⟨Z601,(R u61 Z1467 61),Z2647,Z3929⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1794 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4109 u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3496⟩,⟨(R u1 Z426 1),(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3769⟩,⟨Z632,Z1515,Z2692,Z3951⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R Z3017 u126 126),Z4029⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4125,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,(R (R Z2191 u47 47) u59 59),Z3572⟩,⟨Z513,Z1395,(R (R Z2381 u112 112) u126 126),Z3828⟩,⟨Z695,(R u127 (R u95 Z1597 95) 127),(R (R Z2752 u119 119) u125 125),(R Z3970 u79 79)⟩,⟨Z952,(R u34 Z1917 34),(R u63 (R u61 Z3126 61) 63),Z4046⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4141,(R u72 Z288 72),(R u72 Z288 72)⟩,Z1235,Z2230,Z3635⟩,⟨Z547,Z1430,(R u34 (R u18 Z2561 18) 34),Z3865⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),Z3986⟩,⟨(R u82 Z998 82),(R (R Z1983 u47 47) u55 55),(R Z3203 u64 64),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4069,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1011 82),Z2016,Z3325⟩,⟨⟨Z316,Z4147,Z316,Z316⟩,Z1265,Z2240,Z3661⟩,⟨(R Z564 u79 79),Z1438,Z2594,Z3874⟩,⟨Z781,(R u98 Z1742 98),(R (R Z2910 u119 119) u128 128),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,Z2097,Z3460⟩,⟨⟨(R u72 Z403 72),Z4165,(R u72 Z403 72),(R u72 Z403 72)⟩,(R u18 Z1302 18),(R u61 Z2284 61),Z3724⟩,⟨Z612,Z1490,Z2656,Z3936⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2965,Z4017⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4114,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1135,(R u98 Z2145 98),Z3517⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),Z2332,Z3787⟩,⟨Z653,Z1529,Z2700,Z3958⟩,⟨Z922,Z1887,(R (R Z3093 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u72 Z1211 72),Z2211,Z3602⟩,⟨Z522,Z1401,(R (R Z2459 u47 47) u64 64),Z3842⟩,⟨Z716,(R (R Z1630 u31 31) u64 64),Z2782,(R Z3975 u79 79)⟩,⟨Z964,(R u98 Z1937 98),(R u63 (R u61 Z3137 61) 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1026,(R u72 Z2053 72),Z3335⟩,⟨⟨Z320,Z4153,Z320,Z320⟩,Z1274,Z2252,Z3683⟩,⟨Z590,Z1442,(R (R Z2619 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z790,Z1752,(R u61 Z2930 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4101 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),Z2109,Z3465⟩,⟨(R u1 Z411 1),(R u82 Z1316 82),(R u61 Z2296 61),Z3759⟩,⟨Z616,Z1502,Z2678,(R Z3940 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2990,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3540⟩,⟨(R u65 Z452 65),(R u95 Z1368 95),Z2342,Z3793⟩,⟨(R Z665 u79 79),Z1540,Z2732,(R Z3962 u79 79)⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),(R (R Z3118 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨Z244,(R Z4134 u112 112),Z244,Z244⟩,(R u72 Z1218 72),(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨Z529,Z1406,Z2525,Z3854⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R Z2801 u126 126),(R Z3979 u79 79)⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R u61 Z3149 61),(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4077,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,Z2067,Z3388⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4157 u126 126),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1285,Z2259,Z3697⟩,⟨Z597,(R u61 Z1457 61),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z815,Z1781,Z2947,Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4106 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),Z2117,Z3491⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),Z2320,Z3763⟩,⟨Z620,Z1512,Z2682,Z3946⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z3007,Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1178 u119 119),Z2166,Z3559⟩,⟨Z498,(R u95 Z1379 95),Z2362,Z3813⟩,⟨Z671,(R u127 (R u95 Z1588 95) 127),(R (R Z2748 u119 119) u125 125),(R Z3966 u79 79)⟩,⟨Z941,(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨Z282,(R Z4138 u112 112),Z282,Z282⟩,(R u72 Z1227 72),Z2226,Z3620⟩,⟨Z541,Z1423,(R u34 (R u18 Z2551 18) 34),Z3862⟩,⟨(R Z745 u31 31),(R u34 Z1720 34),(R (R Z2880 u55 55) u64 64),Z3983⟩,⟨(R u18 Z983 18),Z1955,(R u61 Z3185 61),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4083,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,Z2089,Z3445⟩,⟨⟨(R u72 Z391 72),(R Z4161 u126 126),(R u72 Z391 72),(R u72 Z391 72)⟩,(R u18 Z1290 18),(R Z2271 u112 112),Z3716⟩,⟨Z604,(R u95 Z1475 95),Z2652,Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4110 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3498⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3771⟩,⟨Z643,Z1516,Z2693,(R Z3952 u112 112)⟩,⟨(R u82 Z912 82),Z1850,Z3071,Z4030⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4126,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1189,(R (R Z2193 u47 47) u59 59),Z3575⟩,⟨Z515,Z1397,Z2448,Z3829⟩,⟨Z698,(R u95 (R Z1600 u79 79) 95),Z2753,(R Z3971 u79 79)⟩,⟨Z953,(R u34 Z1918 34),(R u63 (R u61 Z3127 61) 63),Z4047⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,Z1236,Z2231,Z3637⟩,⟨Z548,Z1432,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1736 98),Z2898,Z3987⟩,⟨(R u82 Z999 82),(R (R Z1984 u47 47) u55 55),Z3317,(R Z4064 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4070 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),Z2019,Z3327⟩,⟨⟨Z317,Z4148,Z317,Z317⟩,Z1267,Z2241,Z3665⟩,⟨Z565,Z1439,Z2604,Z3875⟩,⟨Z783,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,Z3995⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),Z2102,Z3462⟩,⟨⟨(R u72 Z404 72),(R Z4166 u126 126),(R u72 Z404 72),(R u72 Z404 72)⟩,(R u18 Z1303 18),(R u61 Z2286 61),Z3730⟩,⟨Z613,(R Z1498 u125 125),Z2670,Z3937⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2978,Z4018⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4115 u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3524⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),Z2333,Z3789⟩,⟨Z654,Z1532,(R u61 Z2708 61),Z3959⟩,⟨Z924,Z1888,(R (R Z3094 u59 59) u64 64),Z4035⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4131,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨Z524,Z1402,(R (R Z2460 u47 47) u64 64),Z3847⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2783,(R Z3976 u79 79)⟩,⟨Z967,(R u98 Z1938 98),(R u63 (R u61 Z3138 61) 63),(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4074,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,(R u72 Z2056 72),Z3337⟩,⟨⟨(R Z321 u8 8),Z4154,(R Z321 u8 8),(R Z321 u8 8)⟩,Z1277,Z2253,Z3684⟩,⟨Z593,Z1447,(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨Z793,Z1763,(R u61 Z2931 61),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4103 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),(R Z2112 u97 97),Z3467⟩,⟨(R u1 Z414 1),(R u82 Z1319 82),Z2307,Z3760⟩,⟨Z617,Z1503,Z2679,Z3943⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2994,Z4023⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4119,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1157 95),(R u98 Z2160 98),Z3542⟩,⟨Z455,Z1370,Z2343,Z3794⟩,⟨(R Z667 u79 79),(R Z1548 u126 126),Z2736,(R Z3963 u79 79)⟩,⟨Z937,(R (R Z1904 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),Z4040⟩⟩,⟨⟨⟨Z247,(R Z4135 u112 112),Z247,Z247⟩,(R u72 Z1222 72),(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨Z530,Z1407,(R Z2537 u97 97),Z3858⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R Z2804 u126 126),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R u61 Z3182 61),Z4057⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4078 u126 126),Z88,Z88⟩,Z1058,Z2068,Z3434⟩,⟨⟨(R u72 Z380 72),Z4158,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1286,Z2265,Z3703⟩,⟨Z599,(R u61 Z1465 61),(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨(R u72 Z817 72),Z1782,Z2948,Z4008⟩⟩,⟨⟨⟨Z139,(R Z4107 u103 103),Z139,Z139⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3493⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨Z621,Z1513,Z2690,(R Z3949 u103 103)⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R Z3012 u126 126),Z4027⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4123 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,Z2170,Z3560⟩,⟨(R Z510 u66 66),(R Z1391 u123 123),Z2364,Z3823⟩,⟨Z690,(R u127 (R u95 Z1592 95) 127),(R (R Z2750 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨Z949,(R u34 Z1911 34),(R Z3123 u128 128),Z4044⟩⟩,⟨⟨⟨Z283,(R Z4139 u112 112),Z283,Z283⟩,(R u72 Z1228 72),Z2228,Z3632⟩,⟨Z542,Z1424,(R u34 (R u18 Z2557 18) 34),Z3863⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1723 34),(R (R Z2881 u55 55) u64 64),Z3984⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),(R u61 Z3186 61),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4085 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,Z2091,Z3449⟩,⟨⟨(R u72 Z400 72),Z4162,(R u72 Z400 72),(R u72 Z400 72)⟩,(R u18 Z1293 18),(R Z2275 u112 112),Z3719⟩,⟨Z605,(R u95 Z1484 95),Z2653,(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R (R Z2961 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨Z175,(R Z4111 u103 103),Z175,Z175⟩,(R u82 Z1121 82),(R u34 Z2131 34),Z3500⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),Z2329,Z3773⟩,⟨Z650,Z1525,Z2696,Z3955⟩,⟨(R u82 Z914 82),Z1852,Z3087,Z4031⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4127,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1191,(R (R Z2195 u47 47) u59 59),Z3577⟩,⟨Z518,Z1398,Z2453,Z3830⟩,⟨Z703,Z1606,Z2767,(R (R Z3972 u79 79) u112 112)⟩,⟨Z961,(R u34 Z1922 34),(R u63 (R u61 Z3128 61) 63),Z4048⟩⟩,⟨⟨⟨Z300,Z4143,Z300,Z300⟩,Z1239,Z2233,Z3639⟩,⟨Z554,Z1433,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z777,(R u98 Z1737 98),(R (R Z2906 u119 119) u128 128),Z3988⟩,⟨(R u82 Z1000 82),Z2011,Z3318,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4071,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z2025,Z3328⟩,⟨⟨Z318,(R Z4151 u126 126),Z318,Z318⟩,Z1268,Z2242,Z3670⟩,⟨Z571,Z1440,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z784,Z1746,(R u61 Z2919 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4097,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1081 18),Z2103,Z3463⟩,⟨⟨(R u72 Z405 72),(R Z4167 u126 126),(R u72 Z405 72),(R u72 Z405 72)⟩,(R u18 Z1305 18),(R u61 Z2293 61),Z3756⟩,⟨Z614,Z1500,Z2671,Z3938⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2981,Z4019⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3536⟩,⟨(R u65 Z449 65),(R (R Z1366 u31 31) u59 59),Z2339,Z3791⟩,⟨Z663,Z1534,(R u61 Z2709 61),(R Z3960 u126 126)⟩,⟨Z926,Z1898,(R (R Z3096 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4132 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u72 Z1214 72),(R Z2218 u111 111),Z3614⟩,⟨Z525,Z1403,Z2488,Z3848⟩,⟨Z719,(R u95 Z1637 95),Z2789,(R Z3977 u79 79)⟩,⟨Z970,(R u98 Z1942 98),(R u63 (R u61 Z3139 61) 63),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4075,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1048,(R (R Z2058 u103 103) u112 112),Z3339⟩,⟨⟨(R u72 Z329 72),Z4155,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1280,Z2257,Z3686⟩,⟨Z594,(R u61 Z1454 61),Z2623,Z3922⟩,⟨Z796,Z1770,Z2932,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),(R Z2114 u97 97),Z3488⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2309,Z3761⟩,⟨Z618,Z1504,Z2680,Z3944⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2995,Z4024⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u95 Z1160 95),(R u98 Z2161 98),Z3543⟩,⟨Z486,(R u95 Z1372 95),Z2344,Z3799⟩,⟨(R Z668 u79 79),(R u127 (R u95 Z1583 95) 127),Z2745,(R Z3964 u79 79)⟩,⟨Z938,Z1905,(R (R Z3120 u123 123) u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4136 u112 112),(R u72 Z275 72),(R u72 Z275 72)⟩,(R u72 Z1224 72),Z2223,Z3618⟩,⟨Z531,Z1412,(R Z2538 u97 97),Z3860⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R Z2805 u126 126),Z3981⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R u61 Z3183 61),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4079 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1059,Z2076,Z3439⟩,⟨⟨(R u72 Z383 72),Z4159,(R u72 Z383 72),(R u72 Z383 72)⟩,Z1287,Z2269,Z3704⟩,⟨Z600,(R u61 Z1466 61),(R (R Z2646 u119 119) u123 123),(R Z3928 u103 103)⟩,⟨(R u72 Z820 72),Z1792,Z2958,Z4009⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4108 u103 103),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u82 Z1113 82),(R u34 Z2122 34),Z3495⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z630,Z1514,Z2691,Z3950⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R Z3016 u126 126),Z4028⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4124 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1184,Z2174,Z3561⟩,⟨Z512,Z1394,(R (R Z2376 u112 112) u126 126),Z3826⟩,⟨Z694,(R u127 (R u95 Z1594 95) 127),(R Z2751 u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨Z950,(R u34 Z1916 34),(R u63 (R u61 Z3125 61) 63),Z4045⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z4140 u112 112) u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1230,Z2229,Z3633⟩,⟨Z546,Z1429,(R u34 (R u18 Z2560 18) 34),Z3864⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),Z3985⟩,⟨(R u82 Z997 82),(R (R Z1982 u47 47) u55 55),(R u61 Z3187 61),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1070,Z2093,Z3452⟩,⟨⟨(R u72 Z401 72),Z4163,(R u72 Z401 72),(R u72 Z401 72)⟩,(R u18 Z1297 18),Z2276,Z3721⟩,⟨Z606,(R u95 Z1485 95),Z2654,Z3934⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R Z2963 u125 125),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z176,(R Z4112 u103 103),Z176,Z176⟩,Z1126,(R u34 Z2132 34),Z3505⟩,⟨(R u65 Z441 65),Z1337,Z2330,Z3774⟩,⟨Z651,Z1527,Z2697,Z3956⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,Z3091,Z4032⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4128,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3578⟩,⟨Z519,Z1399,(R (R Z2456 u47 47) u64 64),Z3831⟩,⟨Z711,Z1617,Z2768,(R Z3973 u79 79)⟩,⟨Z962,(R u98 Z1932 98),(R u63 (R u61 Z3135 61) 63),(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z314,Z4144,Z314,Z314⟩,Z1247,Z2235,Z3641⟩,⟨Z558,Z1436,(R u98 (R u82 Z2586 82) 98),Z3872⟩,⟨Z778,(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),Z3989⟩,⟨(R u82 Z1007 82),Z2013,Z3321,(R Z4067 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
