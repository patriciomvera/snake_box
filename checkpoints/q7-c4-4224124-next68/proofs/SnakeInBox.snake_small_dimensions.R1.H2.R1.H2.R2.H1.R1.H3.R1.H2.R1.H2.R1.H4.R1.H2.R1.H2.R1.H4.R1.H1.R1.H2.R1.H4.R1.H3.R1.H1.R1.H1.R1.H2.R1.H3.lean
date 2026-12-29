import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1428682 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439015923739) (lf 66528037642313) (lf 85772107743256)) (node (lf 116560313417877) (lf 12027664485213765386246) (lf 13872528070710259515480) (lf 14631067738)) (node (lf 53328528777241) (lf 14564368595) (lf 3408159) (lf 917571)) (node (lf 7315267629) (lf 68725987057693) (lf 3424615) (lf 7315267629))) (node (node (lf 13355901063) (lf 68723570810909) (lf 139104127393965) (lf 10201464856)) (node (lf 14563942553) (lf 12175256454401242972170) (lf 68727329366109) (lf 704558)) (node (lf 106113677893777) (lf 103367511432038939215151174) (lf 3522863) (lf 123159932829786)) (node (lf 11142112670088899674126) (lf 139103322218653) (lf 3391859) (lf 11142112670088899674126))) (node (node (lf 112161729937549) (lf 139100905971869) (lf 134706483585203) (lf 10469900316)) (node (lf 102265185861787) (lf 14027415695) (lf 1056831) (lf 123157785346106)) (node (lf 1859747) (lf 136904298930377) (lf 3227973) (lf 138553498501216)) (node (lf 11289668610479358230546) (lf 106390194929469984315408416) (lf 3375485) (lf 11289668610479358230546))) (node (node (lf 97316511015053) (lf 1630403) (lf 139104664576213) (lf 10604036126)) (node (lf 86441664369572064459407374) (lf 123709085524113) (lf 3260675) (lf 1572966)) (node (lf 3288670247) (lf 121510733373595) (lf 3391835) (lf 16241279082)) (node (lf 1466519) (lf 860261) (lf 10939924496) (lf 1466519)))) (node (node (node (lf 1105927) (lf 94905178124557991190806554) (lf 128108407095464) (lf 10200924184)) (node (lf 47830836387863) (lf 5436416071) (lf 8389615731) (lf 1335398)) (node (lf 88521357631633) (lf 16443449557) (lf 3522847) (lf 16644595832)) (node (lf 15906218155) (lf 123709890977997) (lf 3441003) (lf 15906218155))) (node (node (lf 13745036271623) (lf 106115557187757) (lf 62129722499121) (lf 86871887822876)) (node (lf 17044376608779) (lf 6241755211) (lf 114852675792889672658288700) (lf 1876014)) (node (lf 123705863905425) (lf 66526426882133) (lf 3326259) (lf 14630600794)) (node (lf 62125695688749) (lf 6510338135) (lf 3539315) (lf 62125695688749))) (node (node (lf 25839664226311) (lf 9298023808193998979228) (lf 133605831098546) (lf 10603487262)) (node (lf 51131384569877) (lf 1663119) (lf 974943) (lf 12483117114)) (node (lf 1482915) (lf 1794139) (lf 3211591) (lf 917605)) (node (lf 16308986035) (lf 123709823844560) (lf 3473789) (lf 16308986035))) (node (node (lf 7674638256168252850316) (lf 11953940565911115726914) (lf 9150688575524852891828) (lf 136350046027806)) (node (lf 87971601793174) (lf 63228026216531) (lf 3416479) (lf 16644571256)) (node (lf 1450153) (lf 120960977551514) (lf 3318163) (lf 16643981424)) (node (lf 1581225) (lf 1941733) (lf 13087408144) (lf 1581225)))) (node (node (node (lf 4765048839) (lf 103366643761306) (lf 13355992207901063725098) (lf 13087473688)) (node (lf 10671562903) (lf 15638012103) (lf 8255332459) (lf 1335408)) (node (lf 106113677910169) (lf 52232775721043) (lf 3326245) (lf 827478)) (node (lf 12684992653) (lf 121510733455517) (lf 3375473) (lf 12684992653))) (node (node (lf 110511187370119) (lf 103916399599773) (lf 13577380161131920359472) (lf 12886179868)) (node (lf 32437673615379) (lf 14027432139) (lf 139104597410012) (lf 16241279022)) (node (lf 8264866511433774596240) (lf 66526426882073) (lf 3473723) (lf 138553095848026)) (node (lf 62125695639569) (lf 6376054815) (lf 3375481) (lf 62125695639569))) (node (node (lf 9961448974183116652550) (lf 12953559217) (lf 66528306159669) (lf 12886196254)) (node (lf 6936696433977169445004) (lf 62127843418129) (lf 8658067577) (lf 138550948364346)) (node (lf 1876141) (lf 67626206978075) (lf 3342667) (lf 16912449637)) (node (lf 7852236853) (lf 1859683) (lf 3441023) (lf 7852236853))) (node (node (lf 3422740499) (lf 1745097) (lf 8121147495) (lf 12482723875)) (node (lf 1318945) (lf 102158438020455122562727954) (lf 3547567) (lf 14630469699)) (node (lf 58827026571307) (lf 53332555817037) (lf 3473761) (lf 138555109113976)) (node (lf 2039977) (lf 57731273252903) (lf 9664503824) (lf 2039977)))) (node (node (node (lf 10134610055) (lf 68723570860085) (lf 62129722712141) (lf 10201374744)) (node (lf 48929945346057) (lf 8560262142083443769480) (lf 8255266875) (lf 12482723886)) (node (lf 123708011454623) (lf 52232775721031) (lf 3359023) (lf 917590)) (node (lf 26941189349415) (lf 139103322218709) (lf 3482023) (lf 26941189349415))) (node (node (lf 5033385995) (lf 139101174472885) (lf 111830139851395719213367378) (lf 123155772080156)) (node (lf 102815008792731) (lf 14832771277) (lf 1139544861982818492) (lf 12482797626)) (node (lf 811043) (lf 66526963769369) (lf 3350935) (lf 15033253984)) (node (lf 105564995944592) (lf 106390194929471084095537232) (lf 3473785) (lf 105564995944592))) (node (node (lf 10671480967) (lf 581699) (lf 68727597867061) (lf 119857371365406)) (node (lf 18144022454295) (lf 14027432081) (lf 8658034785) (lf 14631305306)) (node (lf 56628003266567) (lf 104576584825608357357895706) (lf 3424599) (lf 16241279078)) (node (lf 1548469) (lf 106994141370980030466244642) (lf 83572547584016) (lf 1548469))) (node (node (lf 15944596496403) (lf 1026937276964864194) (lf 7986798679) (lf 1597603)) (node (lf 18144022437905) (lf 1089990970819895490) (lf 3522833) (lf 1876163)) (node (lf 90067113590792198824411146) (lf 68725718605853) (lf 3162467) (lf 90067113590792198824411146)) (node (lf 12953395353) (lf 1908841) (lf 9664593936) (lf 12953395353))))) (node (node (node (node (lf 1335431) (lf 94905178124558541550665770) (lf 66528037642281) (lf 86871619387416)) (node (lf 1237015) (lf 12027736542807803314182) (lf 13872528070710259417176) (lf 15033172003)) (node (lf 53328528777233) (lf 14832804051) (lf 3440927) (lf 1597552)) (node (lf 11879686315) (lf 68725718556701) (lf 3457383) (lf 11879686315))) (node (node (lf 13356032135) (lf 68723570745373) (lf 130307430383788) (lf 133051108442136)) (node (lf 7969714099905612644488) (lf 14698520779) (lf 68727329235005) (lf 14630469678)) (node (lf 123705863938193) (lf 103367511432038939215151126) (lf 3162419) (lf 14630559834)) (node (lf 11142112670088899641358) (lf 8265136760400524181660) (lf 3424627) (lf 11142112670088899641358))) (node (node (lf 112161730035853) (lf 139100905906333) (lf 134156727894226) (lf 133051376877596)) (node (lf 119857371906203) (lf 1712327) (lf 1007735) (lf 12483076154)) (node (lf 10773348927599370633250) (lf 123709622395033) (lf 3293509) (lf 1876070)) (node (lf 11289920812058490978322) (lf 123709890961569) (lf 3391869) (lf 11289920812058490978322))) (node (node (lf 114909770817673) (lf 1663171) (lf 139104664576181) (lf 10604068894)) (node (lf 88521357615255) (lf 1728595) (lf 3293443) (lf 1572970)) (node (lf 7046766631) (lf 120410684874907) (lf 3440987) (lf 16643981418)) (node (lf 11946737814) (lf 958565) (lf 9664053264) (lf 11946737814)))) (node (node (node (lf 2617368583) (lf 103916399648923) (lf 59930565173323) (lf 102264782405656)) (node (lf 47830433718279) (lf 7047028807) (lf 8389615723) (lf 868387)) (node (lf 106113677910173) (lf 14564368533) (lf 3178789) (lf 16913031292)) (node (lf 12685025453) (lf 139103322218715) (lf 3457387) (lf 12685025453))) (node (node (lf 22541666230281) (lf 106115557187741) (lf 13577380161132188991568) (lf 10940022812)) (node (lf 32437673631771) (lf 7315497035) (lf 114852675792889672121417788) (lf 835630)) (node (lf 123708011454617) (lf 53332287348809) (lf 3359035) (lf 14630649946)) (node (lf 26941189333009) (lf 6510338079) (lf 3309941) (lf 26941189333009))) (node (node (lf 25840603766799) (lf 4228341807) (lf 2007157) (lf 10940039198)) (node (lf 103914654638235) (lf 114362766901390) (lf 974911) (lf 12483166266)) (node (lf 1417385) (lf 51133398278219) (lf 3293511) (lf 1876080)) (node (lf 1089973376486105250) (lf 123709823844512) (lf 3359103) (lf 1089973376486105250))) (node (node (lf 7674638256168252850312) (lf 1646787) (lf 9298262528114529304756) (lf 138549069316126)) (node (lf 87971601793166) (lf 63227757748243) (lf 3449251) (lf 16913006716)) (node (lf 1384585) (lf 120410617757850) (lf 3375457) (lf 16912449648)) (node (lf 1581209) (lf 2007269) (lf 9664380944) (lf 1581209)))) (node (node (node (lf 9597689991) (lf 102816283967642) (lf 13355992207350703931434) (lf 10201251864)) (node (lf 10268893319) (lf 14564335817) (lf 8255332443) (lf 16241680498)) (node (lf 123705863954585) (lf 48934106587207) (lf 3211559) (lf 1876054)) (node (lf 15906349229) (lf 139103053766861) (lf 3408241) (lf 15906349229))) (node (node (lf 900812294652502150) (lf 139100906021037) (lf 1990771) (lf 13087506460)) (node (lf 32437673615371) (lf 14832738507) (lf 139104597409980) (lf 16643981358)) (node (lf 319523) (lf 53332287332377) (lf 3506491) (lf 15033213024)) (node (lf 106114751766673) (lf 1843297) (lf 3408249) (lf 106114751766673))) (node (node (lf 87420906365063) (lf 12953559201) (lf 68727329415253) (lf 10603749406)) (node (lf 8117414157133615939724) (lf 62128917192777) (lf 8658067569) (lf 1572931)) (node (lf 1026919682631073954) (lf 67626072694811) (lf 3162451) (lf 16913309820)) (node (lf 1482931) (lf 63229100089443) (lf 3473791) (lf 1482931))) (node (node (lf 5570224147) (lf 1876169) (lf 8121147479) (lf 12483584058)) (node (lf 18144022470681) (lf 133605361361107) (lf 3383707) (lf 14631329882)) (node (lf 58827831894059) (lf 68725987057755) (lf 3490145) (lf 58827831894059)) (node (lf 2039961) (lf 13208400238713586335814) (lf 15369109520) (lf 2039961)))) (node (node (node (lf 11208351879) (lf 33539064438813) (lf 68727060930637) (lf 15369175064)) (node (lf 10330573015638421454868) (lf 1663051) (lf 8255135803) (lf 1572910)) (node (lf 88521223381137) (lf 65426915254295) (lf 3408175) (lf 16241279062)) (node (lf 34637904994343) (lf 123709890928797) (lf 3506545) (lf 34637904994343))) (node (node (lf 5033517067) (lf 106115557073053) (lf 111830139851395719213367346) (lf 15369207836)) (node (lf 120407194837147) (lf 15906513101) (lf 1056891) (lf 13087752250)) (node (lf 1368227) (lf 66526426767385) (lf 3547567) (lf 15033303136)) (node (lf 105564995911824) (lf 106390194929471084095537184) (lf 3539321) (lf 105564995911824))) (node (node (lf 44531361898505) (lf 614467) (lf 112434676557187076642734132) (lf 123155906297886)) (node (lf 86441664369572614550798358) (lf 15101206729) (lf 8657969249) (lf 15033958496)) (node (lf 10847144904496058220550) (lf 104576584825607806998102042) (lf 3490135) (lf 16643981414)) (node (lf 2007221) (lf 125359560868002) (lf 85771570872336) (lf 2007221))) (node (node (lf 29139004497941) (lf 1630279) (lf 2039929) (lf 704547)) (node (lf 53328528793625) (lf 6241820755) (lf 3424537) (lf 1597542)) (node (lf 11544125602) (lf 68725987057749) (lf 3342691) (lf 11544125602)) (node (lf 16711688345) (lf 66528037642343) (lf 133050571571216) (lf 16711688345))))) (node (node (node (node (lf 1597575) (lf 94905178124558541550665754) (lf 136904835670185) (lf 10200834072)) (node (lf 47830433718291) (lf 13490512007) (lf 16712114393) (lf 15033720928)) (node (lf 53328528744465) (lf 16443416787) (lf 3473695) (lf 16241279043)) (node (lf 12684992683) (lf 68725718491165) (lf 3359083) (lf 12684992683))) (node (node (lf 7305658333200028598407) (lf 11658617006051033448476) (lf 70926084186217) (lf 136349643374616)) (node (lf 1269787) (lf 119860459299010) (lf 114852675792889672658419804) (lf 15033172014)) (node (lf 123708011454621) (lf 103367511432038939215052822) (lf 3277107) (lf 15369715802)) (node (lf 11142112669538808283150) (lf 9298154428528259072156) (lf 3473779) (lf 11142112669538808283150))) (node (node (lf 1171471) (lf 7084401006900703232156) (lf 134156727894194) (lf 136349911810076)) (node (lf 119859250954395) (lf 1712271) (lf 1007711) (lf 15369453626)) (node (lf 1384611) (lf 136904298930329) (lf 3342661) (lf 868453)) (node (lf 12550840499) (lf 123709890896033) (lf 3416479) (lf 12550840499))) (node (node (lf 6493974569610265067656) (lf 1728707) (lf 139104933028053) (lf 10604118046)) (node (lf 87421577519247) (lf 63227757764691) (lf 3326211) (lf 1572976)) (node (lf 7046832169) (lf 120960977617098) (lf 3473755) (lf 16912449642)) (node (lf 1581237) (lf 1876195) (lf 102264245534736) (lf 1581237)))) (node (node (node (lf 2617434119) (lf 103366643826858) (lf 13355992207901063921738) (lf 12886147096)) (node (lf 47830836371475) (lf 7047028745) (lf 8389615707) (lf 1335402)) (node (lf 123705863954589) (lf 16443482325) (lf 3260709) (lf 14630469718)) (node (lf 11879686285) (lf 123709890977949) (lf 3244397) (lf 11879686285))) (node (node (lf 40133852274697) (lf 139101174472891) (lf 13577380161132188991536) (lf 10469359644)) (node (lf 50029859676187) (lf 7315628109) (lf 139104664527069) (lf 868398)) (node (lf 123708011454609) (lf 66526963769431) (lf 3391803) (lf 133055537627226)) (node (lf 62125695688745) (lf 6376087639) (lf 3342709) (lf 62125695688745))) (node (node (lf 25840603750411) (lf 4228341791) (lf 68727597867123) (lf 10603577374)) (node (lf 121506840682651) (lf 1712209) (lf 778303) (lf 133053390143546)) (node (lf 1482921) (lf 67626206978131) (lf 3342663) (lf 16242221170)) (node (lf 4094074931) (lf 123709823778976) (lf 3383707) (lf 4094074931))) (node (node (lf 1543675923) (lf 1745091) (lf 9298276040562678857908) (lf 376867)) (node (lf 87971601760398) (lf 63228026183699) (lf 3482023) (lf 704579)) (node (lf 1908905) (lf 1810525) (lf 3408225) (lf 136355683172466)) (node (lf 2040001) (lf 57731273482311) (lf 119856431841296) (lf 2040001)))) (node (node (node (lf 10134560903) (lf 1548349) (lf 1941613) (lf 119856968712216)) (node (lf 10671546503) (lf 14027399305) (lf 8255332411) (lf 16644333688)) (node (lf 106113677910161) (lf 65426915254355) (lf 3326247) (lf 835670)) (node (lf 15906218125) (lf 121510733389981) (lf 3441009) (lf 15906218125))) (node (node (lf 900812294652559497) (lf 139100906021021) (lf 64329148555315) (lf 10469687324)) (node (lf 50029859659787) (lf 15906480331) (lf 139104597278908) (lf 16912449582)) (node (lf 352291) (lf 66526426865689) (lf 3522875) (lf 15369764960)) (node (lf 106114751733905) (lf 53332555800657) (lf 3424633) (lf 106114751733905))) (node (node (lf 9731956871) (lf 12953460897) (lf 68727329415221) (lf 13087522846)) (node (lf 8117414157133615890572) (lf 62128917192721) (lf 8658067553) (lf 1597632)) (node (lf 1368103) (lf 104576584825608357357961290) (lf 3359063) (lf 868454)) (node (lf 12685058227) (lf 106993846205060452603936802) (lf 3506559) (lf 12685058227))) (node (node (lf 3422773267) (lf 1745101) (lf 7986896999) (lf 1572899)) (node (lf 18144022470673) (lf 119860996235458) (lf 3326223) (lf 15033172035)) (node (lf 58827026554891) (lf 53332555816989) (lf 3514795) (lf 58827026554891)) (node (lf 12953493657) (lf 13208400238713586335782) (lf 9664512016) (lf 12953493657)))) (node (node (node (lf 13355835527) (lf 68723570860077) (lf 68727060930605) (lf 10201382936)) (node (lf 10330573015638421454856) (lf 58829979623499) (lf 2072701) (lf 548910)) (node (lf 106113677893785) (lf 47834326425623) (lf 3457327) (lf 16643981398)) (node (lf 34637770743847) (lf 139103322218701) (lf 3539313) (lf 34637770743847))) (node (node (lf 24740957921293) (lf 139101174472877) (lf 111830139851395719213236274) (lf 10469818396)) (node (lf 120409073885339) (lf 15906611405) (lf 1056887) (lf 12482953274)) (node (lf 1400995) (lf 136904298930389) (lf 3178821) (lf 133055940280416)) (node (lf 1466419) (lf 106390194929471084095471648) (lf 3187075) (lf 1466419))) (node (node (lf 82209907429036952849072140) (lf 680003) (lf 139104933028083) (lf 10604027934)) (node (lf 86441664369572614550798350) (lf 14027399313) (lf 3162371) (lf 1572965)) (node (lf 11342766215) (lf 121510733439179) (lf 3539287) (lf 16912449638)) (node (lf 16443220149) (lf 1089996469384528034) (lf 86871082516496) (lf 16443220149))) (node (node (lf 46731190542357) (lf 56630687899719) (lf 113643749955258445950943320) (lf 1335382)) (node (lf 53328528793617) (lf 7852466261) (lf 3522841) (lf 868419)) (node (lf 1417261) (lf 53332555767837) (lf 3359079) (lf 1417261)) (node (lf 1116998272785121432) (lf 62129454243913) (lf 136349106503696) (lf 1116998272785121432))))) (node (node (node (node (lf 13020446854) (lf 94905178124558541550600218) (lf 136355080077480) (lf 10939990040)) (node (lf 17044108140551) (lf 1646665) (lf 136905574121688) (lf 1876131)) (node (lf 88521357631641) (lf 14832836821) (lf 3490079) (lf 16241942642)) (node (lf 11611234445) (lf 123709890978005) (lf 3391851) (lf 11611234445))) (node (node (lf 1122313) (lf 106115557187765) (lf 62129722695761) (lf 138548666662936)) (node (lf 17044376608787) (lf 5436448843) (lf 114852675792889672658419772) (lf 827438)) (node (lf 106113677861009) (lf 1777753) (lf 3309875) (lf 14630568026)) (node (lf 1450033) (lf 6510338139) (lf 3506547) (lf 1450033))) (node (node (lf 25839664226315) (lf 9298010295745849426076) (lf 134156727763122) (lf 138548935098396)) (node (lf 1286173) (lf 1663175) (lf 1007679) (lf 12483084346)) (node (lf 1417379) (lf 1117012018828214424) (lf 3162439) (lf 1876074)) (node (lf 16308936883) (lf 123709622460577) (lf 3441021) (lf 16308936883))) (node (node (lf 7674638247921714299016) (lf 1859779) (lf 9298276040563618513076) (lf 133051511095326)) (node (lf 720663361889681550) (lf 63227623530515) (lf 3350935) (lf 16241918066)) (node (lf 1384615) (lf 120960977617050) (lf 3490139) (lf 16241279088)) (node (lf 2039989) (lf 1908965) (lf 12886081552) (lf 2039989)))) (node (node (node (lf 4764917767) (lf 103366643826842) (lf 13355992207901063921706) (lf 10201096216)) (node (lf 87421443301511) (lf 14564270279) (lf 8389615675) (lf 917539)) (node (lf 88521357598865) (lf 14832803989) (lf 3309861) (lf 15033172054)) (node (lf 15906250925) (lf 139103053766869) (lf 3285391) (lf 15906250925))) (node (node (lf 110510650499207) (lf 139100906021045) (lf 13577380161132188794928) (lf 102265050841116)) (node (lf 50031738724379) (lf 7315496973) (lf 139104664395965) (lf 917550)) (node (lf 7084274890716363292816) (lf 53332287348761) (lf 3440955) (lf 136354072559706)) (node (lf 62125695688721) (lf 6376087583) (lf 3252619) (lf 62125695688721))) (node (node (lf 25840603750407) (lf 4228243487) (lf 66528306159701) (lf 102265185058846)) (node (lf 121506572230805) (lf 62128917192781) (lf 14093889000144529768510) (lf 136351925076026)) (node (lf 1482925) (lf 51133398278171) (lf 3162443) (lf 16644874360)) (node (lf 7852171315) (lf 123709555343520) (lf 3408255) (lf 7852171315))) (node (node (lf 1812127763) (lf 1679561) (lf 8121147507) (lf 1335342)) (node (lf 87421510402190) (lf 102157552558725185994768402) (lf 3514795) (lf 1597526)) (node (lf 1400875) (lf 53332555817045) (lf 3440993) (lf 138554706460786)) (node (lf 1384601) (lf 57731273482279) (lf 123154966773776) (lf 1384601)))) (node (node (node (lf 11208302727) (lf 33539064504349) (lf 68727060930667) (lf 123155503644696)) (node (lf 1253401) (lf 14564270217) (lf 8255266907) (lf 16912769148)) (node (lf 123705863954577) (lf 48934106587159) (lf 3162411) (lf 868438)) (node (lf 8707709976289488486540) (lf 139103053766813) (lf 3457393) (lf 8707709976289488486540))) (node (node (lf 2885804043) (lf 106115557138589) (lf 63228563054643) (lf 119857237147676)) (node (lf 50031738740763) (lf 13758980237) (lf 139104060407996) (lf 12886425658)) (node (lf 417827) (lf 66526963769417) (lf 3277117) (lf 15033221216)) (node (lf 97318323159184) (lf 53332555735073) (lf 3449251) (lf 97318323159184))) (node (node (lf 10671497359) (lf 106115489988768) (lf 68727597867093) (lf 10603905054)) (node (lf 1302559) (lf 15101206733) (lf 8658034801) (lf 1572950)) (node (lf 56628003282983) (lf 104576584825608357357961242) (lf 3408215) (lf 917606)) (node (lf 16443154611) (lf 106994141352965631956762658) (lf 3539327) (lf 16443154611))) (node (node (lf 5570453523) (lf 1876181) (lf 7986896983) (lf 1573027)) (node (lf 53328528793629) (lf 133055135768770) (lf 3490065) (lf 15033983072)) (node (lf 58827831861259) (lf 51133398229021) (lf 3539297) (lf 58827831861259)) (node (lf 16711590041) (lf 13208400238163494748198) (lf 9664544784) (lf 16711590041)))) (node (node (node (lf 11208417415) (lf 68723570860061) (lf 110016824868412175078228012) (lf 10201415704)) (node (lf 10330573015638421438472) (lf 58829979607051) (lf 68727732084845) (lf 1597486)) (node (lf 123705863938201) (lf 65426781003799) (lf 3506479) (lf 16912449622)) (node (lf 11142112670088899674150) (lf 123709890863261) (lf 3359091) (lf 11142112670088899674150))) (node (node (lf 112160656195725) (lf 139101174472861) (lf 111830139851395168316571698) (lf 10469851164)) (node (lf 120409073901723) (lf 1712331) (lf 1056863) (lf 119859250413626)) (node (lf 1466531) (lf 123709622493337) (lf 3195205) (lf 136354475212896)) (node (lf 63225878454323) (lf 106390194929471083827036192) (lf 3219847) (lf 63225878454323))) (node (node (lf 82209907429036952849072136) (lf 811075) (lf 136905641320661) (lf 15369224222)) (node (lf 86441664369572614550765582) (lf 15101206673) (lf 3195139) (lf 1876160)) (node (lf 92370185240710) (lf 121510733439131) (lf 3359067) (lf 917610)) (node (lf 1466535) (lf 827491) (lf 9663963152) (lf 1466535))) (node (node (lf 116560313385109) (lf 56630687883271) (lf 13872528070710259515496) (lf 14630469667)) (node (lf 18143888220177) (lf 7852499029) (lf 3359007) (lf 1597546)) (node (lf 4094009387) (lf 68725987057741) (lf 3408231) (lf 4094009387)) (node (lf 1531963) (lf 62129454243881) (lf 138548129792016) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dce2f781af0d49 0x1dd62f381af0d35 0xfca3bbc29304f1 0x1dd4218477988e2) (w 0x1df602581a08ef7 0x13fa2bec5cd0af9 0xfec39f44ff8b9a 0xce430e477f8e6e)) (q (w 0x1cec19c86208f03 0x1e0439b47838ed2 0x16dc2da47818eb6 0x16d42db85948f0b) (w 0x14623c3c4310b2b 0x13fc2d847898b9a 0x1e362db856e8f17 0x1e461df878f8b6a))) (q (q (w 0x11c423e47938902 0x13fc2b5479587f6 0x13cc2e584ce8f2f 0x13ac2da84808f33) (w 0x16d62e685ca89d7 0xefc3cdc4cf0ad6 0x1e7e2e6852a8f3b 0x17d63ab82d50be9)) (q (w 0xfdc2c1c4ed0b05 0x16d62da85b087ef 0xac43bb47a1899e 0x1e8e2e685908eef) (w 0xb7413c47a58b96 0x13c428442d985b2 0x15042d7858c8f4f 0x13da20fc269083e)))) (q (q (q (w 0xdd432044f78aea 0x175426745418e56 0x133c27885d68b1b 0x166428245098a12) (w 0x4141df45af8a3a 0x92c34d45d585aa 0x1eae19686d68f53 0x1eb624b84990d7d)) (q (w 0x1ebe23884730e29 0x1ec61d383a90e19 0x1ebc3ad84790e39 0x1c3c1d687208f5f) (w 0x2dc06e47b18f62 0x1acc23986a08f67 0x1dee1fd877a8f6b 0x1a3dbc1730341))) (q (q (w 0x16f429147b9827e 0x50c0e1850b0a47 0x1ef60ed846c8f77 0x134422c8219094d) (w 0x6b4201842c8f7f 0x120c2ca842c8f83 0x134420b83fb0f87 0x16bc06e47c588e2)) (q (w 0x6140c484b28f8f 0x1f2e08c80ec8f93 0x47608e811f0db5 0x1b6436d838b0dd5) (w 0xf3418087768f9b 0x1dde1b483670796 0x1a3e7c1f502a5 0x1a3e8c6ef0cfa))))) (q (q (q (q (w 0x17023e9c6970e16 0x15d42b947d589e6 0x1f661d686588faf 0x15ac2afc5cd0abd) (w 0x1afc24686d08fb7 0x14ce27785328fbb 0x14043efc5c50a59 0x14ce29985668fc3)) (q (w 0x19ce35d8673000d 0x1f8e3798681000d 0x1f9636a8677000d 0x1a1634286f7000d) (w 0x9a437bc4e70a89 0xb6c13c47e78a22 0xf3c1ce83990fd3 0xe243f447eb8796))) (q (q (w 0x17462e884ce8fd3 0xe743f6c2d70799 0x1fac1a1833f04f2 0xe741cc82788fdf) (w 0x12dc0c782568fe3 0x7e43e747f3847a 0x1fd615183688f9f 0xe2c3bb47f78726)) (q (w 0x1476276851c8ff3 0x1fee34283a90fa1 0x1b5a3fec7890b81 0x1a923ffc6db0752) (w 0x9e2400c6a10752 0x201636f880385ae 0x201e33583b10e3d 0x202632883b10dad)))) (q (q (q (w 0x9e4405c687000d 0x98c1328364901b 0xfa41f584b0901f 0x204e2db85589023) (w 0x17342aa48158a06 0x148240bc5b10aab 0xe4c13c452189e2 0x206e2e285c29033)) (q (w 0x1cfa283c4ef0a0d 0xef240ec70f08e6 0x1f3a1dec4ef0ae6 0x8a411687530d2e) (w 0x12a624484a889df 0x207e389867d02a5 0x832410c53d04d1 0x12ca411c13d027e))) (q (q (w 0x1f3c412c3e907d6 0x1a5c0a947cf9046 0x7e43e786978ea6 0x11cc36747cf83ea) (w 0x11cc33448238d7a 0x139c28848278cae 0xea432d44e78286 0xfac22245118762)) (q (w 0x20ae05f80ee9053 0x20b636083a90d79 0x1112417c0bf0fc5 0x17142b0483188ba) (w 0xd5c2abc5571067 0x20de26b86e8906b 0x20e626b84db0e7d 0x1a8241dc2b30799)))))) (q (q (q (q (q (w 0x1c4a41ec64d0762 0x1ca241fc65f0762 0x1eb63d686c90936 0x2106326824d0d31) (w 0x2104127824b0c9d 0x1f663ec86569083 0x1f641d883af0e19 0x195632a80068fb3)) (q (w 0x1a6a421c2e90dcd 0x1c72422c651049e 0x1a423c6690762 0x202337c66f0d3e) (w 0x195a040c30f019e 0x33e288870f0756 0x144633383d30cc5 0x212631c80ad0e41))) (q (q (w 0x212e1f283eb0885 0x1c6a0afc13b02bd 0x18f2426c47908ea 0x213e36386610156) (w 0x1da2428c50901bd 0x20e641c873b09b2 0x214e11381c50419 0x1aca2cbc4ed0b2d)) (q (w 0x1c8242ac6a1065a 0x215e31c874106f2 0x16c442cc5cd0b09 0x10ac2ca848290b7) (w 0x87c0b9820690bb 0x1fee02c87fa90bf 0x16122d1c5b70b45 0x167a2c2c42d0f46)))) (q (q (q (w 0x1643e847a38b9a 0x218e42c85c090c3 0x167a432c7a30b21 0x16c4241459f8faa) (w 0x105c1fd885c8fab 0x764107485d897e 0x206c2d9486783a6 0x13762de84dc90d3)) (q (w 0x21ae0a180010a16 0x21b632780570bc9 0x19a2437c0590d09 0x17142d04871889a) (w 0x10ec3d185b090e7 0xea443080ce90eb 0x218443780ce90c3 0x16842e2857e90c3))) (q (q (w 0x1686438866a8aff 0x1a437c29b0819 0x13ac2e34871812a 0x21de2e2851a89d7) (w 0x5cc35948798a5a 0x13c429a487b8d9e 0x5041f283dc89e3 0x14d63cf85c087bb)) (q (w 0x10c23cfc05901d9 0x12fc43ec2d5035e 0x22061fd848290ff 0x2062441c44b0961) (w 0xc242344819871e 0x221e2cc858a910b 0xbda444c5c50b0d 0x105425b488b860a))))) (q (q (q (q (w 0x80e2788202911b 0x104c0d088770b0d 0x12da43bc4cd098a 0x9941b5488f861a) (w 0x16f42a9489184c6 0x224e22584808aa7 0xa8429e85bd0a9d 0xe1c3f4454f84d2)) (q (w 0x19ba3f4c3cb079e 0x8b425a489580b2 0x132425f8880912f 0x12aa44dc3311133) (w 0x1643f2489d882e 0x1ba41fc8486913f 0x13cc2c8877b0862 0xc140b9819f0a32))) (q (q (w 0x2fc3ba83650d6e 0x1b8413c83c7078a 0xb7c07680ef0dca 0x1a6c16682db05ae) (w 0x1f9402c801f0596 0x1b7c36a84cd097e 0x1b6440487ff02aa 0xf1e37186d7075a)) (q (w 0x19dc1e38023000d 0x11b422243c78daa 0x105425b86ea8a33 0x81c2088215043e) (w 0x146c274852d0b0e 0x1b943ba8173033e 0x45c31886b70d36 0x29405d8361017e)))) (q (q (q (w 0x133426280ef01da 0x1b6440487ff02aa 0xa6c37186d7075a 0x1b54003801f078e) (w 0x7e404889f0cee 0x16021e3c417085d 0xb6c40245818b6e 0xe2413c45878daa)) (q (w 0x6c01182ca900b 0xc2414b82789143 0x228e15f83c8852f 0x1ffc0038025052e) (w 0x81c10a84b5058e 0x162c1b084ed0a62 0x105415a8411054a 0x1b7c36a84cd098a))) (q (q (w 0x29414d801f0cee 0x9400348a58dc6 0x19dc36f86d5052e 0xafc1e484b1003e) (w 0x31415183610ffe 0x31635b88a5058e 0x1b6414bc3ad0dad 0x3140b9869a858f)) (q (w 0x1b92062c6b70dc6 0x13b42c58411082e 0x1a6c0b982070a62 0x18c406286eb043e) (w 0x29414d84cd098a 0x2022062c6b70dc6 0x4341e648a58176 0xacc15886db0ca2))))))) (q (q (q (q (q (q (w 0x1b6415283a7075e 0x2022158c8a50daa 0xac406282c7017e 0xac61a08278818b) (w 0x31606280ef1011 0x316062889f1011 0x7f2163c1bd03c5 0x5ac01a41fd8296)) (q (w 0xb2c031811305b6 0x1f9402c802501da 0x1ffc062801f1012 0x121c0ed846a803f) (w 0xd644f80ee804b 0x19dc36a8285000d 0xe1c1c48279003e 0x18e36c86df0daa))) (q (q (w 0x10b40cf83ef081d 0x13b42c8851b0b16 0x14b429884f309d2 0x87c20b82070a56) (w 0x5cc26684c5097e 0x10840ea824482d7 0x117425884b5088a 0xf6c3ba816b0dd6)) (q (w 0x18c437086e50dc6 0x2ec34d83470d6e 0xbdc0898117017e 0xa3c18082791012) (w 0xf341e48365014a 0x1b7c36a806306d2 0x1b6400f80c50cee 0x3161c3880480c7)))) (q (q (q (w 0x1202031c29700c5 0x52c0dc42978662 0xb0c03141b98376 0x102200fc7ff003e) (w 0x21c2031c48702da 0x7c0ddc6770daa 0xfbc216401f9012 0xfbe0d7816a8587)) (q (w 0xe2416582db1019 0x13a61b5836501ca 0x13a2276c2db1005 0xf3c1c4880d051e) (w 0xc34384ed079a 0xdaa274c11910e2 0x1bfa072c2cb01ca 0x1bec34f84f387de))) (q (q (w 0xe2c35d86330e16 0xd9405280bf0176 0x1c0c16f85e906d6 0xd92072c26101ca) (w 0x39607284e9070e 0xe2c12381b704ad 0x5140a3814906ca 0x2ec05f8119000e)) (q (w 0x1bec2798702828b 0x6843fe84aa8293 0x131425f8173082e 0x5243854247899a) (w 0x1aec31983650716 0x2ec33781450bd2 0x16402b80a5017e 0x46407287cb01d2))))) (q (q (q (q (w 0x1bcc1d686ee81cb 0x1f8c1d687d0828b 0x78c0b3815e8293 0x1844303800684c3) (w 0x13ce0ec825689d3 0x14ae0a6814f036e 0x9a400084dd0a79 0x1e4016802909bb)) (q (w 0x3fc04d809d00fa 0x12bc0ee846c8053 0x121c1f5802480f3 0x3fe0e481e280fb) (w 0x14b61e782b90795 0x14f61378275068e 0x12c2303c0590291 0x184613c83090846))) (q (q (w 0x19de33e8145000d 0x19f615282bf1075 0x181c3e580950ced 0x181c43887ca8cef) (w 0x51433b83ad0d02 0x181e0e48212828b 0x50a33bc2290421 0xa4c1e546818fce)) (q (w 0xc242584293879a 0x1a1c1a085188de7 0x1c406813f0282 0xc0417b838b0712) (w 0x3941e683cf04ca 0xb2416280590a56 0x14660a2811900ae 0x1a1e1b0835f01c9)))) (q (q (q (w 0x1d0c3a583ef0e8d 0x1d4c35485f30d8a 0xc04276863b1022 0xf2c16f82bf01ca) (w 0x294343880f079a 0x146407580bb017e 0x1a8a072c1450232 0x121a0a2c6a1075a)) (q (w 0xf941ed43ef880a 0x101616a83be87b7 0x110a28cc5750b35 0x166e1798367061a) (w 0x121a2f9c38b0969 0x2054191416d82da 0x1a1e26284c301b6 0x1d0e1d8808901b5))) (q (q (w 0x14023f3c1c90891 0x16d424047fd8b8a 0x11bc22685b5899e 0x1e6e3cd83ba8fff) (w 0x81a401c8330b9d 0x1f8605587430fc2 0x11a2404c1930961 0x10fa220c1d70882)) (q (w 0x1032100c4130402 0x36a406c48b082e 0x158241dc0b7049a 0xcfc13c45618ffa) (w 0xcf415847fd8686 0x162c2cc85648563 0x166620983550b17 0x36a438c797077d)))))) (q (q (q (q (q (w 0x120a452c24d0156 0x1e461fd83390f22 0x229e2ec80f50c01 0x1f6e1ab87db0775) (w 0x15ca454c1c90d31 0x72422245198a32 0xff4169842a8ae7 0x22b605d80ea9157)) (q (w 0x15662ac878d0775 0x1e36191881501bd 0x133a40ac87101b5 0x8d431648718b9e) (w 0x22be1b983750d6a 0x1a6a458c3730f35 0x22ce07d860903d6 0x170e2e185c50b9d))) (q (q (w 0x173e25285c5899e 0x22c22a2c54504d1 0x4ac3f748b1891a 0x156e2ba855a8fdf) (w 0x170e26785c30955 0x82445ac4f10bad 0x1e5c06d48b7899e 0x22e608988448f2f)) (q (w 0xfec3ca85950855 0x182245dc6ab0d5e 0x87c10248bd83e6 0x10ac28c83b8917f) (w 0x230e08c869a9183 0x1e843ca48c59082 0x231e05b88b68f43 0x18a464c1c91081)))) (q (q (q (w 0xaec1e448cb860a 0xac446548cd857a 0x1d0c32648cb84f2 0x1e963d284ce919f) (w 0x1a82468c12b0d35 0xc8a469c6ab08f2 0x7b434d48d59026 0x22f619788bc91af)) (q (w 0x117425848d98d42 0x1ad435287f111b7 0x1a7c35484d309b6 0x237e044860891bb) (w 0x11b22a1c54304d1 0x2386221844903ae 0x145613486f70a29 0x107a296c1190a59))) (q (q (w 0x15d42b341818302 0x159e45a84ce883f 0x1aac23887a10d5d 0x4ac2c8877a8aeb) (w 0xcc42e586090b9a 0x1aac2388575099e 0x4ac45c45cb8d5e 0x1bde04a80ec8b9b)) (q (w 0x12c2102c5670409 0xd5a3bdc4610732 0xf3a3d0c4cf1006 0x12c2401c3cd060e) (w 0x205c19048b58fe2 0x2324296869a902f 0x22e60ae81e28a5b 0x237646e84d70d65))))) (q (q (q (q (w 0xf6a1eec26707b9 0x4fc0e543db8282 0x72e13282f4827f 0x11aa17ac3eb08d1) (w 0x99417c446987d6 0x5ee09e817a85f3 0x119a17bc26505ed 0xfac3de446787d6)) (q (w 0x11b61f5846c88d7 0x108a152c2630549 0xf9c20343e987d2 0x10261f38408880f) (w 0x2212211c2651115 0xfac22047bd87d6 0x1e618680788883 0x1efa3cac4d70f29))) (q (q (w 0x96c15047bf891e 0xa861f1845a84b7 0x7020e1c1370385 0x97417841c1826e) (w 0xbbe12e82ee85e3 0x56a0bcc13502f1 0x964141415b8266 0xa0612c82808507)) (q (w 0xf521ebc13907ad 0x4e41ec43d58272 0x116e1d7883a87b3 0x1f022eac4db0ba9) (w 0x13bc3e747c189ae 0x101626d840489df 0x217a09bc1370f75 0x192c32a47bb891e)))) (q (q (q (w 0x1956264885c8c97 0x22c23e7c24d0fc1 0xeac40a47e1874e 0x205626d88c08757) (w 0x1a1d3c3a70fb5 0x13643c84147828e 0x138e271800089b3 0x2272c4e50001)) (q (w 0x138400044df89be 0x138628581428003 0x50a285c50d0285 0x14fc13441438a1e) (w 0x14362eb84ce84d3 0x13ea267c5d3099d 0x14ec27c44fb8b6e 0x13f629d84fc89f3))) (q (q (w 0x151a287c5bd0af1 0x16f428b453b8b7a 0x137e2df84de8a2f 0x2134c5bf04d1) (w 0x163c28540018b1e 0x14fe2b4854a8a17 0x150a271c56909c5 0x14e427a45438ad2)) (q (w 0x14a629c852889eb 0x1a272c53909c9 0x504003413b8276 0x4f609e80068283) (w 0x1a29cc689000d 0x1a4400345478d26 0x15a631580068a97 0x1a2bcc695000d)))))))) (q (q (q (q (q (q (q (w 0x1784003458f8d1a 0xe0018152800f 0xf5a0a9c67902a5 0x97c1ea43d784be) (w 0xf6612f83d887ab 0xf521ebc3df07ad 0xf7c1ec43d587be 0x16de37c880a87b3)) (q (w 0x11022dec26707b5 0xfac03c4441860a 0x506133814080f3 0xfa20a9c6f902a5) (w 0x1bec29c45bf8576 0x151e38385468a73 0x15a22a5c7030a95 0x1c242bc45698c66))) (q (q (w 0x163e37f858e8af3 0x1eea003c5e9000d 0x98c33e45d38496 0x178607987ce8baf) (w 0x13622f4c4d50fc1 0x205c3ca44d988e2 0x1734304462b88f2 0xb7c45d85cb0662)) (q (w 0xb3435686af082e 0x72446245cb89a2 0x1a840a285ca8c67 0x1acc35686a3092e) (w 0xc341e483cb0d6a 0x112c184846108be 0x117e34f83db0886 0x105420b88b50d69)))) (q (q (q (w 0x1aa434f83fb0856 0x1abc46586b30d5a 0x1ab424b84cf0b2e 0x9e43508479060a) (w 0x19e6355869f0d52 0x1aca33ec4d70d5d 0x18cc33c867d1196 0xf241e58445059a)) (q (w 0xc0c1808305028a 0x1aa413c83db08be 0x19ba22fc6a30d3e 0x2bc45f4679812a) (w 0x1a3646b86b28d13 0x110c1b283091145 0x9e422f82f3070e 0x117e34f83db0d52))) (q (q (w 0x1ee2348c01b03c5 0x2dc3a146938006 0x47c08686090c9a 0x49434d411f81e2) (w 0x117c13a81ca8d2b 0xe7c08f87ec8df3 0x141c3ef86890c5a 0x11e424b858d10e2)) (q (w 0x1a7c1ed8442823f 0x1a2622f82750396 0xe7437dc2d70791 0xf6c13a86a911c2) (w 0x1fb237fc45f0d3e 0x5142ba46338c66 0x23841ce8633064e 0x1a7c1ed86a90892))))) (q (q (q (q (w 0x1ab424b845f04ea 0x1a2437f86b30896 0x121429646ff8d46 0x51408f88a88a5b) (w 0x11240de852d0d42 0x117c355869f07b6 0x117435a86ad0d46 0x5ea08fc6890dfe)) (q (w 0x84c0a2c20f030a 0x47e37c811e8a5b 0x1aca37cc7a5085d 0x134c357467d8cfa) (w 0x1bfe33e845d0d6a 0x47a3c8c4e30a4d 0xd9208fc6890dfe 0xd1a344c3890546))) (q (q (w 0xf341e485cd090a 0xf6c319844505ae 0x117c1c482750d3e 0x2841a34633823e) (w 0x9d416b83cd0792 0x28608f845f0712 0x17ca37dc3890df5 0x225416546ff845a)) (q (w 0x22432682a30f4b 0x11e4190832304f6 0x1ad422e85728f77 0x174424c848b0d32) (w 0x11e416b87bb1026 0x20f4072869a8f9f 0xd1430487cf0fb7 0x18cc05086fb064e)))) (q (q (q (w 0x1ab434482e30d42 0x47c34f83db0d56 0x2374357463388be 0x1a2215dc2bb0d13) (w 0x1fd2344c365056a 0x3c41c48743014a 0x1f3e461864c8df7 0xaec1e684c10df6)) (q (w 0x1eec2ae87a70712 0x1a84304868905c6 0xaec1e48327068a 0x1aac31984bf0142) (w 0x28622f811f0712 0x112208fc8970d69 0x184215dc445060a 0x221c267445f8fe6))) (q (q (w 0x157635686af101a 0x12d4308c19307d1 0x1a2611d82568c67 0x21c237dc7990fa9) (w 0x112c2b947bb9066 0x1f860e584428ae7 0x1d0a3f6c0030cdd 0x182431687f5815a)) (q (w 0x202e078812b024a 0x1ab435784170b85 0x140c19888d48b87 0x20ee11684b6902f) (w 0xd9a37cc4170df1 0x217619180a505c6 0x514303485f8e86 0x1a1c28441458392)))))) (q (q (q (q (q (w 0x1292442c0890e86 0xf4c20b84390b3e 0xba4356844d08de 0x167e35786ab0926) (w 0x222e2c6850701b5 0x1ad41b6859f0d41 0x9e41c386a30732 0x284358869f0d52)) (q (w 0x167e0f58608870f 0xc8a1c3c3870d65 0xcc404483570aae 0x155e237849305d2) (w 0xd5a1c3c8d7070d 0x2b43a188978ac2 0x464095864d0c12 0x102c25248a981e2))) (q (q (w 0x102e40d83550872 0x22c619888d10c11 0x1a02454c8a90d35 0xe1c1e548b58806) (w 0xc8c2aa87d4917f 0xcc408c864d0112 0x11bc17485cd0c12 0x1ac435583fb0d36)) (q (w 0x173635086af0142 0x1a6c08c880b0c99 0x23062c685070fab 0x284358849308de) (w 0x1acc45f85cd0d42 0x202c04488168b9b 0x464326846f05d2 0x22ea405c12b0c12)))) (q (q (q (w 0x117c35a844d082e 0x1ac41e682cd0d5a 0xc9c35783870142 0x1acc34d869f0d52) (w 0xde408f445f8b9a 0x46432680ad0aae 0x1a5431688c50d36 0x47c405869a823f)) (q (w 0xc24350860908be 0x1aa413c85cd067e 0x1ac435983870d3e 0x3e43c6411f8142) (w 0xd9222fc3310112 0x11342e54557857e 0x184425845cb898e 0xc142e586b50be6))) (q (q (w 0xf2c1e486a10aae 0x1aa413c80a10d62 0x3b2182c3870d3e 0x155c1e645cb80a6) (w 0x1aa413c83050602 0x20322e6c3870d3e 0x11341e9879510b6 0x1acc35886ad0d56)) (q (w 0x18461b2829b0d5e 0x231430886ff0d69 0xc04184869b0b9a 0x9e40508305064e) (w 0x1acc1c3869f0d52 0x1f3a182c11f0d46 0x1e9c46886090e86 0x29435684910a1a))))) (q (q (q (q (w 0x1736078846f06ce 0x204c35684910ba1 0x18243e780890646 0x22c42e682e311a2) (w 0x11bc1c383cb0d42 0x1a8c35980a10d62 0xf322e6c305023e 0x3e43a14611859a)) (q (w 0x193433c87ca8dff 0xb7c16085e30dfe 0x143434d87a7079a 0x29423786ad0922) (w 0x233a160c36506ce 0x143434d87a70232 0xb0407886ad0922 0x18241b380a508de))) (q (q (w 0x1734180833f0d42 0x9e408f86a3060a 0x1acc1c3869f0d52 0x47e3ed80a10d62) (w 0xb0620e841b0d01 0xc16272854d0505 0x119419fc6330961 0x47e46b811e870f)) (q (w 0x21120eec1dd05e9 0x107606b841b83d6 0x77625881dd096d 0x1a6a2a6c6a90fd9) (w 0x12da2e6c4b7047e 0x10e2319c36d115e 0x7e42a6434b8696 0x11bc249858c8f1b)))) (q (q (q (w 0x77418386f28f9f 0x806100835a8de7 0x15323edc4170949 0x11120fac1f903ea) (w 0x46c304446388c6 0xc9403982f08237 0x14c33740738642 0x6d42a6405381d6)) (q (w 0xc8c171844285e3 0x10e403b82ee8fdb 0x7d430442ef8876 0x6020fac1010d36) (w 0xfec2158431055a 0xab4154840c8303 0xab622687da8553 0x21423edc22d0421))) (q (q (w 0x60c0bd480b8112 0x12543cc481784ae 0xd0c46f832290b7 0x8cc2a648af864e) (w 0x225e44b80da9163 0xe461ca839104f1 0x14a1cac3bd0b19 0x3aa029c0bb0212)) (q (w 0x74c09f43bd808a 0xbdc1b2413f83c6 0x17c04c80de9177 0xfe421586ae8133) (w 0x138428b8178917f 0x17442d1843882f3 0x9c413a811e8a2f 0x10240a684689187))))))) (q (q (q (q (q (q (w 0x904121854c8813 0x5dc17684e48483 0x18cc2a286990402 0x1a74353837106de) (w 0x103420a84130cda 0x206446d42018926 0x11a60c680d485db 0x83a15cc2b904f1)) (q (w 0x76445846338392 0x294074864c9033 0xc8c1ab808301b2 0x366078855b083e) (w 0x178c05d805701d5 0x404082864d0c5a 0x153a458c0f101f6 0x103c229854f8076))) (q (q (w 0x3643cd48cb894a 0xa8c45d40d98b1a 0x23460b08680919f 0x2356138846500c5) (w 0xa8246ec0550cdd 0x237e21c843f039e 0x233a1c3c38704f1 0x105c46548e384ea)) (q (w 0x170434e86a70aba 0x124443888890f32 0x22fa465c6af0d5a 0x146421748e5854e) (w 0xe461c8836891cf 0xeea474c44d0951 0x2204357478f8f1e 0x11bc35587990b62)))) (q (q (q (w 0x1acc42a88eb8922 0x1522476c6b10d5a 0x23b4352426984d2 0x9ec1f9454991ae) (w 0xc8c1a980da91db 0x36624b80d886a7 0x15d2477c44b0fc1 0x1bea478c4430896)) (q (w 0x11c41fd86ad0916 0x1a3435786b50d56 0x95c0d984ee91e7 0xb8c47844ef845a) (w 0x1ab41ed80d9092e 0x1a8435584710d3e 0x15ce2b9869881b3 0x1e643c284990f2a))) (q (q (w 0x23c6238856b0ade 0x20c07688b30c99 0x156c3f648b381e2 0x11c42ba858d0896) (w 0x13bc34d47ed8d56 0x22cc3f684990d32 0xb5430485e311ba 0xeec1dc80f11162)) (q (w 0x1a8c35683db11e2 0x127435586a101b2 0x1a9434f868d11e6 0x1aca06cc6af0a92) (w 0x13be35280d911b2 0x15261fa80110501 0x364277847b10a9 0x22f442a40d98d4a))))) (q (q (q (q (w 0x149629281c089df 0x16aa2cfc0fb0b3d 0x72422345ab8a86 0x103c455854e888f) (w 0x133c2ae88890b2e 0x1a9c23a83d310e2 0x1abc20b84890d3a 0x235c42a454f8d5a)) (q (w 0xdec2a786aa8d1b 0x1a9406c837306fe 0x1aa2a7c6b50d62 0xc8c01780890236) (w 0xd9c2cd82e304f2 0x142017c6a90d3e 0xbc05280dd006e 0x19341f6842d034e))) (q (q (w 0x14c2ae84110cde 0x9fc165829b0546 0x13d42a9807304f6 0x178c2a2882111ba) (w 0x1abc20b840505a6 0xdfc1bd869d0d4e 0xdb41c0862d0866 0x141c2c8869f07b6)) (q (w 0x21c4444858d0ab6 0x1e642b583bf059a 0x1a8c2a786ad0916 0x11e435a80d906e6) (w 0xbe35286a10d56 0x1dd2028c4790d55 0x10bc0fd829905ba 0x1e6420b8591117e)))) (q (q (q (w 0x122c35782850062 0xbcc356866f04f2 0x1a7c1b483670546 0x70a029c6b50d52) (w 0xdc10482070432 0x1f7c04680dd09ca 0x1634438888b0a0e 0x1934004848f0a52)) (q (w 0x2f405d86990cde 0x18240288053014a 0x2154195832f0a8a 0x1a840178327076a) (w 0x1a8c316854f0866 0xdcc1c0837b06fe 0x19b434e86a70d6a 0xbe06c836d0d4a))) (q (q (w 0xde1da83370301 0x1514100829f09c9 0x10fc007827d00e2 0x222443983230642) (w 0x1634438855b083e 0x1a9c35686ab07a6 0xdc4017866d0d3a 0x124c35280d906de)) (q (w 0x1ac435082e908ee 0x1a9435084ef0d46 0x13940bb869880a3 0xbbc34d82eb045a) (w 0xfcc1fa844b0022 0x105421384b70962 0xa6c2a98413081a 0xbec1b285451042)))))) (q (q (q (q (q (w 0x19b434e86a705c6 0xaa423a834906da 0x237a008c49107a6 0x4421c82ff0b56) (w 0xefc15488eb05a6 0x15ac44488730b02 0xf4c3cc88710ba2 0x1a9c35686af0922)) (q (w 0x127406c86a50d3a 0x1aac23a8051005e 0x46352868d0d62 0x1aca028c4150b99) (w 0x14e225845d0aea 0x16442be85490ef1 0xcdc196803707b2 0x144215403787f6))) (q (q (w 0xdc24b87990b22 0x12741b686af07f6 0x18b401780110866 0x143c35583b506ea) (w 0x1a7419b88210a76 0x1a941b8836f0d4e 0x14c359847101b2 0x1aac008802f08ba)) (q (w 0x14613a83e8806f 0x12c425a82430fc2 0x1ab41ed8497006e 0xbc008836d0d3e) (w 0x36435183750c5a 0x146421840378d4a 0x912039c2d5080a 0x7dc0fd88190326)))) (q (q (q (w 0x5b430484b50482 0x2154197845d11b6 0x81208dc6a1064e 0x29410586990932) (w 0x64c0de83e90fee 0x12c425a8445042a 0xd8c0a241778d5a 0x18ac46e827b0596)) (q (w 0xb342f187e705c6 0x23c434c83bf080a 0x117402986b30932 0xf6c35781770896) (w 0x1aac23c811b0d5a 0xbc00880370d42 0x3641b686a50d3e 0xfec0fd86b28023))) (q (q (w 0x234c3cc85910856 0x1aac35784170d36 0x22c430486ad0916 0xedc35a83730d46) (w 0xbe35280d90022 0xc8201bc2e90645 0x1fcc34d411b85d2 0xbc20c0c0f103ea)) (q (w 0x1fcc12b84b503b6 0x18b4078869b047e 0x1fcc3c641818302 0x414304869b0a56) (w 0x3c401781810bc6 0x1a9406c836d0022 0xbe22685748023 0x81a06cc2e91151))))) (q (q (q (q (w 0x21426e41818a66 0xc8c007827d08a6 0x1824174811b0872 0x1a9c19383450d42) (w 0x3e23a866d0d3a 0x5fc229828911a1 0xfcc1fa842d03a2 0xfe42e184a50856)) (q (w 0x3c1e4807d06da 0x165c14f829d081e 0x16042d188891036 0x21c4267855d0ab6) (w 0x11d41e9858d0ba2 0x19b434e86a70d62 0x1aa400888c309da 0x105c24586ab0d3e))) (q (q (w 0x3e35a86af0d5a 0xf3c1e486950749 0x284137834102ff 0x4446184ed001e) (w 0x3e351869f0d52 0x1134156834b0ab9 0x168c35186af07a6 0x11c4438881b0ba2)) (q (w 0x122c355800f0d66 0x15d20e8c6b50d5a 0xf6c461832711de 0x1ad4356848b0d3e) (w 0x744358800f0d66 0x284137817f0022 0x230c27681d10d62 0x3e34f86a90022)))) (q (q (q (w 0x5fe15883891175 0xc9c0bf802f0d65 0x4446186a90d3e 0xf4c2ae829b001e) (w 0x122c35586b108ea 0x232a017c6b50d5a 0x1acc143807d11ca 0xdb41c482ad023e)) (q (w 0x206c2cb802f0792 0xf4c43884cf0aba 0x230c27686b108ea 0x1aac34f86a90022) (w 0x1abc35684170916 0xbe00783490d6a 0x193444a87cb0d35 0x18243f680830112))) (q (q (w 0xd041a186b30d42 0x122c34f83db064e 0xbc05086b50d5a 0x15cc252407d8022) (w 0x21c42e1881b043e 0xe3431686a108f2 0xbc03e83c906da 0x1abc2458417001e)) (q (w 0x1ad435686ab07b6 0x1aa400888c309da 0x1e9c3ea400f8d3e 0xf3423b88c0805f) (w 0x13b41a087f10d42 0x3c34f86a91186 0x220203ec4930022 0x746355817f8f0a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4359846f0ba2 0x1a8c35884930d5e 0x124c06c407d864e 0xf3c35186a10022) (w 0xe8431686b106da 0x230c276807d0792 0x3c008869f0d52 0x143401786a080fb)) (q (w 0x125c02987e0805f 0x1a7c19386ad07b6 0x1f400786a31186 0x11743f040d98022) (w 0x1f400788c303eb 0x1f634f83db0022 0x1f43598471005d 0xf3c35686ab092e))) (q (q (w 0x1aa446184ed01b2 0xbe00886a30d3e 0x53c0c982f50be5 0xe2c15881dd07d2) (w 0xbc1c583c9119e 0x1aa446184ed001e 0x20aa03ec0110d3e 0xc8c3268083112a)) (q (w 0x15543f382e3115e 0x1e5424c85b10d32 0x1abc0bb844b00a6 0x1a843da86ab07b6) (w 0x1f405083410d66 0xe2c1e483270d5a 0x230c276800f005e 0x3e354869f0022)))) (q (q (q (w 0xf3c1e683410fe1 0xbe27882068023 0x19f2029c1ed0d65 0xd9a007c00f11ae) (w 0x63c259407d8182 0x36646486b08143 0x5de16a88e70809 0x10e421d82e70381)) (q (w 0x13842bd852307aa 0x178a0eec2c109ce 0x7942ea854d0366 0x5a4007841d0c12) (w 0x8ec0f4854c83ef 0x13ac25441fb83b2 0x80626584c1089a 0x1514112837f0955))) (q (q (w 0x142c27382c10a6e 0x100422c845702fa 0x120c240854d0806 0x206c3c281e503d2) (w 0x1014126856d0ade 0x48408585e30c9a 0x19b434e86a7018e 0x3c26584c70982)) (q (w 0x19e407440c781e2 0xc0417b42058176 0x10040ee422586ce 0x88c110821f0806) (w 0xab4252847d0f2a 0x131c260844d0952 0x206c2b587a30996 0x7762b787850ada))))) (q (q (q (q (w 0x18b411582051081 0x8161b983810d46 0x15ba111c0af06ad 0x3c26584c103a2) (w 0x9060f2854c83a3 0xee416a85e30366 0x5a446b86b303a2 0x90e00784c104ae)) (q (w 0x15c2a6819100d1 0x19342f1860903f2 0x167c0818101059a 0x1acc0e883bb0772) (w 0x7640fd862d11ae 0x3c260824304a2 0x63403081b683f3 0x193405d88ad01a6))) (q (q (w 0x235c35981d103ee 0x1a8c316825702d2 0xdb41b98381040a 0x1a34357800f03f2) (w 0x13040e883ba83ef 0x1acc07886af001e 0x1ad435281f711ae 0x18b4063805283a3)) (q (w 0x7dc35781d10702 0x14a063c6b50d4a 0x7ac30480c70672 0x87c25540538d4a) (w 0x100420182c0818f 0x7de245889c83a3 0x216a0fcc075026d 0x2f410841fb88ea)))) (q (q (q (w 0x90e1ba83a6840b 0x9fe18483010885 0x20d20eac1d50969 0x2012143c11b05d2) (w 0xb7c1e64289860e 0xb060d98688853b 0x15bc24f87850f29 0x131426d83b9102a)) (q (w 0x11dc01b42e787f6 0x174c29a81f6806f 0x102403142ef843e 0x15fc21c4025804a) (w 0xfd40cc840e85e3 0x165c2c18887085a 0x66626284c9097e 0xc0c15c42f38b92))) (q (q (w 0x1f4215cc36b06d2 0xbfe1d482fb812a 0x1a14183c0590ded 0x3b40674309819e) (w 0xbec067432190c2 0xc2619083090752 0x7a190c39701a5 0x45436d432b822a)) (q (w 0xcde18480cf0ee6 0xd0e0ac815710d5 0xd2e1e385190781 0xa021b7c1af0bc9) (w 0x10f2134c25904d2 0x14840cf428190e6 0x113c228868086e3 0xe041238716876b)))))) (q (q (q (q (q (w 0x7c0858635043e 0x6bc1d48309019e 0x73434042479002 0xf0410482070666) (w 0xd941b5836d014a 0x11140f080ee876f 0xbdc46d845d06be 0xf5418088d487ab)) (q (w 0x1c6c22e84428603 0xedc14d887707a6 0xfec20a871d0602 0xabc01e802b005a) (w 0x17402f887f085e 0x1f7c27b87d70b22 0x68428d851f0f12 0x16f438b871502e6))) (q (q (w 0x42c08886350c26 0x3c426284cd097e 0x1c44376867b0e26 0x7c16a81af0752) (w 0x33c41682470e3e 0x20041d487b10612 0x2fc17d80ee807b 0xea43d880cf007a)) (q (w 0x17aa01ec0cf0ff6 0x33c01e805d8656 0x3ba01ec3a90612 0xf601e804505fe) (w 0x17e3d880cf017e 0x33a02ec1af00b9 0x5540f1403d807a 0xdf419983c0848f)))) (q (q (q (w 0xff420c84e70a8a 0x164443f842f07fe 0x67c28f87890fae 0x6f410b821b048e) (w 0x133425f8209040e 0x1c44376867b098a 0xabe0b982d50752 0x21fc1fd81ed0e39)) (q (w 0x1c5415785310b2e 0x29407187170752 0x18d430985eb007a 0x3c40858111022a) (w 0xea402e805f105a 0x7c06783091002 0x27c03684e2807b 0x106402d81430052))) (q (q (w 0x10c4024804702ae 0x165c0d0819f085a 0x16ec2dc852109fa 0xfec26684bf1132) (w 0x1bd440080f10662 0x1c3c19b86830e66 0x44430b810b0c72 0x1ce418481150bde)) (q (w 0xa601e80cf0e6e 0x5cc01481ed0e7d 0x18e410b821b0e72 0xc24067801f0216) (w 0x1ce2014c03d1002 0x16e01e880102e6 0x3bc02ec0950d09 0x1f7c10380a510c2))))) (q (q (q (q (w 0x131426681a10a36 0x33c01483371002 0x33a02fc05b007a 0x1cfa02ec03d00ba) (w 0x14bc3c281ed1136 0x17407780a5040e 0x1c3c26284cd0e6e 0x7c08886170052)) (q (w 0x16c01e8309019e 0x129a014c05f008a 0xc0c17b403d90d2 0x7843fd80ee80b7) (w 0x1763d880cf017e 0x1741078253003d 0x20b406780bf0612 0x1cea014c7b10052))) (q (q (w 0xa601487190752 0x7a02ec421096d 0x46400f405f8f96 0x1f6404a814880db) (w 0x3b402c87e2819f 0x38e1d687d9019e 0x38a0a4c4eb0559 0x1b63ec802900da)) (q (w 0x56a071c417094d 0x10ea10dc4df0a26 0x3f42f342ad87a6 0x1902157c6db0ca2) (w 0xbde36586650156 0x143217fc3810775 0x35c06c42038406 0xc2a340d9849e)))) (q (q (q (w 0xc33943018e9a 0xcb41d343098d8a 0xd7c18182f88657 0x197c001864a85f3) (w 0xcde43a847e8667 0x72433385110b42 0x132c26384c1037a 0xf423f43a98cd2)) (q (w 0xf626584c70982 0x112c2d084450ccd 0xea41068215007a 0xfec331866b082e) (w 0xc3f2403d8cd2 0xaec23543a98dbe 0x2440f143b7888a 0x3fc15686e68783))) (q (q (w 0x16c43d187a90d6e 0x131c26087ab0902 0x1ada156c0910996 0x1b9c07f83d58f52) (w 0xab604882ad089a 0xab407681130db5 0x1ba41e081bd113e 0x1b8420d81f30122)) (q (w 0x77c1db42ad83d6 0x1134373847b093a 0x77e15685bd03d6 0xcb41e0c78f0901) (w 0x18c436d83790dae 0x130407881070226 0x106c0f584cd0996 0x41c3cf815e820f))))))) (q (q (q (q (q (q (w 0xab40b3841b0122 0x2fc1ea410783be 0x57a0efc09101de 0x41c36c81df0036) (w 0xab40b381eb0836 0x41c0f986e8820f 0x41e0f586e303d6 0xcaa087c10f0b95)) (q (w 0x57e26384c105d2 0xbd20efc3030395 0x1f240c482ad911e 0x8440f981ef0752) (w 0xc0e0f581070dd6 0x16c423f83fb0dc1 0xba421e86e50f46 0x131c260844b0dae))) (q (q (w 0x1ba40de86e70996 0x1b5c081815e8657 0xf661b683990db6 0x44c3fe80310145) (w 0x10841ec83a304f2 0xcac25a84b30102 0x7cc0f786e90752 0x41c37586d50dbe)) (q (w 0x18c436c80a50dce 0x106c047810f0bce 0x1f240bd403183d6 0x23e0c483e88103) (w 0x20413a830d096e 0x28c0f982f48147 0x2e4018820d0102 0x106c18187e5017e)))) (q (q (q (w 0xc60f581070dd6 0x74c0ed80810419 0x7ac08386eb0062 0x8cc0f783a88063) (w 0x41c375803103b2 0x41e0a2803183d6 0x1f9c087c2bb0395 0x2fc0e5c1c90b7a)) (q (w 0xf5420d8031020e 0xab4233403183d6 0xdcc1ba8646820f 0x7be08980ec83a7) (w 0x133426081af02ed 0x131c2608242855b 0x41416a84d88487 0x1aac35286af0607))) (q (q (w 0xcae35986090bc6 0xe8e273857b07ad 0xeda1ebc0bf0421 0x1cc21ecc1c90b7a) (w 0x74e0e986370702 0xf6e2ff844d0bf5 0x133426584c10781 0xfb619c844d0783)) (q (w 0x12ca1fec1891075 0x156401b43ff88ba 0xaf615e83e8880b 0x102613782710749) (w 0xa4a0e9c1d310ad 0xaf425a44098812 0xdb40a442bd8966 0x13041e783cd064e))))) (q (q (q (q (w 0x52622684cb098e 0x106e1b683270795 0x1e620efc35f03bd 0xfec216441d88e2) (w 0x81611a820488a7 0x1e62111c49b0445 0x2f41b342358922 0x11d417883f288cf)) (q (w 0x11ae0b9840e85e3 0x27a24fc48f099d 0x6c42738545005a 0xae01586808363) (w 0xfdc267402d805a 0x182a1fbc49107a6 0x1a82254c6cf0662 0x137e35984ab8662))) (q (q (w 0x15e2270c09509d1 0x185a275c4e90662 0x1cfa277c32d0662 0x13d62778625065e) (w 0x13de38783390c25 0x7b4285c4f50e3a 0x144e3e683c88a1f 0x137a28cc2e30891)) (q (w 0x7fc1ea860903da 0xcca1eac0310496 0x16c226fc23b046e 0x1dda20ec795083a) (w 0x2ec190451b871a 0x148e0c785be8643 0x13da072c0e50051 0x134c1e344ef89de)))) (q (q (q (w 0x13de26888e8878f 0xda0fbc4d303ed 0xebc3d94037875a 0x46e23b811a8a53) (w 0x14a295c0f30fe9 0x126423540538052 0x14be263868688d7 0x2352298c84b11c1)) (q (w 0x134c177453384ee 0xae644882b885df 0x1ffa20ec4d70839 0xec422f453589a2) (w 0xa1e249828688bf 0x16620bbc4db02ed 0xf840e84537892e 0xd0e099834283a3))) (q (q (w 0xcaa1a5c4d30695 0xec4442432b8052 0x15260a986928a77 0x46a126c24d0a51) (w 0x122429a411b875a 0x117e239845e8a53 0xfda143c3ad050d 0x11dc11a43ad88ea)) (q (w 0x70401c8790846b 0xd54037808b039e 0xdc21f843906ae 0x132c26383d305d2) (w 0xd841524039899a 0xaec236844480df 0xd5617482428383 0xfd21b0c36d06cd)))))) (q (q (q (q (q (w 0x120c35943f787a6 0x7a4120446d83da 0x14d612588d68483 0x10a2a7c36d0c21) (w 0xfec3b84043856e 0xdd42f642b78eba 0xdb40fb86ac8aa7 0x85429e811f0526)) (q (w 0x1ea408c82570062 0x16cc40d81ff1082 0x1acc35783fb0906 0xf54260824b0a6a) (w 0x92c3d480530996 0x156612586ab093a 0x157612b823d0481 0x1aaa2b6c44f0a89))) (q (q (w 0x178c16a84d90496 0x44408a86a50c12 0x1ad42ae80f1118a 0x21043d484cd0ab2) (w 0x14d435986af03fe 0x6cc12045358496 0x132c260846c8ab3 0x11b6125869b07aa)) (q (w 0x2bc1ac829b0f49 0x105c35a83a10c5a 0xb341e7828f0d5a 0xa4c218842d06da) (w 0x16e408f855f0b2e 0xcac236853d0b62 0x90435981b307f6 0x1304018825503da)))) (q (q (q (w 0x14d40d384cd098e 0x1aac34d81ff1082 0x95612586a30d5e 0x1a6c01881ed0655) (w 0x1a6c29a85590496 0x1f14356428f8496 0x47c149838b0d6a 0xc40f6853d0d66)) (q (w 0x1abc12a828f0232 0x14d40d383d50982 0x1aac34d81ff1082 0xfec3b6424b8496) (w 0xc2bc42558eb2 0x105c0bb428f8e9e 0x1c8401b870e82ef 0x113438f432b8e7a))) (q (q (w 0xce41e043d58e36 0x53c0bd885288db 0x15760e483b68a6b 0x15ce335824f0d69) (w 0xf0619c83810781 0x1e14255c4ab0901 0x15d626584c10b8e 0x120423f833b1169)) (q (w 0xaa2bdc4cb0982 0x6c404f842d051a 0x165c27683c9064e 0x15ec2dd85b909fa) (w 0xe0c1c282210192 0x15d425284a706da 0x1abc26386ad082e 0x1a9c33686a90ae6))))) (q (q (q (q (w 0x1304461869f0d3a 0x494316824102fa 0x1ac2015c12d0bc6 0xb341e3409f87b2) (w 0x83406c86ad0292 0x60c0d3864d0d5e 0x904420822904ae 0xac25585b90b2e)) (q (w 0xae2b984cb0982 0x18b4115855904ad 0x3c407c80f30bc6 0x210401886090056) (w 0xae0f686b30c9a 0x32612b82290481 0x7b4359844d013d 0xae42085730056))) (q (q (w 0x1d3c3a6844d0ea5 0x1f4c2268300813f 0x27e04f80030af2 0x50201fc03f032d) (w 0x152206cc3e50006 0x11343b34149838a 0xde439741978ed6 0x219421641b18c8a)) (q (w 0x13041e983fb0876 0x920e2c4cb098e 0xfec23f4025861a 0x2a405384e48443) (w 0x2a62cb83c6814f 0x95a120c1c90419 0x7a4328428d8306 0x41e08384b2861b)))) (q (q (q (w 0x132c26384c1066d 0xe0e1c580c2866f 0x514066846d0cb6 0x20ec083844b01e2) (w 0x60c0c4808104ae 0x19a40f280310c06 0x92c327822903da 0x110417c84b487cb)) (q (w 0x3342f980c285f3 0x63c12b84b50cee 0xccc1148241020e 0x7b4125864f03ca) (w 0x120c1fd86608883 0x196c1dd856f0f0a 0x130432b83310882 0xc430184cd0996))) (q (q (w 0x95c07886690cca 0xf941208107031e 0x193c0f283330452 0x712220c1ed0496) (w 0x1774330864d035e 0x112c236865b025a 0x63c12b80f10882 0x199c08381bd082a)) (q (w 0x198c1f28241041a 0x19a433280310c06 0x794199822903da 0x19820e2c24b0c9e) (w 0x1e8c21d83e58a22 0x195c19884810b62 0x9041068667037a 0x20ec25a81890896)))))))) (q (q (q (q (q (q (q (w 0x131c26081c506da 0x19a401886030996 0x794199822903da 0x19820e2c24b0c9e) (w 0x90433283dd007a 0x7b4125864f0452 0xf442ae83e4807b 0xfd40cd842c87a3)) (q (w 0x198426584c107f6 0x162442c85810b22 0x199420b84c7081e 0x5bc326866307a2) (w 0xccc0e2866b007a 0x193c0f681e50cd2 0xcc401b403d8496 0xc3401e86508337))) (q (q (w 0x41c02882f4807b 0xb543c94051857a 0x133426584c10672 0xbd614282ca838b) (w 0xc36028818f020d 0xd821e8c1af0bb9 0x171427b436185c6 0xf7623784d10912)) (q (w 0x11341fd82f3094d 0x13a2179c41709a6 0x12d2216c61b0006 0xc2c744419012) (w 0xc09e446d8e8e 0x7a406c81c0894b 0x92c34c44ab83da 0x126410344cd801e)))) (q (q (q (w 0x13f6116820c89ef 0x156624a84910d91 0x17622b9c0030d09 0x3522bac1030202) (w 0x22435e40418082 0x17ba2bdc60b0c9e 0x9322bfc0f901f6 0x93612581a10b5e)) (q (w 0x9322b9c7350ae5 0xdc4286424d8096 0x92c269849e86e3 0x162608a8256893f) (w 0xf22ccc55b0655 0xf9c243403d849e 0x1dd437243e787d6 0x16ae20b846a8b3f))) (q (q (w 0x99c132826d0a61 0x9b60d9825684cf 0xb2a0fec14f03f9 0x13b402c82850bae) (w 0x126c0c083588b5f 0xd6602580dc8303 0x150a126c1730499 0xdec2a245bf86f6)) (q (w 0xdfc2df437b86fe 0x113422c83a286ff 0x684005815a8b7f 0x874273400b833e) (w 0x876443840e82b7 0xdea2e1c48b0df1 0x2ac31a437b89ca 0x105c10e849e8b8b))))) (q (q (q (q (w 0xbc286421d891e 0x103c43184a6805f 0x171e16f83ce894f 0x207a087c10f0891) (w 0xdfc0a144498476 0x112611b844886ff 0x1726014838b0fb1 0x1736014850b0b69)) (q (w 0x10ba06ac30b01a9 0x126438b45d585aa 0x178e22e84b48baf 0x80a308c23d103d) (w 0xac2101c24b02e6 0xe7e1e683cf073e 0x138a308c2390c21 0xa72271c04f009a))) (q (q (w 0xf4c10e429d825a 0x76c0ec84b2843b 0x18ae1e9843e8c37 0x118a316c46f0e35) (w 0xa6c16541c7838e 0x294163820888c7 0x67c022815501ce 0x5cc24c824b0f6e)) (q (w 0x104a073c52109e2 0x21341e988711112 0x1edc43c84f6833f 0x9b440f42c782e6) (w 0x1b5c0f281e90892 0x207c308826c8c9b 0x197e36b81e503d2 0x1db2336c4890e59)))) (q (q (q (w 0x922337c47308ee 0x9261078213030a 0xe9c1dd831f0f2d 0xc6c44b431f8986) (w 0x14ba18ac31f062a 0xb543b5431b869a 0xd36246866c863f 0x123624584890ec1)) (q (w 0xd3439884930edd 0x14be16a8394869b 0x1292336c3730809 0x29c2a244a582a6) (w 0x107c18b8356814f 0x124c24b87608cf3 0x163433c888a8cfb 0x130c18a46798f36))) (q (q (w 0xd3c19143158cf2 0x16343cd888b0ab6 0x130e0bd820c869f 0x19e62ff83730bd9) (w 0xc5605b849b0629 0x11f2343c48f0e61 0x43a346c3e307c2 0xd4418d46938282)) (q (w 0x1e9c2aa83528637 0xeea1a8c5770ad6 0x1cb218dc3510636 0xd4633e87290922) (w 0xc521a9c49b0d0d 0xc56397877106e6 0x10c224dc87b0ec5 0x18b438e467d83a2)))))) (q (q (q (q (q (w 0xc2b4462d8cde 0x1c5423b87588cdf 0xc2a54687909a 0x1d941b987288d2b) (w 0x1a7617284dc8d33 0x72435b8173118d 0x18c234fc497037a 0xdd431846a381ee)) (q (w 0x2d414f835a8d4b 0x126423640b5892e 0x12643b0429f8612 0x14224bc5590d9a) (w 0x124438b4559845a 0x12443b246a98e36 0x1b1619685b48d6b 0x1d543af82210ec5))) (q (q (w 0x8f411c80d88443 0x8f411c829e8def 0x1b3c24c87628df3 0x198c24c864e8e27) (w 0x8f411c828e8e53 0xf461e886648473 0x14843d381a301ba 0x19a405585d28e67)) (q (w 0x174e36787710c8a 0x1b4239ac48f0d91 0x1d7a3a3c4990916 0x19aa3b0c6cb02e6) (w 0xf1a3bcc6630916 0x53c0db478d8b3a 0xf1c335414d829a 0xdbe1b786ca8f1f)))) (q (q (q (w 0x1a5a1a9c3530fb9 0x1dba3c8c309091e 0x1b323c9c495091e 0x1e4e3c986d10912) (w 0x1e5e2f280ab0bb5 0x11aa2e2c5c50d79 0x3ec30647a587a6 0xd3c197831a8f53)) (q (w 0xa3a18dc32f0112 0x95c0d981b503ca 0x1eae00187e2869f 0x3de07d80f70c01) (w 0x3dc30181010c51 0x1a563a586948f63 0x68c20181330435 0x1eaa099c1af0862))) (q (q (w 0x13e404c421b8e4a 0x6cc2c440998f4e 0x52425284fc89f3 0x4142ed4589904a) (w 0x13e22bac5750c02 0xc544114725847a 0xe04322431588e6 0x1ece02580de8f57)) (q (w 0x1dc23dac1b30d29 0x2243d947ab8f56 0x1d0c02585d88f67 0xd6432b47d581ba) (w 0x11cc40f43598bd6 0x1c7c29586468faf 0x41430147dd8c4e 0x3ec2ec47ed81fa))))) (q (q (q (q (w 0x1d8a3fac7ed0bba 0xc021a5c7690696 0x77439647fb8a52 0x18dc398867f0e56) (w 0x1fa31bc6f10e5e 0x1fe06880d3061e 0x13402780b106f5 0x8dc18040d185a6)) (q (w 0x204c42e40d38476 0x1cd2187c5d11116 0x224187437b8e8e 0x1ff60f687ae8e6b) (w 0x18fc23681210d11 0xdb41bd87348c7f 0xdfa344c03d0ffa 0xb4c25084590f82))) (q (q (w 0x127c3ce86c50b2e 0x19a4247817d0cca 0x192432e864f0666 0x7b43fe86890ca6) (w 0xcca1bfc03d03ca 0x3ec2ee81e50582 0xdfc07887b10fda 0xdec3cd437f812e)) (q (w 0x12861bf803d0ffa 0x1e142e7842708f9 0x1f040ad46898ba2 0x1514331841703ee) (w 0xb4c344845708b2 0x206c2b583b9059e 0x127c43887990b2e 0x7b441386690cca)))) (q (q (q (w 0x192432e864f091e 0xdfc25080fb0ca6 0x11e43ae415b807a 0xee63a3876486ff) (w 0x1e6a250c0fb0e6a 0xdfc250836d0772 0xf40ad866b01f6 0x8ec11b821a82b7)) (q (w 0xf40f6831486ff 0x1e7218ac0fb02b6 0x1cac445885101a2 0x1afc33f86f10e46) (w 0xf41a9831506e6 0x3460ad80fb0112 0x1a6439581af02ed 0x5de24e83730cf2))) (q (q (w 0x1cc218ac5491061 0x34618d879b01a2 0x1e6c1dcc36d0e69 0x3ec01e80d08943) (w 0xcbc0ad83530ffa 0xcbc07d84a081a3 0x1e9c2aa885e82b7 0x112c14b85bb0b62)) (q (w 0x213a1a9c089096a 0x1d0c24182f707f6 0x15dc2b787a70f0a 0xd4c1b683970776) (w 0x3ec0ad87130df2 0x5fc2e84353865e 0x1eb4395872702ff 0x34418d83530e5e))))))) (q (q (q (q (q (q (w 0x1ff419780fb007a 0x6407f40d183da 0x14d42de81c086a7 0x12860f681c18392) (w 0x1ad43b7454581a2 0xf40ad8577891a 0x1d9a0adc5450ffa 0x16ee3b5872b0cda)) (q (w 0x1cbc226841d0e4d 0x16ec18d87310e5a 0x15140f6815b069a 0x22419780fb007a) (w 0xdb41fe415b8ffa 0x13fc2b583bb02f6 0x90410780a50e86 0x8b419780fb0392))) (q (q (w 0x19c16483648637 0x2741dd802706da 0x13fc16684fb0ad6 0xbe43a183ab0a06) (w 0x8141068131014a 0x108404782570cee 0x41c028830d032a 0xcbc07d81ed03ca)) (q (w 0xecc04b822d0112 0xf4068815b0636 0x524210808e804f 0xdb43ed820f1076) (w 0xd44445879b014a 0x8b4412831b004e 0x3ec01e80d102b6 0x9e3fe8089065e)))) (q (q (q (w 0x3463a3837b0ec9 0x80a013c1e9004d 0xdec2da879b0946 0x1af438e850b0e2e) (w 0x1ebc0de83b30e3e 0x4c62de81ed076e 0x4c20adc1210c99 0x9c07d8097007a)) (q (w 0x7942a484aa81f7 0x19e40bb831e8263 0xb020bbc3bf0776 0x79425541958242) (w 0x3ee25080fa840b 0xb0634b87fb051d 0x214218dc5d30ec5 0x18b42f5837b8096))) (q (q (w 0x87623a821c8757 0x142c1fec5290e35 0x1d9223ac71f0e3a 0x1da2251c6d102e6) (w 0x1d6c3b1849b043a 0x87636787710eda 0xf41d981ed08e9 0x3ee07d8027012e)) (q (w 0x17d42fc83db0f29 0x175c35e44758bfa 0x3341af80c28957 0x28605082bc819b) (w 0x12ac38e87af02fd 0x17921afc7150e32 0x1b3c36386cb0606 0xf40f6835e89ff))))) (q (q (q (q (w 0x25c1d9850f004e 0x5641be826886bf 0x56c1fa83f30c6a 0xb3c23585eb084e) (w 0xb4c444858105aa 0x17443ce879b07a6 0x1c6435e871710e2 0x1c4438d86870e2a)) (q (w 0x33412b4159892e 0x3360c481831076 0x83c2de817b0fce 0x56e11681c90482) (w 0x5fa07dc0fb06be 0x1c5438c871d0d52 0x143c01e81ed0c5a 0x25c1d9802701f6))) (q (q (w 0x1ca4238817e804f 0x19a401e83390cca 0x3ee013866103da 0x9a637d83fb0cc9) (w 0xce429483d90ccd 0xf433581ed0cd2 0x83a167c0fb004e 0x72412087e7019a)) (q (w 0x124413440cd845a 0x16f423880cd0cce 0xccc19c86630cc2 0x7940f681e90cd2) (w 0xf401380fb059e 0x3ee2398612804f 0x9a601e85c506b1 0xc6a167c67d085d)))) (q (q (q (w 0x4ca169c03d0ace 0x14bc2fe400d801a 0x21f2099c7690f56 0x1134071431b87f6) (w 0x1d5c3ae87590eaa 0x2cc058800c81c7 0xb5442880dd0346 0x141c07e804b035e)) (q (w 0x1644290831b0b1a 0x187a006c7990a1a 0x32058c60b0932 0x6542ec80b101f6) (w 0x7b40f48625085a 0x180c305862103ca 0x9c01e81eb0c1e 0x7b407d8624801b))) (q (q (w 0x138c29340b3804e 0x1c410b80dd0386 0x163445b802f0a0e 0x187c24c81731116) (w 0x181401e84330166 0x180405580f70c1e 0x9c3058603001a 0x18741a183708167)) (q (w 0x1342718143035a 0x22dc06e8071037e 0x222c2c681730a0e 0x188c24a846f0c3e) (w 0x1894216817d0166 0x18840f281ed03d2 0x182c07b86010156 0x1864302860f0c06)))))) (q (q (q (w 0x360068027007a 0x32038c1af00e5 0x7b4312400d83d6 0x1732059c1eb004e) (w 0xf643118489089a 0xf41d9861d08e2 0x189c059847b001a 0x122434b40b3804e)) (q (w 0x1f1c0d040f78602 0x3f631d866e81f7 0x1da2059c1eb0165 0x3320dfc5fd0baa) (w 0x142c0bf41c38b7a 0x1884248846f0c3a 0x189430f81c30c46 0x7ac0f681e9085a))) (q (q (w 0xf41d980b303ca 0x1902006c00d004e 0x1762013c5db05aa 0x1e0c2cb83390636) (w 0x2ce26781330f02 0x4ce2ff80710ed5 0x1e6c3ce8381004d 0xb541c082e68387)) (w 0x18bc36586cf0d8e 0x85e0e1848f0bca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073927),(3,9664774160),(5,747804643539526401888490962984),(6,7121154851568265969711),(7,6308741166),(8,76473745596118426715701408),(15,1572959),(18,623997044472097261801946415304),(19,702640713217220636),(20,1835103),(21,9298172429179248173102),(22,16617053857904990317674203731435069449),(23,2596450522303779392825907806027802),(24,1253439),(26,105563787837590),(27,12618090910408166268950),(28,2268352339660451890939053325606752926706107787283620184089),(30,10603716655),(31,584369360696268336208670851216),(32,544755279439118145865691332752),(33,111611974221965),(40,9335169527058145902764),(41,138553499066414),(45,16242155731),(46,1139531665762648237),(47,1013397337400262751),(49,1121530462936432840),(54,14630510679),(55,121509726740635),(56,2596428235151942711924780200886289),(57,2596428235151942711924780267995153),(60,136355885326525),(62,8117553796211801309340),(63,56826155070416369027842188),(64,16980541611),(71,15906472107),(76,589384679741348435351477003970130569469966),(79,76171477310752275358351477),(80,139104597016753),(81,139102516641963),(83,16617053857906804222867422093791944710),(84,15680295474736128458800),(88,102264782938136),(89,1544941101287480285627889666214694659227868981313547919392),(90,104576031423285595711201291),(98,8412728729038447247554),(99,940873120095352194018654511133),(100,869297544232173614),(102,76473524226164749350838430),(103,14630969439),(104,16912957563),(105,8929093430318629888114),(106,66498926925102680015872140),(108,124806650757288),(113,940910601112325390067397607484),(114,12953313375),(115,1072104436920664117441204715567),(123,9298248983227028275323),(125,1906700021816972425492386522808334),(126,810742502202245148),(127,133603213492374),(131,9335169527061367193780),(135,133605831164082),(141,12618090910408166268998),(142,88521223381088),(143,1013422079767216174),(152,9298253513216344031400),(153,41873602851157906431836042860001878048),(155,34458075442046894512341010),(157,13020487814),(158,13020520582),(159,133053390569622),(160,1859718),(161,14905419600110310195234),(162,16308986010),(163,13020536966),(164,1026923531391565992),(166,12148154512),(169,107214464712872),(172,329425402577711871977167690448509059063840),(173,1139544309341053086),(175,2454456317570733495200563322945562),(181,20771479611374824904953459660200058906),(182,136905573990569),(187,58491143521541801809449655582419443744),(188,2028384577127457100133599765872650),(189,1409195),(191,2596450523211359430959640590614590),(192,1906774311216278323433512003518490),(202,106114483200145),(203,1135040155125457008),(204,8620303888645783627377463232553007),(205,103367622207080622914215958),(207,40211743323015102720168290703280422954),(216,9150566931049000927325),(220,12886352016),(221,12886204567),(223,911198827628094809293187719216),(224,1135043461848244411),(225,212360125659047680840684549646913446068256),(226,299616552525231895230632108049),(227,139104530219189),(229,16309239995),(232,2535600816102142132265419658395682),(233,1135030266030686301),(234,1139544860908757171),(238,3936251688831021646868733900778557884997058589),(239,14832787611),(247,1013397337601654926),(250,9335174031210079535316),(251,14020088508102268911676),(252,34458075442046894512341019),(253,124826313759663920238805051),(254,136352328163480),(256,37783396492987540009639996),(257,2596450522304259152287012330291247),(258,1135040709713608876),(267,2765545600621653349506464521470421920089882656),(269,981883686357368922),(270,9298276038910592090206),(272,13873068506513834672234),(273,104575551798932480008347677),(274,1089992070801334426),(282,124826313759666119262265406),(284,9335169500120178032760),(288,133603280773290),(289,240187873930756292923244126234),(291,11946606631),(292,76169411027718040785748122),(293,516155),(294,264946673646399610962649014289),(298,1117025756146180201),(301,1486237360156401674),(304,11946606726),(307,138555110088899),(308,47523673768733227501240772875176378399),(310,869298093786661009),(319,133605831155925),(320,126035018231867612016033842),(321,1468229558448218118),(323,292188609283274450977964998682),(324,68917073748282960992862402),(326,869298093786751136),(327,1116991675178483832),(329,123709823721632),(331,113643749955258445950803993),(334,123709823656081),(335,837768498281513083),(336,13724936103172250435636),(338,14631403723),(340,13355992207350704087117),(342,279807093454690238819551412241),(343,1008911880251637793),(344,9187505493132019597506),(347,1135043453861634153),(348,8412701700842472407194),(349,133605831123122),(350,139104597016748),(352,5111781311526360184714158991409214),(353,911162558709718156508953706535),(355,264937908971150433195214979086),(359,500916914291154792973273565514374245122082),(361,343045835697094726047596382289688525520943),(364,1026937277300359313),(374,626472924476854024459007885506),(375,309519165923766777377276010522),(376,302092432677621179267322363974),(377,170161456641861274105739316804089679413295),(378,936859786657513607),(379,837756402579406875),(380,76473708765672976156090523),(381,10671546454),(383,871548477895258300936769241117),(384,1089970077414260850),(385,36574175471427285135073297),(386,252561531298705554139634548742),(387,10738720903),(388,837768498281513018),(390,9335169527058145902769),(391,2453380080461913966375484671529557413022916630),(394,626472924476817994559859818664),(397,911162559004888579686309158929),(399,1134975282328510481),(400,76472638611294281631244428),(405,103372086810108639601950742),(409,810742502202261534),(411,36574286205938771480272946),(415,139104597278924),(417,2089335797133173826439968242941962),(421,5030347102986789281376367592996896),(422,138554707230843),(423,9150454358652851724408),(424,16242131067),(425,1094477524929470599),(426,2332717292293872877564855278870554),(428,5801160379221589802771945644883994),(432,120406858768467),(439,837748699420827695),(440,2596450522303779392819309930954790),(445,21270122678712560785971275107678732305),(447,8043649714780571410522),(449,9335065932719830827163),(451,76473745596115677668245698),(456,68916852301775236653883546),(458,2596450522303890217423131734687776),(463,75264044999732556069077149),(465,282281160255261575416230772770),(467,2596450515956845183492593700569114),(468,105565197271208),(469,2765621821877677112626597254024143668183818262),(470,316947410622438425180156444710),(474,20106946762926914808466907235166257186),(475,1135043461848514738),(476,2442105844084087247305490515523420131973914649),(478,87971601793039),(480,309521584107469920158550827033),(483,13577366650333239574576),(488,711647909250457630),(490,1135040155125456982),(491,986391685037899935),(493,9298248963432396005392),(494,37783396492988639789695036),(498,133051510972446),(499,16711983320),(500,15906472108),(502,309521584070576447956130725913),(503,1121530462131003561),(507,108203214805083494590242854),(510,73144624317690730322247742),(511,1139547611231781052),(514,21269980649851854681295169527417667606),(515,16644907176),(516,9298172442926029996188),(517,312070246660263538467466491014854744105971171298336850),(525,123705796304985),(526,302093943871829718097587798078),(527,3514715),(529,16443654355),(534,810742502202212376),(544,139104597278893),(547,134156727763131),(548,869298643206905942),(553,111225898316026438285582384),(557,10551947470165694996502),(559,299607786669183913019509448718),(561,114362498007115),(563,990912328639144093),(564,66497856851808571939332244),(565,13355929156955920621615),(566,98967590600810),(570,7626810007715157599873078458458128),(582,16241369211),(587,16241868923),(589,136351925076011),(591,15643401989337891192891),(592,138554774134971),(593,1135009369000632363),(594,1026919682631098536),(595,2596457951153752788652853595439146),(596,9150422813659485626426),(597,12483256406),(609,103366643826860),(614,12483018798),(615,15643415502336132104254),(620,299615645461932319830211559449),(622,2028448957264014187361744988487686),(623,7121294485151041167390),(624,87421376192536),(626,15089733908562725388294),(627,15089887040847405711394),(628,10201645080),(629,1116976279464910935),(630,1026944424327389378),(631,123155503849561),(632,3547451),(633,106115020226720),(634,1117015863091470423),(635,94904624722236330264051738),(636,869298093786652817),(637,3449113),(638,1139516821147631786),(639,74960263653474107748991001),(643,3514655),(644,10589007626139714961470),(645,136354475475033),(646,15938563407515484930110),(648,1089957978155278366),(649,68010047283617017535135834),(650,10884029409635961733186),(651,2596450522304591288276824347000894),(652,133605830836307),(653,68917073739262014017216666),(654,3481903),(656,3547439),(657,15906513073),(658,1801471740275482642),(660,4612231017210527285310),(661,86441553801714655652192281),(662,12550815898),(664,9298276039463033012434),(665,139104932790485),(666,12953542837),(667,264948790558054204299589271594),(668,1097830),(669,21270041474795628939919754166463053849),(670,1117016416404635800),(671,3318087),(672,981870488190722141),(673,14942313105852063088706),(675,16241442930),(677,1097840),(678,98967590600750),(679,123705796304977),(681,8043428987816261165072),(682,3383639),(683,120960977617105),(684,76473708765663080484339884),(685,3514711),(686,1135043461848514747),(687,3383643),(688,2842911),(692,10470080540),(694,1010195646379969729036085166146),(697,1008905284121591904),(698,702645114417979425),(699,16913416315),(700,16644096120),(701,837756402310529047),(702,3383655),(703,1008885483583037465),(705,3481959),(706,13392912720395093475376),(707,123709286916288),(708,76471679380617293550944424),(709,2974043),(710,15790989454925808517182),(711,1097834),(714,3088753),(715,3481969),(716,129666223386726824151810070),(717,1094498968963555482),(719,12886081585),(720,9298275992726473170974),(721,3449203),(725,109412398870107956040917039),(727,4624946528544538771598409238569095),(730,316949526759199150935728914494),(731,1876102),(734,227),(735,2535600817310809674953263623241762),(737,2596457949944716284063034502529072),(738,837755298369495067),(739,123709554950289),(740,139103053267039),(741,720663361621205127),(742,5030592224787118176846534323109950),(743,2596457951153826611658494940250174),(744,15495841549746455691326),(752,302083665936084429574922018841),(753,1139547611231649980),(756,37783285731457754703839264),(761,1139544861244612796),(762,79171683098705),(771,133603213525146),(776,1139516821281767510),(781,16980476085),(789,916112505662629223798567223346),(790,16644980855),(793,133603280773274),(795,480520577804869145837122808366858754523199),(799,58337312416998296243748892),(805,10604298270),(810,309521583996834513707028119632),(815,139098959519830),(825,12483346490),(827,869297544030929050),(832,2028448957264014187371642338213922),(834,15033483360),(835,1982583),(838,13872528070710259392600),(840,97866602373255),(841,133605293965446),(842,98967590600816),(843,1135006073687965820),(846,156546505898354161178027518096747805097990),(847,330786365749919291838315578281788996706335),(849,864776896871931935),(850,864776896872423515),(866,2596450523211359444467140937834558),(889,9335169527061367455961),(891,1139535513248047272),(892,9334921799941448073339),(893,316949526759199144338659147838),(895,86441406115155032525709329),(905,136351925100664),(914,1139516820207952017),(916,102265185591326),(921,71947670249131091943403958975269650446),(929,86441406115155582617075737),(944,102262097961003),(953,1008885488952279089),(954,105562780868657),(955,68917073743779359821660314),(956,138549069307934),(957,1139544312227045589),(958,91276186993368266130579473),(959,1117015860474355808),(962,3449209),(963,13909421554458692288560),(964,3383599),(965,3088671),(966,15938549891768062181424),(967,911200037070355696843114283038),(968,9297996781647895527547),(969,138554706968699),(970,13872496542763753201752),(971,6862891436128740794384),(972,15237587132714521968702),(973,2596450522303890217423132271558688),(974,2596450522303890217420932711432224),(975,87971601760391),(976,2596450522303779527950940601040922),(977,3383667),(978,109412029912708484048576559),(979,3547423),(980,864774697848676383),(982,14631256187),(983,2031735),(985,5801001905668187577310696190451729),(986,7121253957702868148336),(987,91277847263391892245962766),(988,13020586118),(989,12802616914984861155390),(990,1117027414004408500),(991,14020088512500382261301),(992,13577348635934796931113),(993,316949224417041260440665653296),(994,37783396483988588098945072),(996,139104596893867),(997,1013416029701980302),(998,995401079087431770),(999,129359785610246974478180414),(1000,1097814),(1001,16912531580),(1002,47522984132125641791178723186801106970),(1003,810742502201958519),(1004,14631026783),(1005,1139516821147566234),(1006,708177870553942005196874301471),(1007,3416379),(1008,1099011914909565140),(1009,14630830170),(1010,1572998),(1011,133605831098555),(1012,8412728727938734244000),(1013,9335079445721628819616),(1015,9335079445720152416409),(1016,9335079445721964413122),(1017,1139531664957218976),(1018,711652313672720417),(1019,139102919434394),(1020,76472970819353232557736090),(1025,123709354016928),(1027,138549069316191),(1029,21270122678712561708376032787566895118),(1030,13356005721448725102666),(1031,14765744323),(1032,16980418780),(1033,3449175),(1035,106115489947808),(1037,3416445),(1038,136354475204704),(1039,98967590600790),(1042,16980418748),(1044,133606032556210),(1047,842260551895662682),(1049,3416411),(1051,136352327802993),(1052,16644833409),(1053,1139540462862344379),(1054,10603978798),(1055,15369224287),(1056,12483543103),(1057,1089976669047545939),(1058,12886196287),(1059,136350046027871),(1060,8265123215508995563547),(1064,2596450522303779392810512764026894),(1068,3383659),(1075,12550840474),(1078,837748149664858128),(1079,13356357007167529508962),(1080,15348267597156779278398),(1081,3416435),(1089,139104060407925),(1091,3481963),(1092,3416427),(1093,2596450522303779392810512764059670),(1094,139102986403949),(1096,14698438810),(1097,13873054995715153903704),(1103,12886204559),(1104,114362766647431),(1105,123709823844555),(1106,86441664356061815668711446),(1107,5756068777307792465944),(1115,2596450522303779392825357446234138),(1116,97867877499015),(1117,1089992070801293514),(1126,130307229155533),(1133,1139547611231781084),(1137,133055672705229),(1142,13208765037980051890274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428682,get4 s1428682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ce3b582b70265 0x85e09987af042d 0x70c3ce831f0bfd 0x172a18fc79305cf) (w 0x7841db435f812a 0x17a43f1437d8282 0x3a43e880bb08e6 0xce4082824b06fa)) (q (w 0x15e400386730fa6 0x42c0f681eb09d2 0x13fc30540bb801a 0x42c18380ba8673) (w 0x142c10b40bb801a 0x18f210bc5750766 0x1804320864509b2 0xce4125821686fb))) (q (q (w 0x2ee0f681eb0176 0x7b413381470261 0x4541af85b703d2 0x1a414a80328263) (w 0x92c37d403380ca 0x19cc2a583fb00d3 0x2ea10bc5390af2 0x14a205dc00d0262)) (q (w 0x15e433987d30496 0x11341e042678a8e 0x1b4436686cf0c5e 0xc7a14ac24b0c16) (w 0x42c14a862d0166 0x7ac00683b301e2 0x2ce05d879303da 0x2cc285830704cd)))) (q (q (q (w 0x7b40f5800d0766 0x15c01940b38176 0x142c13342958322 0x34059811506be) (w 0x7ac0f680bb0766 0xbec20287e28167 0x1f4a05dc0830a8e 0x151c274857907da)) (q (w 0x1be159806e84cf 0x1ed217dc09109c1 0x92c10341b5836a 0x8261258208840f) (w 0x13da18fc24b0f6d 0xebc05a43398496 0xede11686f8816b 0xa1a0fdc24b03f5))) (q (q (w 0x11cc14b428788ee 0xf0626b8452852f 0xc6a163c24b058d 0x123c063431b89ae) (w 0xae01e802a818f 0x16fa0bcc13502f1 0x92c0c041398272 0x71608281c48303)) (q (w 0xe42101c4990405 0x92c45b43919122 0x1ce26d807287b3 0xbca017c24b005d) (w 0x9c42d742f387a6 0x26607c809884e3 0x1cca071c57701c5 0x1c8c31b43ed807a))))) (q (q (q (q (w 0xb3e26882ce880b 0x4e201cc24b0071 0x134c2e1413987c6 0xbce24582f287c7) (w 0x1a7a0cfc491033d 0x16413343af875e 0x10be04a813c84cf 0xd2a229c05901dd)) (q (w 0x11d21a5c5fd05aa 0xfec3aa446f85aa 0xd2c23783c70862 0x1d5c01c875e8697) (w 0x99a01cc68f0e32 0x15dc17383b303a6 0x224402c814684cf 0x784077817b04ce))) (q (q (w 0x42c078820f0422 0x4442858253022a 0x2cc25081ed0c5a 0x772133c3b3001a) (w 0x17ec2f885fd0bbe 0x11bc1a581af06fa 0x15bc3c285710b2e 0xe431041338266)) (q (w 0x15dc17381330ece 0x15541d9850b0c5a 0x9742b587a30abe 0x74c0bb8405074e) (w 0x15dc17380a5017e 0x99c1d9850b0c5a 0x44408a810b01e2 0x7b400680b30942)))) (q (q (q (w 0x1c1408d86ec8073 0x65c14b413384b2 0x5de31087690e32 0x246048850b0175) (w 0x74c07580e90032 0x24407440bb8766 0x173a048c35f0766 0x151c20b844d02be)) (q (w 0x163c2a587d10fa6 0x244052882f0af2 0x246316835f0aee 0x1f4c2a3815f0385) (w 0x18b441785790fa2 0x15e43e8832d014a 0x10bc3dc8212832f 0x224407580e90032))) (q (q (w 0xc1c0cb40e9817e 0xecc2bb81d30176 0x6340db40bb8aea 0x2e4115807f04ae) (w 0x65e0f581e503d2 0x3a40f581ed0176 0x2ee00680b30072 0x2442b4810109d1)) (q (w 0xd7c07483b303a6 0x1fc03082568123 0x24405c822b01d6 0xe4059800d0176) (w 0x1860f581ed03ca 0x902048c22909f1 0x7241028229051a 0xe6059803900c2)))))) (q (q (q (q (q (w 0x14d4083818f0ab1 0x6242524061845a 0x17b40af85fc8167 0x190205dc5fb0bd6) (w 0x1d9c395871906aa 0x176c1ba80ba8203 0x2ee08082ad0bda 0x150401382d50aa5)) (q (w 0xd4405d879b0f3a 0x2cc1eb8211014a 0x41c285862d082a 0x4440f481e503da) (w 0xecc078810b022a 0xe41168825001a 0x95c0f68060804f 0x9e01c822d004e))) (q (q (w 0x1ca030c14d0619 0x1b3c2f281af07f6 0x179205dc6cb0d8e 0x1b2c36386cf0636) (w 0x1e6c2b8824b0b2e 0x100c1da41018776 0x7140be84190802 0xc240d782ad00e6)) (q (w 0x1b0c36785e50c16 0x1b2c35c86cd0ce2 0x1db2039c24b0d92 0x1b14110846b07a6) (w 0x2ec2fa844b082a 0x222425a84b702b2 0x21c43ce836d0f0a 0x125c039879b0ba2)))) (q (q (q (w 0x3c431680270072 0x34088850b022a 0x94c0f281e90766 0xc16a80068217) (w 0x5363f988110d2a 0x1cc3cd879d06da 0x10d41044073892e 0x13c4444846b014a)) (q (w 0x21c43ce842701d6 0x1bec0b980570a1a 0xc04236824b0d8a 0x1c9434a8309051e) (w 0x125c31680730cbe 0x95a039c3b30a16 0x1862ba823f00c2 0x1cc030835f042d))) (q (q (w 0x7a40f281eb0a16 0xe400683b3092e 0x7b4085862d004e 0x2fc2de810e804f) (w 0x18611681c9041e 0x1d7c3aa83fb00e1 0x1c624c87130bee 0x17f43b481af037d)) (q (w 0x12dc22584150902 0xdb43c28597096a 0x92c08085d1099e 0xc0c3aa40738176) (w 0x12642fb875f0c3e 0x1ebc05d80730e26 0xa3a039c3b30a16 0x6bc18f410b8fae))))) (q (q (q (q (w 0x1ca0acc7170e32 0x18408a80f104a6 0x340888039004e 0x205c120407383da) (w 0x7a40a6415f845a 0x794080879d06da 0x57c05d824b0f5e 0x1c401c802700e6)) (q (w 0x9c039815f0176 0x7ac28540718072 0x6f428c83228177 0x92c2c683d90ab6) (w 0xc242368173053e 0x3b40758083014a 0x1ebc2de81c700ae 0x7843cf40578cbe))) (q (q (w 0x1ebc2de810f042e 0x6dc0c683210f5a 0x7ac2ba823f04ae 0xecc05d807103d2) (w 0xe4013807302be 0xcb402b4071801a 0x1c940f4865f051e 0x9c006815f00e2)) (q (w 0x7b401c807303ca 0xf0420b8738801b 0x1cdc23e85b90b2e 0x11343b9873f0efe) (w 0x454013c73f0e82 0x207438784f50e7a 0x1cec08c800d0222 0x120a01cc119001a)))) (q (q (q (w 0x15e2e887850efe 0x1c6360824b091e 0x1cfc39d80390942 0x1c3c08884f5103a) (w 0xe600681190e82 0x122441988730815 0x10543bf87c280e7 0x13d439f822d020e)) (q (w 0x1cec3b981e50222 0x15a05dc119022a 0x2ec360824b092a 0x44427a873f0e76) (w 0x207400681190e7a 0x3408c80390e1e 0x1cfc24c80568177 0x1cec02bc7390496))) (q (q (w 0xe405d80610d82 0x444387881d09ea 0xc1201cc00d0232 0xc94027804d05d6) (w 0x22420080df0646 0x13d430b841d08fa 0x16c4341873f0dea 0x204c28687a70f32)) (q (w 0x122407881eb0ba2 0x1cec006873f089a 0x1c3c32d87410e7a 0x3401c803d0c5a) (w 0x185c08e8638809b 0x189a027c0890156 0xf6c226804b1016 0x199205dc03d0b42))))))) (q (q (q (q (q (q (w 0xf431085f90f66 0x1804025880a8203 0x2ec2da41118bb6 0x456316803d0aee) (w 0x12c044848d10a1 0x199c3b785fb0c46 0x456316803d022a 0xf408a83fd0e3d)) (q (w 0x12c244880a822b 0x1dc4312871d0eda 0x18b401e86690bfa 0x12a208ac115023b) (w 0x29405581bd0426 0x6843ea843d02de 0x14743d385a3062e 0x133c28685d110a2))) (q (q (w 0x1224226804b035e 0x188c31386210bb2 0xf419886010c06 0xb440538358829b) (w 0xeac04c87a7010e 0x122402581af0a1a 0x17ac38c83350676 0x1bb431a86570e36)) (q (w 0x184c38f867b0e22 0xf408e8115029a 0x4b409580878c5a 0xe4078804d024a) (w 0x26603c820e809b 0x1b0417181c9088e 0x21240558323061e 0x1634445855b014a)))) (q (q (q (w 0x122c39c40a78c72 0x4842f741158e82 0x45442880a70096 0x3c428586170112) (w 0x196c40e870f007a 0x7ac006804d0072 0x105c1e08660822b 0x1644331810107a2)) (q (w 0xf42c687990a0e 0x195c3bc86690cd6 0xc3c0e48098829b 0xb8c2f685e5088e) (w 0x141c06f83230096 0x83a04cc58d0ab6 0x63e2bd81c904a6 0x12c2fe83310bb1))) (q (q (w 0x2ac0c780df0132 0x141c3ea80a5015a 0x53401e858d0222 0x454092812d0256) (w 0x2660788039009a 0x13404c81c101a1 0x141c25082688133 0x1c5a06fc03d0b1a)) (q (w 0x26438f80df0916 0x13401c80f1029a 0x454095812d024a 0x224c2f9404d8f5e) (w 0x10dc2094099845a 0x264327817307b2 0xd9c1b280a50536 0xc8c32c82e30716))))) (q (q (q (q (w 0x19a4006865b006e 0x16342ad82350b62 0x198c24884cf110e 0x196204cc03d0cce) (w 0x10ec174844b0be6 0x5bc27e81bd087e 0xf941168491081e 0x8b429a8107082a)) (q (w 0x15b206fc6630cce 0xba408d851704fa 0x11c272855104b6 0x11ac15583d10342) (w 0x194c3248511033e 0x180c19885dd0cba 0x14842c6855b0cae 0x124426788870a1a))) (q (q (w 0x198c0b9803d0cce 0x4b406f864f0cc2 0x17442d184cf110e 0xf433386630922) (w 0xcc404c808b010a 0x4ac301804d0cd2 0xe432b800d0cb6 0x12c41c587e0808f)) (q (w 0x107420a844b0ef6 0xf41e886650782 0x164419885bd0cc2 0x11c0ad87290f32) (w 0x196c096812b0c06 0x13432b8669001a 0x185a023c039007a 0x3c4428808903d6)))) (q (q (q (w 0x26639e87390922 0x14d43ed808f020d 0x29436087f7045a 0x2243a180ab0656) (w 0x48428586170c72 0x26402585ef024e 0x12442c685070ab6 0x34387873d0e72)) (q (w 0x7a4059409981e2 0x8b408388250fb6 0x4562ab83c881bf 0xe2c2f987bd0846) (w 0xd620a6c535045a 0xd442c685070faa 0x14d406f80a5029a 0x264095812d01e2))) (q (q (w 0xe401e804d008e 0x15ec1bd85e481bf 0x1f54088815b8156 0x63e2c6850704d2) (w 0x4b409580df092e 0xf40788099024a 0x266023804d0072 0x3c4428804f01b9)) (q (w 0x1f52027c58d0a0e 0x1634088850702b6 0x1e2c3a140df807a 0x7ac28586170902) (w 0x83c04080a50896 0x1cfc11681c90482 0x22405340818e1e 0x49c090850b0c2e)))))) (q (q (q (q (q (w 0x1264027804b0bde 0x3c439c80810d82 0x2640238039007a 0x13e006870f009a) (w 0x5ec0c483831075 0x8b40e48241041e 0x117c3cb853a8103 0x29c0258796814f)) (q (w 0x1f2053c3310a76 0xe2c05880a705c6 0xf406f87ad0e26 0x12ac284826880fb) (w 0x4ac01e808100fa 0x2640278125025a 0x13401c80f1008e 0x6741fa40398f5e))) (q (q (w 0x2292023c3d3081e 0xf40c7404d8112 0xe60f68038809f 0x15f442c80470f31) (w 0x122420b83c10b22 0x34013873a808f 0x1cf431681eb0a16 0xd7c3424027801a)) (q (w 0x9e01c800d004e 0x15e203ec3fb008d 0x152c29c84eb0f8a 0x8340f0879f0b1e) (w 0x95c0d381b70306 0x14a204cc1e90072 0x86c19883790402 0x8a421680fd051e)))) (q (q (q (w 0x3a404c80a7842a 0xe40cb81e503d2 0x120c16687868133 0x6bc19880b19006) (w 0x189c3b582b704f2 0x1d4c38587710bfe 0x6bc12a80b081bf 0x17ec3b382790662)) (q (w 0x1d3438386230eda 0x65c20480df0132 0x9c29e80e90c5a 0x11c38b40998072) (w 0x1c5438c81af07f6 0x1c7c38e871b0bd6 0xd1a023c62d0132 0x11a04cc3cf1006))) (q (q (w 0x1f42c7404783d6 0x106c29440b18a72 0x92c10a83dd01bf 0x4460d3836f04ae) (w 0x48601c83070161 0x1d5c0bb81fb0b61 0x44409041278d96 0x9c0f581270c5a)) (q (w 0x9e023821d0072 0x1b4415b833100d1 0x874013871f0c4e 0x11c09387930c5a) (w 0x12a435e402783d6 0x1a61ee824b0402 0xcc412582550df5 0x1c6c3b686cd0ece))))) (q (q (q (q (w 0x7ac31680270c46 0xf72013c0470f26 0x92c3dd404786f2 0x18d412580468223) (w 0x1c7435e870d0892 0xa3a023c2150e3e 0x69c0da86970162 0x207a058c25709f2)) (q (w 0x8a41158697014e 0x794180862d0162 0xe407481e906be 0x88a048c0270122) (w 0x6c436782e90222 0xb7c04c40a78e5e 0xcc42da40998812 0x27c147881f0496))) (q (q (w 0x1e4c3168309085a 0x2c62758216813f 0x27a088c4f9013d 0x444128835f052a) (w 0x7ac04881e903ca 0x1dc2013c039004e 0x1a2048c645014e 0x16643e7406981be)) (q (w 0x1c8428586170112 0x1cfc387873d0cb6 0x3e408e40a7807a 0x37e2fe86250cd2) (w 0x14a42d086ff0c4d 0x188c37f86668223 0x16d41ea83db0222 0xc9c1d2807f014a)))) (q (q (q (w 0x14f41e783cd1006 0x18b42c6850703ca 0x1f743984111869a 0x3e42fb411d8cd6) (w 0x4741f186630c3e 0xb3401e862d010e 0x1c07c87d48243 0xf43e8864b09d2)) (q (w 0x3541e54007814a 0x1406ac4ed0736 0x444090807f000e 0x6dc0a8818d01be) (w 0x95c0d381e503d2 0x16c40bb858d0a0e 0xf41a6862d0f32 0xe40068027014e))) (q (q (w 0x1fe044819a800f 0xc04216828f103e 0x1c0d983330436 0xf431685d11026) (w 0x7940f48257069a 0x1852003c039004e 0x44632c85ed01f2 0x1c6c333852b0c85)) (q (w 0x3e42ed41218c46 0xf741bc86290c02 0x37c04381110242 0x18b42c68507023a) (w 0x3f2088c03d069a 0x86c216881f0a56 0x8ac11381e90666 0x163400385070452)))))))) (q (q (q (q (q (q (q (w 0xd34013803d0c5a 0xb34167412783d6 0xf3c307860502b7 0x12a419883290432) (w 0x6362948069064e 0x8ec04fc1e9013d 0x49c088818f846e 0x4460038215004e)) (q (w 0x137c1bf807f0859 0x17444098099046e 0x654034811c80ff 0x8542c6850700fe) (w 0x8dc11d828e80ff 0xf4023807f0122 0x1cb40698120808f 0x1c08881e9008e))) (q (q (w 0x18b401c858d0a0e 0x29c093834d007a 0x1e0f5800d004e 0x7ac00685cd0e7d) (w 0x1cf43a08489089a 0xf4316800d0e7e 0x229c3014047804e 0x19ac079864680ff)) (q (w 0x195c07986348123 0x1fc04885290662 0x60c33b80bd010e 0xe412b81e9036e) (w 0x9c06f8007007a 0x199407986408133 0xc9c23e80e307f6 0xdb42d885c10796)))) (q (q (q (w 0x113424483dd0f32 0x8ac043807f0122 0xe406f8099042a 0x11c013803d0c5a) (w 0x10b4198881e80ff 0x95c0f281b30582 0xcc41dc409983d2 0x1a5c40f80f307ba)) (q (w 0x3f421680f70666 0x854114822b044e 0x29e0f4862d0132 0xd3c1148227051d) (w 0xe403f81e9014e 0x1fe0038027007a 0x117c1c682e308cd 0x17ec07c804b010e))) (q (q (w 0x1db438d8623007a 0x89c18040878cce 0x21c0f480990452 0xf401c807f0eda) (w 0x7ac0238007004e 0x1d042858528808f 0x1fe01e800d0e7e 0xf3c19a821902b5)) (q (w 0x184c33d86ed0d7a 0x1a4294818d064e 0x3e405d8296810f 0x19ac38f85ff0c4e) (w 0x95c0d38177010e 0x18b43cc85b10b22 0x21e06f803d0f26 0x19ac3138091009d))))) (q (q (q (q (w 0x79404f80690476 0x18b406f8087042a 0x11c03f8793007a 0xa72027c039004e) (w 0x85401e83dd06da 0x191c04888a4810f 0x1b4434b8089046e 0x21c335871f0c4e)) (q (w 0xf42c685070316 0x191c048804c810f 0x19ac38f86270da2 0x13cc04f8069032a) (w 0x141c04c8215010e 0xf43c9862d0b1a 0x7a4013804700fe 0x2292034c039009e))) (q (q (w 0x8dc147407f81e6 0x22403f8645032a 0x18943678669069e 0x13c0f480690e3a) (w 0x18b42c685070072 0x9c01e80470f26 0x2642348040809f 0xd1c185818f04ae)) (q (w 0x190c1c683cb0526 0x1b3429e808900fe 0x188c38d876d0cce 0xe4006804f0e7a) (w 0x18b42c68507000e 0x9c01e80470f26 0x1bba003c1ed03d6 0x3e433240278162)))) (q (q (q (w 0x1062fc86210202 0xf2a013c005004d 0x12d2023c38b0de6 0x95a027c3cb0f7a) (w 0xe400381e5061a 0xec09a84dc80d3 0x214045802f06ee 0x2bc099822306b6)) (q (w 0x204c19882e90336 0x92c43888330ba2 0xfa4023407f892a 0x1004227807f0436) (w 0x125437d85b507c2 0x3f429e83310496 0xc0434a842d0612 0x8fc11c86110ae6))) (q (q (w 0x1a410a822d047a 0x79400681e903d6 0x7b43168039000e 0x9040c18204800f) (w 0x142c03840478392 0x1cfc40e87410e76 0xa9c12f851480d3 0xf1c2d584110016)) (q (w 0x2e125841702e6 0xfec200845708da 0x147444383e10806 0x127c37d85b50b2e) (w 0x1e4418483310496 0xa3c40f8695085a 0x1c60f581e50d2e 0x1b2403fc7c50d8d)))))) (q (q (q (q (q (w 0x1af425486cb0d9e 0x21612586d10496 0x100c20082d10d01 0x120c1f1845908ae) (w 0x12a42f286c9052e 0x1b0c35c86710d96 0x1af430586cf0da2 0x21e06887990b62)) (q (w 0xfec20084570015 0x16d434682b70806 0x1e642d885910df6 0x133c28e88711112) (w 0x189c16683e28017 0x2c1938331079e 0x105c16185aa8017 0xdc400587710eb6))) (q (q (w 0x22243cc859102e6 0xcc40bf400b90e2 0x1d8c30f87550117 0x105c1e0400b8016) (w 0x1c7c38e87150e2e 0x2e3cc85910016 0x1f043df83df0745 0xa0a048c4170b56)) (q (w 0xc9429f83f10516 0x20c02481630286 0xc7c1b886fb08b2 0x1d84198829701ce) (w 0x188402085f90ebe 0x1dac38c868f0e92 0x141c043800b0ed2 0x14342d888130a3a)))) (q (q (q (w 0x1e642e884cf0b1a 0x5f40d9808501a2 0x11c03481a700e2 0x7a401c825703d6) (w 0x1063d7800d000e 0x11e36582030ebd 0x812024c2510081 0x1b3a034c1c90452)) (q (w 0x1b2436586d100fe 0x1a40f586bd0952 0x210203fc0070082 0xca042c6fb0262) (w 0x93c420835f10da 0x150a019c1eb03d2 0x4e40fb81430552 0x1704444845908ae))) (q (q (w 0xcc3cc88710b6a 0x6b404283fb0802 0x64403f836f035e 0xc2436484a902fa) (w 0x1b0c35c86710d96 0x85435e86cf0da2 0x3440f581e909e6 0x10401c804900d2)) (q (w 0x13bc3e24033800e 0x2c39b873f0e72 0x4c4169400b8496 0x3ac335407f81a2) (w 0xc7c2f080a5008a 0x128c31386470672 0x216068871f0eca 0x8ec042800d0015))))) (q (q (q (q (w 0x133c28e81e900e2 0x34412588710fbe 0x7ac00380690066 0x2e01c8041042a) (w 0xc7c05283bd05ed 0x2c3af87610672 0x7a410a80710476 0x133c28e88710fbe)) (q (w 0x1a406880330496 0x2e00380410072 0x17642fb808b0121 0x17042c885eb0bbe) (w 0x92c43888890f32 0x1d41ef813680e3 0x5cc19c85ab0f7e 0x31a042c4170406))) (q (q (w 0x10040e88543070a 0x116422b86fb0286 0x18fc30f82970662 0x1c5c34586fd0e8a) (w 0x17042d88071010a 0x21c444487df0f32 0x8ec03f40718496 0x1a40f4828f0bfa)) (q (w 0xce40e781f880ff 0x128c31382970406 0x1c43a8871f0eca 0x6bc0d681a900fe) (w 0x7a427982150866 0x1f7c3cc85b103d6 0x1a4068824b10e2 0x1c600380410072)))) (q (q (q (w 0x1d437d8165026d 0xce40be833108b2 0x11c34a8621052e 0x1c643a4875f0ec2) (w 0x2c03887690ed6 0x1e6443885b10fbe 0x85421980330496 0x3440f581e909e6)) (q (w 0x10401c804900d2 0x1622005c7af000e 0x8b412082570306 0x13bc02b403383ca) (w 0x10639f873b0d82 0x2104023c271028d 0x16c41c587ad0f32 0x182c14b82790fe6))) (q (q (w 0x1af436786bb0612 0x28423083eb0896 0xcc12b80410a7a 0x3400381e503d2) (w 0x12601c800b03d6 0x207c001829f0161 0x17f4025866880af 0x1fac02383270b6a)) (q (w 0x88418f802704f2 0x1e6426785b10a3a 0x6cc3f9838b0f5a 0xfac22581a700ae) (w 0x10429e80a108c2 0x7940f4803304ae 0x2c0f5800d000e 0x1ebc024824b0072))))))) (q (q (q (q (q (q (w 0x1e43bb821a804f 0x111405280af07d6 0x80c0b981bd005e 0x42c0a9846d01fa) (w 0xedc37b83090ae6 0x9c10a823d047e 0x79400681e90066 0x1e003800b0072)) (q (w 0x2e1e085950f29 0x1c5420b83d3094d 0x1c7c38d87190e2e 0x14a006c57707aa) (w 0xac0074027800e 0x60008524805f 0x9c08c8007005d 0x1024074802a805f))) (q (q (w 0x14f4003800f023e 0xce0f5802f004e 0x153401581b3032d 0xcc0b481e5001e) (w 0x324013802f000e 0x1c266802f000e 0x7dc2a7842a804f 0x95c40d8597042a)) (q (w 0x120c0d385b30b72 0xae1fd84170f8a 0x103c0b0803b02f1 0x15f442c83f5081a) (w 0x120c3e184510b62 0x18240de8331066e 0x105405981eb09fa 0x41c1e9814b02fa)))) (q (q (q (w 0x7fc29a86ad00a2 0x1ac4353822d104a 0x1acc35783fb098e 0x9c00386a1001e) (w 0xbe31680070d56 0x16f40bd80610199 0x9c116802f0482 0x9c00384cc804f)) (q (w 0x12dc20a800a800f 0x57c186400b8896 0x9e0f2822d04ae 0xbe1d0823f009d) (w 0x12da019c23d04d9 0x8fc1e682570a46 0x1c3f240398742 0x1063d486508077))) (q (q (w 0x1b9a023c6a30ca1 0x1b62024c6e30922 0xba4315404f8d4a 0x14e0eb81d480a3) (w 0x1b8435b87a50dcd 0xbac34e40578dc6 0x25402c805e80c3 0x1fa4014405f8052)) (q (w 0x1c60f6801e80d3 0x33c02c87cb0dad 0x1b603687d90052 0x1e633183b10e2d) (w 0x18d203fc2a30561 0x171435e871905de 0x228c1b440858762 0x16ac20b8584810f))))) (q (q (q (q (w 0x39400f408b897e 0x21e04380288123 0x1a41e6827f09d9 0x22c40340998052) (w 0x211c3e288068117 0x27e1e886610cca 0x94c005c00b0969 0xf44198809f0b92)) (q (w 0x211c095812d0c06 0xec4330866500e2 0x17c0148079107a 0x14c41ae82f4813f) (w 0x1a404c838b0512 0x3042cd84ed013e 0x16f441f8071000a 0x27e02f8029003e))) (q (q (w 0xa41c681250131 0x172444683c08133 0x1e2410a871f0b22 0x6bc0ac82c702d6) (w 0x2ac38c80790096 0x21440340a18cae 0x4b414e865f06da 0x18d432b80a10bd6)) (q (w 0x26404f87150d7a 0x211c41f80050b7a 0x7c03c883d00e2 0x21a04fc05f0052) (w 0xbca043c5c9044a 0x18a40438807043e 0x199c32780790182 0xbc1e8808a8143)))) (q (q (q (w 0xe3409281e5053a 0x199c1fd83d30142 0x211c32786650cc2 0x17c014807900e2) (w 0x201c10f800c8117 0x12fc0608635010e 0x1954403400d8d7a 0xf340178327059a)) (q (w 0xe3409281e500d2 0x1af438c8173001a 0x1404583b10e2a 0x20f40388847107e) (w 0x17c014801f00f2 0xf0c015400d813e 0xa643328661064e 0xe244038279010a))) (q (q (w 0x166c1b4836d0716 0xb242de80990182 0x7a42038079058a 0x1401484c9097e) (w 0x20f40388847107e 0x6409f801d0026 0x7c02f800d0036 0x4e0928038801b)) (q (w 0xbc200ec14d0051 0x11f426283110632 0x168420b81990b72 0x199c288801d100e) (w 0x20f403c84c9097e 0x1994423866107f6 0x264040402b8762 0x20fc03880050382)))))) (q (q (q (q (q (w 0x3402f80290b7a 0x6642dc847e8053 0x1c6420b83fb07a6 0x201c1ea87150e36) (w 0x20f4014801d0056 0x1c442384c9097e 0x7c02f800d00f2 0xec4325400d80da)) (q (w 0x17ca006c00d0fa2 0x1bcc0a781930f7a 0x244006401d8716 0x7e131807e801b) (w 0xb2012c02500c5 0xa604d809d00f6 0xae26b84d10ed5 0xb626884d30ed1))) (q (q (w 0x158400680b706ad 0x15fc32d402f88b6 0x194201cc7f50c2e 0x17e318860d01e6) (w 0x1b92031c3e700c5 0xac3b8406989a6 0xb8409483ce8057 0x1c641b86e480db)) (q (w 0x1d7a03cc4db0dc9 0x1caa03dc76309ae 0x199203fc72f09ae 0xaa040c66909ae) (w 0x1a4375402b805a 0xb8408b83ce805b 0x21600687a080d3 0x36a043c0d90629)))) (q (q (q (w 0x341df408b801a 0x26600683ba8123 0x38204dc00d01b9 0x341ab409d801a) (w 0x2860068322813f 0x2142053c00d06b5 0x343cd40b1801a 0x2ee0068798816f)) (q (w 0x1742060c00d0a19 0x3443840c7801a 0x336006858c8193 0xf62067c00d099d) (w 0x3444540d1801a 0x3e006800e81a7 0x1e7206dc00d0a6d 0x3411140dd801a))) (q (q (w 0x38600683ac81bf 0x8d2071c00d0a2d 0x341ca40e5801a 0x3a6006818081cf) (w 0xdc2075c00d033d 0x341f640f7801a 0x1f6006807c81fb 0x5fa07dc00d01f5)) (q (w 0x340264101801a 0x42e00682fe809b 0x1a039c00d00e5 0x3401d4007801a) (w 0xee0868630801b 0x26a062c0c50791 0x5cc068410d8156 0xf40d7877c81a3))))) (q (q (q (q (w 0x2fc1b4403d81ae 0x47634882608223 0xd5419780310c19 0x40c1af85e68063) (w 0xdc36c410381e2 0x1b6c1bc803a823f 0x6ec422403b86e6 0x211405f80348243)) (q (w 0x1b6412586b70242 0x4ae1968242824f 0x8bc10588b90751 0x1f4375800b0466) (w 0x45c306859f0662 0x1f9444f879f03de 0x1a6c09084cb0982 0x1b8412586b70dc6))) (q (q (w 0x48401a88450dca 0x48401a400b908a 0x4ac3184035908a 0x3bc07880a50172) (w 0x92c35b80590f3e 0x3442281270242 0x130423d800b0db6 0xc2005c12705d2)) (q (w 0x1f9405c86310206 0x92c35b8035014a 0x3636d8127108a 0x18c43cf80f10061) (w 0x1adc05287e50172 0x49c09088450496 0x220c37540318db6 0x221c2d1880d0872)))) (q (q (q (w 0xad405385650ac6 0x1f626584c70536 0xa1c25a803b0dd5 0x78c13d84850416) (w 0xc9c03e88a10596 0x49c17482d70792 0x3bc3f280a501da 0x92c35b86e30242)) (q (w 0x2c374800d108a 0x1cc2c9407d8dca 0x1bac225803b078e 0x13b416d853300c6) (w 0x1f415883c9059a 0x1b8c372859f07a6 0x132c26086d50dbe 0x3b408b812705d2))) (q (q (w 0x3437088450242 0x211444f800b0dd2 0x49c1a481ca8017 0x1b9c006c24b0d6e) (w 0xc4373400b8016 0xb2a018c035001a 0x94374403b80de 0xa1408d87f10662)) (q (w 0x44c306803b04f6 0x1e7c01883c3078a 0x27c2b18813113e 0x1f9400686e705d2) (w 0x2c1b68035014a 0x1b5436f8121024e 0x2e36b8845098e 0x3624982e90109))))))))) (q (q (q (q (q (q (q (w 0xea2012c1f10751 0x1e436d403183b2 0x1292037c587006b 0x12e40ec816d030a) (w 0x9dc2328399011e 0xb401a82d700de 0xba43e6407380e2 0x1e4016849d0dae)) (q (w 0x109447682ca80fb 0x221c0d0840f008a 0x16a42d285210b06 0x21626084bd0976) (w 0x1f2415e81d90949 0x21421c844b07de 0x1fc41e980db0536 0x1b8c37286e10f9a))) (q (q (w 0x127425e84bb0daa 0xdb403c816f005a 0x3c1f380350792 0xd41e4807d0982) (w 0x1e40fa86e680f3 0xf241cc85bd0b3e 0xb40388073006a 0x1c40f3802480e7)) (q (w 0x15c2c580de80f3 0x227c01d40578d6e 0x1b9c03e80570422 0x3c25987e1082a) (w 0x130424382910b7a 0x18c436c839906da 0xb401a83c90742 0x12b40dc803e8077)))) (q (q (q (w 0x1fc41ce80730076 0x4bc03c81510daa 0xf241d083cf03e6 0xee038802d006a) (w 0xb1c074804508c5 0x1a6c3ba80af02e6 0x8cc24386b70522 0x1b8c01d8215095e)) (q (w 0x1b64372836d00e2 0x1b543f883a10c62 0xf2403c8151005a 0x14cc038403b806a) (w 0xee01d806f005a 0x12d40b684410061 0xc60168465071e 0xe2c1e4880f09d9))) (q (q (w 0xb41f38031006a 0xd2018c0710076 0xc401dc0710682 0xe2c40882b0807f) (w 0x98c1518071006a 0x111202bc02d0062 0x4442de824500a6 0x178c0658421025e)) (q (w 0x9e41e682ed08ba 0x203c40884ed1176 0xd141c5833d06d2 0xfc0188071006a) (w 0x92029c057005a 0x1b5413c402583b2 0x9403840578dbe 0xe7425a84b10842))))) (q (q (q (q (w 0xb2a012c02d006a 0x22413d8651113e 0x169c2ad80370236 0xf4c012844b0872) (w 0x16f40fa86e705d2 0x12f425d86e10dc6 0x15c016806f064e 0x1b6436b803f067a)) (q (w 0xd41a2860d00a6 0x12c2012c0710062 0x15c15a82b3090a 0xb40388035067a) (w 0x96012803f0062 0x29405687f70db1 0x7d44214031805a 0xfe36b802d0db2))) (q (q (w 0xb8c01f801f06c9 0x16f428188130142 0x1b5c01880890e86 0x15c31886510c1a) (w 0x4a40388341067a 0xc9c07881170246 0x130425e83c9079a 0xd40168811004a)) (q (w 0x9416f80348063 0x1b9c22e8446807f 0x20cc04f82e300fa 0x12ec36b87430a02) (w 0x1c41b6802d0982 0x110a029c60d0db2 0x1f4373845d0b7a 0x22435b802f05c6)))) (q (q (q (w 0x194405686d700a6 0x1b403480f10c1a 0x9ac139803b0022 0x1c402b86310db2) (w 0xe2c1cc839d0742 0x12ec018836d006a 0x4601f8025005a 0x4fa012c04b0135)) (q (w 0xcbc06e402d812a 0x10ec2d180c6805f 0xcc404480a08063 0x9e0f68026806b) (w 0x13b201dc2810191 0xfe1e484b508ca 0x30a029c61b020d 0x4c41c4057824a))) (q (q (w 0x39a009c0110056 0x152a034c4d50702 0x1b63a5870304e2 0xfa037c7a90db5) (w 0xf4c018403f8562 0x104037865a8063 0x2dc1b080a08083 0x1b5a038c0c71026)) (q (w 0x172039c6e7023e 0x33202ec39d0466 0xaba03cc0110016 0x1292032c0f100ca) (w 0x203203ec16710ce 0xb7c1cf40858536 0x7b4003408f8246 0x27e00584c10137)))))) (q (q (q (q (q (w 0x2b634a84d7051d 0x4b40f481e50066 0x26c0f688390056 0x3c24d803c8067) (w 0x1dc01a87188197 0x1da43a48433026e 0x1d2c38187ef0c42 0x104c155840e806b)) (q (w 0x117c17284370052 0xd43b387190662 0x6f40aa81e30106 0x81c10481a5039a) (w 0x222427d88130a3a 0x140c28281ab0fbe 0xbdc08680fb0a02 0x12f425d81250c82))) (q (q (w 0x1b2c34780d700f6 0x1d843b487010e92 0x1fbc31080f90096 0x1d2c01588390e06) (w 0x1fc05287f88053 0x95c0d3824d01f6 0x12c31080f90052 0x1d840be823d0fde)) (q (w 0x1b2c34a87030bf2 0x3c03d88390e96 0x1912014c02b03ca 0x141c07c810d0026) (w 0x12c3f7851f0c4a 0x1d3c2fe87090196 0x3c01484d70d9e 0x1fc2009c02b1072)))) (q (q (q (w 0x1a543f9838b00da 0x4640f2874b0e06 0x15e2014c02b1072 0x1fcc1c587f104e2) (w 0x135c3a78709051e 0x20408c81e50052 0x27c01588390026 0x7b40f480330136)) (q (w 0x26c0f688388027 0x12dc1c186328053 0x15a019c18900a6 0x7408a40358232) (w 0x1f6c17c80350716 0x46401984fd0482 0x7a4056822d024a 0x9c003802b03ca))) (q (q (w 0xa400980070056 0xbec3cf400783da 0x3c42f382af020a 0x8c01080fe8027) (w 0x6e00d8352803b 0x61403e80d91051 0x7640b381c90c0e 0x50413287e6804f)) (q (w 0xae1208029827a 0x7240f180270c65 0x179c0258650804f 0x1b8c3c686ea8067) (w 0x167c01980fd0dca 0x17c16582cd05b2 0x7cc0878363017e 0x55411982310aba))))) (q (q (q (q (w 0x99415d8027014a 0x6c00e800f0fce 0x11140ed83eb0006 0xd60e481e302ce) (w 0x1674332878f0cc5 0x167c01980fd01f6 0xb6427681f30072 0x12dc165855d059a)) (q (w 0x43c0ef8363017e 0x1f9c13282bb014a 0x740e4844507d6 0x2cc120816f0036) (w 0x55401380350482 0x76c1f581e302ce 0x4ec00781c9088a 0x9940f18007013e))) (q (q (w 0x9e0e485bd0fce 0x141437280a90dc5 0x1bac02f86510116 0xb2c16682d90b3e) (w 0x7400d80c306c6 0x72415d80a50106 0xce2de87e704ca 0x157413281f3028e)) (q (w 0x54404f85bd0fce 0x8cc0e482310492 0x1a4a01ac007029e 0x92401a80bf012a) (w 0x1c0a782330462 0xa430340358392 0xe405f86928073 0xe601381c9012a)))) (q (q (q (w 0x1b5a029c0070fc9 0x142c328860d0a76 0xb2c0f884ed0f5e 0x2f41b1800300be) (w 0x43c05282e307d6 0x5143f384450576 0x1c008809f0b7a 0x6c00e80050392)) (q (w 0xe4029809303b2 0x5ea001c027006a 0x2f4087401d83fa 0x24c0e480330b7a) (w 0x5440c483ff012a 0xac049801d0986 0x9c00186330482 0xe003809f0392))) (q (q (w 0x17c03280d5073d 0x22c328401d81e2 0x12406040278f4e 0x25400c801d004e) (w 0x2940088083002a 0x34a00cc0050d0e 0x183436b80490112 0x294008801d0ca2)) (q (w 0x1a436d401d8d0e 0xb6405186eb0c62 0x167c0338117059a 0x2e4078835101ee) (w 0x5c00e879f017e 0x640f1811d02aa 0x1a1c0f987e5000a 0x8340b78183030e))))))) (q (q (q (q (q (q (w 0xc0038011041e 0x160a8809f001e 0x1b5c37380510db1 0xd4434386e30dc2) (w 0x7606385a30033 0x16407780bf06a2 0x3aa013c6870022 0x8441b5816f0536)) (q (w 0x2f402f87428057 0x10fc171802b014a 0x31c3d385a30032 0x1b9c02483d30182) (w 0x1944370860d0dae 0x27c0f980270dc6 0x7840de80070022 0xc2013c0030d0e))) (q (q (w 0x1b8c37086e70092 0x1c024402b8022 0xce1c5803e8063 0x1e5201ac39311c5) (w 0xcb404c4039865a 0x1adc24c86e28093 0x194407a85e680a3 0x25c03740538c62)) (q (w 0x136079804c80af 0x3aa02cc4d50215 0x11c4080405f8866 0x3623b800c80cb) (w 0xaa030c25d00c1 0x2c1d7402b8016 0x19626b806480d3 0x1b5a034c01100d1)))) (q (q (q (w 0x64c46d406d800e 0x4241af406f8bc6 0xda402d836a80ef 0x1b6c00987e480b7) (w 0x1ee0ec80868027 0x5b2036c32d00d9 0x194370407d88ba 0xba400386d880ff)) (q (w 0xfc37787070076 0x6f401880110d0e 0x1740a880070016 0x62410684410896) (w 0xca01dc233096e 0x1740a8803b101e 0x1c01540338466 0x8340de844b0c5a))) (q (q (w 0xcc11984b70312 0x1a1c00e40338882 0x6f41a880070022 0xe2c0c48233041a) (w 0xaa00ec09f0066 0x112c3438005037a 0x7408384b3000e 0x7ba002c233029e)) (q (w 0xe2c0fe80c30126 0x12dc1ff801b0742 0x90431981890052 0x160038233000a) (w 0x6e1ff800703f9 0x178c03e83e700f5 0x2e005807e803b 0x1b8200ec06f0039))))) (q (q (q (q (w 0xa600386d708f2 0xbe0088057005d 0xe1c22084850531 0xb341b6804f006a) (w 0x16404880b70dd6 0x3c408b86310db6 0x1b5436f830700ee 0x1b8c072856b0062)) (q (w 0x4436b86e7013e 0xce00b8023000e 0xb34213886f0595 0xee0f9860c806b) (w 0x194404f83b3005e 0x1064030402f800e 0x17c20680a102ea 0xb2c306829b0112))) (q (q (w 0xbc36d82df03e6 0x19d436e80330ca2 0x3342ad86d70012 0x79c1d480e10516) (w 0x5741fc83fb0dd2 0x160c0aa83f7006a 0x27c06788870046 0x1b9437383d30022)) (q (w 0x15400386e30062 0x121c22580e28047 0x1ba401183270626 0xfdc07083f907f6) (w 0xf4c37286d702aa 0x33c2c186e70dc6 0x1c008809f0062 0x5414c80c48047)))) (q (q (q (w 0x78c36c82df0042 0xcbc0de82e90db6 0x112c306802b0872 0x1b5436f848703e6) (w 0x1b8437183d30062 0x5619380070dce 0x139c40685ad0541 0xea4165817d0536)) (q (w 0xbf403183ef05ba 0x38c21f844b039e 0xfcc0ab827b0626 0x79c00a83f907ee) (w 0x15433a86dd08f6 0x1b8c1e986e50d36 0x221c2c186e70dc2 0xc40648873019e))) (q (q (w 0xc9c0038011013e 0x183409485c6802b 0x1ba419683310db6 0x560038327002a) (w 0x1b94370803100c9 0x102017c007013e 0xce00380f1060e 0xb422980bf009d)) (q (w 0xb6003809500ee 0x1d0c03980a500e1 0x2dc01686510112 0x141c36b860d0066) (w 0x1c00880cd0ab6 0x16a016c3b3013e 0x6410586eb010a 0x5240de8027000a)))))) (q (q (q (q (q (w 0x1b7c09f81e303e2 0x1b8437183d30dca 0x144a002c0070dce 0xb2c14d801f101a) (w 0x20c010803700e6 0xb436d82df000a 0x5401786e903e6 0x156c44388730046)) (q (w 0xf4c06680cf0192 0x1b8c01886e10dca 0x4404f86e70d36 0x1f9401480550dbe) (w 0x2a00ac0070dae 0x18c404786e90662 0x24c328860d009a 0x1b9436a86df012a))) (q (q (w 0x14406685070d6e 0x2e0038011013e 0x1b6431881230a35 0x114c32880690156) (w 0x78c0de80d1014a 0x1a6c37180510016 0x1adc36a86df0022 0x1b5c36d8003000e)) (q (w 0x6c375400b800e 0x48c09480430322 0x1ac0338415082e 0x3dc44381a70822) (w 0x1443728173019e 0x2284007829b0dc6 0xb7c0058155002e 0x154008809f0db6)))) (q (q (q (w 0x2e00380030d6e 0x1b41b6801d0dd1 0x1bac04880e7064e 0x1ac20b842901e2) (w 0x3dc14d81a70822 0x1540aa80171142 0x1adc37181730dca 0x221c05d856b0d36)) (q (w 0x4404f8051019e 0x1ba42258038802f 0x1ba200dc8db0962 0x264024832f0076) (w 0xe5c02380070022 0x6c1b682b3054a 0x104420a84170dd6 0x6e00386e30536))) (q (q (w 0x29405583910c61 0x6f403480d10db2 0xb2c17a802103c6 0x1b8436f86510036) (w 0x1adc37181730dca 0x2ec2d8856b0d36 0xc02880cf110e 0x6e0038011013e)) (q (w 0x78c05281bd01a1 0x6c00ec09508a6 0x1adc02a8011002e 0xc02886e30d36) (w 0x1dc3184017800e 0x1b6403480af0ca2 0x6f406880a50572 0xb7415f82d90576))))) (q (q (q (q (w 0x1b8c02885bd002e 0x1b5436f80110d36 0x2c00380030d6e 0x1f9401486d7002a) (w 0x55400e400b800e 0x167c01e80f70ca2 0x14740b985e70dca 0x1c008809f019e)) (q (w 0x1c02886e30d6e 0x1c3f2809f001e 0x5e04a8452802b 0x2fc02980250ca1) (w 0x6e2f380a5017a 0x2641a184550f99 0x2c418e831701c2 0x3942b586d30dba))) (q (q (w 0x761b682eb0022 0x74009838d00a5 0xd24003809f0ca2 0xd9c00b86510096) (w 0x17c171817102ea 0x6f414d843f0056 0x179c00d852d00b6 0x32443980790a0e)) (q (w 0x1b841e980110062 0x3c00186e70fca 0xa40058015013e 0x4e00386e30dae) (w 0x23344508005068d 0x12c4137827505ae 0x1b6c37581ef067e 0xdb402783790536)))) (q (q (q (w 0x2e400680a70c62 0x194404a8017014a 0x4404f80450096 0x1b5c36c82e90062) (w 0x1600380030dce 0x2542cf82470345 0x272006c007013e 0x2d40008075011a)) (q (w 0x73c002800d0ca2 0x6f417480e30896 0xf4c00980190db2 0x148444388730dc2) (w 0x33c0648507083e 0x1b9c01880790182 0x4404f800f0006 0x1f9400486750da6))) (w 0x2c00a81ff0bce 0x1c37186d70052 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h32 h69 h73 h91 h92 h95 h103 h107 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s1428682 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1464,Z2664,Z3918⟩,⟨(R (R Z510 u66 66) u73 73),(R Z1768 u39 39),(R Z3094 u28 28),Z3998⟩,⟨Z790,(R u98 Z2145 98),Z3462,(R Z4095 u120 120)⟩,⟨(R u18 Z1089 18),Z2345,Z3787,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1519,Z2799,(R Z3936 u120 120)⟩,⟨(R u92 Z610 92),(R Z1874 u39 39),Z3194,(R (R Z4023 u87 87) u107 107)⟩,⟨Z817,Z2191,Z3543,Z4124⟩,⟨(R Z1153 u55 55),Z2371,Z3835,(R Z1153 u55 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1545,Z2948,(R Z3957 u120 120)⟩,⟨(R (R Z665 u69 69) u73 73),(R u103 Z1988 103),(R u63 Z3236 63),Z4056⟩,⟨(R u82 (R u65 Z866 65) 82),Z2266,Z3635,Z4140⟩,⟨(R Z1256 u27 27),Z2461,Z3873,(R Z1256 u27 27)⟩⟩,⟨⟨Z382,(R u98 (R u65 Z1689 65) 98),Z2997,(R Z3975 u115 115)⟩,⟨Z750,Z2055,Z3323,(R (R Z4073 u32 32) u115 115)⟩,⟨(R u18 Z971 18),Z2311,Z3735,(R Z4159 u117 117)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R u34 (R u18 Z2557 18) 34),Z3899,(R u92 (R u91 Z1370 91) 92)⟩⟩⟩,⟨⟨⟨Z88,Z1473,(R (R Z2696 u115 115) u120 120),(R Z3922 u87 87)⟩,⟨Z519,(R u34 Z1800 34),(R u63 Z3125 63),(R Z4006 u115 115)⟩,⟨Z805,(R u98 Z2157 98),Z3467,Z4100⟩,⟨(R u82 Z1109 82),Z2357,Z3805,(R u82 Z1109 82)⟩⟩,⟨⟨Z146,Z1528,Z2875,Z3940⟩,⟨Z620,(R u34 Z1910 34),Z3200,(R Z4027 u87 87)⟩,⟨Z821,Z2226,Z3561,(R Z4128 u117 117)⟩,⟨Z1186,(R u63 Z2388 63),Z3841,Z1186⟩⟩,⟨⟨Z306,Z1552,(R (R Z2964 u123 123) u125 125),Z3961⟩,⟨Z690,(R u119 (R u103 Z2000 103) 119),(R u63 Z3242 63),(R Z4060 u117 117)⟩,⟨(R u82 Z903 82),Z2276,Z3644,(R Z4145 u120 120)⟩,⟨(R u91 Z1274 91),(R (R Z2482 u111 111) u128 128),Z3877,(R u91 Z1274 91)⟩⟩,⟨⟨Z403,(R u34 (R Z1729 u2 2) 34),Z3015,Z3979⟩,⟨(R (R Z773 u95 95) u111 111),Z2076,Z3331,(R Z4077 u32 32)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2326 u111 111) u125 125),Z3756,(R Z4163 u120 120)⟩,⟨(R u92 (R u91 Z1425 91) 92),(R u98 (R u82 Z2586 82) 98),Z3905,(R u92 (R u91 Z1425 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1497 u95 95) u125 125),(R Z2724 u55 55),Z3927⟩,⟨(R u91 Z544 91),(R u98 Z1828 98),(R u63 Z3135 63),(R Z4010 u120 120)⟩,⟨Z809,Z2171,Z3496,(R Z4116 u107 107)⟩,⟨(R u82 Z1119 82),Z2362,Z3826,(R u82 Z1119 82)⟩⟩,⟨⟨Z176,Z1534,(R Z2884 u55 55),(R Z3946 u32 32)⟩,⟨Z630,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),(R Z4031 u87 87)⟩,⟨Z825,Z2233,Z3594,Z4132⟩,⟨Z1201,(R u63 Z2401 63),Z3858,Z1201⟩⟩,⟨⟨(R Z323 u39 39),(R u92 Z1643 92),Z2969,(R Z3966 u32 32)⟩,⟨Z718,Z2027,(R u63 Z3265 63),Z4064⟩,⟨(R u82 Z912 82),Z2286,Z3670,Z4151⟩,⟨(R u18 Z1306 18),Z2488,Z3883,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1736 98),(R u63 Z3023 63),Z3985⟩,⟨Z777,Z2089,Z3339,Z4083⟩,⟨Z1027,Z2331,Z3761,Z4167⟩,⟨(R u92 (R u91 Z1429 91) 92),Z2604,Z3910,(R u92 (R u91 Z1429 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1507,Z2756,Z3932⟩,⟨Z574,Z1850,(R u63 Z3139 63),(R Z4018 u87 87)⟩,⟨Z813,Z2175,Z3536,(R (R Z4120 u107 107) u120 120)⟩,⟨Z1130,Z2367,Z3830,Z1130⟩⟩,⟨⟨(R u1 Z212 1),Z1539,Z2933,Z3952⟩,⟨Z647,(R u98 Z1942 98),(R Z3229 u128 128),Z4051⟩,⟨(R u18 (R u1 Z840 1) 18),Z2242,Z3613,(R Z4136 u117 117)⟩,⟨(R (R Z1232 u87 87) u120 120),Z2456,Z3862,(R (R Z1232 u87 87) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),(R u34 (R u1 Z1663 1) 34),Z2978,Z3971⟩,⟨Z725,(R u103 Z2041 103),(R u63 Z3270 63),(R Z4069 u32 32)⟩,⟨Z936,Z2300,Z3719,(R Z4155 u115 115)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2513,Z3895,(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨Z460,(R u98 (R Z1745 u66 66) 98),(R u63 Z3035 63),Z3992⟩,⟨Z782,(R Z2115 u73 73),Z3399,Z4090⟩,⟨Z1044,Z2339,Z3765,Z1044⟩,⟨(R u92 Z1437 92),Z2647,(R Z3914 u120 120),(R u92 Z1437 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1469,Z2665,Z3919⟩,⟨Z512,(R Z1769 u39 39),(R Z3096 u28 28),Z3999⟩,⟨Z792,(R u98 Z2148 98),Z3463,(R Z4096 u120 120)⟩,⟨(R u82 Z1103 82),Z2348,Z3789,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1520,(R (R Z2802 u117 117) u120 120),Z3937⟩,⟨Z613,(R u103 Z1880 103),Z3196,(R Z4024 u87 87)⟩,⟨Z818,Z2193,Z3553,Z4125⟩,⟨(R Z1154 u55 55),Z2377,Z3837,(R Z1154 u55 55)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1546,(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨(R (R Z666 u69 69) u73 73),(R u119 (R u103 Z1990 103) 119),(R u63 Z3237 63),Z4057⟩,⟨(R u18 (R Z900 u2 2) 18),Z2267,Z3639,(R Z4142 u115 115)⟩,⟨(R Z1259 u27 27),Z2474,Z3874,(R Z1259 u27 27)⟩⟩,⟨⟨Z397,(R u98 (R u65 Z1692 65) 98),Z2998,(R Z3976 u117 117)⟩,⟨Z751,Z2064,Z3325,(R (R Z4074 u32 32) u117 117)⟩,⟨(R u18 Z974 18),Z2320,Z3737,(R Z4160 u117 117)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3900 u87 87),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1479,Z2706,Z3924⟩,⟨Z521,(R u34 Z1802 34),(R u63 Z3126 63),(R Z4007 u117 117)⟩,⟨Z806,(R u98 Z2158 98),Z3488,Z4102⟩,⟨(R u82 Z1113 82),Z2358,Z3806,(R u82 Z1113 82)⟩⟩,⟨⟨Z158,Z1529,(R Z2880 u55 55),Z3942⟩,⟨Z621,(R u34 Z1911 34),Z3201,(R (R Z4028 u87 87) u115 115)⟩,⟨Z822,Z2228,Z3589,(R Z4129 u120 120)⟩,⟨Z1188,(R u63 Z2392 63),Z3848,Z1188⟩⟩,⟨⟨Z308,(R u63 Z1568 63),Z2965,Z3962⟩,⟨Z700,(R (R u103 Z2006 103) u111 111),(R u63 Z3243 63),(R Z4061 u120 120)⟩,⟨(R u82 Z906 82),Z2281,Z3649,(R Z4146 u120 120)⟩,⟨(R Z1286 u73 73),(R (R Z2484 u111 111) u128 128),Z3880,(R Z1286 u73 73)⟩⟩,⟨⟨Z404,(R u98 Z1730 98),Z3016,Z3980⟩,⟨(R (R Z774 u95 95) u111 111),Z2080,Z3333,(R Z4078 u32 32)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2328 u111 111) u125 125),Z3758,(R Z4164 u120 120)⟩,⟨(R u92 (R u91 Z1426 91) 92),(R u98 (R u82 Z2587 82) 98),(R Z3907 u107 107),(R u92 (R u91 Z1426 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1499 u95 95) u125 125),(R Z2726 u55 55),(R Z3929 u107 107)⟩,⟨(R u91 Z546 91),(R u98 Z1836 98),(R u63 Z3136 63),Z4012⟩,⟨Z810,Z2172,Z3500,(R Z4117 u107 107)⟩,⟨(R u82 Z1120 82),Z2363,Z3827,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1535,Z2912,Z3948⟩,⟨Z632,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),(R Z4032 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2236,Z3595,Z4133⟩,⟨Z1222,Z2435,Z3859,Z1222⟩⟩,⟨⟨Z331,(R u92 Z1644 92),Z2971,Z3967⟩,⟨Z721,Z2028,(R u63 Z3266 63),(R Z4065 u32 32)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2295,Z3697,Z4152⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2499,Z3884,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1737 98),(R u63 Z3024 63),Z3986⟩,⟨Z778,Z2096,Z3341,Z4084⟩,⟨Z1038,Z2332,Z3762,Z1038⟩,⟨(R u92 (R u91 Z1430 91) 92),(R Z2615 u55 55),Z3911,(R u92 (R u91 Z1430 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1508,Z2767,Z3933⟩,⟨(R Z588 u28 28),Z1852,(R u63 Z3140 63),(R (R Z4019 u32 32) u87 87)⟩,⟨Z814,Z2180,Z3538,(R Z4121 u107 107)⟩,⟨Z1134,Z2368,Z3831,Z1134⟩⟩,⟨⟨(R u1 Z213 1),Z1540,Z2934,Z3954⟩,⟨Z648,(R u98 Z1943 98),(R u63 Z3232 63),Z4052⟩,⟨(R u82 (R u65 Z859 65) 82),Z2243,Z3620,(R Z4137 u120 120)⟩,⟨(R (R Z1233 u87 87) u120 120),Z2458,Z3864,(R (R Z1233 u87 87) u120 120)⟩⟩,⟨⟨Z360,(R u34 (R u1 Z1666 1) 34),Z2991,Z3972⟩,⟨Z747,(R u103 Z2042 103),(R u63 Z3272 63),(R Z4070 u32 32)⟩,⟨(R Z941 u27 27),Z2302,Z3722,(R Z4156 u115 115)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R (R Z2537 u115 115) u117 117),Z3896,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z471,Z1746,Z3071,(R Z3995 u107 107)⟩,⟨Z784,(R u34 Z2122 34),Z3434,(R Z4092 u115 115)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z2341,Z3774,(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u92 Z1439 92),Z2652,Z3915,(R u92 Z1439 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1470,Z2693,Z3920⟩,⟨Z516,(R u103 Z1779 103),(R u92 Z3113 92),Z4000⟩,⟨Z795,(R u98 Z2151 98),Z3464,Z4097⟩,⟨(R u82 Z1107 82),Z2349,Z3801,(R u82 Z1107 82)⟩⟩,⟨⟨Z139,(R Z1521 u32 32),Z2870,Z3938⟩,⟨Z618,(R (R Z1903 u69 69) u117 117),Z3198,(R Z4025 u87 87)⟩,⟨Z819,Z2195,Z3559,Z4126⟩,⟨(R Z1155 u55 55),Z2380,Z3839,(R Z1155 u55 55)⟩⟩,⟨⟨Z300,Z1547,(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨(R (R Z669 u69 69) u73 73),(R u119 (R u103 Z1994 103) 119),(R u63 Z3239 63),Z4058⟩,⟨(R u82 Z901 82),Z2268,Z3641,(R Z4143 u117 117)⟩,⟨(R u91 Z1262 91),Z2476,Z3875,(R u91 Z1262 91)⟩⟩,⟨⟨Z400,(R u98 (R u65 Z1694 65) 98),Z3003,(R Z3977 u120 120)⟩,⟨Z761,Z2067,Z3327,(R (R Z4075 u32 32) u120 120)⟩,⟨(R u18 Z983 18),(R (R Z2323 u111 111) u125 125),Z3738,(R Z4161 u117 117)⟩,⟨(R u92 (R u91 Z1421 91) 92),(R u98 (R u82 Z2577 82) 98),Z3902,(R u92 (R u91 Z1421 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1495 u95 95) u125 125),(R Z2721 u55 55),(R Z3925 u32 32)⟩,⟨Z525,(R u34 Z1815 34),(R u63 Z3127 63),(R Z4008 u117 117)⟩,⟨Z807,(R u98 Z2160 98),Z3493,(R Z4114 u107 107)⟩,⟨(R u82 Z1114 82),Z2359,Z3813,(R u82 Z1114 82)⟩⟩,⟨⟨Z159,Z1530,(R Z2881 u55 55),(R Z3943 u87 87)⟩,⟨Z622,(R u34 Z1922 34),Z3220,(R (R Z4029 u87 87) u117 117)⟩,⟨Z823,Z2229,Z3591,Z4130⟩,⟨Z1189,(R u63 Z2394 63),Z3849,Z1189⟩⟩,⟨⟨Z314,(R u63 Z1569 63),Z2966,(R Z3963 u87 87)⟩,⟨Z701,Z2011,(R u63 Z3246 63),Z4062⟩,⟨(R u82 Z907 82),Z2282,Z3651,Z4148⟩,⟨(R u18 Z1293 18),(R (R Z2485 u111 111) u128 128),Z3881,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1732 98),Z3017,(R Z3981 u87 87)⟩,⟨(R (R Z775 u95 95) u111 111),Z2083,Z3335,(R Z4081 u107 107)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2329,Z3759,Z4165⟩,⟨(R u92 (R u91 Z1427 91) 92),Z2597,Z3908,(R u92 (R u91 Z1427 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1500,Z2753,Z3930⟩,⟨(R u91 Z555 91),(R u98 Z1838 98),(R u63 Z3137 63),Z4014⟩,⟨Z811,Z2173,Z3506,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u82 Z1121 82),Z2364,Z3828,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1536,Z2921,(R Z3950 u107 107)⟩,⟨Z633,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),(R Z4033 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2239,Z3596,Z4134⟩,⟨Z1225,Z2446,Z3860,Z1225⟩⟩,⟨⟨(R u103 Z333 103),(R u92 Z1649 92),Z2972,Z3968⟩,⟨Z723,Z2031,(R u63 Z3267 63),(R Z4066 u32 32)⟩,⟨Z917,Z2297,Z3716,(R (R Z4153 u115 115) u117 117)⟩,⟨(R u82 Z1319 82),Z2511,Z3885,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1739 98),(R u63 Z3029 63),(R Z3987 u32 32)⟩,⟨Z779,(R (R Z2112 u73 73) u107 107),Z3390,Z4085⟩,⟨Z1039,Z2333,Z3763,Z1039⟩,⟨(R u92 Z1432 92),(R Z2616 u55 55),(R Z3912 u115 115),(R u92 Z1432 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1509,Z2768,(R Z3934 u115 115)⟩,⟨(R Z590 u28 28),Z1860,Z3177,(R Z4020 u87 87)⟩,⟨Z815,Z2185,Z3540,(R Z4122 u107 107)⟩,⟨Z1140,Z2369,Z3832,Z1140⟩⟩,⟨⟨Z261,Z1541,Z2935,(R Z3955 u115 115)⟩,⟨Z654,(R u98 Z1948 98),(R u63 Z3233 63),(R Z4054 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2261,Z3632,Z4138⟩,⟨Z1235,Z2459,Z3866,Z1235⟩⟩,⟨⟨Z377,(R u34 (R u1 Z1668 1) 34),Z2992,Z3973⟩,⟨Z748,(R u103 Z2044 103),Z3317,(R Z4071 u32 32)⟩,⟨(R u91 Z951 91),Z2307,Z3724,(R Z4157 u115 115)⟩,⟨(R u82 Z1332 82),(R Z2538 u115 115),Z3897,(R u82 Z1332 82)⟩⟩,⟨⟨Z472,Z1754,Z3092,(R Z3996 u107 107)⟩,⟨Z786,(R u34 Z2131 34),Z3439,(R Z4093 u117 117)⟩,⟨Z1076,Z2342,Z3784,Z1076⟩,⟨(R u92 Z1446 92),Z2653,Z3916,(R u92 Z1446 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1471,(R (R Z2695 u115 115) u120 120),Z3921⟩,⟨Z517,Z1799,(R (R Z3118 u123 123) u128 128),Z4004⟩,⟨Z804,(R u98 Z2154 98),Z3465,Z4098⟩,⟨(R u82 Z1108 82),Z2356,Z3803,(R u82 Z1108 82)⟩⟩,⟨⟨Z141,Z1527,Z2871,Z3939⟩,⟨Z619,(R u34 Z1906 34),Z3199,(R Z4026 u87 87)⟩,⟨Z820,Z2223,Z3560,(R Z4127 u115 115)⟩,⟨Z1182,(R u63 Z2385 63),Z3840,Z1182⟩⟩,⟨⟨Z303,Z1551,(R (R Z2961 u123 123) u125 125),Z3960⟩,⟨Z671,(R u119 (R u103 Z1996 103) 119),(R u63 Z3240 63),(R Z4059 u115 115)⟩,⟨(R u82 Z902 82),(R Z2273 u107 107),Z3642,(R Z4144 u117 117)⟩,⟨(R u91 Z1265 91),Z2479,Z3876,(R u91 Z1265 91)⟩⟩,⟨⟨Z402,(R u98 (R u65 Z1695 65) 98),Z3013,Z3978⟩,⟨(R Z771 u95 95),Z2074,Z3328,(R Z4076 u32 32)⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2325 u111 111) u125 125),Z3739,(R Z4162 u120 120)⟩,⟨(R u92 (R u91 Z1424 91) 92),(R u98 (R u82 Z2583 82) 98),(R Z3903 u32 32),(R u92 (R u91 Z1424 91) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1496 u95 95) u125 125),(R Z2722 u55 55),Z3926⟩,⟨Z543,(R u98 Z1827 98),(R u63 Z3128 63),(R Z4009 u120 120)⟩,⟨Z808,(R u98 Z2161 98),Z3495,(R Z4115 u107 107)⟩,⟨(R u82 Z1115 82),Z2361,Z3823,(R u82 Z1115 82)⟩⟩,⟨⟨Z174,Z1533,(R Z2883 u55 55),Z3945⟩,⟨Z628,(R u34 Z1924 34),Z3222,(R (R Z4030 u87 87) u120 120)⟩,⟨Z824,Z2230,Z3593,Z4131⟩,⟨Z1192,(R u63 Z2398 63),Z3854,Z1192⟩⟩,⟨⟨Z317,(R u63 Z1573 63),Z2968,Z3965⟩,⟨Z704,Z2025,(R u63 (R Z3247 u55 55) 63),Z4063⟩,⟨(R u82 Z910 82),Z2283,Z3661,Z4150⟩,⟨(R u18 Z1297 18),(R (R Z2486 u111 111) u128 128),Z3882,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1735 98),(R u63 Z3019 63),(R Z3982 u87 87)⟩,⟨(R (R Z776 u95 95) u111 111),Z2086,Z3337,(R Z4082 u107 107)⟩,⟨Z1023,Z2330,Z3760,Z4166⟩,⟨(R u92 (R u91 Z1428 91) 92),Z2598,Z3909,(R u92 (R u91 Z1428 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1506,Z2755,Z3931⟩,⟨Z565,(R u98 Z1840 98),(R u63 Z3138 63),Z4016⟩,⟨Z812,Z2174,Z3517,(R (R Z4119 u107 107) u117 117)⟩,⟨Z1126,Z2365,Z3829,Z1126⟩⟩,⟨⟨(R u1 Z206 1),Z1538,Z2932,Z3951⟩,⟨Z634,(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),(R Z4050 u32 32)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2240,Z3602,(R Z4135 u115 115)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2450,Z3861,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1656 u95 95) u128 128),Z2977,(R Z3970 u107 107)⟩,⟨Z724,(R u103 Z2039 103),(R u63 Z3269 63),(R (R Z4068 u32 32) u107 107)⟩,⟨Z924,Z2299,Z3718,(R (R Z4154 u115 115) u120 120)⟩,⟨(R u82 Z1323 82),Z2512,Z3886,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1742 98),(R u63 Z3030 63),(R Z3988 u32 32)⟩,⟨Z781,(R (R Z2114 u73 73) u107 107),Z3397,Z4086⟩,⟨Z1043,Z2338,Z3764,Z1043⟩,⟨(R u92 Z1436 92),(R Z2620 u55 55),(R Z3913 u117 117),(R u92 Z1436 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1510,Z2778,(R Z3935 u117 117)⟩,⟨(R Z591 u28 28),Z1872,Z3182,(R Z4021 u87 87)⟩,⟨Z816,Z2186,Z3542,(R Z4123 u107 107)⟩,⟨(R Z1151 u55 55),Z2370,Z3833,(R Z1151 u55 55)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1542,Z2938,(R Z3956 u117 117)⟩,⟨Z660,(R u119 (R u103 Z1987 103) 119),(R u63 Z3235 63),Z4055⟩,⟨(R u82 (R u65 Z864 65) 82),Z2262,Z3633,Z4139⟩,⟨Z1242,Z2460,Z3868,Z1242⟩⟩,⟨⟨Z378,(R u34 (R u1 Z1669 1) 34),Z2994,Z3974⟩,⟨Z749,(R u103 Z2046 103),Z3319,(R Z4072 u32 32)⟩,⟨(R (R Z966 u87 87) u115 115),Z2309,Z3733,(R (R Z4158 u117 117) u120 120)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R u34 (R u18 Z2551 18) 34),Z3898,(R u92 (R u91 Z1369 91) 92)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1766,(R Z3093 u28 28),Z3997⟩,⟨Z788,(R u34 Z2134 34),Z3460,(R Z4094 u117 117)⟩,⟨(R u18 Z1081 18),Z2343,Z3786,(R u18 Z1081 18)⟩,⟨Z1447,Z2654,Z3917,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
