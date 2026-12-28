import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2387161 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 630857) (lf 1630362445917274154)) (node (node (lf 25840603766799) (lf 11677319198) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 15906513101) (lf 136904768684216)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 48934106587207) (lf 3162411)) (node (node (lf 8117414155484147122316) (lf 827488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288719529) (lf 6376054863) (lf 3342673))) (node (node (node (lf 4765048839) (lf 9664503824) (lf 4765048839) (lf 4765048839)) (lf 2751782921) (lf 47834057990151) (lf 1974385)) (node (node (lf 95667176464518) (lf 11677319203) (lf 95667176464518) (lf 95667176464518)) (lf 96768768655502) (lf 62127843434569) (lf 8658034785)) (node (node (lf 118209782145171) (lf 1876026) (lf 118209782145171) (lf 118209782145171)) (lf 16443154611) (lf 118211594469526) (lf 3326259)) (node (node (lf 35736342749209) (lf 16643981413) (lf 35736342749209) (lf 35736342749209)) (lf 33539064422427) (lf 827491) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 7047159881) (lf 1666395641519816786)) (node (node (lf 7674638256168252850316) (lf 1335397) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91880723694654925561987088) (lf 131955422757008) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 12885835840) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3244349)) (node (node (lf 105563922071704) (lf 16643981426) (lf 105563922071704) (lf 105563922071704)) (lf 68723839311925) (lf 127558852821158) (lf 3178861))) (node (node (node (lf 11476885643) (lf 100066027552796) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 12175202411205714526218) (lf 136355885383892)) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 7852433491) (lf 3408159)) (node (node (lf 10537361547) (lf 1876046) (lf 10537361547) (lf 10537361547)) (lf 66524816023607) (lf 1728667) (lf 3162439)) (node (lf 1417385) (lf 11806492703664571285536) (lf 132506789404841) (lf 3309941)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 1679561) (lf 62129722712141)) (node (node (lf 43432789794827) (lf 548894) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 8707854109071898132620) (lf 68727329235005)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 100067571941522) (lf 12617996333166656897046) (lf 3359023)) (node (node (lf 18144022421519) (lf 16107044960) (lf 18144022421519) (lf 18144022421519)) (lf 136901614297257) (lf 53332555800609) (lf 3342675))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 98531217821732469624815622) (lf 13577380161132188991568)) (node (node (lf 82209907429036952849072140) (lf 475171) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688749) (lf 62128917192781) (lf 8657838145)) (node (node (lf 963870385950048390) (lf 933946) (lf 963870385950048390) (lf 963870385950048390)) (lf 12685058197) (lf 53332287348809) (lf 3424567)) (node (node (lf 53330676293663) (lf 15435907174) (lf 53330676293663) (lf 53330676293663)) (lf 1414163272302936090) (lf 1876195) (lf 3309923))) (node (node (node (lf 1138699) (lf 10201374744) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 15638012103) (lf 2007157)) (node (node (lf 1543675923) (lf 1335402) (lf 1543675923) (lf 1543675923)) (lf 97318524526737) (lf 63227623530515) (lf 3326223)) (node (node (lf 7969822190145161576584) (lf 14362001475) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828762948696850582) (lf 119311441666201) (lf 3408193)) (node (lf 319523) (lf 95509714830349899516968988) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 86321394720907) (lf 117658213859356) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 1679437) (lf 66528306077753)) (node (node (lf 14161436819) (lf 11677769774) (lf 14161436819) (lf 14161436819)) (lf 8855301943827363070096) (lf 7852433429) (lf 3522847)) (node (node (lf 85837127663781805736280084) (lf 933966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953542169) (lf 53332555767837) (lf 3162443)) (node (lf 1876141) (lf 106115557105825) (lf 136905372803273) (lf 3424633)))) (node (node (node (node (lf 89070240874630) (lf 95667175669776) (lf 89070240874630) (lf 89070240874630)) (lf 127005338427527) (lf 1876173) (lf 68727060930637)) (node (node (lf 43433863536647) (lf 827422) (lf 43433863536647) (lf 43433863536647)) (lf 1360112928808026126) (lf 12322848423588720623686) (lf 14020102025498824769596)) (node (node (lf 47832446984199) (lf 136351656640566) (lf 47832446984199) (lf 47832446984199)) (lf 4094107701) (lf 119311441748119) (lf 3506479)) (node (node (lf 10551960966121102950414) (lf 15435874405) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 136901614280857) (lf 106390194929471084095471648) (lf 3211609))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 117661167575174) (lf 132507057856689)) (node (node (lf 114910844559503) (lf 1335363) (lf 114910844559503) (lf 114910844559503)) (lf 35737416622097) (lf 62127843385361) (lf 3227907)) (node (node (lf 101715094462613) (lf 12885540928) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 66526426882073) (lf 3178809)) (node (node (lf 53328528744465) (lf 15436054630) (lf 53328528744465) (lf 53328528744465)) (lf 35738222026797) (lf 1892455) (lf 3539303))) (node (node (node (lf 5033287691) (lf 131951596797976) (lf 5033287691) (lf 5033287691)) (lf 90068884478223274941366282) (lf 14027399305) (lf 68727329415253)) (node (node (lf 3422773267) (lf 1335410) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 14430150867) (lf 3424537)) (node (node (lf 17044376608779) (lf 868419) (lf 17044376608779) (lf 17044376608779)) (lf 101167352037526) (lf 1117012018962530504) (lf 3522881)) (node (lf 1368227) (lf 103915929829532) (lf 66527500754985) (lf 3457393))) (node (node (node (lf 112711552835723) (lf 126454307012636) (lf 112711552835723) (lf 112711552835723)) (lf 15906218155) (lf 6241787981) (lf 13872528070710125199416)) (node (node (lf 99516339658901) (lf 131953073193006) (lf 99516339658901) (lf 99516339658901)) (lf 63225878454323) (lf 14295916693) (lf 3260709)) (node (node (lf 103914386186381) (lf 14362124374) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023593) (lf 68725718556701) (lf 3342667)) (node (lf 30239724216359) (lf 106115490054304) (lf 9150634525732254580904) (lf 3375485)))) (node (node (node (node (lf 2617368583) (lf 9664225296) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 47834058006599) (lf 110016824881924623227781164)) (node (node (lf 96216999387275) (lf 16107044894) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 1712209) (lf 8658067569)) (node (node (lf 118207768879251) (lf 639034) (lf 118207768879251) (lf 118207768879251)) (lf 93091568025198314593337364) (lf 972895731106496662) (lf 3244337)) (node (node (lf 18144022470673) (lf 16107044965) (lf 18144022470673) (lf 18144022470673)) (lf 9150418326558640242840) (lf 106993846205060452603936802) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 95667712540696) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 5973286983) (lf 132506990543024)) (node (node (lf 114910844690577) (lf 14362632278) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446957) (lf 132505178579089) (lf 3350935)) (node (node (lf 119309428007063) (lf 15369502784) (lf 119309428007063) (lf 119309428007063)) (lf 1396146674501828646) (lf 66526963769417) (lf 3359035)) (node (node (lf 106113677893785) (lf 1015914) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 1612345848116068390) (lf 3342697))) (node (node (node (lf 11476770955) (lf 10469228572) (lf 11476770955) (lf 11476770955)) (lf 94569476931722) (lf 8560262142083443769480) (lf 112434528969722038816768052)) (node (node (lf 10403094675) (lf 1335420) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 117661972979858) (lf 3326235)) (node (node (lf 32437673615371) (lf 1015875) (lf 32437673615371) (lf 32437673615371)) (lf 31339772813337) (lf 1117012018828214424) (lf 3227973)) (node (lf 10773348927599370633250) (lf 35738221944865) (lf 108807751456828358694338600) (lf 3391859))) (node (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 14027432139) (lf 136905574121688)) (node (node (lf 1237015) (lf 12214288438) (lf 1237015) (lf 1237015)) (lf 63225610002451) (lf 16443482325) (lf 3211559)) (node (node (lf 6936696433977169445004) (lf 131955757547606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94300641436780481642561560) (lf 14832738461) (lf 3490127)) (node (lf 56628540203047) (lf 581699) (lf 59930564976683) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506559) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811120682653817520134) (lf 696393) (lf 1630361895557480490)) (node (node (lf 43432789811215) (lf 12214255646) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349415) (lf 14027432077) (lf 70926889492541)) (node (node (lf 47832447000599) (lf 12214599734) (lf 47832447000599) (lf 47832447000599)) (lf 100617462112403) (lf 48934106488855) (lf 3244331)) (node (node (lf 8117414157133615890572) (lf 1876064) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288719513) (lf 6376054815) (lf 3162451))) (node (node (node (lf 9597689991) (lf 15369109520) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 56630151012359) (lf 62129722695729)) (node (node (lf 95667109314694) (lf 11678277678) (lf 95667109314694) (lf 95667109314694)) (lf 96218677297294) (lf 62128917192783) (lf 8658034753)) (node (node (lf 118209782145159) (lf 15435874362) (lf 118209782145159) (lf 118209782145159)) (lf 12685090997) (lf 1777753) (lf 3424565)) (node (node (lf 53328528793625) (lf 16644874360) (lf 53328528793625) (lf 53328528793625)) (lf 32439015923739) (lf 860261) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 10201186328) (lf 110512261177481) (lf 110512261177481)) (lf 58827026571307) (lf 99135754527527676485877768) (lf 1666395641519816754)) (node (node (lf 7674638256168252850312) (lf 15435874339) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 131955422724240) (lf 3383707)) (node (node (lf 7969714099905612644488) (lf 136352327729216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957911) (lf 136903762043093) (lf 3309885)) (node (node (lf 105563922071696) (lf 1015922) (lf 105563922071696) (lf 105563922071696)) (lf 68723839311917) (lf 1044962122311188646) (lf 3244397))) (node (node (node (lf 13624500363) (lf 10469457948) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 12175328511995280900106) (lf 134705476960436)) (node (node (lf 14161207443) (lf 11677581358) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 6241853525) (lf 3440927)) (node (node (lf 1286173) (lf 15435874382) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 120960373571738) (lf 3211591)) (node (lf 1482921) (lf 11806492703664302850080) (lf 136904835915977) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 9663922192) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 1745097) (lf 62129722712109)) (node (node (lf 43433863536651) (lf 639006) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417126) (lf 44535523139655) (lf 68726792364093)) (node (node (lf 30238650327047) (lf 12214681654) (lf 30238650327047) (lf 30238650327047)) (lf 1482805) (lf 12617996333166656798742) (lf 3408175)) (node (node (lf 17044242358287) (lf 933984) (lf 17044242358287) (lf 17044242358287)) (lf 136901614297241) (lf 53332555735073) (lf 3359063))) (node (node (node (lf 10134610055) (lf 9664610320) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 127008023060679) (lf 13577380161132188991536)) (node (node (lf 97316511015053) (lf 1335354) (lf 97316511015053) (lf 97316511015053)) (lf 35737416622121) (lf 53331750395921) (lf 3162371)) (node (node (lf 1253401) (lf 16643981370) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 66526963769431) (lf 3473719)) (node (node (lf 53328528777241) (lf 131956831289446) (lf 53328528777241) (lf 53328528777241)) (lf 1414162721943142426) (lf 1908965) (lf 3342691))) (node (node (node (lf 1006739467) (lf 15369175064) (lf 1006739467) (lf 1006739467)) (lf 58827026554891) (lf 13490512009) (lf 68727597867123)) (node (node (lf 1812127763) (lf 16107044899) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 63227757748243) (lf 3522833)) (node (node (lf 7969822190145161560200) (lf 786499) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352135846) (lf 136903762043033) (lf 3440961)) (node (lf 352291) (lf 106115557138589) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 112709673787531) (lf 10469769244) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 5436448843) (lf 66528305946681)) (node (node (lf 7748434236364146507923) (lf 15369355310) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 14564368595) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 16643981390) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524816023605) (lf 68725987057741) (lf 3195211)) (node (lf 1876149) (lf 106115288670369) (lf 136905372803241) (lf 3449251)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 1876181) (lf 68727060930605)) (node (node (lf 43433863667727) (lf 1875998) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 12322848423588720623630) (lf 14020102025498287898684)) (node (node (lf 84022336846697872777953286) (lf 12214829110) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3825639445) (lf 119311441649815) (lf 3522863)) (node (node (lf 10551960965571011592206) (lf 15436914790) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115288604825) (lf 106390194929471083827036192) (lf 3244381))) (node (node (node (lf 13355901063) (lf 10200793112) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 126457260597382) (lf 132506990739664)) (node (node (lf 97316510998665) (lf 639011) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446959) (lf 62128917192721) (lf 3260675)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 31339772796967) (lf 66526963769429) (lf 3211577)) (node (node (lf 53330676293657) (lf 16107044970) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 57731273482311) (lf 3178857))) (node (node (node (lf 2885902347) (lf 10201481240) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 15638143177) (lf 68727329415221)) (node (node (lf 5570256915) (lf 16643981347) (lf 5570256915) (lf 5570256915)) (lf 106114751783057) (lf 118211795902611) (lf 3244315)) (node (node (lf 32437673631771) (lf 16107044931) (lf 32437673631771) (lf 32437673631771)) (lf 100617260679318) (lf 977398781112287384) (lf 3547567)) (node (lf 1400995) (lf 1581121) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 10469851164) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 7315529805) (lf 13872528070710125068344)) (node (node (lf 117108525703317) (lf 11677876270) (lf 117108525703317) (lf 117108525703317)) (lf 63225475784723) (lf 14832836821) (lf 3309861)) (node (node (lf 103914386137229) (lf 15369683030) (lf 103914386137229) (lf 103914386137229)) (lf 66524816023577) (lf 12839366271999003951132) (lf 3359055)) (node (lf 56628003282983) (lf 106115489988768) (lf 9150666052578913616040) (lf 3391869)))) (node (node (node (node (lf 4764852231) (lf 9664315408) (lf 4764852231) (lf 4764852231)) (lf 8486322024707295297670) (lf 56630151028807) (lf 132507057627309)) (node (node (lf 96216999387271) (lf 933918) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688294) (lf 53331750412365) (lf 8658067553)) (node (node (lf 100615582834823) (lf 14362001466) (lf 100615582834823) (lf 100615582834823)) (lf 12416622771) (lf 118761685926038) (lf 3162419)) (node (node (lf 35736342749213) (lf 16108003440) (lf 35736342749213) (lf 35736342749213)) (lf 9150449853405299277976) (lf 106994141352965631956762658) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 100065759117336) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 7047028807) (lf 132506722107568)) (node (node (lf 6493974569610265067656) (lf 786467) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 132505178546321) (lf 3449251)) (node (node (lf 101715094446217) (lf 126456722931776) (lf 101715094446217) (lf 101715094446217)) (lf 1396146674501828630) (lf 53332287234073) (lf 3391803)) (node (node (lf 106113677893777) (lf 16107061360) (lf 106113677893777) (lf 106113677893777)) (lf 33539064438813) (lf 1612345298024710182) (lf 3359083))) (node (node (node (lf 10403045515) (lf 10469269532) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 1663051) (lf 112434676543674628493180980)) (node (node (lf 12013707411) (lf 100067235512366) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 1744981) (lf 3391773)) (node (node (lf 10404098780955983101962) (lf 14362001486) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 66524279136309) (lf 1810643) (lf 3260741)) (node (lf 1384611) (lf 35737953509409) (lf 108807751488355205353373736) (lf 3424627))) (node (node (node (lf 17043571204107) (lf 10469998620) (lf 17043571204107) (lf 17043571204107)) (lf 15906349229) (lf 15906480331) (lf 136905574121656)) (node (node (lf 17044108140563) (lf 105565330604086) (lf 17044108140563) (lf 17044108140563)) (lf 63225878437907) (lf 14832803989) (lf 3260711)) (node (node (lf 8117288054694580748428) (lf 14362230870) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288719541) (lf 6510338135) (lf 3539279)) (node (lf 56628003266567) (lf 614467) (lf 58830516477995) (lf 3383707))))) (node (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (lf 100617059377319) (lf 827477) (lf 1941613)) (node (node (lf 43433863553039) (lf 475166) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 15906611405) (lf 68727329366109)) (node (node (lf 30238650327059) (lf 12214640694) (lf 30238650327059) (lf 30238650327059)) (lf 100067639189666) (lf 47834326425623) (lf 3309867)) (node (node (lf 18144022454295) (lf 15435874400) (lf 18144022454295) (lf 18144022454295)) (lf 136902151184567) (lf 6375989279) (lf 3277139))) (node (node (node (lf 10134560903) (lf 126453501706256) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 98530627489893313900199942) (lf 62129722499121)) (node (node (lf 1187857) (lf 12214255651) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 53331750412305) (lf 8657969249)) (node (node (lf 819738705199775878) (lf 868410) (lf 819738705199775878) (lf 819738705199775878)) (lf 12416622741) (lf 53332287348821) (lf 3359031)) (node (node (lf 35736342749201) (lf 1015909) (lf 35736342749201) (lf 35736342749201)) (lf 1414163272303001642) (lf 893029) (lf 3539297))) (node (node (node (lf 900812294115631238) (lf 117657945423896) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 14027399367) (lf 1666395641519685682)) (node (node (lf 7674638256168252833928) (lf 15436374118) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494649641645356941328) (lf 1728595) (lf 3178761)) (node (node (lf 7969822190145161576596) (lf 12885917760) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 119311441764505) (lf 3350935)) (node (node (lf 105563922038928) (lf 16644014200) (lf 105563922038928) (lf 105563922038928)) (lf 68723839311901) (lf 127008761233574) (lf 3309933))) (node (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 13758980235) (lf 2039929)) (node (node (lf 12013756563) (lf 117659421818926) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 5973385237) (lf 3473695)) (node (node (lf 33537319477275) (lf 868430) (lf 33537319477275) (lf 33537319477275)) (lf 66524279136297) (lf 1810525) (lf 3342663)) (node (lf 1876137) (lf 106115557171377) (lf 136904835915945) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 9663963152) (lf 1335435) (lf 1335435)) (lf 100617059360903) (lf 1876169) (lf 68726792478797)) (node (node (lf 25840603750407) (lf 14362001438) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417102) (lf 44535523106831) (lf 14020102025498824900700)) (node (node (lf 47830836371463) (lf 131953610063926) (lf 47830836371463) (lf 47830836371463)) (lf 3825639475) (lf 12617996332616565440534) (lf 3440943)) (node (node (lf 10551960966121102983190) (lf 16643981408) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 106115288703129) (lf 106390194929471084095537232) (lf 3424599))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 118210990497927) (lf 13577380161132188794928)) (node (node (lf 114908697059465) (lf 12885426211) (lf 114908697059465) (lf 114908697059465)) (lf 26941189333009) (lf 62128917192777) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 1015866) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443154581) (lf 53332287348761) (lf 3506487)) (node (node (lf 53328528777233) (lf 15435972710) (lf 53328528777233) (lf 53328528777233)) (lf 1548349) (lf 1941733) (lf 3424615))) (node (node (node (lf 1812062219) (lf 126454038577176) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 14564335817) (lf 66528306159701)) (node (node (lf 3422740499) (lf 16107462768) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 12470386349580669698066) (lf 3211543)) (node (node (lf 1269787) (lf 1876035) (lf 1269787) (lf 1269787)) (lf 101167352135830) (lf 136903762026649) (lf 3473729)) (node (lf 417827) (lf 106115557073053) (lf 62129454243881) (lf 3408241))) (node (node (node (lf 95118293049483) (lf 10469810204) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 6241755211) (lf 66527500640313)) (node (node (lf 1220629) (lf 126455514972206) (lf 1220629) (lf 1220629)) (lf 32439284441139) (lf 14832804051) (lf 3195173)) (node (node (lf 86322065875085) (lf 1015886) (lf 86322065875085) (lf 86322065875085)) (lf 66524279119897) (lf 53332555702301) (lf 3244363)) (node (lf 1026919682631073954) (lf 869298094524989600) (lf 132506789159081) (lf 3187075)))) (node (node (node (node (lf 1006706695) (lf 9664151568) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 125358554317000) (lf 68726792233005)) (node (node (lf 81605370723237347941498886) (lf 15435874334) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 12322848423588720590862) (lf 25636634718)) (node (node (lf 84023517546404981246148614) (lf 12885426234) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 118211661586583) (lf 3178801)) (node (node (lf 1318945) (lf 868453) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 1859683) (lf 3342685))) (node (node (node (lf 13356032135) (lf 10200834072) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 1646665) (lf 132506990739632)) (node (node (lf 114908697043081) (lf 1335374) (lf 114908697043081) (lf 114908697043081)) (lf 62125695688721) (lf 101553901283135817486237712) (lf 3293443)) (node (node (lf 119307817394327) (lf 12885688384) (lf 119307817394327) (lf 119307817394327)) (lf 31339772796951) (lf 53332287332377) (lf 3277113)) (node (node (lf 53330676293649) (lf 933994) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311931) (lf 1612345848116297798) (lf 3211625))) (node (node (node (lf 5033385995) (lf 136349643374616) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 14564270217) (lf 68727597867093)) (node (node (lf 5570453523) (lf 16644333688) (lf 5570453523) (lf 5570453523)) (lf 132504104607919) (lf 14295916691) (lf 3277083)) (node (node (lf 32437539397651) (lf 933955) (lf 32437539397651) (lf 32437539397651)) (lf 1515577) (lf 1117012018962530456) (lf 3178821)) (node (lf 1466531) (lf 35738222010417) (lf 66528037642281) (lf 3506545))) (node (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 5436448781) (lf 13872528070709319761976)) (node (node (lf 954862087250813074) (lf 136351119769646) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284424723) (lf 16443449557) (lf 3326245)) (node (node (lf 121508719730837) (lf 126458199326806) (lf 121508719730837) (lf 121508719730837)) (lf 94298575369917379513745432) (lf 12839492372788570325020) (lf 3440975)) (node (lf 56628540153895) (lf 106115221553312) (lf 59930565173323) (lf 3416479)))) (node (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 56630687899719) (lf 131957302001836)) (node (node (lf 79174434898054) (lf 16643981342) (lf 79174434898054) (lf 79174434898054)) (lf 792729753094504590) (lf 62127843434573) (lf 8658067521)) (node (node (lf 118207768879239) (lf 786490) (lf 118207768879239) (lf 118207768879239)) (lf 12685058227) (lf 972895731106496662) (lf 3277107)) (node (node (lf 53328528793629) (lf 933989) (lf 53328528793629) (lf 53328528793629)) (lf 33539064487979) (lf 15302680738) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 10201022488) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 5973352521) (lf 64329148555347)) (node (node (lf 7674566190327676371080) (lf 1335392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 131955422757064) (lf 3482023)) (node (node (lf 119307280490633) (lf 12885770304) (lf 119307280490633) (lf 119307280490633)) (lf 1396146674501730326) (lf 66526963769369) (lf 3506491)) (node (node (lf 106113677861009) (lf 136355548954736) (lf 106113677861009) (lf 106113677861009)) (lf 68723570860077) (lf 128108608413863) (lf 3391851))) (node (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 58829174317131) (lf 112434676557187076642734132)) (node (node (lf 14161191059) (lf 11677417518) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 5973385299) (lf 3490077)) (node (node (lf 10404224881745549475850) (lf 786510) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 35737953558569) (lf 1810635) (lf 3293509)) (node (lf 1417379) (lf 11806492703664571351088) (lf 136905372803303) (lf 3506547))) (node (node (node (lf 17043571204103) (lf 286750) (lf 17043571204103) (lf 17043571204103)) (lf 15906218125) (lf 13758980237) (lf 136905573990584)) (node (node (lf 17044108140551) (lf 12214362166) (lf 17044108140551) (lf 17044108140551)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3309863)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 6510338127) (lf 3211601)) (node (lf 56628540137479) (lf 680003) (lf 1630362445917470794) (lf 3408255))))) (node (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 11953940565911115726914) (lf 68727060930667)) (node (node (lf 25840603750411) (lf 12885426206) (lf 25840603750411) (lf 25840603750411)) (lf 26941189316623) (lf 14832738445) (lf 68727329366077)) (node (node (lf 47830836371475) (lf 15369420854) (lf 47830836371475) (lf 47830836371475)) (lf 98968060313746) (lf 12617996333166656897094) (lf 3326251)) (node (node (lf 18144022454287) (lf 868448) (lf 18144022454287) (lf 18144022454287)) (lf 101717107875993) (lf 53332555800657) (lf 3293523))) (node (node (node (lf 11208302727) (lf 9664544784) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 98531217785703672605851654) (lf 62129454063665)) (node (node (lf 44532435656719) (lf 12215148598) (lf 44532435656719) (lf 44532435656719)) (lf 35737416622125) (lf 62127843434513) (lf 8657969217)) (node (node (lf 963853893275631750) (lf 16107044922) (lf 963853893275631750) (lf 963853893275631750)) (lf 16443187381) (lf 66526426882133) (lf 3408183)) (node (node (lf 53328528793617) (lf 1876092) (lf 53328528793617) (lf 53328528793617)) (lf 1414163272303001626) (lf 958565) (lf 3162467))) (node (node (node (lf 900812294652502150) (lf 10201333784) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747488267) (lf 14564270279) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 868387) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 63227757764691) (lf 3244303)) (node (node (lf 7969822186296669536392) (lf 639043) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617327796375) (lf 136903762043081) (lf 3375425)) (node (lf 1335331) (lf 95507501207548606221221916) (lf 1908841) (lf 3342701))) (node (node (node (lf 1155085) (lf 10469621788) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 13691871370) (lf 66528306077785)) (node (node (lf 14161240211) (lf 11677728814) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 7852499029) (lf 3490079)) (node (node (lf 51131384569883) (lf 16107044942) (lf 51131384569883) (lf 51131384569883)) (lf 66524279136281) (lf 68725987057749) (lf 3424585)) (node (lf 1482925) (lf 106115557171361) (lf 128108608430249) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 1745101) (lf 68726792478765)) (node (node (lf 43432789794823) (lf 786462) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899384334) (lf 43435743043599) (lf 14020102025498824900668)) (node (node (lf 47832447049751) (lf 12214747190) (lf 47832447049751) (lf 47832447049751)) (lf 7852171315) (lf 119311441748167) (lf 3457327)) (node (node (lf 10551960966121102983182) (lf 1015904) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 136902151184565) (lf 106390194929471084095537184) (lf 3490135))) (node (node (node (lf 13355835527) (lf 9664692240) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 127008023044231) (lf 13577380161131920359472)) (node (node (lf 114909770817679) (lf 12886237248) (lf 114909770817679) (lf 114909770817679)) (lf 62125695688745) (lf 53331750363153) (lf 3195139)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (lf 9002857885867424759956) (lf 66526426882121) (lf 3522871)) (node (node (lf 53330676293661) (lf 136354877866086) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 2007269) (lf 3457383))) (node (node (node (lf 2885804043) (lf 10201415704) (lf 2885804043) (lf 2885804043)) (lf 90067113590792198824411146) (lf 15638077641) (lf 66528306159669)) (node (node (lf 5570224147) (lf 933923) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 12470512450370236071954) (lf 3277079)) (node (node (lf 17044376608787) (lf 15435874371) (lf 17044376608787) (lf 17044376608787)) (lf 828762948696850582) (lf 136903761928345) (lf 3506497)) (node (lf 811043) (lf 105565801316524) (lf 66527500755017) (lf 3441009))) (node (node (node (lf 112710479093899) (lf 15369207836) (lf 112710479093899) (lf 112710479093899)) (lf 11611234445) (lf 7315497035) (lf 13872528070710125199448)) (node (node (lf 86321931657363) (lf 11677810734) (lf 86321931657363) (lf 86321931657363)) (lf 63225610018867) (lf 16443416787) (lf 3227941)) (node (node (lf 103914386186389) (lf 14362083414) (lf 103914386186389) (lf 103914386186389)) (lf 35737953443865) (lf 68725987057693) (lf 3293515)) (node (lf 1368103) (lf 106115490054320) (lf 8855486620552901755048) (lf 3219847)))) (node (node (node (node (lf 1543626759) (lf 105562780467216) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 1630279) (lf 110016382146554406048989228)) (node (node (lf 81605370723245044522893318) (lf 868382) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 97318524477583) (lf 12322848423038629232654) (lf 8658067577)) (node (node (lf 100615582834835) (lf 548922) (lf 100615582834835) (lf 100615582834835)) (lf 7852236853) (lf 118761685926086) (lf 3211569)) (node (node (lf 18144022470681) (lf 1876074) (lf 18144022470681) (lf 18144022470681)) (lf 136902151184537) (lf 63229100089443) (lf 3318163))) (node (node (node (lf 9740061028098951421958) (lf 10939990040) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 15637815465) (lf 5436416071) (lf 1085497268139327664)) (node (node (lf 114910844559501) (lf 14362001443) (lf 114910844559501) (lf 114910844559501)) (lf 35737416605713) (lf 101553901350691461164236816) (lf 3326211)) (node (node (lf 101715094462601) (lf 12885729344) (lf 101715094462601) (lf 101715094462601)) (lf 31339772698647) (lf 66526426865689) (lf 3309881)) (node (node (lf 88521223381137) (lf 16643981418) (lf 88521223381137) (lf 88521223381137)) (lf 33539064504349) (lf 1612345848116297766) (lf 3309929))) (node (node (node (lf 5033517067) (lf 10201563160) (lf 5033517067) (lf 5033517067)) (lf 95669055742114) (lf 15638012041) (lf 68727597867061)) (node (node (lf 10134659219) (lf 1015843) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 14430134419) (lf 3293467)) (node (node (lf 32437673615379) (lf 16643981379) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558581) (lf 1117012018962432152) (lf 3195205)) (node (lf 1859747) (lf 35738222010401) (lf 108807456308923179341512744) (lf 3539313))) (node (node (node (lf 112711552966797) (lf 10469916700) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 7315628109) (lf 136904835801273)) (node (node (lf 954862087519248530) (lf 11677958190) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878470707) (lf 14564368533) (lf 3162407)) (node (node (lf 121508719730829) (lf 14362165334) (lf 121508719730829) (lf 121508719730829)) (lf 94300641405253634983526424) (lf 14832803997) (lf 3457359)) (node (lf 30239724199943) (lf 869298094524989600) (lf 59930565173291) (lf 3539325)))) (node (node (node (node (lf 4764917767) (lf 9664462864) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 56630687948871) (lf 130307430383788)) (node (node (lf 95667176464522) (lf 1015838) (lf 95667176464522) (lf 95667176464522)) (lf 96768768688270) (lf 53331750412361) (lf 8658034801)) (node (node (lf 118209782161559) (lf 827450) (lf 118209782161559) (lf 118209782161559)) (lf 12148170901) (lf 118761685827734) (lf 3309875)) (node (node (lf 18144022437905) (lf 1876082) (lf 18144022437905) (lf 18144022437905)) (lf 33539064487963) (lf 1876069) (lf 3473761))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 7047094345) (lf 64329148555315)) (node (node (lf 7674638247921714299016) (lf 1876003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446929) (lf 114912656949392) (lf 3514795)) (node (node (lf 119309428007061) (lf 131954281152576) (lf 119309428007061) (lf 119309428007061)) (lf 1396146124410372118) (lf 66526426767385) (lf 3522875)) (node (node (lf 88521156264080) (lf 16107143280) (lf 88521156264080) (lf 88521156264080)) (lf 68723570860061) (lf 127558852821190) (lf 3457387))) (node (node (node (lf 13624270987) (lf 95667980976156) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 58829174300683) (lf 136905641074869)) (node (node (lf 10403111059) (lf 105564793733166) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 6241820755) (lf 3359007)) (node (node (lf 10537361555) (lf 827470) (lf 10537361555) (lf 10537361555)) (lf 35737953558553) (lf 1728715) (lf 3342661)) (node (lf 1482915) (lf 11806492703664571351072) (lf 132506789404873) (lf 3277173))) (node (node (node (lf 43431850270727) (lf 1335326) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 14832771277) (lf 1121530463204868280)) (node (node (lf 30238650343447) (lf 12214452278) (lf 30238650343447) (lf 30238650343447)) (lf 92487031301390908245950482) (lf 1761367) (lf 3326247)) (node (node (lf 8117414157133615939724) (lf 14362312790) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297269) (lf 6510338079) (lf 3260753)) (node (lf 88858040197222780681601030) (lf 811075) (lf 1630362445917470762) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271e40f82b511cd 0x272615a82bf11bd 0x272440882b3102d 0x128c2be84909393) (w 0xfe41ff85b49397 0x7240e785b6939b 0x27462268414939f 0x1b7a4e9c0810519)) (q (w 0x1fac38646df8ff6 0x26142e4898c93ab 0x276629e884c93af 0x21424edc7fb0e8d) (w 0x27764de89890a7a 0x26123a8c6c10ea1 0x1fa24ecc9af13b2 0x1d2e3a589df8fd6))) (q (q (w 0x1f3e3f487eb0f9d 0x1c224f0c5490829 0x1fac3ce49e38ff6 0x15fc2c9479d8fd2) (w 0x172433747e98352 0x279e36f879893cb 0x1fe434a49e98322 0x1fec3f346c38d86)) (q (w 0x27b63fd879893d7 0x1e644f7c7fb0ff1 0x27ce2c989f18d2a 0x209239cc7fb0e71) (w 0x202a4fac9ab0966 0x1eba4fbc8990966 0x27e62dd87af8d7a 0x1a544f7c9ef0fcd)))) (q (q (q (w 0x1c264ed870893f7 0xd324f5c9eb0e49 0x1fec3e549fd86aa 0x1ba2500c7f913ff) (w 0x7e41454a038d82 0x281e4f187ca940b 0x1a52504c2b307c5 0x1b044024a0b9006)) (q (w 0x1b92374c6e90d2a 0x21d2506c70f0fa6 0x3e41a64a0f8766 0x16ec0f783529423) (w 0x285608e851e9427 0x207a50bc2490519 0x18ba50cc1a9034a 0x1fb438d4a1b8cda))) (q (q (w 0x76417f86eb0e37 0x287e1b08338943b 0x1a3a510c3b507b9 0x288e34b86570772) (w 0x289631d84810c69 0x147a513c027008d 0x85a514c445089a 0x63a515c0350856)) (q (w 0x3fc0c84a2d941a 0x1ce43a34a2f8346 0x28ce0dc89349463 0x101c3c987e50eb1) (w 0x83c2e04a358ae6 0x23ec49d85dd146f 0x28e64a1893f11be 0x1e6a51dc54b0d01))))) (q (q (q (q (w 0x4251ec7f30fea 0xe1c0a04a3f9172 0x290e3d187a09483 0x1f4c3bb4a458e9e) (w 0x1a5424a88010eef 0x292617083f4948f 0x1ca23bcc7a30ef1 0x279c2c84a4b8d76)) (q (w 0x293e3fa873a949b 0x1a744c74a518dc2 0x295646c801094a7 0x42457c8af0021) (w 0x22ac00848bd917a 0x101c35c875e9157 0x1ffc34a4a578dea 0x27862a289e08fff))) (q (q (w 0x1c3a52cc20f0535 0x1d341478a5b8d7a 0x1c963fd872494bb 0x1d1a4f5c9eb0679) (w 0x1afc39647258e4a 0x2986373833d14bf 0x1b8c3c6c7eb0f19 0x1fec3c54a638a16)) (q (w 0x299652586e28f17 0x2002453c8a70021 0x1c3e34a870f0fa6 0x1b043894a67851e) (w 0x29a612a829e8e27 0xd4a535c2c707e5 0x14ac4884a6d841e 0x1e62537c9031202)))) (q (q (q (w 0x1fd43f9478b8f16 0x29ce35f86e694e3 0x263253ac54b0cf9 0x29de481893506c2) (w 0x76439987ef0dd9 0x1afc3d0859094f3 0x29ee16381ec8d7f 0x29f64d388d911ee)) (q (w 0x29f653e82cd11ed 0x22e64b988b903d9 0x7b24b9c755080d 0x1bd246cc9a711b2) (w 0x1d7c35cc1d90d72 0x29ea189c4070626 0x278c3cc46f5859a 0x146a53fc28f14f7))) (q (q (w 0x7541a94a8189ae 0xb541f74a8383a2 0x1c9e5278726950b 0x1dca52eca5d07c1) (w 0x2a263cc8a878ff6 0x2a2e4d885dd137d 0x1b92546c7ad0b71 0x2a32547c4950eee)) (q (w 0x17744ba46bb8d76 0x1a5c4c64a8d92f2 0x27543944a918d36 0x275616d83f28e53) (w 0x2a4e0e881d50695 0x83c37a831d0695 0x161444046f59526 0x83c1514a9391c6)))))) (q (q (q (q (q (w 0xed41d9887a952b 0xf844ed87f8952f 0x17242dc49db8d2a 0x268453c83769533) (w 0x2a6e451801086ef 0x42541ca830021 0x165c44b48b5916a 0x261a54fc89b153b)) (q (w 0xc7c07b4aa18b2e 0x2a8e2bc817a81ef 0x2a961478a0d0321 0x134e2a284d30a35) (w 0x17c210bc1d1042d 0x2a9e31c8635089e 0xa82554c321060d 0x21c2555c205059a))) (q (q (w 0x2ab6491889502a6 0x1b9c401c7a31005 0x2abe37481908dcf 0x2ac62d585af0cf5) (w 0x113622684530c75 0x23d2559c6bd0fa1 0x1eea55ac8e50a56 0x9241d447bb8ff6)) (q (w 0x79c1cc47fb877e 0x16144ae4ab783c2 0x1fac3ed4ab9911e 0x16402e80ba8fb7) (w 0x2af630286349577 0x18ec31a84810c3d 0x222a55fc1e50472 0x1462560c57f0afa)))) (q (q (q (w 0x2b0455c451989a2 0x2b0611c84589573 0x187a561c7e70ce9 0x28c41d34ac58b5a) (w 0x1ca41484a3187be 0x2b1e3f686aa8e53 0x2b260ec80030dd6 0x19ca125c2430496)) (q (w 0x14f43394acb8c9a 0x2b3e325889c959b 0xa42568c7f50fb1 0x11540224ad38492) (w 0x2b3e567889e95ab 0x1c26146870907c1 0x1aae35686ab0005 0x962356c64b0c89))) (q (q (w 0x1fd43854ad784d6 0x215239dc73b15b3 0xfba56dc35f06c2 0x78c56ec2e107a2) (w 0x92447a4adf83c2 0x1b0439f4ae19256 0x1cfe1b38acc8d83 0x1fc2566c1f90b75)) (q (w 0x27fc3b94ae38e72 0x1f4435e874c8ee7 0x1c9e39383388d7b 0x11623a6c361110d) (w 0x1fb437547d18b8e 0x1f624ffc1d90f06 0x1f4c3df47d995b2 0x9b4139829e8f7f))))) (q (q (q (q (w 0x2b9617b83a68fa7 0xfba573c7f50f79 0xb7c05d4ae98702 0x2bb62cb860295d7) (w 0xa32577c6c10749 0x2b643de4a07940e 0x2b6630286328f7b 0x1d543c1c7ed0f05)) (q (w 0x1da63f6876895e3 0x18b2579c64b12d9 0xac44144af5854a 0x2bde14082b311e2) (w 0x250a57cc6070d25 0x181c3164afb86ce 0x1eb63f587ac95fb 0x19c257fc3bf10c9))) (q (q (w 0xd429049eb93d6 0x13cc20a4b018062 0xba60f382e89607 0x18cc31c82370be1) (w 0x2c1e23d8466960b 0x198a584c2eb06a5 0x2c2e33c8681064e 0x24ec586c5971279)) (q (w 0x171c3248678961f 0x2c4e2e386809623 0x19e433e82390bdd 0x2c5e11b8680962b) (w 0xd4c1a6822d042d 0x20de41b80109633 0xfca58dc2a507e9 0x1d5258ec3f50646)))) (q (q (q (w 0x1d562038003158e 0x2b1e17682f51591 0x2c7e03683cd02f1 0xe620edc1db0021) (w 0x2c861f983f10466 0x2c8e33c85af1615 0x16dc1aa85c70cf5 0x295c0ec4b25867a)) (q (w 0x794021841494af 0x1a6c35489448087 0x2ca62238430964f 0x1f52595c4b30b25) (w 0x278450a47d58f46 0x11fc24380be942b 0x160c080818c890f 0x2cbe181834c965b))) (q (q (w 0x27be34a89ef0ce5 0x27c42c74b318c96 0x2cb452883a89667 0x29940c84b3582a6) (w 0x121430f4b378676 0x180c1d186468c3f 0x2cee30385fc9673 0x2cf6014844b008d)) (q (w 0x164a59fc5dd0c75 0xfc23c5c50b0f16 0x9dc30f4b418372 0x10525a1c63b0c66) (w 0x113622686350c36 0x63c5a2c9e70b25 0x6325a3c083094a 0x14b45314b4982a6))))))) (q (q (q (q (q (q (w 0x63a531cb2d0202 0x1e82373c6950dce 0x12b431447a18faa 0x297c3c747d58b96) (w 0x2996532833a94bf 0x18a25a2cb450319 0x1a40324b4b8946 0x82c2f085c0969b)) (q (w 0x2d4624f8592969f 0x85a5a9c2df07e9 0x68c41c4b558456 0x1a54401878e96af) (w 0x1ff434a48038a16 0x2d6e2b78b3296b3 0x1a543f987f50ff9 0x101a3fec68d0fe7))) (q (q (w 0xe40a0475f8ebe 0x2d7e3f8868e96bb 0x1fe63fc89ed0b19 0x200a3c7c7a30f1d) (w 0x1b044024803821e 0x2d8634a83ab13db 0x1cba5b1c4330a2d 0xcec402872f8ea6)) (q (w 0x40c1b38b658d2a 0x145c019851a96cf 0x2dae1da88de96d3 0x239a5b6c72f067d) (w 0x2d8a5b7c8f70d36 0x279c0c74b6396d2 0x2dce251862c96e3 0xd2c1a68031042d)))) (q (q (q (w 0x2dde087818c96eb 0x16d2500ca010d29 0x8b43404b798b92 0x17025bdc5e50b82) (w 0x1d642034b7d8416 0x170401a84308eb3 0x177433c4b7f8b7e 0x2d5e5ab88809703)) (q (w 0x228e45180110232 0x1a425c1c2310bdd 0x1d742034b858c92 0x2e1e3ce866e8ebb) (w 0x176a5c4c4b90c71 0x2e2e2da85bb0446 0x22023fcc7f90d29 0x2bc42034b8d8352))) (q (q (w 0x237c172881095e3 0x2d8a5c7c1a9034e 0x4044404b918a86 0x27b64f686949727) (w 0xe9a5cac10f0675 0x107c4e54b9793da 0x2e6e2e3866e9733 0x16da5cec5dd0c65)) (q (w 0x20c0c74b9f83de 0x2e8e1af83e29743 0x2a3e0418a8f031d 0x289a5d2c3850cf9) (w 0x36c07b422f845e 0xc1e0ea830681ef 0x86a10ac1d10429 0x16bc330421b83a2))))) (q (q (q (q (w 0x198e2d786628cc3 0x95a2cec1d70b39 0x74c12c425783a6 0x8660e8821884b3) (w 0xc12184c1d50611 0x16ac2f7430583aa 0x17ce2d585f28bdf 0x17c230ec5ad0c39)) (q (w 0x75455445f18b56 0x2aa60e98ad6944f 0x28aa128c1cb04a1 0x1a7c4f24a2b83a2) (w 0x175e2d185d693cb 0x1fa232dc5a70cb5 0xfe421447e98d52 0x118e1fd84628853))) (q (q (w 0x94a230c3fb08c1 0x168c2ec42538396 0x176e2d185da8bb3 0x196232ec5a70cb9) (w 0x73418046598b4e 0xbfe0e682fe8603 0x7fa17ec1cd05f9 0x169430c41ff8392)) (q (w 0x185e2d286168c33 0x1332267c3fd099d 0x72c12744cd87fa 0x80e0e48202849f) (w 0x109a100c1c90401 0xfe4212442787f2 0x166e0e7859a884b 0x28ba2ccc1cf0b31)))) (q (q (q (w 0x4642694a2f8afe 0x1cfe350873e89a7 0x287256bc6a51655 0xf9437a4a1d839a) (w 0xdde469837687cb 0x1e2a125c1cb0495 0x16145a346f58af6 0x298e2bf8a628f17)) (q (w 0x2a3a595c57f1689 0x1ad40014a8f8b0a 0x1ade35b80028d6b 0xa357c6af0005) (w 0x1acc00146b18d62 0x1ace37581d88007 0x762375c6ed03b1 0x1bc40ec46ed8dde))) (q (q (w 0x76637981d88ddf 0x101a18cc7230631 0x1d6c20346f18eae 0x110e3b38442880f) (w 0x1a52379c8050d29 0x1fd436d46959002 0x1b463f586d08db7 0x110a18cc7eb0631)) (q (w 0x1e8c36e44438fd6 0x1b2e3a986ca8dbb 0x1d82391c7ed0f4d 0x1fb437b47538fda) (w 0x1c063f687008def 0x1aba3abc7ef0ed5 0x1fbc37546af8fde 0x1bc63f786f08dd7)))))) (q (q (q (q (q (w 0x1bb2358c7e50d61 0x1f943ac46ed8fca 0x1bee3e486fa8eb3 0xa3adc7c90efd) (w 0x1f2437740038f92 0x101e3e484068ddf 0x1dba36bc7970dad 0x1e5c3c347618f2e)) (q (w 0x1ad63cb86b48ecf 0x1b223aec7970eb9 0x1d1436c46c98e8a 0x1bfe3a286fe8db3) (w 0x1c82383c7450e0d 0x1d1435b47218e8a 0x7460e880108d6f 0x420efc1df0021))) (q (q (w 0x71c00841d783ae 0x74e0e98010838f 0x420eac1d50021 0x22c400841dd83ba) (w 0x1dae46080108e8b 0x423b7c87f0021 0x2344008477f918a 0x1e5e46680108f0f)) (q (w 0x423d1c85d0021 0x232400847a791aa 0x4640780108f93 0x7b2004c00903d9) (w 0x3c0f6400d801a 0x7b61ff859a801f 0x7b22ccc3ff0b31 0x16842cc41ed8b42)))) (q (q (q (w 0x166e2d4859c8b33 0x2dda2cec69d1441 0x65c59a47e58b06 0x1e2e0d3878a8fd7) (w 0x200a3f6c1a314c5 0x17c431d47ef8b06 0x1fd6562827703c2 0x18ac34783d50ce1)) (q (w 0x1b0c5598a710fce 0x752400c69516b2 0xf7a401c00d0012 0x10f452b48058766) (w 0x173c2e88a56901f 0x1c0718b1890bb 0x22c6361874690ff 0x18b2460ca010c59))) (q (q (w 0x9dc56248c58d7a 0x1a52464c6330c76 0x23bc4788b3b0f7e 0x43408386b6919b) (w 0xf0c35c48d18322 0x108420c875491ab 0x298e1e683f29443 0x2cd61da86bd07c1)) (q (w 0x1ae2462c8c507c1 0x22c41f14b45844e 0x3c0048a9a968f 0xb6c5d3c00d16ef) (w 0xfc41f98393071a 0x91452b4ba991d6 0x2d0e2ee8b429757 0x23024fec2eb13f9))))) (q (q (q (q (w 0x8ac1a548c18c0e 0x282c539818c975b 0x2ec63a883de975f 0x147a5d9c8b107bd) (w 0x98c52b4bb581f2 0x1a3c51185d30baa 0x1f2c3f886290c5a 0x2ee601681d0976f)) (q (w 0x1eda508c2eb1421 0x1d743e24bbb8eba 0x175a3e2c2690c2e 0x2dda5dec6eb0f6a) (w 0xfc416d82e10796 0x295a5bbc8eb07ea 0xb9a5dfc6130c22 0x2f061fa83f104e6))) (q (q (w 0x291a5e1c3ad07e1 0x28043144a47883e 0x2f1e3038628978b 0x109e35b8765084d) (w 0x19f25e4c5dd16fd 0x2f361aa8bcb8c92 0x21fa5e7c3450a35 0xe0c5a0487f81d2)) (q (w 0x2f4e20b852097a3 0x10a25eac02f0a41 0x23ac5d34bd78ec6 0x2f6600d8428974f) (w 0x1fe25edc08f0ea9 0x8a42eb4bdd8946 0x2f864f7866f17bf 0x1f1a5f1c23b0291)))) (q (q (q (w 0xb745d34be58d72 0x12443b18bd8974f 0x14e42c386f10926 0x2fa60d983de97cf) (w 0x175431782250ce1 0x2fb6303868c97d7 0x16fa30bc7c30c2d 0x2b625f7c42b0bbe)) (q (w 0xb941f94bf18b8e 0x2fd62cc864297e7 0x12425fbc42b0b7d 0x18ea5ecc49317b2) (w 0x5c24b4bf985ca 0x147a5fdc4210a16 0xcdc0ff4bfd823e 0x16e433a8221002a))) (q (q (w 0x127c2e78443092a 0x238447486fb080e 0x20e200ac9df0f5a 0xf0c46f8b411726) (w 0xeb4188875d03b2 0x1a3c1aa82290b9e 0x133c3258b310cde 0x15ac42f80150f0a)) (q (w 0x23a430288f70ade 0x29c44ef88a111c2 0x137c505877916b2 0x1e34283850b019e) (w 0x1242110c41f0ffe 0x1ada37dc47108da 0x1244408805100fe 0x18cc24c84bb092a)))))))) (q (q (q (q (q (q (q (w 0x2c1203fc8a111c2 0x2e4e2d888eb0932 0x124402880170d6d 0x1fc5c94bff892a) (w 0x142c28380cf17fe 0x2284472841f156a 0x171c2e7875f11c2 0x133c47b864b0cde)) (q (w 0x88437d80150f0a 0x141c28584df019e 0x282c3c689df0ef2 0x2384474841f0ffe) (w 0x5655a88e511ea 0x141c28580cf099d 0x8860c4888080ff 0x1ed43ff89df17c1))) (q (q (w 0x88424a4b938de2 0x127c20c85930a16 0x23dc2b5864b1726 0x23d447088e911e6) (w 0x543108ab511ca 0x290c3bc87ff0f1a 0x159c47b40159416 0x2f7c3394015802a)) (q (w 0x98c34742218cde 0x7643098bdf8c5a 0x1ea42cc8643061a 0x2fac33785d30eba) (w 0x277c3ed864b1662 0x2acc5ac8a710ffe 0x1a143374be18d2a 0x98c1e34beb8c52)))) (q (q (q (w 0x1a3c5db83db0622 0x93a1e3c64b1662 0x9740ec8c019446 0x7b446685ff08be) (w 0x23bc303862d078e 0x1b0c45088e111d2 0x2acc5ac8a7115ce 0x17243d488f10d2a)) (q (w 0x1d643ae87030e82 0x159c5f585d50ba6 0x2384474856f0ad6 0x1a5455987ff13be) (w 0x128c5058a430b26 0x1e4c2ba4beb91e2 0x2fac47b47938eb2 0x5647a8ab5002a))) (q (q (w 0x190c32080d50999 0x2a6e0b08a9a956b 0xb6c5f5c3cb0019 0xfd45bb83f105c2) (w 0x164c0ca8b8d11be 0x192c1aa8b93093e 0x238447488eb1662 0x16c43108a0b1486)) (q (w 0x159c2b588f511e6 0xf825bbc56f10be 0x7641e1868f04ce 0xb941fa4b8d86d6) (w 0x237c602c1bb1807 0x12942c58811171a 0x15bc42f88a111d2 0x1442314b8d86aa))))) (q (q (q (q (w 0x165c603c4950922 0x1e0c5c68ab50b66 0x1d643ae89730eda 0x192c33785d10b9e) (w 0x1d4447088e91662 0x1ffc4ef87db0de6 0x282c3bc8b5914e2 0x23c42d9c5670ad6)) (q (w 0x23a424f84a31726 0x192c2b3856b11c2 0x2ddc2d988ec971b 0x5447984ff11ea) (w 0x1d041e3862c8b67 0x174c5f087590c0e 0x164c2d988f113ca 0x23cc325866f171a))) (q (q (w 0x23a42b7856b0ace 0x13fc47a88a111c2 0x1ffc4ef86c3002a 0x282c5218b5914e2) (w 0x2d5a1e3c6951566 0x23da2d9c8a3023a 0x6e45d443c7878e 0x1a3c1d683b511be)) (q (w 0x23742cb8be70bea 0x13fc47088e911de 0x217c325856b0a66 0x1d0629e88390ade) (w 0x16642fa8bb711b9 0x161c27f88a117ce 0x23a42b5875d0f52 0x228e29c853311c2)))) (q (q (q (w 0x23c4451859711dd 0x29c43bc8ab50e82 0x2d6450586c30fb6 0x192c4b987830ffe) (w 0x13fc47088e90ad6 0x147a3a0c5330a72 0x2d5e2da88a3882e 0x2dde23b846d0bf9)) (q (w 0xf1c00a874111ed 0xfda00ac8f311ea 0xf1e1d688df05ca 0xf1a1fbc6b90f71) (w 0x27bc348835507ae 0xf1e0ca8b5914e2 0x2ccc1e3864b11e5 0x1634252881111ee))) (q (q (w 0x2f744788a0b1486 0x163a1e3c01511ea 0x2daa3a0c691147a 0x204431c88dd05ca) (w 0x17d45ec8499094a 0x25cc3b18783156a 0x1a44302860d0de2 0x1f6c53887790d1a)) (q (w 0x23bc3ff8b591416 0x14e447088e90b62 0x23cc32585330a56 0x18345788ab49023) (w 0x29c434688ef0b2e 0x23b43ff8b590fb6 0x23a4479864b1022 0x14cc295853911c2)))))) (q (q (q (q (q (w 0xf1e47a83c7002a 0x23da408c0490d55 0x192c5f643c7878e 0x23cc47788f715e3) (w 0x545ac8a7111ea 0x8f200ac3c711e2 0x3dc0a343c7807e 0x171422485c096d7)) (q (w 0x2e4e0448754971b 0x6325d4c42f0a3d 0x1d1c1f14bb7949a 0x2f9e1da89da97c3) (w 0x2aba5f6c66b0d21 0xaf41ee4c098202 0x195c32a8bbf06e2 0x18a2605c6930d22))) (q (q (w 0x127624e8c0d8c22 0x303e20485df1191 0xbac608c4c50c89 0x5600a88e69827) (w 0x105260ac56f0b21 0x94260bc5790aee 0x25ca60cc6ed0e06 0x191260dcc070ed2)) (q (w 0x1afc5054c1d85f6 0x15ac5dd85d88d7f 0x164c11384410ace 0x290c314862d0b22) (w 0x307e34a8a0b1566 0x17f2610c38507dd 0x143c2b14c238d0a 0x2dfc207847b1616)))) (q (q (q (w 0x16fc60786331192 0x1a4a287c59b0bba 0xefc2c88a3d947a 0xd410a4c258ade) (w 0xc1a613c5c10b7e 0x30a61a983510636 0x12642518b4311e1 0x151c28f4b4391d6)) (q (w 0x148c33e4c2b8856 0x30b61ef8b3306aa 0x12fa617c35507c5 0x18d43198233174e) (w 0x132c083850c974f 0x30ce2f484149863 0x131c24f849b1725 0x30c42838491092e))) (q (q (w 0x10525c9c41f17f6 0x2fda2a1c5470a86 0x48c5d44bf78bc6 0x159c292858c97f7) (w 0x16fc2238b7e986b 0x153c2a68414986f 0x30e61cb83f48a9b 0x2f6a61dc83911be)) (q (w 0x2e4c24b85250112 0x126c24f841f1862 0x2e0427c8b0a9727 0x11fc4e84bdb8bba) (w 0x17a458549d189e6 0xe5c1f84c3d8816 0x31061cb8680987f 0x170461384d1179d))))) (q (q (q (q (w 0x2dec5858b7f0d02 0x31025bdc5dd187a 0x18a441c88df0b8e 0x307c3e581a30352) (w 0x199447088e90d86 0xed41ef4bcf8b62 0x2f3e3038bce9887 0x23ac5bd88f10946)) (q (w 0x2a6a622c01511ee 0x217c24c850f02be 0x2ccc3cc856f0b26 0x10bc47b88eb0d86) (w 0x542cd85dd0b7e 0x2a6e1da83e08a1f 0x152c41c81a30a1d 0x148c00a85dd186e))) (q (q (w 0x143e477859b188a 0x1b0c3e58b1b0c59 0x6a441c88df072e 0x128c00a81950346) (w 0x23c42518607183e 0x238447485b10a1e 0x23dc47780150cca 0x34404486aa8a1f)) (q (w 0x1a3a58dcaaf175e 0x190c30285ff073a 0x103c32f8649174e 0x23cc58586790d02) (w 0x197e4758c3d11ee 0x2abc5d7848f1671 0x2b9c3ff87db0b2e 0x20444b94b3996b2)))) (q (q (q (w 0xbec2348b390b66 0x190432384150ca2 0x147c26284d101f2 0x108c20d88e50a2e) (w 0x171c2da8417083e 0x23ac61e88dd0cbe 0x5445088e111d2 0x1b0c3f8859711ee)) (q (w 0x2b9c3ff87db0f5a 0x239c28788ed16b2 0x190a2d9c8ef11e6 0x1ae4127865305e2) (w 0x197e45088e90e0e 0x1d7c2b386510d19 0x18b412e85cd0cbe 0x11743ea85ff0c52))) (q (q (w 0x2334251860708be 0x165c47088e911e2 0x1f6c36187f10f96 0x23bc5ac8ae70ffe) (w 0x122c6118ab48cbf 0x1e0c408cb8b083e 0x159c3ae89730f6e 0x164c599849f0936)) (q (w 0x1eb436187990b2e 0x2d6457387ff0fb6 0x6a45c78c3a919b 0x148c46681950346) (w 0x23b432f86210b66 0x238447488f70a1e 0x239c47980150cca 0x1242287c8ef1102))))))) (q (q (q (q (q (q (w 0x107c3c787791726 0xd54175834e8b67 0x7fc35a86fc919b 0x142c22f8223003a) (w 0x16d42dd8c310fde 0x2384474841f0b66 0x7fe3c785971142 0x2d0c5bd8bcf11e1)) (q (w 0x23bc2cd801511d6 0x1edc5c548dd91ee 0x117429485250eba 0x23a420f85b303fe) (w 0x7fe2cb88a111c2 0x108c28f80f91635 0x127c2da8973082e 0x164432885c708d2))) (q (q (w 0x19043238b0b082a 0x217c26284ed033a 0x239461e8c1716c6 0x1e643d687db03fe) (w 0x1b0c50587ff0c42 0x237447685970cbe 0x228447088e911d6 0x23bc47980150cca)) (q (w 0x1fe2211c8f70aca 0x148c2b280151686 0x20e42a588e489db 0x2f743d681a303fe) (w 0x23b450587ff1666 0x1994211852309da 0x159447788f3002a 0x5644088e70a1e)))) (q (q (q (w 0x22404786b70ee1 0x107c6188495180e 0x1acc380824e83ff 0x1ffc3ed8640849f) (w 0x13b62e385be8847 0x2acc3468b110c51 0x143e3cd8a710f3e 0x5222d9c32b0cc5)) (q (w 0x2cd4317465f807e 0x17bc0f186628ff3 0x220624c863a90bf 0x632450c4990c71) (w 0x84c1a848dd81fe 0xe2c33e48e78236 0x23ae2518bc691d3 0x1c5a476c0730175))) (q (q (w 0x85a477c2c30dd6 0x19fa478c5eb0bba 0x18b2588c64906aa 0x192c3484b1b8f42) (w 0x1e763ce858e966b 0x1ae259cc6f10ec5 0x16da5a1c2b9057a 0x6425bdc5d103ea)) (q (w 0xc3450e4b8f821e 0x171c152862a9727 0xfc25d3c67b07de 0x1f8432c4bc7870a) (w 0x11ec31947e18eba 0x10242078550979f 0x18de3028636983f 0x1fd22a8c4530aa1))))) (q (q (q (q (w 0x9ec1f9447b88f6 0x23265e788c88feb 0x180a23dc47b1609 0x2e1c2c94b05849a) (w 0x1f763c787dc970f 0x164c33a862707c5 0x1b0c52189df0e8e 0x5e25e7ca0b0ffe)) (q (w 0xbac1a54c238796 0x5600a88e29877 0xea2471c0ff166d 0x12143194c458d82) (w 0x17742df4c47882a 0x565b780149893 0xfba5b7c3950d01 0x28f42c74c4b854a))) (q (q (w 0x313627a8662947b 0x2c6c56b4c4f8cf6 0xcac33d4b1b8966 0x195c32a8bbe98a3) (w 0x2f2e5e5869098a7 0x315601880e303a1 0x94e359870104a5 0x315e430856f1225)) (q (w 0x99423a84e50625 0x9960b58169044a 0x2442189c1a91105 0xefc34944e586e6) (w 0x316e11f829e98b3 0x31762e985d5177d 0x2cca62fc09311fd 0x56435b4c618a7a)))) (q (q (q (w 0xf041ef4c6382ae 0xc543484c6586d6 0x1aca633c3c107be 0xf7a634c2a70556) (w 0x762635c3af06d2 0x229a636c2a70556 0x24483800f001a 0x31c604d82a098df)) (q (w 0xa7a639c4d70a41 0x2aa41514c758596 0x81c2e04aa98542 0x31e6544849298ef) (w 0x15562aa840b0aad 0x240a2abc90718dd 0x298a637c8830346 0xf2c1f84c7b85b2))) (q (q (w 0x31fe3548a0a98fb 0x32061e683cb0aad 0x3660bf80d90305 0x23fa641c2310431) (w 0x81c14d4c858946 0xe341c98556840f 0x32260d68858990f 0xefc3fd8ae315f1)) (q (w 0x32360f7828e9917 0x190a647c7ad0b6d 0x217c58a4c9185ee 0x192433f485f9616) (w 0x32363898c8c9617 0x315628b8c550a3d 0x324e0f082cb154d 0x281e57e8249140d)))))) (q (q (q (q (q (w 0x75264acb3b131d 0x183c3474c9781c2 0x146c22384329933 0x327626b8c9b8a42) (w 0x158a64fc25f1591 0x83c1a84ca188ce 0x74c0e882a29947 0x17141188214994b)) (q (w 0x9244c34ca78b7e 0xe9a655c91d1953 0x1cec1d247278e4e 0x32be2158414995b) (w 0x78c11683070699 0x2b22658cc29042e 0x19020f9c1fb03e6 0x15bc6454cb38b2e))) (q (q (w 0x32de15a8814996b 0x109265ccab11345 0x191259cc3f91672 0x1c4c1454cbb95a2) (w 0x32fe17b8338997b 0x2b225d1c2b31745 0x147a660c3ff0b42 0x1662661c4530892)) (q (w 0x2141474cc583f2 0x32c40168c28998f 0x32b665682909993 0x1712665c5231145) (w 0x19c2666c02d005e 0x12cc4dd4ccf8c96 0x334e568864699a3 0xa2c1d281ef1875)))) (q (q (q (w 0x261261dc7130d82 0x17742e04cd583f2 0xa940f7828a99af 0xbb41dc83a499b3) (w 0x2c260f78b0899b7 0x190a66ec6070d1d 0x24c4054cdf8b2e 0x20440d4ce1810a)) (q (w 0x52670cce11116 0x129c3174a939526 0x33960498aae99c7 0x164a66accd51205) (w 0x31e635284a318f2 0x205a673c10f0a11 0x33a649a8887034e 0x2464445815310cd))) (q (q (w 0x22640a9887499d7 0x15bc2c74ced924e 0x2cde0878b3699df 0x124a678c6990c51) (w 0x1a945a54cf38946 0x1aee35d87749697 0xed4577caef0de5 0x24c4049888699eb)) (q (w 0x20ac169894099ef 0x34004878699f3 0xb1c0044cfb933e 0xb1c4014cfd859a) (w 0x244554cff859a 0xa6a680c921001a 0x3400481d303a2 0x3416449800c9a07))))) (q (q (q (q (w 0x1dba683c8930011 0x2ee2682cd071a0a 0x2ee614f829b00b6 0x340a680c00f1a01) (w 0x3c6824d03801e 0x3c4574d059126 0x341e49c8009001a 0x18d431d84811589)) (q (w 0x1e763ce86729a13 0x24ca685cb8d0861 0xa6a686c93b083e 0x1712687c233045a) (w 0xf40a14d11882e 0x129425989669a27 0x21e429e88309a2b 0x346666185f09a2f))) (q (q (w 0x25a268dc20d06a5 0x21744d84af395e6 0x168c325864f11ae 0x347e32589b49a3b) (w 0x3486417864b1055 0x2422691c41f11fd 0xe541fa4d258b2e 0x34a630388969a4f)) (q (w 0x34ae28d8b690249 0x34b666682110541 0x34be04d80990edd 0x34c601580310541) (w 0x19ec33e84531705 0x102c5c186809a67 0x34d6699866309ea 0x8941888471101d)))) (q (q (q (w 0x1a3c346862904c6 0x12fa407c6990c56 0x130a69bc40b081e 0x1642260c4c10812) (w 0x17412c44c38946 0x8b40f08d0f0542 0x1724315422d8466 0xb741718d049a1f)) (q (w 0x34ee02081429a73 0x105269ec5dd0c69 0x181c5e24d3f8976 0x9242ff4bc58d32) (w 0x350e3f1865a9a83 0x2a444c786a11389 0x2c9c52989349523 0x165c4fc869494a7))) (q (q (w 0x2c9e01a8c5493f3 0x211a6a2c3850d01 0x26326a3c52b0a62 0x351e6a388550a5a) (w 0x35264b7853d1089 0xfd26a5c53d1065 0x3a41834d4d8702 0x25f26a8c3211a9f)) (q (w 0x256a6a4cd471a92 0xd2a6a9c8430a5a 0x1f2c3144d558642 0x3566090876e9aaf) (w 0x356e28b844916c5 0x35764c3852d109d 0x357e429852d1315 0xc1a6b0c05d0535))))))))) (q (q (q (q (q (q (q (q (w 0x358e1a8834b01c2 0x202c42c84b31829 0x30560ca81bd0372 0x34126b2c11f1119) (w 0xa826b3c3cd0796 0xb6c6824d619ac2 0xe3c6824d6985c2 0x8c41504d6b872a)) (q (w 0x17ac6844d6d846e 0x23760cb88dc9adf 0x35226b8c41f0de9 0x1a526b9c5230d02) (w 0xa326bac6a50eee 0x1a542318a5b00ae 0xfec61a89730ed2 0x18b42d1861113e2))) (q (q (w 0x106450086a50c5e 0x15f46ba8493092a 0x80a61ac4a30d4a 0x1ed437b86f10002) (w 0x168c11185d90f66 0x202c0da888e8003 0x27ec4f24a199432 0x35de60b81829aeb)) (q (w 0x155a6bcc4a511fd 0x24326bdc2e105b6 0xb7c2ab4c85990a 0x69c4814d7d85b2) (w 0x3606078814a9aff 0x3b41758649065d 0x29c40b483a70d22 0x360e1df86db149e)))) (q (q (q (w 0x36026bfcd7f1105 0x154a1c8c54d0722 0x187a6c2c409081e 0x16ac5c1461f8b5a) (w 0x321e1c18c869707 0x2a6a50cca1919d1 0x1a6457e4a9b8d3a 0x200e007880295fb)) (q (w 0x2be259ac6971669 0x160c6734ce98d32 0x346e0918d1a99cf 0x30f25d0c5851741) (w 0x160c6184c3d881a 0x319634b8c649863 0x31fa5c7c583171d 0x73c6604c7f8afe))) (q (q (w 0x130e35284c29983 0x1f825f4c6a917d1 0x1a9447547e18b4e 0x322e34c8c8a91d7) (w 0x34ca65ac6a51969 0x7846b74d339562 0x35d634f8d749adf 0x2cc21c8c1eb0721)) (q (w 0x7a42264b318d2e 0x2f763528bdc889b 0x2efa3fcc6990ff1 0x1a9458d4bbf8b4a) (w 0x31762d18c5c9637 0x314a633c69d18cd 0x7240f94c538b4a 0x21762d1885c83e7))))) (q (q (q (q (w 0x34725c3c6a1170d 0x160c4684d1d8c9a 0x30563528c1491a3 0x143a400c6971001) (w 0x16140ff450f8d32 0x27c00280a083ff 0x28635287d4813f 0x33ca24ec6990939)) (q (w 0x15f426147d58afa 0x2bc634f8af08987 0x324a63cc57d18f1 0x1a9c5d14c9383d2) (w 0x2f762be8bdc9747 0x2f9a612c69b1849 0x1a7467a4be78d3a 0x281e34c8a0699e7))) (q (q (w 0x25267ac3b313b5 0x21ea04ac6b10d8e 0x3402363c98f033a 0xac5ea4d019242) (w 0x361e1068c2897ab 0x16da6c4c6770c69 0x290c2c74d8b8b2e 0x12944174d8d8ade)) (q (w 0x12944334d8f92da 0x9c412c4d919012 0xfba6c9c29b1ac2 0x10245624d9586f6) (w 0x366620f85b89b2f 0x21a44b78c2512fd 0xc1c00382169b37 0x16ac2d686349b3b)))) (q (q (q (w 0x25b420f89b09b3f 0x18ec51484be9b43 0x83c1028aa69b47 0x358404e82a09b4b) (w 0x36a601583509b4f 0x365c2f84dab9b4e 0x365e20f888a8be3 0x36b63cd8a7119d1)) (q (w 0x7426d7c20f1a65 0x36bc1a84db1801a 0x36d60308bb89b67 0x17ce2e08b8d0be5) (w 0xdd26dbc41f12dd 0x222a375c6eb0e66 0xd541fa4db98946 0x26c42e489c49b77))) (q (q (w 0xfde1fb85d89b7b 0x25726dfc59b0b7d 0xd326e0c81f094e 0x27026e1c67b0642) (w 0x32926e2c9ad0b92 0xb3467e800d001e 0x3c3bf4dc7858e 0xb341638cfd001a)) (q (w 0x3400787a699fb 0xe146e4c9a30012 0x372e11982c706f6 0x25fa685cd0b0b89) (w 0x2a126e6c97b0c96 0xb845744dcf875a 0x374608f834c95d3 0x269a6b2cd651065)))))) (q (q (q (q (q (w 0x269e4d1899f0c96 0x1e9c52a864b19f5 0x269c004800d001e 0x3400781d6934f) (w 0x7420ebc5a90012 0x37560068dd3801e 0x26ea6ebc4ef0cc5 0x93a6ecc9bf0c96)) (q (w 0x20c47f4ddb84be 0x377e32589109bbb 0x1ada6f0c5c90ce1 0x130a0a7c151029e) (w 0x3f435b41519b5a 0x1abc36681129bc7 0x379e16b829e9bcb 0xd426f4c5231a89))) (q (q (w 0x1e8457e4deb8066 0x37be5a1875e9bdb 0x146c29084471605 0x356668d8d589be3) (w 0x19126d4c02d1b51 0xad440547dd8fba 0x37d6253888a9be7 0xd322f8c5f11a11)) (q (w 0x83c1a54df78242 0x1a5c3f98b349bf3 0x2a7c2e485b69bf7 0x37f655c8dfa953f) (w 0x1a026ffcc4f1a89 0x1794700c67b189a 0x14bc3374e03872a 0x381634b8bbf18ba)))) (q (q (q (w 0x2da2703c2f70675 0x13be626866309de 0x212c006800f106d 0x1f22626c84b0012) (w 0x265c007800d0012 0x3c00481d29c13 0x3400488b49c17 0x23fa706c961001e)) (q (w 0xd2a707c96303f2 0x17746134e118606 0x190c3ec828a9c27 0x38563898a168fb3) (w 0x10525ddcbbb0bb5 0x367c6814e178972 0x43c07f88449c33 0x23e4124890a9c37))) (q (q (w 0x387e07c851a9c3b 0x3182710c6a10d7d 0x2ae44c588530d42 0x3c00488bc98c3) (w 0x6ac4034e23801a 0x1a844f941ad835a 0x2c9e0028b269c4b 0x140168259053d)) (q (w 0x20ec08089009c4f 0x68c40f4e1b9c36 0x340084e29833e 0x388e4c18e229c57) (w 0x1dfa53dca7b0519 0x264c006800f0012 0x33ee0078cfa9c5b 0x2dd2717c513186d))))) (q (q (q (q (w 0x32f43794e3185d6 0x38ce70a86f2997b 0x38d6261809313d1 0x327a71bc6990d29) (w 0x38e6147828b009e 0x237271dc35507d9 0x66c4474e3d82a6 0x3906049895c9c7f)) (q (w 0x39040c74e43911e 0x391e15983e09c8b 0xcfa724ce41051d 0x14c1284e4b85ea) (w 0x762726c3a5074e 0x393e2d3821f062a 0x2dba728c3850695 0x24c5524e538bca))) (q (q (w 0x395e0f8828e9cab 0xbfc32c87210fc5 0x194c0ec42ff861e 0x11440568044861f) (w 0x16bc2d58678815b 0x2bdc4e4893e88a3 0x242c0fc89a89393 0x350257bc28f142e)) (q (w 0xd845a34e598c0e 0x396e16983f2968f 0x125272ec2d907e5 0x129c4604e5f883e) (w 0x2040c74e618d32 0x399655c86c29cc7 0x19c2733c72f143d 0x6a444649fb93f6)))) (q (q (q (w 0x39ae2b3875c9cd3 0x1a42736c37317d1 0xf0446a4e6f8b12 0x39c66d48a3e91ab) (w 0x2172606c4a91819 0x162c6744e738ad6 0x1fc43a383b51536 0x1d7a73ac7cb15fa)) (q (w 0x1a3a73bc56b0ace 0x14e45a84e7991aa 0x39ae2b58e6a96a3 0x19ba73dc7a903d9) (w 0x641014e7d887e 0x80273fc28b051a 0x35b42f94e81803a 0xd6c35c4e838b82))) (q (q (w 0x39ac3464e8586ca 0x3a26049895a9d0f 0x39fa745c06902f1 0x324273fc6b30dee) (w 0x1642746c97b1b9a 0x10c2747c62d0d16 0x3a465c685c5199a 0x2232749c7bf0bfd)) (q (w 0x1adc73b4e95834e 0x1adc3b284289d2f 0x14cc29c8bbe9d33 0x27fe4ff84cc9d37) (w 0x1b0c3f88bed1665 0xf7c5a886b91cee 0x1d1c361879918ca 0x5643554e9d8d86))))))) (q (q (q (q (q (q (w 0x3a862ee867a9d3f 0x2aba30bc6ed0c2d 0x171c2e04ea381f2 0x3a9e0a988689d4b) (w 0x3aa669e82711a11 0x3aae3038e931c6d 0x2eca622cc450de5 0x25bc756c57f0352)) (q (w 0x3ac655c8cf29d5f 0x2af2759c85d0b6d 0x1a747574abd8b8e 0x3abe4468933076a) (w 0x1bbc32887850999 0x9140ab86430c8e 0x2d646798b9715a2 0x2aba75ac3b50d3a))) (q (q (w 0x3304085833f0032 0x1cbc126824502ae 0x33cc5cb8eb50352 0x25c455c896f0de6) (w 0xbdc1da869d116e 0x2e5c19a8bae9d6f 0xd5c75b89769d73 0x22344bd8eaf06ba)) (q (w 0x3abe48d89331202 0x316a75bc3cd1171 0x316e0c783a900f2 0xfd41e683931171) (w 0xe345a04ebb87e6 0x6e475d8ebd8796 0x1ba44f68c5a9d77 0x3afe73581d898b7)))) (q (q (q (w 0x22e2760c32b07a1 0x3aec75e82cd058e 0x1d7c38382509d87 0x138c2b584410c26) (w 0x2bf4317862d074a 0x2acc36089f30d7e 0x38dc37984b302b2 0x252455c896f172e)) (q (w 0x25e440e869912e2 0xa0415282d505a6 0x25ec480888d05ee 0x7bc14c4ec59236) (w 0x386c517833f00f2 0xe94761823f108a 0x280c39786c110d2 0x1a6c5cb86f302a6))) (q (q (w 0x25ec17b8ab912de 0x246c4468ec51202 0x2acc5218e8e9d8b 0x25bc71b8a0b0966) (w 0x25e440e86991572 0x3a3e15282d505a6 0x2ae44b7869b16c9 0x386c74783ef06aa)) (q (w 0xeb41df88691d86 0x25ec17b888d1d8a 0x3ada747c91b1202 0x3a3c7574eb78796) (w 0x21a476188449d1f 0x3a3c4b7819d0346 0x38da747ceaf111a 0x15bc35f4eaf9566))))) (q (q (q (q (w 0x1a6455c896f0966 0x3b1e08586aa9d8b 0x32400b843d0ea9 0x1a4423a804b09d2) (w 0x63c0c6858f0b22 0x290c3f8816b02d2 0x1cf439c86dd14e6 0xefc0a9856f074e)) (q (w 0x2a12025c69b0afe 0x37ba064c31d0636 0x9c56a41698952 0xc8c19481450282) (w 0x5ae0168c82804f 0x1aca23ac4e10cb9 0x1e414f44e98dee 0x1b763248c108cbb))) (q (q (w 0x1ce655c8d4913dd 0x25fa608c6e91741 0x42c0c84e8f9d1e 0x55c0ac86ab011a) (w 0x31fc75c8c6914e6 0x3ae60d48ead13b6 0x3ae675c83571d59 0x342434084f50899)) (q (w 0x25e45468ec99d42 0xacc5f34a8d92ea 0x2ae475c896e9d97 0x240445b89711292) (w 0x24cc1da869d11ca 0x3a3c48d888d12fe 0x1bcc3a88c2c9d73 0x16ec21d85da985b)))) (q (q (q (w 0x194c32145db8b6e 0x1ad43d581d90b32 0x7dc0f880cb0d6e 0x3b3617b8cbf1c0e) (w 0xce275dc2a51d75 0x2d82767c36503e2 0xcfa768c15705ea 0x3302769c2910316)) (q (w 0xef476981f703e2 0x3b445b083a502b2 0x1b04397871319b6 0x9244bb4ed18de6) (w 0x25ec74682f71da2 0x24044be87ff0fb6 0x223448d8e8f11ca 0x25fc4b7869b1572))) (q (q (w 0x3a7e0ab8e9e9d1b 0xfb435982a51cad 0x42c0ca83970d56 0x64c0c78845020a) (w 0x22dc4b88949145e 0xeb41dc83a11d12 0x3b4674f86b29caf 0x3b4c1de81f703e2)) (q (w 0x1c4c5b083a519b6 0x3b5637986c10e5e 0x21a43898ebb051d 0x1bcc3608ae502a6) (w 0x393c5fa4ebb911a 0x3b3463186b50f56 0x211475d81f903ee 0x2b940ab8e89145e)))))) (q (q (q (q (q (w 0x1b043978a0b14e6 0x91c3ff87db0de6 0xbdc76a82490482 0x25c445b888d0d36) (w 0x91c1208e571292 0x1bcc53987131daa 0x3a344bd82f71416 0x252455c896f0d36)) (q (w 0x239448088b712e2 0x3ae448d897f1d1e 0x4147634845911a 0x7dc0f88ac69203) (w 0xfc25fac241048e 0xa941464e57871e 0x2bbe1248aee9d13 0x191a746c2af18a5))) (q (q (w 0x166423ac64308ea 0x1acc35c87230fc6 0x166432786429d1f 0x27fa75cc7a903b2) (w 0x21c35a49ff89c2 0x9041454ebb811a 0x3b3670d888c9d8f 0xa322e1c59b0b85)) (q (w 0x1aa47564ed7941a 0xed44b7888d1db3 0x31b276dc91b12fe 0x166c6854edd9cd6) (w 0x14e473e89f29dbf 0x1a3c13386b91cee 0x1b0c5f387e70fe2 0x6a41da86a91bf6)))) (q (q (q (w 0x2ae445b89711292 0x25ec4be891b12de 0xdc41b58dcd111a 0x39f64bf897d1db6) (w 0x150637887910a81 0x18e431d861b1865 0x30ce25c8d3e8f23 0x9241d247918f22)) (q (w 0xe940688b929a7f 0x2e146164b938752 0x127c2484b858d52 0x1dc43af84630836) (w 0x2ae415289da985b 0x25fc1da896f0d52 0x2ae44584edb9236 0x1eda458c96f0d52))) (q (q (w 0x16dc2ed843b1cd6 0x39c2770c59713f2 0xa846b18d611c22 0x1eb45c28ee103de) (w 0x2a3436187ff0fe2 0xf7c54d8355044a 0x25244bb8edb1162 0x25bc3548ab912e2)) (q (w 0x199448d897f076a 0x2114472897b1cfa 0xbc47264b858c42 0x3ab2383c7071686) (w 0x39361da86a906aa 0x1b0c73a4e719236 0x246c4b786a91572 0x2e144bc897f12ee))))) (q (q (q (q (w 0x35846988c969ceb 0x34c61078ca30696 0xe8c34786531d69 0x1b0c7558c5b0fe2) (w 0x39c469889750b2e 0x1aa455c88b712e2 0x25ec48d83b512de 0x25dc303884511ca)) (q (w 0x39d415e82a512fe 0x3aaa5c2cb8512f2 0x2e144464c5b8b2e 0xd5445883de970b) (w 0x25fc1da896f0d52 0x2ae45f348b19236 0x16c47188aee9ce3 0x39c41528d6f151a))) (q (q (w 0x1aa455c89791162 0x39f44bf83b512de 0x246c4bb8281108a 0x2ae448d8ecb170a) (w 0x22c64998b8512fe 0x2a3669983211a69 0x25bc4998e691161 0x2e166d2829a9163)) (q (w 0xa6a6d2c49913e5 0x28fa718cd6104b2 0x8e45be4a3f822e 0x2f965f286189ceb) (w 0x18ea73ec46f0c31 0x5fa756c5df0976 0x1f1c30c4eb5836e 0x178c2a786809db7)))) (q (q (q (w 0x1ee42ed4ee18716 0xd2a772c6b91dc7 0x285a773c31d0646 0x3aec6364ee98102) (w 0x3bb61028d629dd7 0x6440f780f906a1 0x1cec1d44eef8522 0xd2239dc249142e)) (q (w 0x9e18e81e3004e 0xe0475b8e5d1171 0x3bc642288b106f6 0xfc41fa82df1d6d) (w 0x2dd2778c8b11de2 0x3bce1c285dd05aa 0x3bd643b864b10f5 0x164a77bc36110c1))) (q (q (w 0x20c4b54ef993d2 0x3bf613781809df7 0x57277fc4c312d5 0xa42780c6b10da6) (w 0x2432506c191141a 0x204a2abc5570bd6 0xff42864d799af2 0xa8400a4f0387f2)) (q (w 0xa9403c81ef050e 0x3c1e15d83e29e0b 0x29960878a650fc9 0x1aca784c41f1599) (w 0x23c7804f0b86ae 0x9cc69e4f0d8112 0x127c37a4f0f84f6 0x2aba37ac4190a52)))))))) (q (q (q (q (q (q (q (w 0x3c46443801519ee 0x3c4e48485dd1219 0x20a222bc4570089 0x345668a881b0946) (w 0x163c259852b1379 0x20c5574f158b22 0x3c6634c89889e2f 0x19ec27984530aa5)) (q (w 0x317c4414f1b8cfa 0x2b6c272883a98bf 0x2b6c57d883e89cb 0x386c081883295b7) (w 0x24c0c84afb89fe 0x276a78fc1011e3b 0x347054f218566 0x3c8e0a7875e9c17))) (q (q (w 0x299a792ca010c5d 0x267c67d4f2783f2 0x3ca62e3888099f7 0x2dca583c063160d) (w 0x7441a54b738566 0x130c3d08b4a9e57 0x3cb61598cf68f43 0x15a62b685690ebd)) (q (w 0x23522b6cc8d06a1 0x3e42b64c8d86e2 0x358a2b6caaf0de6 0x9246224f2f8416) (w 0x169c2d1866e9e63 0x220c1b08bb29e67 0x17743404bb3913a 0x1a4423987c49e6b)))) (q (q (q (w 0xfc05d47c58d1a 0x3ce624c80c49e6f 0x39da79dc1290289 0x3c7154f3d91aa) (w 0x15bc43b4e2b8012 0x15dc079817a9e7f 0x3d0e07881409e83 0x22d27a2c2311ac5)) (q (w 0x3caa7a3c16102be 0x2b844db4f2b83aa 0x3d266318e7695c3 0x45232fc3870cbd) (w 0xc341bb41158d9a 0x3d2e21f87e08d9b 0x3d3635182b3168d 0x1a3a394c729067d))) (q (q (w 0x1a9c7904f4f862a 0x3d4617b8b969e43 0x36627a9c1ef1979 0x14ac33a4d9983f2) (w 0x16ea7aac6a906c2 0x13c35a4f57883e 0x259430389669eb3 0x3bde77b88789eb7)) (q (w 0x3d7647f836112d5 0x34004800f0f45 0x14a424f89f29ebf 0x2400787969ec3) (w 0x6bc67a4f63801a 0x254c52b4cf58d52 0x34227b2c8cb1332 0x5ea7b3c63504f6))))) (q (q (q (q (w 0x2d2a7b4c3cf04f2 0xde2276c41709da 0x131c3aa4a7994f2 0x141c0678de49ed7) (w 0x6744324de58a16 0x3dbe13d86349edb 0x218a7b8c26b1c15 0x7e46c54f73833a)) (q (w 0x3dde0a9818e9eeb 0x26da7bcc52b13dd 0x37864d489b31bc2 0x209a7bdcce114cd) (w 0x20227bec8150492 0x22627bfc19d034e 0x6f41f94df39be6 0x3e0e0a987fa9f03))) (q (q (w 0x24ac4e28879113a 0x1a9434d89be9f0b 0x246450b89649f0f 0x1b1e363889e9f13) (w 0x3e2e49382491365 0x207c6e08085140d 0x30ec3794f8d92ba 0x2dac6e84f8f8492)) (q (w 0x79c1734b6b823e 0x6f46014f9183c6 0x3dfc644880a9f27 0x21cc0ce8e549913) (w 0x22127cac965112e 0x227a7cbc9190126 0x24c44f4f9995fa 0x227c50388989f37)))) (q (q (q (w 0x9246564f9d910a 0x32de65b8926995b 0x206a71ac56f1c69 0x2e827cfc967056a) (w 0x6e4435888f02a6 0x6745a44fa1832a 0x222c0d3881a9f47 0x3e960cc886a9037)) (q (w 0xad440a81531011 0x12c4334fa799da 0x3a9c48d4fa992da 0x251c4af8fa89d4f) (w 0x370434c8a469f53 0x26244b7898f130a 0x54c6224a4792ba 0x3eb66b383f09f57))) (q (q (w 0x20fa7d7c0f91f45 0x20ca7d8c1a90346 0x20c27d9c1a90366 0x21627dac1a3033a) (w 0x6ae7da88330356 0x25aa7b1c99b1ec5 0x24aa7dbc8430a7a 0x14f46e44fb98a7a)) (q (w 0x20b429e88069f77 0x163c2c88fb7094a 0x3efe4118e2a9f7b 0x6b441881b11011) (w 0x215c29e89c4835b 0x3ee67dc883c9f83 0x25b27e1c56f10f1 0x33927e2c8670ade)))))) (q (q (q (q (q (w 0x15bc43a4fc78202 0xb947b14fc9937e 0x3f0c4e24fcb85b2 0x2074731888c9f87) (w 0x354c7e2858e9cc7 0xb7c0dd8d269aa7 0x3f3e0dd83f49f9b 0x16447db84a313b9)) (q (w 0x6c44194fd18b1e 0x68c4034fd3834e 0x29227eacfd31016 0x2cc467d4fd78702) (w 0x3f6e7738d629fb3 0x34527eec3cb1c19 0x34127efc2d905b6 0x33845574fe19f8e))) (q (q (w 0x222c1f782e51fc7 0x2340ab8e969fcb 0x2abc5d784ad010e 0x251c459895f12ce) (w 0x3f941e68fdc9fcf 0x24646a981011fce 0x3f7609584ff1116 0x21627f2cfc71015)) (q (w 0x3f1c44c4fe99f8e 0x3f947f481bb1806 0x15bc7ee84a50946 0x6ec7f14c038b26) (w 0x4047ef83cd07e6 0x13fc4458d531c1a 0x6ec1f94d538256 0x3f847f28fdf079a)))) (q (q (q (w 0xdec6a984a51fd2 0x27c42b785931806 0x354e65c88029807 0x3f1e0dd82d907d9) (w 0x226a7eec3cb19f5 0xd541c2889d1662 0x6540d581a31f5a 0x2ccc601c12b1806)) (q (w 0x22645ee888a9fbf 0x68c6b3880b17e6 0x3f7c0ca81ab1fa6 0x25b2601c12b1806) (w 0x3f7e08081a319ca 0x3512601cc03113e 0x345477c4fe1986e 0x14b46014ef999c2))) (q (q (w 0x33946758bae9807 0x27cc6848fe69fcb 0x2464118822b1666 0x68c7ef8ce51ac6) (w 0x7840f181010a5a 0x21a2601cc030702 0xb6c02583ef079a 0x22dc4a489711236)) (q (w 0x326a7efc8b912fe 0x3fa61a88521006a 0x366c1528eb707dd 0x24c30384a3140e) (w 0x246c4ad897712f2 0x128c4f94d9b92fe 0x256c4bc8d491fd7 0x12cc15a8a069fdb))))) (q (q (q (q (w 0x6ec7784a078102 0xfbc16f81be9de3 0x7840f183d107e2 0x19ec2a385ee9fdf) (w 0x6027f8c385174a 0x9d61e683ef04ea 0xb6405f827907dd 0x3f1e1e68fc684f3)) (q (w 0x6fc55283cd1895 0x312e1408bc119c2 0x3fce16d8f6f07dd 0x105428f85bd1449) (w 0x7a45f782db0ab2 0xb7c7e78fee944b 0x26dc503882c9f9f 0x3ee47e0853d13ba))) (q (q (w 0xfc41e58db09fdf 0x6026d8cfc70376 0x31ea7fac3cd00da 0x1e44f44c7b8376) (w 0x3fde207855893d3 0xb9c0df83cb1b29 0x3f827fcc1e71782 0x3f861c28d9b0bba)) (q (w 0x177462485131a89 0x9240498a0c9ff7 0x3ff645588b50f92 0xa047fc8c4b0019) (w 0x33ac64588669fff 0x24644b689671f8a 0x39567ca8e552003 0x25944d98e3510e5)))) (q (q (q (w 0x5345954e359372 0x2cae24485630932 0x159424389e90b1d 0x150c232806b1656) (w 0xcac5d285230a22 0x3e40f3861d1b2a 0x924475892c890f 0x2acc52d82911f16)) (q (w 0x400404981910dca 0x38d42438dff0b8e 0x3ffc6d88e55054a 0x2fdc0238ffb1ffa) (w 0x2dd45588fe11bee 0x166c0f783850502 0x121e07c8e510062 0x14462b781531915))) (q (q (w 0x300c0d1812b090d 0x20740408aae890f 0x246c02588690376 0x25fc45b894912e2) (w 0x164c2528f7c92e3 0x1e647c489e9851a 0x64437286df14b6 0x17147f882e519c2)) (q (w 0x148c2cd89710a26 0x30845e38ba5054a 0xd1c183831d0642 0x68c24382eb01c2) (w 0x256a243c0f91806 0x68c7f1497199ca 0x23647ec8dc89657 0x4ac6728fb69c6b))))))) (q (q (q (q (q (q (w 0xf345f54f7d8346 0xfbc1fa81bf17d7 0x338455282a51b3e 0x3e167c289b69f2b) (w 0x3ff47ca8c051fc9 0x68c09589710242 0xc40f780f91806 0x3be46258fba9f2b)) (q (w 0x68c09582811ff2 0x258667289609897 0x312c4b08db11fc9 0x300c0d18d9b0242) (w 0xc40f7848701f2 0x3fd24b0c34b1f2a 0x15bc6c881dd02c2 0x38d42c980ed1b1e))) (q (q (w 0x3ef42b28f7d025a 0x1b8c36f86d10f32 0x338409081230322 0x300c0d1812b12e2) (w 0xdec1aa848701f2 0x31ec7f2412d92c2 0x3e40d18f7d1c6a 0xdec1aa8487025a)) (q (w 0x4ac7f7412d92c2 0x164c2518fc88da3 0x3df44f449619f8a 0x1b7c52d87991f12) (w 0x68c67081910dca 0x365415282e501f2 0x38418383471dce 0x6ec0d18fe492e3)))) (q (q (q (w 0x3b9c1f889711ff2 0x3841a18347060e 0xa0407c8487025a 0x13e4331412d8256) (w 0x3a413a85211e36 0xc1c2de80e501b6 0x3fe40df8dff1aa6 0x2ac454686651782)) (q (w 0x9d61c28351069a 0xd0e1c28dc31bfd 0x121e4b484a51055 0x308415282e51ef5) (w 0x23c40038307063a 0x122227cc1ef0502 0x18746108bc70172 0x2a0c03581e7063a))) (q (q (w 0x157c2ad8543060e 0xd34290851f01d2 0x84c2de8fe1070a 0xd0c27c8a8d04ea) (w 0x2ac41a683510b36 0x299a13ac281070a 0xd3418e8d95054a 0x157e670835103de)) (q (w 0x15647f984131005 0x148428d8bef0b7a 0x3f7c00384d7042e 0x9d4140855f060e) (w 0xbac09581a31806 0x166c0968351069a 0x14842de86348abf 0x1c074827b042e))))) (q (q (q (q (w 0xc741838fdf07a2 0x157c1728c0507de 0xa041a6835105d6 0x157e0d18c03025a) (w 0x25f46a48b3112f5 0x103c650497192fe 0x146c223855909e6 0x2c07280e90a42)) (q (w 0x38d2223cc2906a6 0x18ea4f4cdc90a7a 0x134425f85210b7a 0x27a416d8a25081e) (w 0x299e2cd8bef0256 0x16f42918da517f1 0x289426885210a36 0x299c2cd812b13d2))) (q (q (w 0x4ac1bd844706aa 0x147c275844c944b 0x27a401a8b0105b6 0x111c51282171a32) (w 0x157c1aa837b12e2 0x300c09682750502 0x21e2226c12b0346 0x234c4d089c50096)) (q (w 0x9e2275c92b12ae 0x104c2078803097a 0x146c59e8a2b0ab2 0x2c07480a30a42) (w 0x35d213cc34d060e 0x35244bc89751b9a 0x2cc44dd441392fa 0x128c7e24559937e)))) (q (q (q (w 0x3ea22afc58f0b26 0xa2c0498f970396 0x25842c74971851e 0xa944b887111486) (w 0xc741f883ef0376 0xdec7fc834d05d6 0x15647e149618502 0x31e22afc58f0abe)) (q (w 0x34544f949718126 0x9d422686d1144b 0x4ac0d18c03025a 0x14f46d884ea8da3) (w 0x9e40f589610606 0xd4417581ef0426 0x11341408fed069a 0x68c601812d04ea))) (q (q (w 0x14f47e142798256 0x31ec4f88fd10abe 0x9e41aa837b13d2 0x68c601812d04ea) (w 0x9e6368844d0256 0x20742b78ef110d1 0x35244bc8a071666 0x157e4bf891b12ee)) (q (w 0x20b44db8a071379 0x36f24b0c92b138a 0x27bc33a8ef50ade 0x21c2515c7ff13be) (w 0x26e2533cef513ca 0x15bc580c92d0492 0x32f44ef8f8b14ce 0x27c4275858f0ffe)))))) (q (q (q (q (q (w 0xfc41f781bb054a 0xc1c28f831d0a46 0x7bc10b8007006a 0x68c1a6835105d6) (w 0x28ac2ac4c4b8502 0x26da515c58f1f86 0x345c0a98fc31916 0x3ee47e0853d13ba)) (q (w 0x27a463d89f11456 0x1b44625835506f6 0x9d4226855f04f2 0x300c0d1812b025a) (w 0x9d66728966825b 0x128c48c8fe712d9 0x27c42c7859304ea 0x2b8462d89bc84eb))) (q (q (w 0x27144e089af136e 0x1aac24f897284f3 0x232c4cc89670ace 0x113623889bf12a6) (w 0x22cc4a38e9712d9 0x113425184ad12be 0xa44029818e889b 0x26f47f5896a8abf)) (q (w 0x29cc389855e8da3 0x157e0438a0b0de6 0x24b449483551661 0x63c0f7815906a2) (w 0x29cc22680870abe 0x27cc59980fb01fa 0x68c36882751416 0x11360f18f2e84eb)))) (q (q (q (w 0x1b7c3cc88810b25 0x27ca2afc1a30322 0x3fa440e895b094a 0x157c07c8cb110fe) (w 0x300c0d1828119c2 0x4ac1708fcf089a 0xe046b182310412 0x2caa2afc12d03c6)) (q (w 0x3f3c69a827501f2 0x11342af81e50256 0x4b41c081e31ac6 0x32c443f851a84eb) (w 0x20b40408aaf01f2 0x8241188d731a8a 0x11340f182811ac6 0xe047e785230702))) (q (q (w 0x4ac09682750a7a 0x2bcc4f7412d8346 0x15644de427599ca 0x20a469089e48abf) (w 0x1132368c82d13ea 0x36b42c748818702 0x270c4da88770ade 0x340048dd292b7)) (q (w 0x27c63618ac293d3 0x3fac7b14ac38b92 0x6ec0be4b2b9c1a 0x312e6c6873c9807) (w 0x15bc4058c0510b1 0x27cc5998c5b894a 0x4b4445889f070a 0x2ccc1aa8c5a98f3))))) (q (q (q (q (w 0x227444d8b3113e6 0x4b4445889f18f2 0x316c7f5889898b7 0x359a62dc12d1116) (w 0x31e66028bf30702 0x322e5e38fcd1acd 0x2f7436186851aad 0x348625185c91aea)) (q (w 0x359c62e8af507d9 0x1f2c3f3844d0cde 0x1b0c1aa836d0ace 0x226c5678b3117ba) (w 0x322c44e8d21112a 0x202c63c88990946 0x316c0ca81ab1fa6 0x227c43e88890256))) (q (q (w 0x2d8a57ac12d1116 0x17a42ee8b751aa2 0x128c35f4c5b8bd6 0x351433e8c5b1132) (w 0x223429e889d070a 0xa0457a85230a5a 0x322a63cc12d1116 0x37cc7924c8b8376)) (q (w 0x31e42b788591916 0x226425185c7113e 0xe146a2867d18b6 0x14b4446853d113a) (w 0x222c1408af50a46 0x322c4054c5b825a 0x227462d81ab1fa6 0x4b40958af50a7a)))) (q (q (q (w 0xb842f08d08825b 0x36e444c4af583c2 0x19241d68ba698b7 0x2acc538868d19d2) (w 0x1cea346c79f0f36 0x21d441483bf0102 0x26fc49389b319da 0x2045b88ad68f37)) (q (w 0x2494439882702a6 0x205428888088f3f 0x2b5a5b8c6071636 0x20bc124808114f6) (w 0x1e6c3cf8b71125a 0x30845e382a5037a 0xf347b1479f9682 0x312c3fd4a7b9d7a))) (q (q (w 0x26cc53d8ced10ea 0x38225d3c9bf124e 0x3eba625cebd079a 0xbac3d2834d1406) (w 0x21cc2b7804b0b1e 0x254446389951896 0x3942625c9251372 0x200c004800f03a2)) (q (w 0x31e675e83cd001a 0x3e9c40a8cb51011 0x1cea5b8cb71056a 0x20bc0a98081056a) (w 0x1cee5b8892d10f6 0xce01985131651 0x69c7bf8c79100d 0x38aa5b8c195178e)))))))))) (q (q (q (q (q (w 0x69c7bf88231d7a 0x32d61248f529917 0x20456b82b514fd 0x355e0b0817894ff) (w 0x144443c4d7380d2 0xfb26c6c9bd136e 0x3a9c7314d9b87a2 0x351471783429b4b)) (q (w 0x1702624cc490bba 0x171c7f98d0919b2 0x1bcc3f387130cde 0x312442a864b0d86) (w 0x215c429884f0492 0x2f1a624c59b107a 0x37fc1a1832b026a 0xd0e2ee8ea11a8a))) (q (q (w 0x340470482a51969 0xf341fa8d63196b 0x33660dc8ebd1682 0x20244398ee910c5) (w 0x1bcc59987130ade 0x54c04086e69013 0x2024496887b105e 0x3f0c59946e7854a)) (q (w 0x3bd45cd863a9b5b 0x27cc3f3856f0932 0x3eaa5cdc6c31666 0x2e6c496887b0492) (w 0xfbc1d68c4b1b5a 0x322466c8f930dce 0x31247c9834319b2 0x31325cdc44d025a)))) (q (q (q (w 0x20c47e381bb18fa 0x213c5038511100e 0x312641e885710a2 0x31e65588c791681) (w 0x7bc1a680f91ca9 0xb641e88ee7063a 0x6f46d6c3f5054a 0xeb46258ba70e76)) (q (w 0x2e6c6248c790f3e 0x3e3a3cfc44d025a 0x21cc43183ad054a 0x6540ce83f107ea) (w 0x2e6c6248c790f3e 0x29fa3cfc12d089a 0x20246b1882f03de 0xa041528f910f36))) (q (q (w 0x312c39d8ba68f37 0x33643cd83ef075a 0xfc239dc12d1892 0x336439d81bd1b5a) (w 0x11340968b9b1892 0x37ec2c588c08e77 0x21cc43b83ad054a 0xfc41fa887510f2)) (q (w 0x1cec0ca819d0d8e 0x2e6c624879f19b2 0x2cba39dc44d025a 0xbc475c479b822e) (w 0x20262ee8d448f3f 0x29fe0d380811ddd 0x201c6028f831a2d 0x29cc38986c114fe))))) (q (q (q (w 0x213c1248a0b0de6 0x2024096883d10ae 0x2daa597c73b0a46 0x2fbc28d804509a2) (w 0x3e125cdc11f17f6 0x293c3fd49ed93da 0x3a9c48d8ba78dc2 0x36944bb886912fe)) (q (w 0x32245cd89ed0a56 0x166c5978f9319b2 0x1cec2918809089a 0x3e441958c2093db) (w 0x2f1c1398ec0965f 0x51a5cdc1bd1872 0x312e1838045063e 0x146c0a284f101ed))) (q (q (w 0x246a07bc11f1ba2 0x3a8a278c97f140e 0x13f4022814719c2 0x2cbc6b186630426) (w 0x19f4558828116e2 0x394c6248d450bc6 0x4b44f6873b0a46 0x19f46248c791736)) (w 0x1cec291812d1ca6 0x66393da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11677712430),(19,467996952189899587335354499216),(25,14564253847),(33,954875282531164297),(37,20771215915279992755492794126762762269),(63,846853145309238579751365017670),(74,1582191371073917348503010435743750),(79,11678122127),(80,13577312604388663763017),(86,941344690694856838),(100,1085473625216540847),(108,8117414157133615882380),(123,65289927187904618030137497),(138,118477903405421912725274630),(150,58337422881250920301453337),(167,123615100178952994481725446),(168,309519165923789313519502458912),(180,153824247165813226898073070772647151149090),(181,1049465169229701263),(213,85772108308513),(214,702645114417979425),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124806650757288),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,194621209362531),(249,2089335797133173826439968242941962),(255,3813882065300745560857892824355396323750723615),(256,10847144907794660253702),(257,10847144912192706764806),(259,1040428282691272873),(266,819750800968704134),(267,1035923583082487942),(268,1035927981128999046),(269,1035927981531652230),(272,7627077366491404415415201427030088),(278,12416573609),(279,109962371203209),(293,2170465435547780508135207559380998),(295,2028384577127457100133599765872650),(296,10994736874783114616842),(297,2150183023526277184971203076702218),(299,11678351531),(300,11544125578),(306,212523165492200682788326650029407069528578917757329434),(314,2596448039169924516419952043089942),(316,9150666050926021640286),(372,8855301946026721869968),(382,11289668611578937106450),(383,36272091640008663909163026),(384,11289920815357093109778),(386,12215287987),(387,12081062034),(388,12215279762),(391,1000293334991506301463919132706),(393,819708462857895969),(396,127243722429311588778786836),(417,75264524642091823273533593),(443,614054529363309102598229131288),(456,75263159357832243644145800),(483,70124486732194071539032209),(498,69823878667341090608521391),(507,2434149150677748454006948261855266),(515,14794739153262386675778),(521,74962256289207961657262166),(529,4722888963654916227154),(530,12027664488512367419398),(531,2068998919981883390543564107759622),(532,12027736550504451858438),(545,127243279833567804797796360),(547,9150553435096277516438),(550,127005942538409),(552,16711983320),(555,1049431081818857606),(560,1486230763086635018),(561,1486246156249423882),(570,921139219441970303187357696050),(573,74962293182703809416749256),(579,79172488405073),(590,13577366650333038239821),(608,16107839632),(609,12987016787981905813536),(614,1522263958689046546),(615,1522279351851835410),(617,118211795427475),(626,1116992773347090489),(628,10884029392041627942946),(629,74959156740743291165999135),(630,911193692718559914615343013959),(631,134704604283015),(632,529872492916586999150863966225),(636,41377110006458382326801347128263950383),(647,874060931337305936670510252112),(648,309519165923789295375412879389),(652,972895731307823254),(672,2434136767347830231678982132613144),(673,1121521666105204940),(678,1121521666105114777),(680,1117020815256895700),(682,136354006220952),(683,75264229273503114548084790),(684,8854982152514456715320),(687,9150665986049466630200),(692,123314123386407213708361757),(694,3732416491815380238939521087168526),(716,194620672491619),(717,227),(718,11806479192865622130736),(729,16443408573),(737,127558852591782),(747,13282160193960348811304),(748,13282196222757367775272),(749,891425031574052344718489354278),(759,1080992019110232232),(760,74962293214230104172232872),(761,9150666051479267508390),(779,2271899778577775211286597128749090),(780,13429788193594314162220),(782,16108069036),(783,15906611372),(795,1085495067505197165),(812,13724918087124272185396),(813,13724936101522781667380),(814,96768768688143),(815,65288746528717261354746001),(816,16645005524),(817,41376907083324422583942830681993109535),(838,58657236111901192632604603406260985948),(842,28455207006),(853,14351864145614343323654),(854,13651153631026661179442),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,1508763056686546982),(862,3023169),(863,4722803383716721328160),(864,3547451),(865,27717009502),(867,10469998625),(868,3350799),(869,3547409),(870,614054529363309102048473317400),(872,7626800101776548955743851886813200),(875,3318043),(876,3350811),(877,3416349),(878,1666466566462398514),(879,3383583),(883,29412333819204853868091791330733457439),(884,19261292638),(885,2028399433919380983149711151349784),(886,14647165183078376472610),(887,14794739135668052885538),(888,14499591248083033849922),(889,28992077918),(890,38689205287875036433350678),(891,3186983),(893,12322848430735546228806),(895,3350823),(896,3186987),(899,37363136977816041433670095416128460935327885131810),(900,316932297315451575566866841614),(903,20335034462),(905,3547439),(909,3186995),(912,3350835),(913,3187043),(914,2629943),(915,18136064262251954405949466),(916,16624574905800796888285198),(919,3547447),(924,74961296707188076745490488),(925,38385373338960198138559944849166295071),(927,13872496542762679066649),(928,2596457949339663019897467078934560),(930,80273610948675),(933,3088705),(934,864757652734271518),(936,3547457),(937,3187015),(938,2028448957264014187361744988487686),(939,3219787),(940,14647165200672710262850),(941,3285329),(942,14942313105852063088706),(943,15052993570294320398402),(944,3318091),(947,3318099),(948,3187019),(949,80273610948709),(951,80273610948638),(953,3023183),(955,3481935),(956,3514703),(959,1035908187906162790),(961,3187027),(963,80273610948722),(965,38689205292378633242099729),(966,3449175),(967,3514711),(968,75264524628591469214933137),(969,307039356319737415769300418588),(971,1080944184179867760),(973,828762948898070675),(974,2596448045819348736855267885908000),(975,4505254168113135039341533031778151344304881698),(976,34156139369260889183739936),(977,702641815480746012),(979,1116972981198831736),(982,3449191),(983,3481959),(989,3383659),(990,2973999),(991,3481963),(994,4237315833064222388369022851401518292576829506),(996,80273610948714),(999,3088753),(1000,7969930299079226622057),(1001,103915594293390),(1002,12322934001327489499150),(1004,287236849347309189185243791398),(1005,3449203),(1006,1544798451580682290),(1008,297140974714950986839901093940),(1010,10551929453568162258970),(1012,12986944725439260139551),(1013,26296350451642499535708185),(1014,3579060201952221806617),(1015,4722762847470307696671),(1017,25569525854),(1018,1067459226371465376),(1020,309519165813032273038830600224),(1021,94905289007684416478355482),(1022,4722929496601989464156),(1023,28186771550),(1024,309521584107542002496432750657),(1025,1026919683100868776),(1026,96718788228419618752167965),(1028,9187564043225643098295),(1031,34714767393885933500583382057903757640672481845282),(1032,1247046469598402444111371694857565554346160134192789567779444947017800),(1037,79171347398689),(1051,684627416971264024),(1058,14362787926),(1070,2454431560583041301546289728946210),(1071,75264487744119319828267208),(1087,1035943925054292115),(1088,127006546518185),(1104,132506990280785),(1105,118761685434439),(1107,819735405792378934),(1109,80273610948666),(1111,864771402066083904),(1112,14362869846),(1114,80273610948686),(1116,963869287847886934),(1118,80273610948704),(1120,38690238422652149052342320),(1122,316946806196318507277968867360),(1124,132506722107595),(1126,824250001340702771),(1128,8296213655892576140887563882840074),(1130,123617277192009961460531234),(1132,98967590600828),(1134,86441664338046867269173273),(1137,232749654376493142173167067150),(1139,1040432681274515591),(1140,1121530462130856089),(1141,111225787599529900205940815),(1142,53199119357155448965939336),(1143,2271877479334687806636249575604240),(1144,9187564044322335940742),(1152,117570471175457090184601610),(1197,3164372845278272903564582021726240),(1200,74962255901846712965521439),(1208,279803768576604378913216659487),(1209,14315123807345938333762),(1235,1116991675178483829),(1251,783705507583754289),(1252,8855301942176215605295),(1253,12322934001327489499206),(1254,196819561537603),(1255,196819561537571),(1256,125359158403281),(1257,11142049619144025038865),(1258,1085473625686253728),(1259,1117019159009239136),(1260,1117019161626460249),(1261,4722789856972772868128),(1262,1117024659184681049),(1263,3449209),(1264,1026940026482163865),(1265,3383599),(1266,13872496542763753201752),(1267,2892063),(1268,1026919682631073959),(1269,316949224343213723158590046230),(1270,40047679087539506711039023621712764959),(1271,4722911482202540408888),(1272,4722911475605470642232),(1273,4722803383716452892704),(1274,8855473062466563088465),(1275,1080943081916342302),(1276,38689869460746878073749542),(1277,4722911482203211546680),(1278,100615380738099),(1279,2373289537630070031098943830769682),(1280,24764219486),(1281,3547423),(1282,11142297321521979711530),(1283,309519165923789295375412879377),(1284,96718788444595699400957984),(1285,28723642462),(1286,232746933813729620145547165710),(1287,8855139778499468304443),(1288,101167351095319),(1289,108205613165563492789141574),(1290,8412683683694915035271),(1291,11142315338119512449038),(1292,12886081569),(1293,911162559004888571988586995760),(1294,282280554095039643588122443794),(1295,11437526296992653131814),(1296,16617114724944771795730637837180223498),(1297,14020088512500382261301),(1298,72540862415685063759560736),(1299,16443138194),(1300,118211527385238),(1301,479158783560898493395793410310846504435744),(1302,11179150264627227738126),(1303,10551974489564368805902),(1304,316932297315501120111107112986),(1305,725165861937872960),(1306,247617025508219547944967749660),(1307,1044962122311065775),(1308,559606930624056423382736355374),(1309,1121523864993988761),(1310,2596457946921811380668208729522208),(1311,64684283546847403920375894),(1312,55314591967526261657600136),(1313,3514721),(1314,2892097),(1315,72544035643001148413820942),(1316,1085473625417785504),(1317,3449143),(1318,86745150360733360006496288),(1319,3416379),(1320,2580767),(1321,1572993),(1322,80273610948732),(1323,2028448957264014187371642338213922),(1324,1040432131049119914),(1325,3481903),(1326,316932297315451575566598406158),(1327,2810167),(1328,1292563883072208918),(1329,869291496716894365),(1330,26296202859679909463449626),(1331,113647513248677118723424284),(1332,792729753295634571),(1333,869298093920985248),(1334,1040432131183337622),(1335,1117010367546597430),(1336,3416445),(1337,3514655),(1338,1121530462063755417),(1339,1116998272918749241),(1340,2434136759790973803798492227059736),(1341,72542670471362901456396400),(1342,869293696008290350),(1343,50184158065644464972218990393039249425),(1344,118761685434515),(1345,824241204979908742),(1346,1085473625686343855),(1347,3383631),(1348,2892111),(1349,1121524408642306150),(1350,75264487744119317680513191),(1351,24181431293125797785845777),(1352,2031745),(1353,1425454),(1354,1040432130981970062),(1355,85766269542459),(1356,13208413754460270542886),(1357,11806479192865622065184),(1358,63228831621150),(1359,13208413754460270280734),(1360,63228831621216),(1361,7563885732483294199948),(1362,232747236229651964539936358414),(1363,74962293209726508034556072),(1364,96218408665226),(1365,869295345141883022),(1366,126454307012635),(1367,4722789838828884639758),(1368,16711983288),(1369,3481969),(1370,111838108835827811588161620),(1371,1116994424628682904),(1372,95),(1373,6494024117452704669832),(1374,132502963200105),(1375,1085469226834428073),(1376,65289669010057027776749704),(1377,38690090848697360352739384),(1378,15906472108),(1379,16616688732438838669006218255830958086),(1380,2028404384168011861222355525255174),(1381,113643749955256794804297784),(1382,13208332681418425950255),(1383,136347294523422),(1384,3416435),(1385,11142315338119445266446),(1386,977373487780929670),(1387,106389641527148872540094481),(1388,132506722107501),(1389,1116998270905163831),(1390,72844901903755158689751196),(1391,1085473625417785500),(1392,136351119769643),(1393,3121467),(1394,11585073225236054728730),(1395,3416427),(1396,1085473625686335657),(1397,58336906516558436010918024),(1398,13355960682153647882282),(1399,38689574254271261716135983),(1400,114852565094406983399596124),(1401,8121131086),(1402,132506654875817),(1403,91282385702865980080119822),(1404,114852675792884724251983932),(1405,819738700904062999),(1406,13577366650333239574576),(1407,7084252354570109820987),(1408,8321884203),(1409,1026942225639637192),(1410,13355924648406880313355),(1411,15906463915),(1412,100615380688935),(1413,1121523865061097589),(1414,864754357286756416),(1415,1035933475129811008),(1416,1121523865060548665),(1417,136903694680169),(1418,75264635363109006095352008),(1419,1121515066820534441),(1420,8486326530506415587462),(1421,279807093454717274161278091281),(1422,106115020226720),(1423,58337054090517623562469515),(1424,74960522106096258303393944),(1425,136904768684244),(1426,7261870236196289693586831184281622),(1427,118761685573767),(1428,119311374540934),(1429,4868224015280552564598209841397792),(1430,10551929440923711389721),(1432,4612231017210527285304),(1433,4722803383716721393696),(1434,14020088512500852293692),(1435,232759023588511171590498803726),(1436,247614002861602096447494873094),(1437,13356005721448725102666),(1438,109412682498185),(1439,1121528813870252208),(1440,869298094524833945),(1441,123616834470152191827386402),(1442,123616539322239865447612450),(1443,38690090763108074094198816),(1444,86441664356061815668711446),(1445,13577312604388730871887),(1446,61057026490673648194666635),(1447,1085494518957400233),(1448,871548477747684348346489184288),(1449,869295894494970001),(1450,1035925232752582790),(1451,108206830817305543899406434),(1452,27918336094),(1453,38690238350587407785787421),(1454,55616491349509745386070151),(1455,15200693646216236204092),(1456,4722789853673566847002),(1457,1035946675981140168),(1458,4722789852024635015190),(1459,38690090763120168722120729),(1460,118761685926023),(1461,534855084556336815274632355976),(1462,1950088878576943126),(1463,1121523865061171369),(1465,911162558709718153209076785199),(1466,8486331036855090659496),(1467,1630361895557636173),(1468,13208413754460270772294),(1469,13208413748962376736809),(1470,1044962122311065769),(1471,1044962122311319752),(1472,1121530463808970968),(1473,1080992019110232231),(1474,614091105974070521880817033386),(1475,299616552193190518950048956448),(1476,1085497266327126161),(1477,7302553858654636807934968194465862),(1478,127008761258150),(1479,10551929453568162258958),(1480,9187514494833447813320),(1481,52174511276858908223245567086349860904),(1482,11437373169657520209951),(1483,4722789854223926706202),(1484,100949475365906288218857546),(1486,1121528814205984976),(1487,1612380482799722594),(1488,10551893412126692425745),(1489,96718234826095207838384153),(1490,1121530462130938039),(1491,86745039725285669549088794),(1492,1040450275608019079),(1493,145657470096019569166547312004427082432546),(1494,828762948696940713),(1495,4722789838828884672534),(1496,15975456864322930016288),(1497,614073270333130938950187483166),(1498,118761685827607),(1499,2596388618048186500197491214073878),(1500,792729753094414482),(1501,2434166482744992868098160277864488),(1502,2271889873848535090615370251567138),(1503,2535581007851665260734022372622370),(1504,72542670448848202592682128),(1505,106115221422141),(1506,4612194984016132948048),(1507,1121502422705299616),(1508,9187564043226314358984),(1509,940909693458982192140555878460),(1510,136903694131257),(1511,2596448044912654372142095438118944),(1512,869298094457725081),(1513,118211594076231),(1514,118211594018951),(1515,14462706768234112671750),(1516,6775131975356348764950071230414920),(1517,9187564043226448634072),(1518,508960090381549647),(1519,7708226811946787237148528652976173),(1520,15200693613226860347424),(1521,70427898814747242860322966),(1522,2515296122368525333366585419956258),(1523,4612109392530448449568),(1524,11806353092076122865689),(1525,8412584596254762442891),(1526,940873120095347681622732800057),(1527,1085494518957662409),(1528,132505110683753),(1529,1085473625686147217),(1530,2028404386284037923464322595741730),(1531,1121523315976626377),(1532,1085495067505336465),(1533,1040450275608289415),(1534,972895730301067417),(1535,67963555842068352477073370509482319890),(1536,63144374267366975972841018894749884426),(1537,66498041368780108440174737),(1538,1085473625417687185),(1539,827043686533885356516693344326),(1540,38689094607384752834158606),(1541,34714232180086052712446159812967899255549509206050),(1542,111225898334040836526579789),(1543,132506654998729),(1544,38689094571355955815202833),(1545,1666447872617250931),(1546,7139886074005461652203005257957406),(1547,125359158263965),(1548,2150183021712667094620374800023562),(1549,454634856505791655805331191643960242651202),(1550,13651113095329265180691),(1551,136354006221005),(1552,1121502422705299632),(1553,58337349238422802915295372),(1554,309517654397566396361548759069),(1555,8560329705972183711912),(1556,100616455241874),(1557,1121523315238314134),(1558,4549806655356813774617112810692846104363941898),(1559,11806749443478283223072),(1560,12618090908207934595091),(1561,1085492868750647441),(1562,2535581006945450578930107907694606),(1563,1044962122311344342),(1564,1121502421899804825),(1565,1072111691360620170398830813226),(1566,136905372664009),(1567,1121502422705111193),(1568,1121523865061171353),(1569,96718788498638895130804256),(1570,4722789854223926640666),(1571,72846340947973834312122568),(1572,4868256205348351551415632645054488),(1573,35893212823729498988730417878840508550),(1574,810742502202212376),(1575,1121523865128206516),(1576,1121523863249158325),(1577,2535600817311215543840439949131810),(1578,972895730300936330),(1579,819740900598718518),(1580,114852675792881974466011165),(1581,131947905556510),(1582,2535600816102142132265419658395682),(1583,100059182391311),(1584,684613671464960032),(1585,123615100291544634567647238),(1586,11806479223652350337056),(1587,114859759342597481028821024),(1588,117269494144196338226946082),(1589,96718788228419618550841369),(1590,122105197422654854925770786),(1591,100059182276633),(1592,792729752825897095),(1593,118210788769939),(1594,1085463729074946190),(1595,1044962122311000233),(1596,75262753542986066038071449),(1597,106114483200145),(1598,869295895300276381),(1599,235301998436383),(1600,7121294492848293650486),(1601,1049465169229701254),(1602,1080963972637270070),(1603,869296444452053046),(1604,85771571437601),(1605,477896845173195353846318374943),(1606,1012672735531866483567863734306),(1607,1896072624640639014),(1608,13651113095330338922551),(1609,9150670557827942441133),(1610,13355951674954057777226),(1611,98416425255046),(1612,114852675792886373519163437),(1613,1035946125889290374),(1614,1035946121862733958),(1615,16616688737389691836617105506075492358),(1616,990907380433895562),(1617,1040432681274695830),(1618,788210208669253766),(1619,8523413684433464967302),(1620,52780517941291),(1621,6442836011),(1622,32340979549720044529565710),(1623,8523422700980582056135),(1624,8486326528305781686406),(1625,13651113095330943262802),(1626,445711915456691504215961092143),(1627,1080943079298834479),(1628,15369437304),(1629,1878064824006098994),(1630,4722789847626051567654),(1631,11437499272096421175334),(1632,29922832695026112912244742),(1633,128107534688406),(1634,13060772240176380764199),(1635,11142189231282564939793),(1636,8486326528305781686415),(1637,118207567044679),(1638,127008760782983),(1639,113643749973274493660758072),(1640,1080926589241925649),(1641,1878064273109434418),(1642,1035927976296177703),(1643,1121528813870399654),(1644,3914960670753784472290296255463471),(1645,11585118260682304167978),(1646,114852675792886373922201660),(1647,13651113095330943262770),(1648,9664061455),(1649,111225898279992691517685777),(1650,38689094571364202219560982),(1651,12617969311018801094687),(1652,14020088508102268911676),(1653,10469621787),(1654,131951865233435),(1655,871548477895258300936769241117),(1656,13577366650333306880080),(1657,4612109392530448465962),(1658,3579091724402713559069),(1659,105557411618831),(1660,797233348962942992),(1661,98967590600818),(1662,69521647212432485109850214),(1663,68915892971992665942253714),(1664,98967590600762),(1665,8412526042313250930856),(1666,98967590600734),(1667,864790096045736000),(1668,132506721845420),(1669,1040455773099180166),(1670,8486466149785069477952),(1671,111225898316026438285582384),(1672,127008760971335),(1673,65289410570967669760229511),(1674,131951059804241),(1675,9150287705671201398812),(1676,9150634525731381903510),(1677,968374537145409671),(1678,569488992394374353920775962668),(1679,68727597867114),(1680,2596457950851410630761258081255503),(1681,819711762869313590),(1682,8486321992267675230262),(1683,1121502421899878560),(1684,68727060930590),(1685,7969961829223346929810),(1686,1040455770549117063),(1687,788210208870621214),(1688,1040432681274704047),(1689,9187577558973266985127),(1690,75264487744119317680521383),(1691,14295900304),(1692,1085466478122246174),(1693,65289410570967669760229521),(1694,1121528814205984944),(1695,11585037196439035723823),(1696,13355929156955920621615),(1697,15053101674829869383732),(1698,1121523865061171383),(1699,136349643120727),(1700,136353804386393),(1701,684613670324084766),(1702,869295345208991904),(1703,14161445043),(1704,16443400371),(1705,6789212565475876470904),(1706,1103483076057931942),(1707,6936696433976766726283),(1708,64986515114354246910296094),(1709,1049465171511795922),(1710,83569997979735),(1711,83570534850647),(1712,96768768655499),(1713,101167352152230),(1714,824241750708305944),(1715,869298643206905886),(1716,1085473625149415454),(1717,1121502422503882782),(1718,128104850071694),(1719,136905372336297),(1720,2596403474235204747070761100115990),(1721,6936696433976766767243),(1722,4464634545523806421080),(1723,68916151262428048192077964),(1724,819734303528853558),(1725,8892199938323725557814),(1726,7121262966551994310710),(1727,100059182276625),(1728,65288783476248604570755208),(1729,567622228614437842636289078378078121730074),(1730,119311374590104),(1731,824254949143756935),(1732,9187564045974489211056),(1733,13208386729564038815782),(1734,5030631840077190439145120658219039),(1735,79173159493713),(1736,702640713217220636),(1737,130303940485286),(1738,869298094457921712),(1739,56630687883294),(1740,108202698242195238399959087),(1741,58337460008969684288536732),(1742,8486313020257289437351),(1743,16175112368),(1744,126452159406151),(1745,72846340889417690891075728),(1746,5801299032134611934655983984574495),(1747,792729752825888902),(1748,101167351849095),(1749,55617340003333672558264463),(1751,75264635363083714307678375),(1752,4624867290104531573915252033724550),(1753,75264635363083714307678358),(1754,792729752087707787),(1755,963826951549214791),(1757,106114684551225),(1758,1117019159747502185),(1759,15571148998),(1760,79172421288017),(1761,9187523484988258820246),(1762,1117019159076413545),(1763,8412584591307564245134),(1764,1116991675178483832),(1765,7121276479000144109688),(1767,1085473625417834557),(1768,968375087236792473),(1770,8412526040113757872262),(1771,16443400372),(1772,131949516464240),(1773,2028392006581302911773276692037642),(1774,819684821075894287),(1775,9150404784419448447030),(1776,931005871798895127404382863416),(1777,1012654900665982928595003260938),(1778,3813555389741971526666017119122403945823158278),(1779,1085463728873414798),(1780,1121523863517585497),(1781,896317493198766215),(1782,13023964328121953026096),(1783,18777373889419200718953653516160606242),(1784,8412710711340798935190),(1785,1080943078694838302),(1786,62127843033105),(1787,968375087236792467),(1788,1040432681274720431),(1789,4612231017210527318076),(1790,563016481593065532),(1791,9187523489936128270516),(1792,136904768422068),(1793,1121523313761747113),(1794,4192710258614144095408718211193115768867061794),(1795,11437499272096421175318),(1796,98967590600810),(1797,1026919682631098536),(1798,98967590600782),(1799,1035927975088218151),(1800,828762948898177171),(1801,75264524642109965081100456),(1802,15975362285431414972430),(1803,8892357580805304287377),(1804,8892141388229699272872),(1805,963870386016215063),(1806,100059182391339),(1807,118761685925911),(1808,4464548966684787605536),(1809,98967590600800),(1810,4464548966684519170080),(1811,792729753228730503),(1812,79167052046361),(1814,1035926881885814886),(1816,96768768704678),(1817,38689574254270711222099982),(1819,233104854622302),(1820,3367548648892260790728930442054176270729756678),(1821,869298093987987513),(1822,86441664356074460052430873),(1823,52780920479773),(1824,52779712503823),(1825,6442835983),(1826,86441738300672343869218842),(1827,96718788444595699669393440),(1828,11142265792476230238239),(1829,11437247068317056942099),(1830,6825858310556631916575),(1831,14905496164052754554914),(1832,1121502422369714342),(1833,1121523315305357481),(1835,1121502422705283232),(1836,109412398870107956040917039),(1837,869298093920878737),(1838,869298093786661009),(1839,100949106390486919353589774),(1840,37783101309054662545375249),(1842,3383424),(1843,15975425339125202829350),(1844,963823652343128097),(1845,122408351372412926619615298),(1846,11806461196059701379097),(1847,940873120095325166373375016993),(1848,562985691509030944),(1849,170161290163813531935665755039884986646562),(1850,1040455771153162409),(1851,123315045737123898500644930),(1852,67964488917103644906019612288522453026),(1853,222109000056931),(1854,13429788193594314154028),(1855,411078048925814595148352666896638757109794),(1856,10847144907794660253719),(1857,74962256293718159898493070),(1858,123617129618052973334986786),(1859,67299874919211186969567708760530026562),(1860,1360184397399408654),(1861,56825417187140972093513867),(1862,20771641895413477735140884063891873826),(1863,4125806661722910743014263376384913609589063714),(1864,1040455773099180175),(1865,1914089222441812010),(1866,963823652342865937),(1868,2069018727022511956627962493747206),(1869,20771641885508748052392930660361502754),(1870,95792390634990914903112421942270322714667050294591520),(1871,117570471193471488694116358),(1872,1121530463808970936),(1874,127008760971369),(1876,9187564043776405405867),(1877,4612194984015730294826),(1878,1085494517279621265),(1879,202868284858462),(1880,562985691509047338),(1881,487304456093550977346198510397108112375842),(1882,66497856761726133561598092),(1883,7896075762190894997590),(1884,549957784193497929607120731413282958934050),(1885,122406174417886809864421391),(1886,106115020071065),(1887,20771215915288153484462606280588328994),(1889,7896075754493575372886),(1890,64682143544355127275266065),(1891,11142099159290017587238),(1892,9187564043776405471408),(1893,37783101250491923128770592),(1894,963870386016665623),(1895,11437526291494759424041),(1896,16616688732437931716369072554770653190),(1897,6288294709540321106910483858055195),(1898,1427417850506677007530128195947216313386287135),(1899,1292559484488859662),(1900,436884902009831455),(1901,15053101672080754704428),(1902,170157800778040553344717729201773397532706),(1903,127007955665030),(1904,1121523314298642585),(1905,1010267275345448851108805279782),(1906,487304290122605574901487157182466651111458),(1907,103916131229862),(1909,16616688747293212372292601788047179791),(1910,828762948831142057),(1912,963876433666646102),(1913,616566985941803192001534238888),(1914,85770028097564),(1915,9150404801458388541468),(1917,1116958680366063631),(1918,66497856833793073716871316),(1919,106394622251642011513487392),(1920,163425615864559321056148537350),(1921,1540282755446235158),(1922,51680335159311),(1923,96718788228417968478093329),(1924,108202661326189092844003375),(1925,960671696029278924051612762146),(1926,1602473784304346536324238242103311),(1927,1121528813870096557),(1928,58034859384952284955017238),(1929,9187527987483609186358),(1930,58491062446367912084334588903823769617),(1931,38689094571355955815170065),(1932,131950053400672),(1934,86441664446142054620454934),(1935,708130115438087740064599891993),(1936,4169387534761486311456),(1937,16617053857906804222867422093791944710),(1938,4722875446808451612720),(1939,38689426680315922522431502),(1940,132502963167313),(1941,828762946549137542),(1942,864753254150823951),(1944,38689574254271261716111386),(1945,1693423836756484184),(1946,1121528813870317752),(1947,53198971783200660266270860),(1948,6493974569610130817105),(1949,4381530368342877992106098368331910),(1950,20771215915288153484462613428554760226),(1951,702630268997738589),(1952,7859033637662647066764),(1953,55617266144289887205113992),(1954,1049439880529477801),(1955,86322065752142),(1956,170157800778040553344717702170278820536326),(1957,2434178864865653283477311055216692),(1958,36574175430877293685628960),(1959,114852675792881972318511157),(1960,38689869402176441069002778),(1962,113643491624268673533354039),(1963,13208332681419566997542),(1964,122406174399872410482499590),(1965,131949784834126),(1966,1116992768381034553),(1967,8412526040113757782044),(1968,38689205319404632274444320),(1969,1080962878159519856),(1970,594245071879327059109264850984),(1971,132506721951920),(1972,544751652698588818922605330580),(1973,156546505898354161178027518096747805097990),(1974,7084252339176946802719),(1975,1085495066230128813),(1976,1026919682966642856),(1977,702614872076328991),(1978,108203104088588605979025455),(1979,86441664356061815668711438),(1980,38690090862204860699959352),(1984,869298093987930257),(1986,1414266632906145839),(1987,16107184225),(1989,131948911910955),(1990,356564514415498574931662602287),(1992,1080963428250927248),(1993,1085473625417654417),(1995,3892699151),(1996,13577312603837364043806),(1997,68175022907407),(1998,72539497140423885949485070),(1999,1080943080641011759),(2000,708160039082574618359302152209),(2001,86441775194167088290963478),(2002,702614320642777105),(2006,7121271967153038532638),(2008,864774697848676383),(2009,83569393803297),(2010,702645111263338527),(2011,1116976276981882958),(2012,1116976276981882938),(2015,810742502202146832),(2016,1116976278793887833),(2017,1116978477548707933),(2018,85768417288270),(2019,869295894763380881),(2020,1080949679992873053),(2021,7121253957702868148336),(2022,1121502421430018193),(2023,869295894494904465),(2024,7140022271286031101436025530712096),(2026,83572548182049),(2027,1085473625350676640),(2029,103916198355110),(2030,7121294487350735511666),(2034,47152829754817613102571542),(2036,8486470663287348846742),(2037,38689795628729638756933664),(2041,1085495066498629805),(2043,1117012018358452376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387161,get4 s2387161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21444278a07100d 0x25e2597c83d10ae 0x13c64bb881d09e2 0x24aa5b8cfcf1891) (w 0x246a5cdc9c51b1a 0x25e4434897f0a22 0x3dc5cd852b12ee 0x10ac0748c4a8a23)) (q (w 0x37445fd851f0a36 0x2cbc29584f1023e 0x13c6226852312c2 0x6f4288844d19b1) (w 0x27b433184f116e2 0x13c6096873b0a46 0x6e463c82371871 0x198e1e88c208a23))) (q (q (w 0x144675e85111bfd 0x1cee5588d351ac5 0x172425982b50c5d 0xd40748cb092c3) (w 0x374428f851b06a2 0x2047bb49ed823e 0x14ac495882d10f2 0x3e8a597cc891b4a)) (q (w 0x3ed4418804b1422 0x2dc642088351092 0x13aa5cdc5c91e49 0x366a624c879033a) (w 0x312e0f181e105be 0x31e65ba8d9d1ac5 0x20c45b88153174d 0x29fc602880696e3)))) (q (q (q (w 0x3aac539871310a2 0x214c2cb8a0b0de6 0x213c426824916e2 0x13c4096883d10ae) (w 0x26a4503882494ff 0x281e4d589231362 0x209c41486071a1d 0x1f2c0408b71905e)) (q (w 0x351427586c3155e 0xd2c07c813505d6 0x8dc1158a0706a2 0xfc41f782a505c2) (w 0x13ae0f181e107a2 0x148c29589ed1de1 0x26cc6ec8cde940f 0x181c68f4ba79376))) (q (q (w 0x33763258cdc99bf 0x26ac4d889ad1352 0x358c11583f49a3f 0x29fc0dc8cd903c6) (w 0xb9c27c835099b3 0x19ec6ca83f1026a 0xc840f3831d174a 0xa042758b7518f2)) (q (w 0x33646448a7f09e2 0x148c4f68b2e85cf 0x31e418e8d950dce 0x282c53984eb16ea) (w 0x13c41408c8905ce 0xfc2173ccd914fe 0x312c5ba8c79063a 0x29fc66c82e7037a))))) (q (q (q (q (w 0x2d02173c4f10502 0xb9c09688331ace 0x33a444b44eb889a 0xd0c44c86c30fe2) (w 0x22721a1c89f077e 0x15bc1df83431bf6 0x20cc44d84eb10b2 0xb9c442889f025a)) (q (w 0x3af46b483f48687 0x281c40544eb8372 0x13ac44c89611aea 0xa04288889d159e) (w 0x1b0c3e5812d1066 0xb9c1a188951136 0x3e4c62585ee89d7 0x153c2c781951912))) (q (q (w 0x19245d2867b0a46 0xefc6fd8691113a 0x1fc427588590ade 0xd0c44d86c30f32) (w 0xb9c4198885113e 0x7bc22342e7825a 0x92438980f90522 0x213c3798739155e)) (q (w 0xfcc40381950102 0x20cc1aa82db18f6 0xdec62683cd107a 0x215c429864b0702) (w 0xe14096838310aa 0x1e7c5df434385ce 0x192c6fd868f1cd6 0x2d6456886c30fe2)))) (q (q (q (w 0x7645df8e86888f 0x288c303844689d7 0x17242ea84eb0772 0x14e43f387f10ce2) (w 0x214459886c30a66 0xd54429864b0686 0x215442088351092 0xdec626825b070a)) (q (w 0xe0c41e88570702 0x3cc21a1c12d05ce 0x54c4278447877e 0x20f442b83431062) (w 0x4b417383831066 0xb9e7e48b32825b 0x3bfa1a1c6070ff9 0x6f45a944eb9f86))) (q (q (w 0x13e6516828c89e3 0x3f22288c86f1ebd 0x2ccc4f986d10966 0x25fa2a7c6c30fce) (w 0x20744bc88691d8a 0x153e332854f0a56 0x3642373c1e115b9 0x2ccc4f98d8f0ade)) (q (w 0x214429689788e73 0x27b66ae89768f3f 0x281e41e852d1235 0xfca516c64b1ae9) (w 0x275253fc2db1ede 0x8c05649d5879a 0x272614089c8815b 0x2bea56ec1c91c9d)))))) (q (q (q (q (q (w 0xb7c7e54afb8662 0x312e77888b0965f 0x397a4c9c99319f9 0x15fc7d14c798b02) (w 0x33f61bf8dc299b3 0x28226a2c1e31c05 0x1a646064a098d4e 0x2d462be8b50981b)) (q (w 0x343a6aec5eb1de5 0x1a7c4b04d0f8d3e 0x2a9e6cf8aa692c3 0x93a1fbc5a307ed) (w 0x72c6ed424f8396 0x160e2c18b369b1b 0x9a30bc5a50c2d 0x7345fa40278646))) (q (q (w 0x16062c08f1e966f 0x2eda5f2c5a517c9 0x674025457f8afe 0x2b1e0e68ac68097) (w 0x33923c8c1e90f21 0x15ec78a4bb78b0a 0x2fd61c28dfe8af7 0x2a32672cab11a69)) (q (w 0x16146084a8d9562 0x302e3538c0a8b0b 0x2dca5a8c6a116a1 0x1a8c5a34b738d4e) (w 0x230634c88c0968f 0x30b23c8c2dd0f21 0x1294249457d8afa 0x26f45d389aa9823)))) (q (q (q (w 0x1b4625986d0974f 0x18ac2598607104d 0x9c47054c2d8c5e 0x353616f8d4c9a6b) (w 0x34640f183811e89 0xd346a78fe89a33 0x364630389869a9f 0x15c43378c5d0d1d)) (q (w 0x37ec1b689df14e2 0xefc59887ff16b2 0x132c213436d8c96 0x1424285808d010e) (w 0x4042c085d30322 0x351c4238d750cde 0x1f9c45d898d1296 0x1e343798a030d86))) (q (q (w 0xbc442e44278ffe 0x190c306860f098e 0x192c2cb8d410846 0x1ffc3ed86950f7e) (w 0x211c519886a9b37 0x2252519c10102a6 0x28cc0c74d9d9b2e 0x282c5398195155e)) (q (w 0x207c0408a33923a 0x25726d2c12d07a6 0x36940de88470b02 0x6544478a0b14e6) (w 0x2d226d2c12d12de 0x1ddc63c4dad8202 0x3e2c15a88269b73 0x28046874dc38492))))) (q (q (q (q (w 0x11345e04a018c0e 0x22e429889ee9783 0x22e662689a71b92 0x37364f88b311b79) (w 0x374e1aa83811171 0x376e1e583cd1b91 0x37fe44c819710e9 0x1134701c3cb1c45)) (q (w 0x26147148c7b07e2 0x35d4213886b06aa 0x211c325836d1662 0x223c4c4891d1a92) (w 0x263445d896f131e 0xdb66d2812d1296 0x262a213c1971691 0x291a1b6c12d06da))) (q (q (w 0xa0440f8bc10102 0x19c410f8e48948f 0x21ac2b88e0518ba 0x3534711830b0796) (w 0x192c59a868f148e 0x25bc4c7888f1312 0x1f9c096894b1176 0x1a5452d86c30fe2)) (q (w 0xfd413982a5075a 0x36941b6838307e2 0x4b44c5812d131a 0x291e1e583ec86db) (w 0x109c1398e0310d5 0xd5453983f107ea 0x247459881011416 0x263c4478d49108e)))) (q (q (q (w 0x3f5c4c6896f1316 0x2f061b68da5025a 0x3e453981991691 0xf2c0138a0b10d6) (w 0x223c40f8e23123a 0xfd41398f931fae 0x2f04702c38307e2 0xdb61b68da5025a)) (q (w 0x24743798ca91875 0xfd415283ad025a 0x36941b68bc7070a 0xcac6ae867a86db) (w 0x261a5e0c385063a 0x181c6874c3b9f1a 0x36962538c789953 0x2a4a4a4cf031291))) (q (q (w 0xe041b681e31dda 0x343c3e789e49c57 0x15ec2598dec8f9f 0x27144de89b7105a) (w 0x1f3a2bdc98d12fa 0x261c4c286070c96 0x28944c7898b1312 0xb4c15281951a92)) (q (w 0x26143e58ca88f9f 0x1b0c4c78989130e 0x6543e78b410a9e 0x2a4c1f782d3054a) (w 0x6e46a347cf86da 0x15ec3038fc31636 0x27144de89b7105a 0xb4c3e7898d12fa))))))) (q (q (q (q (q (q (w 0x2a4c0ca83ef054a 0x1f9c368457b86da 0x65436189f30ab2 0x28aa2accd4906aa) (w 0x15640dd86c30f32 0xe0c6a48355032a 0x263c598898a8ab3 0x35241aa85590f9f)) (q (w 0x6ec36845598706 0x2ccc4f987e71f86 0x15644c689bd0d86 0x6542bd83831a92) (w 0x15ee10785f28ab3 0x2a4c715859b0ab2 0x28b44c2455986da 0x1b464c7898b1312))) (q (q (w 0x289648d852b1239 0x28ae4f88dcd1b89 0x347a596c1531659 0x262a6a3c9b1077e) (w 0x2cb4496495b92b6 0x256c3258acf10ae 0x26224adca671aea 0x3524209895b05ce)) (q (w 0x347c5058a730fce 0x19c2173c6c30fe2 0x181c2b88d75101e 0x261c4eb8dfb0c96) (w 0x263c4c5898910d6 0x153c4c0894b1176 0x1fc468f82e7037a 0x65436187cb0fce)))) (q (q (q (w 0x35245958e2285cf 0xb9c0dc83cb079a 0x1a4a173c3ad032a 0x27144c68fc30fe6) (w 0x26f44db86071bb6 0xb9e1d682e7138a 0x1b0c3cc84eb1379 0x13ae1078fda8827)) (q (w 0x38ac1b68a9305ce 0x2a4a173c55907ce 0x1f3a2acc383150a 0x171c31d849913e6) (w 0x302444e47cf93e2 0x1e43e7897d10aa 0x367c6818271053e 0xb541aa837b154e))) (q (q (w 0x2ba40ca8015150a 0xdb417385591a92 0xa842cd8e908ab3 0x156400a820f05aa) (w 0x2a9a2acc2e706da 0x3f0c51e45f18be2 0x1a3a3e7c98d138a 0x1b0c5ad87f11dea)) (q (w 0x21ac3f5891c92b7 0x256c4b78847111e 0x1fae302829f047e 0x256c4b78a33111d) (w 0x18140ca87eb00f2 0x54c6d087ec8fd7 0x21ec44f8857125a 0x1f3c3f5898f12fe))))) (q (q (q (q (w 0x6541e98aa70c0a 0xdb400a83e9075a 0x15641f38adf1a92 0x36ac55547cf85ce) (w 0xf2c1e68d03040a 0xfa46cf87cf0376 0xf9c1b6801509d6 0x17c23e7c2e70ab2)) (q (w 0x1fae56f8aa704f6 0x5427587cf0372 0xdb42ac83e707d2 0xdec45c42e785ce) (w 0x13ae16382cd06aa 0x156636881ad0a9d 0x15644c681ad0825 0xfc20d6cd4905a6))) (q (q (w 0x16a40eb83e506f6 0xf9616382cd0af6 0x21ac48e8a731691 0x153e2a78a0b111e) (w 0x322440f8fa5111d 0x26322a7c54f0ab3 0x3e42ac854f0826 0xe0c1f883d1004e)) (q (w 0xb4c16383e5035a 0x26dc7e18af8804f 0x1fc4515898d138a 0x35241d686c30abe) (w 0xd541c1826d14b2 0x2c741f983f507a2 0x35d44c94027804e 0xf2c7b18dc9134e)))) (q (q (q (w 0x9c6a484eb07e2 0x6b61f282c7059a 0x269c4c9852b1ae9 0x3af453d8e231b92) (w 0xf940d68bd11d86 0x6b601382cd058e 0xfd41e683831ba5 0x9c0d68b1d07e6)) (q (w 0x9e173836d1526 0x38620d6ca2b0abd 0x3f5c00a82d5163a 0x9ec1368b8487cb) (w 0x7a416d83f3002a 0xdb4173802707ca 0x27d40dd8870804f 0x2272173c9f316b6))) (q (q (w 0x215449588791b5a 0x2d6c431436d92fa 0x2612209c92d123a 0xb9e0ca89b105ce) (w 0x13ae4c7852b12fd 0x21422a7c3cd14d5 0x1fac54246d19bfe 0x8c471847cf85aa)) (q (w 0x261a118cd090be2 0x26144c6898f1402 0xd2a3f5c12d1312 0x1fac00a47ed973e) (w 0x261a45cc2a50fd7 0x262c4c4898f19ba 0x1b0c3f8812d12b7 0x4b41f783ad131a)))))) (q (q (q (q (q (w 0x28060cb886a93eb 0x263c32589d713f5 0x27ee4c58989131a 0x264c7048ca91ec5) (w 0x2252515c2cd054a 0x28aa519c899153e 0x105c5da4a2b858e 0x22e44fa8014947b)) (q (w 0x3d8c7578a2a9173 0xb1c166828114fa 0xb9e4ec82e693eb 0x17246878c2d1b21) (w 0xb9e36187cb05ce 0x28ae4918d4710e1 0x12c400c864d1671 0x190c5bc85b70c12))) (q (q (w 0x343c671862f155e 0x36f444f882f0b2e 0x270c4d289b91362 0x1f2c27f80f905ce) (w 0x6543ff87ad0d86 0x12c65ac8ad1174e 0x26e44d88dbd1b15 0x7bc173c2e71386)) (q (w 0xc0c5d384b11852 0xb4c152802705d6 0x1eb45ac8ad113ea 0x1d942124a598ffe) (w 0x1f463185b70876 0x249c2cb89f91e2e 0x254c4d989ab1052 0x2abc3ff87ad1376)))) (q (q (q (w 0x7341738425975e 0x3e425881ef1466 0x65452c834d0696 0x1eb445c82d309fe) (w 0xb9e01382a50ffe 0x17246878ce31eb5 0x232c36884248963 0x270c2cb89b8884b)) (q (w 0x12c62e484b10b6e 0x2dc407c8a33084a 0x3b9c68f834d03de 0xfc41d6831d0796) (w 0x1f2c3f887ad05ce 0x13fc4fa86c30ffe 0x9c45c82d3054a 0x20b4730896a85cf))) (q (q (w 0xb9c4e289bd136e 0xb9e45c82a505a6 0xd1c0748bd30b71 0xc746b1830703de) (w 0x2d241e68872884b 0x2ce2368c9251c12 0x11c424684370caa 0x181c6748bc50d1e)) (q (w 0xf2c43947658036 0x1d9449286d11692 0x16dc2dc8aaf0b42 0x3e40f782051466) (w 0x1724212834d0696 0x1fc43798a0309fe 0xeb43ff87ad0d86 0x137c0f78eb28da3))))) (q (q (q (q (w 0xbac17884230696 0x1a3c306860f0b2e 0x26cc5d389271bf6 0x26ec46589531bb2) (w 0x2b443d68d1f0da2 0x1b0c5ac87ff0fe2 0x10943f646d1875a 0x36f42cb87ff0f5a)) (q (w 0x270c4df89b91362 0x17342e58a56884b 0x9147ed81ef0b6e 0x17fc329865116ee) (w 0x1ebc3df868f0d26 0x38dc30385970fe2 0x26bc49589b70d86 0x234c4ab89a1137a))) (q (q (w 0xeb421286d11382 0x22e41fa83ef032a 0x12c45b84425804e 0x2b443d68a2b174e) (w 0x2d643ff87cb0fe2 0xa944fa8ebd0d86 0x7bc6e882eb05a6 0x22e4173811f06a2)) (q (w 0x2632258c027084a 0x372444e8ebd1892 0xb9c6e882eb0962 0x22e421282cd058e) (w 0x27d43f542e7804e 0x109617382a506f6 0xb9c2128dcb04f1 0x214c29e89fa84f3)))) (q (q (q (w 0x1f9c33881ad0c96 0x3f044fd44258d86 0x6b41c185c9084a 0x27644ee82e706aa) (w 0xb9c1c18355035a 0x139c3298a56884b 0xefc62c868f16ee 0x1e0c3298ab48963)) (q (w 0x2ddc735897303b2 0x2b5c25985350d7e 0xfcc4168195131a 0x12c443c83cd18f6) (w 0x255c46985cd0b96 0x96c2cb86071342 0x1efc36187f10f32 0x12c65ac8ad11c6e))) (q (q (w 0x2f142da848b12d5 0x1ebc3df85fd0962 0x372471b86070b2e 0x26bc42a892b136e) (w 0x10944e089c5137a 0xdec1c1838104f2 0x9e601384ff05ce 0x263a173cd1710d5)) (q (w 0x4b44c644259f82 0x1b46096898e8963 0x19c43178e8d0c51 0x1d962e489cd139e) (w 0xfba3f5c1e31dd9 0x203a3f6c3cd058e 0x1b4447b48b9977e 0xefc3f9895a8da3)))))))) (q (q (q (q (q (q (q (w 0x4b44c7886b123a 0x166c2bd47f3802a 0x9e444087f311ef 0x256e0a983a68fe7) (w 0x271c73049f5877e 0x261c4ae8989103e 0x175435a8eb893f7 0x19c412382410746)) (q (w 0x3ec50b828d031e 0x1f9c568835501fa 0x15b455787131406 0x192c37986c316b2) (w 0x207c4e380811316 0x252c45d8989108e 0x24744c7888f1302 0x16c40ca81bb0372))) (q (q (w 0x5409687f304f2 0x5409689fa8adb 0x20bc15a8e3293f7 0x26244fd89b9125a) (w 0x27ee00a812d19c2 0xfd41e58cb51fb5 0xdec7114a2b87e2 0x15b4440812d1456)) (q (w 0x27ec63d801504f2 0x30ec48e456d8fe6 0xe041668d308fe7 0x9e447bc8f713f7) (w 0x12c447a456d8ada 0x9e447b856d0963 0x3e4720819084f3 0x14dc42e456d869a)))) (q (q (q (w 0xe0c5988671108e 0xbac178856d06aa 0x183c321860308de 0x192c2cb82491a82) (w 0x252c45d898b130e 0x24743688985111e 0x29cc36187e7025a 0x2d645688ae71416)) (q (w 0x391229bc195002a 0x15b648e8153032e 0x388c47ac37b18f9 0x15b443588f793aa) (w 0x282c7028a73108e 0x9e47eb812d111e 0x12c625880150a6e 0x54c48e8cab1889))) (q (q (w 0x1b44447886b077e 0x14de00a812d123a 0x24b443d8f77113d 0x1bf415682028adb) (w 0x32ac35a828d0522 0x3ec07e818f02b2 0x1bcc5578a730e26 0x20445d894b1416)) (q (w 0x2474447881f108e 0x4b429b81bb0372 0x12c42d88331002a 0x23dc29b42ad832a) (w 0x12c41568881025a 0x1b9a156c01504f2 0x18ea258c1e30702 0xa7c0df8d19015e))))) (q (q (q (q (w 0x364c1388383068a 0x12c455382310f9e 0x9e401382ad05aa 0xd1468c8da28707) (w 0x324c3f6861b1b26 0x1faa258c2d50462 0x6ec25843818702 0x9e415680270706)) (q (w 0x9c3fa83e4804f 0xb541408381154e 0x272013c279055a 0xfcc057859b199a) (w 0x340c69a826d0c72 0x35844fd8d3106f6 0x9c107829b0542 0x9e415682d51b3e))) (q (q (w 0x9e65d68b74804f 0xe92038c0710911 0x2622156c3ad047e 0xe0e4de89790a56) (w 0x24aa1b6c6e906d9 0xb341fa43e5944a 0x165c07c8b568963 0x20cc429884f1692)) (q (w 0x16ea173c52305ce 0x131420b86471612 0x2aa229bc51b0a3e 0xb7c1f646d183de) (w 0x14de2cb85368dcf 0x249c4918a2d1251 0x8146b046e9925a 0x214c2e48cce8f9f)))) (q (q (q (w 0x27647e089dd0fce 0x1fd60d686c30a7a 0x3272440c1211501 0x128c63c48f78242) (w 0x3ec47d9888693f7 0x2fc03481c0944b 0x28b44a041c18186 0x3cb41484a2b928a)) (q (w 0x28ac49f4a338516 0x28b44294a2b9276 0xdcc4288857109a 0x203a52bc7f51456) (w 0x273c424884f0c0e 0x27647e089dd139a 0x19b4335853d0a66 0x295c3e587f10f5a))) (q (q (w 0x9c36187ff0fea 0x203e68689308feb 0x227a4eec0691d69 0x6a444a889b145a) (w 0x295e0d48898945b 0x39ac46a8c6d13b5 0x2c6252ccb331cee 0x192c08f851b1826)) (q (w 0x299e4a289411266 0x299a535c11f1505 0x343a533c52b0a46 0x233c4aa89ad1bde) (w 0x199c3258cdf181a 0x29ee29c85330b4e 0x1724400c6071001 0x26d253ec97512ee)))))) (q (q (q (q (q (w 0x2bc2400cdc51002 0xf8c6f08b431cee 0x16841758dd106aa 0x190432281cf07fe) (w 0x47c28d84c51002 0x148c6328a7b14fa 0x1f2c3a385390a56 0x2b4436187f10fce)) (q (w 0x47c29b480196b2 0x19c40f788cc8a6f 0x172454c864b0c8a 0x233649d89451282) (w 0x2f9c32586250d1d 0x29ee4d889ad076a 0x7645a183b113b5 0x35d4273875d0ebe))) (q (q (w 0x29ec2e489cd139e 0xdac25484ad1e66 0x1f9c3f887ad06e2 0x1ffc0d68e251666) (w 0x28ac3748a2d0d86 0x295c4ed49cd804e 0x19bc347885d04ce 0x1fc41b5856b0ace)) (q (w 0x1b0c0d68dfb0fce 0x37644d589531196 0x28ac4df83b51376 0x6b637489cd004e) (w 0x192c1ef83b51251 0x3a461446e98cd6 0x192c73749cd86a6 0x248c4d68801076a)))) (q (q (q (w 0x1eb44668a991362 0x1ffc3f387f115a2 0x105c26286c316b2 0x146c4e681ef0a3e) (w 0x14ac458811f0a46 0x20060d687f5004e 0x26ac4dd89f91365 0x105c4e681ef1002)) (q (w 0x22c408f851b0a3e 0x9c0d685230a56 0x128c49841ad8fea 0x200608f8a3e8feb) (w 0x22c441f811f1501 0x2336291852b0a7a 0x273e07781b70281 0x148c295851b1161))) (q (q (w 0x28b67b688869457 0x200606f8801106d 0x359251fc09312cd 0x20da53dc0f9175e) (w 0x6dc0bc483794d6 0x77c095839a94d7 0xe6e41b8f2b03b6 0x28b40d781a910b1)) (q (w 0x28b60d4876e906f 0xc7c0ca8e8b106d 0x222a53ec307063a 0x2252540c9310352) (w 0x22ba54fc93b0352 0x2b540a04a2d945a 0x57c5164ad5828a 0x5c7ac4ad782c2))))) (q (q (q (q (w 0x3d3c1ef4adf83b2 0x2f9c1da86071686 0x1bec3c9875f1836 0x1fc43a38f61083e) (w 0x138c2518a0b0ef2 0x3fac36187990986 0x11dc2e5879295d3 0x2be65f3862d0c5e)) (q (w 0x2154047853b1e91 0x3e408f8aaf175e 0x2c264d0895711a6 0x353c18e831f0301) (w 0xf7c1aa8b09069a 0x1d1c0138943076a 0x15944b5892b0d86 0x20b4034889d138a))) (q (q (w 0x2ba44588af9057e 0x130c2718fc302c6 0x1f2c4b584a31fd6 0x255c46986c30f32) (w 0x26bc01389431342 0xc7e0d6892b137a 0x3b645cb830d1685 0xecc67a81530ad2)) (q (w 0x3d8457484c3113a 0x25f4361879912d6 0x250c4d0895711a6 0x24ac4de89af004e) (w 0xc7c3d388f7035a 0xaf4366431f835a 0x148c70f46cd8572 0x2e5c07c89fc92fb)))) (q (q (q (w 0xecc44e8baf1db2 0x9c4a1892b10f2 0xc7c0a681ad02c2 0x2e5c09586cc93fb) (w 0x22741b68cf51db2 0x326c49588790766 0x1e9c06f80e702be 0x250c4de833113fa)) (q (w 0xc7c0a68027035a 0xdb60d4889c863f 0x9c0d68943063e 0xc7e20f8968835b) (w 0x1b360e681cf0c8d 0x20fa4fec0991bcd 0x24ec4a0893d0a6e 0x14f4533883e95d3))) (q (q (w 0xdc42e78a5894cf 0x192c5988c650cde 0x1b0c3a387ff13be 0x2c261b88f0695f3) (w 0x19d23e7c2d10f9d 0x193c68e86b906e2 0x1a3c133885c9657 0xed45f38c650cde)) (q (w 0x1f9c3a385670c96 0x2ccc23886c30fe2 0x14e476e4b2d93e6 0x2be45f38c651bf6) (w 0x2ce63618747076a 0x31b43358e6b0d21 0xed45f38c6507be 0x14e436187f10e8e))))))) (q (q (q (q (q (q (w 0x24f42cb842296af 0x2be44bf4b719276 0x25244ba88b712f6 0x233c74e48b78a12) (w 0x25263258af312aa 0x29664aa88cf14b1 0x1a3c31bc5c70c6d 0x192c3a04af98cde)) (q (w 0x26e429b8fc08e83 0x17fa29bc9b11386 0x92424c85c715b2 0x24f44f9866f0b2e) (w 0x1f9c3ed8ae714ce 0x1b0c32587ff16b2 0x24ec48a8941128a 0x1a2444f4a67802a))) (q (q (w 0xdcc73689ef04ea 0x9d636187471666 0x214c42088351671 0x20f442b884d0d13) (w 0x3ccc07c811f04ea 0x3b7213ac6c30fce 0x248c4d88a9b18ca 0x32cc4924ad99186)) (q (w 0x1a441da89231252 0x2ce44924b858dd2 0x7341ff85a10b2e 0x2d5a59cc6ad0c82) (w 0x24a44ce8955119e 0xffc2d08ad896af 0x2e145ab86411672 0x1fc43a385390dd2)))) (q (q (q (w 0x2b663ff87db0d86 0x270c5808aed1371 0x9d445b4aed9362 0x131443f8cb101f2) (w 0x282c3c780150ac6 0x159436187e71e66 0x10d452c42759666 0x19bc23d83710c96)) (q (w 0x23242e385ab13e2 0x9d422d8aed18ca 0x299c4f98f330932 0x1b0c3f38747035a) (w 0x9c00a8b5915ce 0x3f04424868884eb 0x32c408f8fb913b2 0x14ac29e88b11102))) (q (q (w 0x5453382750a46 0x158a13ac1ad004e 0x19bc26285c71192 0x1f9c2b284990846) (w 0x1b0c59989f30b2e 0x2514325893b127a 0x28ac2628b708d13 0x14f4458883f023e)) (q (w 0x251432586890a56 0x181473c46899282 0x10fc1ff86331cee 0x108c1b881cd0b8e) (w 0x192c59886ad0cde 0x12643ff87db0fe2 0x21fe36187e71e66 0x8c457c825b1291))))) (q (q (q (q (w 0x2f9c1ef82a506e2 0x131443f8929076a 0x15943f887470ac6 0x3ccc4f984991666) (w 0x1ae243fc6c30fce 0x26d473b8601048a 0x10d44948955119e 0x11ec1b886850c96)) (q (w 0x171c2d589f10cde 0x3ccc43f845b1192 0x1f9c573849918ca 0x2d6459989f30e8e) (w 0x6b413a86890d86 0x96c595447b804e 0x127c16b875f0462 0x108c273896d1b1e))) (q (q (w 0x235c4d28563098a 0x26c44dc859712b2 0x11c42b286c30fce 0x19bc5958eda8463) (w 0x17f430185c704c2 0x11c4118845b1192 0x165c3f38ae70932 0x1b0c5ac8b3313e6)) (q (w 0x235c4ac89c31372 0x188423d89a51362 0x9c0d682750d12 0x20540418c108463) (w 0xa945f388851232 0x17c0318de7053e 0x47c7dc447b88b6 0x1a4426283b51456)))) (q (q (q (w 0x1ba429588b1170a 0x22de08f88a290ff 0x23264278965180e 0x2f641da85f50d1d) (w 0x23242cb892312c6 0x16844b987530ed2 0x1b0c3f8842307fe 0x2a9a2faca0b0ef2)) (q (w 0x2f9c34782a50c0a 0x13142fa8929076a 0x15942c3856b0ac6 0x14f4374847b10fe) (w 0x1d1c3e785390a66 0x282c3bc86c30fe2 0x22041cd87ff0fb6 0x8c429588b10a46))) (q (q (w 0x9c0d682750d12 0x1eb43ed853684eb 0x14ac45887ff04ea 0x8c601382310a46) (w 0xb9c2cb86670845 0x3ee44ec8853109e 0x1ffc3d68a0b14e6 0x10c22c42758a7a)) (q (w 0x15bc43240438bda 0x2d6c43942e7928a 0x2a5c62282491602 0xe6e2098b3305ce) (w 0xe6c00a89fd0e71 0x11ee0a6806102c2 0x1d143bf81c71659 0x22ac3c38a55115e)))))) (q (q (q (q (q (w 0x15b43258af88a6f 0x97414f8a1d00f2 0xc341528225047e 0x2e5c4ed8c4507be) (w 0xb9c24c8f33152e 0x1d1c3f387f114e6 0x282c2098b3313e6 0x57c1cd80150d86)) (q (w 0xcc423d8537018e 0x111c43242e7829a 0xc3648a8945127a 0x24b45808a971889) (w 0x3da186c30d15b2 0x2ee40e182a5185e 0xc3400a89fd15d2 0x1f6c51584c504ea))) (q (q (w 0x1ffc53d87470f5a 0x14f4291814d0d86 0x9c030852b1162 0x14ac458888102c2) (w 0xd3a07bc523004e 0x2954457876f1c9a 0x20040ea81d11156 0x14f4458888101ee)) (q (w 0x9c17385230a56 0x24ca07bc231035a 0x37ea0e1c52b1cd2 0x173c1ba8e770772) (w 0x192c598866f0452 0x1ccc4a286c30fce 0x30c408686af0d6e 0x22c4295880f0a16)))) (q (q (q (w 0x22b449b892f0092 0x24544a087ff0f1a 0x8c608f8b1883ab 0x4ac198888703aa) (w 0x28b453e8a25153e 0x75601380f71432 0x16ec1ed863d0ce5 0x379400b81fb051e)) (q (w 0x14ac6cb850b0a0e 0x6a443e88890092 0x9d411888b084eb 0x1f9c3c687ad0e26) (w 0x226c36187ff0de6 0x28b453e81d50352 0x28940958a190662 0x9c07b8015153e))) (q (q (w 0x2d40598af883ab 0x305c0be817b075a 0x2cc41aa89cf0082 0x1f9c3f889450c96) (w 0x24e44a088cd0d86 0x3bc08b8a19032a 0x3dc0ea8837144a 0x225a05ac027035a)) (q (w 0x2b3c44f866f1b36 0x1b0c3f3887d1112 0x562958885002a 0x226c00a8c9d1161) (w 0x75408b80b50352 0x9c07b8a9f144a 0x2d64078506802b 0x9c41b8ad70029))))) (q (q (q (q (w 0x6a449c401581ee 0x10470b41d59126 0x26455d8f410182 0x8c616b89fd00d2) (w 0xbac3258b0d0c85 0x3bc08b80eb128a 0x135c05a88b084eb 0x1e343ed8275098a)) (q (w 0x23344a080270ffe 0x98473940b5804e 0xdac2638dfb0d1e 0x19bc32283b519e6) (w 0x2224567889f1ef2 0x1b0c3f887e710fa 0x22c213ac7ff0fb6 0x3ac17582751936))) (q (q (w 0x221444d80ef022e 0x8c451680b50352 0x286441b81d5032a 0x2a7c0d68015144a) (w 0x141a13ac02701ee 0x131426b88b11b2e 0x6a43ff878d04ea 0x6541188a2d016a)) (q (w 0x286441b8a9f03aa 0x3dc0d68015144a 0x22040e140b5804e 0x8c451680b50a46) (w 0x289450c883703aa 0x3dc00a81ad032a 0x3dc41b8ad7004e 0x132c7b54015804e)))) (q (q (q (w 0x30a40158aa8816b 0x358207bc007000a 0x29a400641c3854a 0x7bc6b042759b8e) (w 0xc361c58b6a85cf 0x10ca1cdc29700c9 0x27d448c44138892 0x158a223c88b10ce)) (q (w 0x113223dcaa900c2 0x37c650444d9cea 0x53457245378016 0x17b657d8ecc8adb) (w 0x35ba2fac5dd186d 0x384c2ee85c10456 0x1a264cd84148c7b 0x23ea361c0dd01e9))) (q (q (w 0x364c31c46e995b6 0xbc015851e8e67 0x1a5c34c89bc8e73 0x1d4e55c80270e8b) (w 0x223a3b4c083105d 0x20067ea88471c52 0x2572432cc8b1c45 0x6a449e487f9502)) (q (w 0x395a449c897130e 0x6cc42748c98796 0xb8469348cd927a 0x3b645388bec9267) (w 0x252655c8b591666 0x2ae40fc870f0521 0x12945268ba08e1f 0xd545e549599572))))))))) (q (q (q (q (q (q (q (q (w 0x287658e8e2293b3 0x24cc4ea88c91c45 0xd940fa833c949b 0x299e1c58dd094b3) (w 0x2262534c4511629 0x2c5c6934a7b9a52 0x36444c44a7d872a 0x2a9e1af8be89503)) (q (w 0x12c256bc35f1725 0x10b450a44b18726 0x23364668986942b 0x20dc49a8e3f10d5) (w 0x2b6e16b82a095b3 0x50a574c2d71d59 0x1aca576c0ef0232 0x2645164af986d6))) (q (q (w 0x65472d880095f7 0x2c560dd8e5a961b 0x204a507ca0f127d 0x2ea258bc82503f2) (w 0x8446384b19823a 0x257434d896c9657 0x10bc10885c4965b 0x2ce6540898e8423)) (q (w 0x226442880ff1e39 0xb025abcab9121a 0x7e448647178e2e 0x3c644c74b6b9356) (w 0x4c40bc4b719f0e 0x2ae45308f1c970b 0x21d40d78988973f 0xdb61b6898c835f)))) (q (q (q (w 0x25aa189c3131205 0x2b8c59a4af395e6 0x2ae43ce4ae3874e 0x346c09081d28f3b) (w 0xbac51841d386a6 0x83c651835306aa 0x63655c818c86a7 0x141a0c8cab90321)) (q (w 0x2ae42c945079572 0x163e55c858e8b27 0x64a0c7cab9031d 0x2ae42c841939572) (w 0x163655c858c8b23 0x1432285cab90a15 0x2ae4284450d9572 0x124e55c84928a13))) (q (q (w 0x124224acab90929 0x2ae424b44919572 0x28c655c8aae892f 0x2cca552cab91549) (w 0x2ae45984aaf9572 0x2cce55c8b489663 0x2d9a5a4cab916c9 0x2ae44f74b659572)) (q (w 0x1bce55c86f293df 0x2d623ffcab90ffd 0x2ae45054b599572 0x1a5655c86949417) (w 0x2ffa5b3cab9180d 0x2ae45b04bad9572 0x1fe55c807e96c3 0x1bea5d7cab9175d))))) (q (q (q (q (w 0x2ae461246fb9572 0x2c6e55c8b1a976b 0x2f124f9cab913e5 0x2ae44fc4bb99572) (w 0x108e55c842293f3 0x1afa5c3cab9170d 0x2ae46ba46bf9572 0x237655c88dc977f)) (q (w 0x1ff25e2cab91829 0x2ae45cb47fd9572 0x2f2e55c8e3c972f 0x38925a3cab9168d) (w 0x2ae47104bd39572 0x2f9e55c8e3697b3 0x2bba5f4cab91d55 0x2ae44604aef9572))) (q (q (w 0x2fb655c8eca9183 0x3b524edcab913b5 0x2ae465e4bff9572 0x2ece55c8bb2980f) (w 0x3c12604cab91e4d 0x2ae47884c119572 0x305655c8c449827 0x3f4260dcab91e2d)) (q (w 0x2ae47a64c259572 0x238e55c88e2985b 0x3d42617cab91e41 0x2ae427c4c379572) (w 0x4b655c812c89f3 0x157a561cab91585 0x2ae41a1455f9572 0x30ee55c8d208687)))) (q (q (q (w 0x109a506cab91419 0x2ae467744279572 0x27c655c89f0988b 0x2d6a624cab91fc9) (w 0x2ae40134b5b9572 0x1d0655c8740804f 0x6b200acab90029 0x2ae47f541ad9572)) (q (w 0x2f3e55c8bce98e3 0x3c725cdcab91735 0x1a6c4e14ab99572 0x2dbe2f58b6e98fb) (w 0x78c2f58395189e 0x32763c7850a989f 0x17b670d85ed1105 0x248a01ac0351bd5))) (q (q (w 0x862650c871077e 0x1a0c6a04ca9805a 0x1c2c5278ae7074a 0x1a0e2cb8249142e) (w 0x340a655c2191b4d 0xa7a659c395071e 0x176a0b5c29b02d6 0x20c0c84cb583de)) (q (w 0x28f651e8494997b 0x5ea4f3c9e70b21 0x14ec3af4ccf80d2 0x34c45494cdd8a6a) (w 0xf7c1aa82a519bf 0x19f2677c3e11c8e 0x3b7a679c37f1aaa 0x1712595c2c91656)))))) (q (q (q (q (q (w 0x24c4b44cf58b36 0x345e6798d629a1b 0x1f2c2c884770c59 0x25a268cc4a90f32) (w 0x24c24a4d1b8946 0x1c630d80709a3b 0x25a268dcd1b1375 0x4843c34d1f892a)) (q (w 0x11e623c84bc9a43 0x348225ec5130d01 0x330c2f74d218246 0x9f613e81809a53) (w 0x121a6a3c153031d 0x3ec35b4d49814a 0x39dc02a86b69a9f 0x226a6b2c5910926))) (q (q (w 0x3b5c0c84d758352 0x35547504d8f8102 0x2c0934d5586fe 0x1e642c94d91800a) (w 0x2ae42518d978dbe 0x137c06987549b37 0x7410f8c9e8eab 0xa3c14680cb00a6)) (q (w 0x280c3898191031e 0xe1c1e34c9f8622 0x2cfa1e3c20b0bc2 0xfda13bcb9d04ee) (w 0x327c1f04da18452 0xd4264fc75107c6 0x147c34084491706 0x16326d1c54b0716)))) (q (q (q (w 0x1a842958a0b1486 0x5c45758cfa9b4f 0x33ea575c3cd0796 0x3c405d8fc705be) (w 0x33ea6d5c12f0262 0xb7c0a58dad871a 0x2ec0c189d105b2 0x372e4cf8dab017a)) (q (w 0xc2419784f50cc1 0x33ec1c683910296 0x1d40398aeb05be 0x36b26e6c87702da) (w 0x37341f68dad8726 0x945758dcb00e6 0x5843c3802b0236 0x20ac429894101be))) (q (q (w 0x36b41fa402590ee 0xc226e5c07315d7 0x13cc330832f01c2 0xe446c0812d1806) (w 0x33ec35280f10796 0xb7c05988f31376 0x36b46e582d305ca 0xe4643b807300ea)) (q (w 0xf2c67d82df1e6d 0xe446d58179079a 0x3c4611439190ee 0x2bac05582df19f6) (w 0xf345c28fc69807 0x941c88c0300e6 0x674429882b10ee 0x65444d81a3034e))))) (q (q (q (q (w 0x25ea012cd751282 0x11fc20a8a291b4e 0x4ec4e080c50932 0x5e41cb856509f6) (w 0x1cc1e68fc702fe 0x33ea1c8c99f05b2 0xe446d680f116a6 0x5e401f8fdc89f7)) (q (w 0xe446d684fb0282 0x1b9e3738cfa89f7 0x28a66d680f102e6 0xfc0598a4719f5) (w 0x36b427d8a290282 0x67441588770722 0x25040ca889b034e 0x5021c8c0251aea))) (q (q (w 0x5c40b683ed0166 0x33ec1e58d7682db 0x267c0a0803f0082 0x3c437341719b5a) (w 0x36b40b6817102de 0x50c4e880c482db 0x21dc63d816c82df 0x6540d3819d1056)) (q (w 0xe440128d751282 0x68c44d40259136 0x60a012c02510a6 0x280c379416d816e) (w 0x262a1c8c19302e3 0x1fc46054025804a 0xed43798e650ea2 0x29c45ac44fb8d3a)))) (q (q (q (w 0x28a60058db48dcf 0x291e0bd813d0189 0x11540234b8580ea 0x302e3ca85729807) (w 0x1252611c24916c1 0x2a2625185931512 0x125215ac2b513a5 0x544a149d38ee6)) (q (w 0x35de3b984929aeb 0x249a6d5c20f0b89 0xbdc3ec4db585ee 0x9841d447d983f2) (w 0x1394374426184d2 0x328c33b8a3689cb 0x1602374c9ab121a 0x356c33c45818342))) (q (q (w 0x1f662cb87d89ab7 0x372e51281a11269 0x63a5f0ce6517c1 0x302447c4dcd8102) (w 0x2aa257bcaf71246 0x1f6c3ff4dd180f2 0x11142df4dd38c86 0x2acc34a4dd996fe)) (q (w 0x37867ae89309bb7 0x1a545f08ab31435 0x379634c896c9437 0x2d626f5c78f0a19) (w 0x358404e4cbb9976 0x64a6f6caab040a 0x2ec43794def8126 0x26c01c80c29763))))))) (q (q (q (q (q (q (w 0x21a40ce896e9bf7 0x25ba625cc4b111a 0x312e625881d1d2a 0x25e434c812d12dd) (w 0x239475b8fd712fe 0x211476181b917a2 0x46c52048e59162 0x99c3494a418076)) (q (w 0x37fe2f0863a97a3 0x381603a84b90189 0x143a628c32318a1 0x1efc34a450f8a46) (w 0x1a647328b5e9c27 0x32a414d4b5f8c0e 0x128c2c94ca9853e 0x2ef61138bbc9c2f))) (q (q (w 0x282a70cc3330bb5 0x42c0a74e1b8ef2 0x5720a7c18f0322 0xe34542415d81a2) (w 0x1b9e37386929c3f 0xa3c1488dc3196d 0x5c1228ac8996f 0x2ebc0c783a9009e)) (q (w 0x2d645278a0b14e6 0x1494294875e8753 0x1a6c2b786be9593 0x327664e8a0a9b87) (w 0xed43734e21883e 0x1ff632587fc8dcf 0xf7c15b82bb15f1 0x3e441f74e2587c2)))) (q (q (q (w 0x38ae0cd88049c53 0x3d8a717cccd1529 0x2622719c37d070e 0x2c4c2da4e358352) (w 0x1ffc71087ad0a46 0x1e5a71bc41f0b2e 0x2d6271ec1210246 0x306c4b34e3f94a6)) (q (w 0xb4c0ca882916e2 0xcac07c83ef178e 0x1cec6d78a8d069a 0x1d4e4df8753070a) (w 0x2452301ce130c05 0x1bca709c92b06c2 0x945c74e418e26 0x24d2722c90f1136))) (q (q (w 0x11dc30b4e499f62 0x2db65b686f29c9b 0xa2a727c2f716c1 0x29444fa4e558566) (w 0x142c52f8e069caf 0x54c528819294bf 0x1c946214e5f93ea 0x17f44a847259c0e)) (q (w 0x163a730c3fb07fe 0x1a3630386a50d1a 0x133a731c4530bdd 0x133e285850d09ba) (w 0x1b9c34784e70cb1 0x137673287f1076a 0x63a32cc6bd16e5 0xd5c1ae83b11da2))))) (q (q (q (q (w 0x2f844ed8a030216 0xf4c52986f31462 0xe9c1d786b28d7b 0x3c2a734c18b1202) (w 0x39a45d78b491d3e 0x294c37986c1158e 0x2240478e6987a6 0xf8c35e83b106ba)) (q (w 0x294c732874707c2 0x35dc31646bd87a6 0xb6c1708cfa9aef 0x196632c8e469cdb) (w 0x13e269dc1b71a75 0x179c22c44f98102 0x51422a8b028bcf 0x2e40b644558282))) (q (q (w 0x5b604984968173 0x312581c0811549 0x323c3ff4e47837a 0x200e1658802991f) (w 0x23026e9c5971ba5 0x1f742844e6f8946 0x211c6e5888e8fbb 0x2612739ca251b97)) (q (w 0x2edc4ae4aa19542 0x23ac44f4e75911e 0x39e644b888b1132 0x261a743c2b315f9) (w 0x38de4c5896f1c6e 0x2622745ca531415 0x7544c1479f8f3e 0x34546e0898883ab)))) (q (q (q (w 0x113e22784789b83 0x1e7223cc2b317c1 0x351c44f479d8d42 0x2c0a746c92d10f6) (w 0x2c0e40f89c71002 0x125274ac69b113d 0x40c28544a7894e 0x328c5464e978a5a)) (q (w 0x9c1c28351069a 0xb1c698873a9d3b 0x3a8e013838503ce 0x25944ae8d151181) (w 0xa94169896d12ce 0x36bc706832b1b2a 0x3a8c0138385040a 0x114c67a85ee9b2b))) (q (q (w 0x33cc19080330cf6 0xe1455882cd19fe 0x3860138e5101c2 0x36540708fdb07dd) (w 0x38674e8027070a 0x37522f7cd591119 0x2ac66a683f504e6 0x35361c28fdb178d)) (q (w 0x227a6acce571665 0x363e580882f1b1e 0x384549812d12b9 0x3846f2896681c3) (w 0xdec77383f081c3 0xfd416d8d529b2b 0x2a440134d959b2a 0x13e60a984f89bab)))))) (q (q (q (q (q (w 0xfd45e082db1c19 0x2f061c28fd7178e 0x2a4c4ae8b2d0259 0x2ebc5088b969bcb) (w 0x171c3f68d089caf 0x1eb472b85b719d6 0x3f6c3ff859703de 0xeb45e0819512d2)) (q (w 0xe1469889631842 0x259416a8b2d004e 0x222c0708de51232 0x23d40dd8e28804f) (w 0x2e0a070c37b0796 0x374c4a0437b8b7a 0x23d6529893d1276 0x18ea5c1c52b0b1d))) (q (q (w 0xe1c1a44bc18bd6 0x34d21a4c11b0412 0xacc7c54d358b5a 0xb7c1c983ec9ba7) (w 0x1a6c6224de5837a 0x1e6e1be879a988b 0x310a47bc00711ed 0xb8c1e34c438d3a)) (q (w 0x385e3528e16878f 0x285200ac6a10029 0x1a9468c4a158812 0x1a8e3518b089a33) (w 0xc3207bc20d01ed 0x38c29b430d8a96 0x14de0d3895881c7 0x30624acca531ae9)))) (q (q (q (w 0x168c5de4b098396 0x19663548658977b 0xd0a392c69d0e49 0x1a6c5ad43438d32) (w 0x1d0634b87408d33 0x10a5adc69f1735 0x1a946cd40438816 0x1a9e3538cee9737)) (q (w 0x2e123aac3fd0ea9 0xff405a4b85836e 0x1146228885e816b 0x2f3a42fc6a51875) (w 0x6dc1184bcf8d52 0x1aa635489488463 0x35923b2c6970ec9 0x294c1f049498d36))) (q (q (w 0x1b7c3a38c1987a6 0x17945be4c3b8322 0x5633280148bcb 0x2b0a50ac40d1429) (w 0x1a94544469f8d3e 0x1a5e34b87fc9513 0x31c234ec69d0dcd 0x12ec02146a58d4a)) (q (w 0x12ee5298c128087 0x368a118c1610461 0xb346f646e7823e 0xe4c1c680088ffb) (w 0x2df60498a929587 0x35c2609c5dd1a11 0x31c64b289a913da 0x2ef23a6c74d1105))))) (q (q (q (q (w 0x4141804cef854e 0x32661de8c988603 0x18e26b2c093111d 0x27a41a54d718c36) (w 0xe143328cb91aa6 0x11241bd4d539baa 0x11263b4889e86f7 0x1da640f89c7198d)) (q (w 0x37541c28a8d16e9 0xe140f18ce496eb 0x27d44354cc79baa 0x331c5ba4d75911e) (w 0x2edc0ca8d4c96eb 0x2dd41a880f9111e 0x4b46ea8385004e 0x358a5bacb711526))) (q (q (w 0x24c72f886b01c2 0xbac48e80f9111e 0xe140138e5106a2 0x2a4c096898f1baa) (w 0x31ec6ba40e196e2 0x2d6452d8a4f0ed2 0xc0c48e800f17ce 0x9c3328cb905d6)) (q (w 0x2a4c096898f1312 0x37541c281ef16e2 0x21ac1e58ab08ed3 0x32e40ca8197178e) (w 0x39d46ea83850cca 0x45c423888f1606 0x22f43b4834d01f2 0x3840f7820b0426)))) (q (q (q (w 0x2a4c096898916ea 0x65e5b88dd5070a 0x328c64b8da91551 0x37541c2820f1bf2) (w 0x33cc731867a8ed3 0xe1439d83810642 0x375472881970ed2 0x19ee3038bb48703)) (q (w 0x31c44bb4ab18946 0x20bc60d889e9607 0x1da43a9889896eb 0x2dd23a9c381032e) (w 0x2c0e68a8b031182 0x1d4c5818e371309 0xb4c0e88df70f36 0xfbc07c8195054a))) (q (q (w 0x2a34195834d178e 0x34cc0138b7119ca 0x8346ea8769070a 0x36920cbc1970702) (w 0x34a467e41d19c36 0x1cec0f18a3101f2 0xe065b88dd5070a 0x223c04181d112de)) (q (w 0x2dc44c4881f130a 0x20c1c04753804e 0x4044264769804e 0xe1439d8ebd1462) (w 0x21c44ba8b711baa 0x33923cdc9b10cf6 0x2e941a683510642 0x27cc4728523024e)))))))) (q (q (q (q (q (q (q (w 0x7444bf867b10d2 0x37541c287690f36 0x34540cb800b000a 0x9c0418b710ea6) (w 0x7441c08976824f 0x20c5b881271352 0x36e434a4127804e 0x49c1c089ab12f2)) (q (w 0x1d4c0138d150106 0x171c6f4412796e2 0x7466ea8bb913e6 0x2dc43a98d15104e) (w 0x49e093882f1052 0x226444f81d1112d 0x1d4c68a8b71024e 0x1644287868c824f))) (q (q (w 0x8fc1cd41d18c0e 0x17fc22d8cf300ce 0x1eec6bb85230152 0x2c6c3eb87cb0d96) (w 0xf2c1f782a515fa 0x7442b7886302c2 0xe1439d89290b2e 0x2a4c01381971baa)) (q (w 0x181c4918b71025a 0x20c4928927125a 0x34540938815110a 0x1cea033c0270ea6) (w 0xb4c6108d330656 0x2a60338dd5070a 0x3b9c14c825507a1 0x30841fa81bb0152)))) (q (q (q (w 0x37541c282d30132 0x21aa054c067032e 0x3e40dd888f1ab2 0x39441a88d4d05d6) (w 0x49e48e8dd5070a 0x78c0f08fcd0cc5 0x263c093821716aa 0x19c0548a93025a)) (q (w 0x65c0028b711baa 0x8ac195827480cf 0x32e46998b55052e 0xfd46a680050cca) (w 0xe140338195178e 0x49a033c1971baa 0x2a66ea8d4d032a 0x33d2093c9c70fe5))) (q (q (w 0x34c467f8cf30066 0x32e4728835101c2 0x2c6ea83850cca 0x2622070c067032e) (w 0x2a4c096898f024e 0x2dc403380e1041e 0x15c431f82fe824f 0x3964674868f02aa)) (q (w 0x2b9c53887fb1a7e 0xa420e8c3bf149e 0x9240e8870b1aca 0x36c44358a81130e) (w 0x32e4198891d024e 0x146ea83850cca 0x82c0f781970016 0x4b44c78989004e))))) (q (q (q (q (w 0x19c070820f1526 0x3c3c609406796e2 0x32b45088a0c81c3 0x3e6c44f89b91602) (w 0x30841d68027125a 0x37541c283f5032a 0x23c46288bf4824f 0x3084033834d0062)) (q (w 0x32b2018cdd5070a 0x65e447891d0126 0x261a0e8c69b0259 0x9c01882eb032e) (w 0x375461083ad0502 0xc60f7812703a2 0x357440480331b7d 0x37541c2834d04f2))) (q (q (w 0x2a842db412780ce 0x262c75085c7130a 0x49c1a3832119fa 0x214147870d0f5a) (w 0x9c1408385103e 0x354c17282a503de 0xc403382db05c2 0x362c54541979baa)) (q (w 0xd1c67e8c7d0b8e 0xa0431089b9024e 0x3e6c147870d0f5a 0xb6c1708d5303a2) (w 0x7bc1528dd500ce 0xc40cb8027025a 0xa941728d8e8063 0x3f6c6ca83ef032a)))) (q (q (q (w 0x3e47288665189e 0x19c0e8838506a2 0x3902093c0311baa 0xa944c28a170d06) (w 0x358c4c583ef1aaa 0x394417583851fb6 0x2a440f8085123a 0xc46ea8067131e)) (q (w 0x49c4c38027024e 0x280c213888e8063 0x211c55085b70f62 0x2e9407c81351316) (w 0xd340f7886b0b8e 0x3b9c1e58c510656 0x24741fa8a850192 0x19c16a8d31130a))) (q (q (w 0x37541c280311526 0x2a3c1868db6810b 0x207c44781bf02a6 0x126405780ad1a6e) (w 0x1f4c13d886b0c72 0x35bc0428d530fda 0x2a14013891d130a 0xb541fa81951a62)) (q (w 0xe1403380311526 0x15bc29b40859baa 0x21a434d81530153 0x49e4bf888d103a) (w 0x4b620f86bb18f1 0x2094438869b0151 0x2a64d88aad112a 0x2a409681271235)))))) (q (q (q (q (q (w 0x2b469b81bf061a 0x171c0f78499015e 0x3fcc03c829b0c72 0x1fb43e9826d04f6) (w 0xfd4542802703c2 0xc454982d51a62 0x19c0428dd5070a 0x295462287a2804f)) (q (w 0x25fc62288688153 0x1b7c3cc80a91bee 0xfd40ca85ef0322 0x19c0188a9305aa) (w 0x3e46d48079010a 0x2166ea8385069a 0x13fc2a9840f1589 0x2640578639010a))) (q (q (w 0x2e942918135037e 0x3144195834d0bd2 0xfd454283d10192 0xe140188a9305aa) (w 0x21601380671baa 0x30141e587fd1aa5 0x2a4c5428da9010a 0x37541c280670062)) (q (w 0x12e405f4085804e 0x9646c880590a86 0x2e9409a8c03037e 0x3241e5832b069a) (w 0xa7c555820d1c16 0x32e401380850542 0xb541fa8a850cca 0xe1403380311526)))) (q (q (q (w 0x2a8464740279baa 0x211a018c9851316 0x31da02cc1ab1402 0x3da40be40678bc2) (w 0x20f41b9892a810b 0x5140de80448153 0x6e42a740ad828e 0x31dc11b82068193)) (q (w 0x6546938a24824f 0x4b46938dca825b 0x2c04e412d832a 0x3a544474135800e) (w 0x211c07f8bae828f 0x129435f41979206 0x5fc56c41bf834e 0xdb44a141d1832a))) (q (q (w 0x82e3a6889c840f 0x26f210bce1311f1 0x8ae486893f06c2 0x2d0a13aca73031d) (w 0xd84621427986ae 0xbfe07e8190852f 0x273a186cd97031d 0x278457643478232)) (q (w 0xe1615f89da8703 0x22621cdc0ff173d 0x4640754427947e 0x218c1e2892c8973) (w 0xb4440143c5952e 0x14de20f85068a1f 0x15c64008ebd0ab1 0x30405f81b71679))))) (q (q (q (q (w 0x242408788948bc3 0x17be2a68c408bd3 0x13ce27989d1188d 0x198e45880271089) (w 0x125a341c7f5127d 0x152c28d468d80f2 0x1b2e25189268d77 0x17a2385c2d11781)) (q (w 0x14242838ce71a46 0x39da283c5071b3a 0x17a62c78593093e 0x128c73b8bd10585) (w 0x99c359473b893e 0xf7c112869318ce 0x974584474d87c2 0x1d4e1d383a500a6))) (q (q (w 0xdce41983731139 0x3412132c43d04c9 0x388221ec2c9059e 0x14c644685ed0a62) (w 0x23b23b4c1ab111d 0x20ca3cdc09b0072 0x13cc5ed45318a62 0x181c67844f38bba)) (q (w 0x52419281428f47 0x1ec61248c14864b 0x34723ddc2e11bfd 0x69464f47f3882e) (w 0x254c52989c91052 0x1fd649f88cb1332 0x163a3fdc38b11cd 0xf841ef859104ca)))) (q (q (q (w 0x1b7c36d87470f32 0x15a2132c3b30dc2 0xf862c887e90a52 0xd746348ec70d65) (w 0x22c38746db86ae 0x42472547fd848e 0x11ac23985fc9007 0x8a410f85b688e7)) (q (w 0x34f42408b3e9013 0x1d1c199859c8903 0x9247328aef180e 0x9ec7114333876a) (w 0x165c49143238646 0x3494485481d924a 0x223629589f290d3 0x125a458c2491409))) (q (q (w 0x17247ba48e58ef2 0x2e5c59b8c1491cf 0x8ee11d845691e3 0x6c625281b113e5) (w 0x327a22bcddb0c5d 0x325248dc2b10102 0x25be4c489871542 0x115c5ad8a9f13ad)) (q (w 0xdb61b68a530566 0xdb44bace351131 0x246e48d86f286db 0x24744c48bed131d) (w 0x28060038d8693af 0x5fa508c37d1e85 0x9fe03b827f090a 0x3582242c69b1371))))))) (q (q (q (w 0x96468480051906 0xb546b78ca904da 0x189434e4a3f950a 0xba2540ce710d7e) (w 0x286c5e942e983c6 0x14cc5ee4a1b8566 0x8e42f94a8d8ace 0x1d7475c4a8f8b82)) (q (w 0xdc433688b8952f 0x46c50048b986d6 0x31745ef8e849557 0x128c5ee8a8d1cee) (w 0x174c3f887cb06b6 0x2a3673287e70cde 0x285c5028ebb1cf5 0x1c3c0f64aed8492))) (q (q (w 0x1acc0ec87231d76 0x396457682a9055e 0x1a6c4354aed8492 0x227c5dc88989607) (w 0x27a40eb8cd69613 0xf2c1e6800e83af 0x2cde24c8bf09637 0x5aa3b9c77319c5)) (q (w 0x13725aac26d1e1e 0x2d0c31f84dd8fc6 0x181c66d85ff1d62 0x1bcc3608be70f7e) (w 0x5adc3b516be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1035928528602734689),(18,933921),(19,1581239),(24,1035898290019500070),(25,14564253847),(26,109413756493959),(33,72845750544066088493457553),(37,2535548817783202240660741470543901),(44,85772107784223),(51,1085494518957334697),(56,72845898136035275971076235),(63,103375628089503363965288518),(66,66498004439264813470924948),(74,1582191371073917348503010435743750),(79,11678122127),(80,13577312604388663763017),(84,1116976274834145337),(86,4381495708741934918596408827347078),(90,2332724718724998253256490438705158),(92,66498631664601462463430801),(100,869290946961055897),(108,8117414157133615882380),(112,1121528813870096560),(113,120959970500755),(123,12282355847),(138,118477903405421912725274630),(147,1040455770481967273),(150,1121493075581141025),(154,9866182799),(163,1056798),(167,8296213649545309759541139105619982),(168,309519165923789313519502458912),(174,10404224894390000377866),(180,153824247165813226898073070772647151149090),(181,8597218666330316988586),(182,12322780866295170981919),(183,37887480728195765903539943364824760456),(184,2351232),(198,1288047087694594070),(199,1288047087694594062),(200,1288047087694561294),(201,1288046537603203086),(203,55011733179177566162116634),(213,85772108308513),(214,74962256289190918019350625),(215,1080949679992610849),(216,4722803380417313579025),(223,4722803382616336883729),(224,515041091275998237371667669128),(225,96218408640561),(227,80273610948643),(232,8117432186925086769185),(233,64986515114354248252702858),(234,15369502753),(235,75264524642111064458494120),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,194621209362531),(249,2089335797133173826439968242941962),(255,3813882065300745560857892824355396323750723615),(256,10847144907794660253702),(257,10847144912192706764806),(259,136352327729185),(261,1116998272918429726),(264,1040455773166362759),(266,819750800968704134),(267,1116998272918437945),(268,1035927981128999046),(269,1035927981531652230),(272,7627077366491404415415201427030088),(277,9150666030035837517881),(278,12416573609),(279,109962371203209),(280,72846193135295276053045387),(285,128102769434758),(293,2170465435547780508135207559380998),(295,247605539200129040543652315146),(296,10994736874783114616842),(297,2150183023526277184971203076702218),(299,11678351531),(300,11544125578),(304,1414190210337841178),(306,3200331177178325510147588346128828695234977818),(314,1932061834408574990),(315,1121528813870252205),(316,1012669107979486758199131250722),(318,71636972226331059042861204),(319,507612242114560930430376452250),(331,96718677800160054364004384),(342,1414234198319259698),(346,11142342353119804121105),(371,96768768434215),(372,1080969475833340048),(382,11289668611578937106450),(383,10551681742394047447047),(384,757653760568581784290281644055),(386,12215287987),(387,12081062034),(388,12215279762),(390,316941969755170267668999782414),(391,1000293334991506301463919132706),(393,100059920646177),(396,127243722429311588778786836),(399,62679075708999),(401,1067457027952148576),(402,7969808679346279465096),(409,316950432936816305724792897583),(417,563013732679901276),(419,64986551913254707258335368),(420,824256599686324359),(425,38385170492571267276562905856058064922),(438,614090803521092503120124436513),(441,1116976274834137118),(443,614054529363309102598229131288),(445,131957033328807),(448,564565645203929936007949082760),(449,1117024663345430617),(450,4722875425365692776465),(456,576477796478664718),(461,195611453197918226425913270297),(468,11693206324639258850398830625206598190873434079250),(482,10469515325),(483,8892371075658583056529),(496,4549831159342548215935526802287553986666160157),(498,136353803870266),(507,297137347494716228791800496162),(515,14794739153262386675778),(521,128108541304966),(529,576524531696156754),(530,136349643407449),(531,131948911910927),(532,12027736550504451858438),(542,810745251450986526),(545,127243279833567804797796360),(547,1414216053290549298),(548,79173159346191),(550,127008761110697),(551,131957033410763),(552,9187559539076260069576),(554,564567458592767445992035500180),(555,576522881690370096),(560,1486230763086635018),(561,1486246156249423882),(569,1630361895557537869),(570,921139219441970303187357696050),(572,4722875425365424463904),(573,66498668621138906093764750),(576,1121528813870227632),(578,8657911905),(579,79172488405073),(584,1504246261309063238),(585,1504246261309063182),(586,1504246261309030414),(587,1504245711217672206),(590,13577366650333038239821),(595,12322933991431280402446),(600,869290946692645017),(604,64987511238522682488291475),(605,864786790261981206),(606,9187523502031762817175),(608,16107839632),(609,12987016787981905813536),(614,1522263958689046546),(615,103375628089502813068115986),(617,118211795427475),(622,8275540068723298185325440213147700),(626,1116998272919207993),(628,10884029392041627942946),(629,117656066662489),(630,911193692718559914615343013959),(631,134704604283015),(632,869295894494912657),(633,9187564043226448634056),(636,146091433479693359695507202065),(637,20771641885506027784754795814830170146),(643,12618608874393092939858),(644,1540279456911474710),(645,1540279456911376406),(646,1540278906820018198),(647,8892357563211104788655),(648,810742502202245148),(652,972895731307823254),(664,529893348547321948971647754270),(667,12618036865563303231567),(672,2434136767347830231678982132613144),(673,1121521666105204940),(678,1121521666105114777),(679,869290946961080477),(680,1117020815256895700),(682,136354006220952),(683,75264229273503114548084790),(684,10470162465),(687,1117024656500129848),(692,123314123386407213708361757),(694,11585253399457786454071),(696,106115019964449),(701,74962256293718160435437736),(702,555396320233986056471815483610283811291146),(703,316941969902744220258676195350),(704,86441406191734919298015257),(705,26296202859679909463449614),(706,4722722284834474115089),(710,12987084341976316444752),(711,12987084341976316444704),(712,12987084341976316379168),(713,12987084341976047943712),(716,194620672491619),(717,227),(718,11806479192865622130736),(729,16443408573),(737,127558852591782),(747,13282160193960348811304),(748,13282196222757367775272),(749,891425031574052344718489354278),(752,515043206896254627164032450700),(754,1121523315976364201),(755,69823436013043914066174088),(756,67797767510161627584789409332214644768),(758,117659959230487),(759,9187523509178924015769),(760,9150670554525783654568),(761,9150666051479267508390),(762,9187564043226314383574),(769,576519582752784426),(779,277331515939561726010775109666),(780,13429788193594314162220),(782,16108069036),(783,15906611372),(795,1085481871217631337),(798,9187564043226314096814),(812,279807093454649707523289243680),(813,13724936101522781667380),(814,96768768688143),(815,65288746528717261354746001),(816,16645005524),(817,1753174),(829,309519165923789306921090285597),(833,1080969470195408960),(836,1080980472493310064),(838,1504280895925338182),(842,3473536),(843,563016481593196636),(844,563003285641101341),(846,563009333223759931),(847,544997684231733304),(849,11806461178465904492561),(850,508960090113040416),(851,96722588789153246367678496),(852,309521583406471128460841713695),(853,14351864145614343323654),(854,13651153631026661179442),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,14942159955973048975366),(859,15089733908562725388294),(860,15089887040847405711394),(861,1121514518809354390),(862,16616952421097869300463539164922773535),(863,576514084792041504),(864,3547451),(865,954879131560116373),(867,10469998625),(868,3350799),(869,1080917242319331386),(870,203417369329699),(872,96216798019623),(875,3318043),(876,3350811),(877,64473683330876377718920003313610309666),(878,1666466566462398514),(879,3383583),(883,9187559539076192723097),(884,5050914270840438401461761145094198),(885,2028399433919380983149711151349784),(886,14647165183078376472610),(887,14794739135668052885538),(888,14499591248083033849922),(889,3539072),(890,38689205287875036433350678),(891,3186983),(893,1504253408134668358),(895,3350823),(896,3186987),(899,37363136977816041433670095416128460935327885131810),(900,316932297315451575566866841614),(901,1121528812326477993),(903,4722830383870988599310),(905,3547439),(907,118477091726176767405522960),(909,3186995),(912,3350835),(913,3187043),(914,309519768837001462063827255318),(915,18136064262251954405949466),(916,16624574905800796888285198),(919,3547447),(921,1085481871218172070),(924,118761685377159),(925,2501317100221648244450250240992272874663955255367569834000),(927,13872496542762679066649),(928,309521584070576447957808676896),(930,136355549028477),(933,3088705),(934,528181378281784302400333540721769660563488),(936,3547457),(937,52174349017582079009859655311515041832),(938,2028471242300489109506482273075206),(939,3219787),(940,14647165200672710262850),(941,3285329),(942,14942313105852063088706),(943,15052993570294320398402),(944,3318091),(946,511845831598309714870363812961930837426223),(947,3318099),(948,85772107784222),(949,80273610948709),(951,80273610948638),(953,101252260268172000826359825),(955,3481935),(956,3514703),(959,1035908187906162790),(961,3187027),(963,80273610948722),(965,38689205292378633242099729),(966,3449175),(967,3514711),(968,1121528812594897041),(969,307039356319737415769300418588),(971,1080944184179867760),(973,435807790716356108556700885127),(974,36574286124867380446691360),(975,1080981568514555993),(976,34156139369260889183739936),(977,13577366650333239771216),(979,1116972981198831736),(982,3449191),(983,3481959),(984,4722848401019082498074),(989,1085494517749522601),(990,2973999),(991,3481963),(994,4237315833064222388369022851401518292576829506),(996,80273610948714),(999,1085468127255666827),(1000,7969930299079226622057),(1001,103915594293390),(1002,12322934001327489499150),(1004,2353044272575195376354240345006122),(1005,3449203),(1006,35063091916325800731099158),(1008,297140974714950986839901093940),(1010,10551929453568162258970),(1012,12986944725439260139551),(1013,101167352111273),(1014,869295894897729693),(1015,4722762847470307696671),(1017,12323321301549594304543),(1018,1072128616654514500039738646542),(1020,309519165813032273038830600224),(1021,1121523313090437255),(1022,38689426612764127604891659),(1023,3440768),(1024,10201727009),(1025,11437373171306787553299),(1026,96718788228419618752167965),(1028,1612345298024603689),(1031,1035945574924869696),(1032,1247046469598402444111371694857565554346160134192789567779444947017800),(1037,79171347398689),(1038,126451555524666),(1051,105563586043937),(1058,14362787926),(1070,2454431560583041301546289728946210),(1071,37783396483986388673036367),(1074,477899263172476094639711199263),(1076,1035927977571672118),(1087,12885540897),(1088,118761685704851),(1094,4722911471756710117408),(1097,12885770273),(1104,132506990280785),(1105,118761685434439),(1107,819735405792378934),(1109,80273610948666),(1111,864771402066083904),(1112,91277847448039477437923375),(1114,80273610948686),(1115,972895729294188615),(1116,284383374490720373382679385148133515967118628992000034),(1118,80273610948704),(1120,563012083009585200),(1122,316946806196318507277968867360),(1124,1121502422235349149),(1126,105563317682209),(1128,8296213655892576140887563882840074),(1130,123617277192009961460531234),(1132,98967590600828),(1134,10551785325185745502233),(1137,16926990841650492131713038),(1138,1932087675817869326),(1139,886401642377635721902182293551),(1140,1121530462130856089),(1141,111225787599529900205940815),(1142,53199119357155448965939336),(1143,2271877479334687806636249575604240),(1144,2596396037224760788993072257359898),(1146,1035933475196633138),(1147,126458267099283),(1152,117570471175457090184601610),(1165,2596396037224945202379067945639953),(1177,1121528811319795872),(1188,2158003661430264906565246617357488003359393888857611157510),(1196,74961887183172657987985472),(1197,11584825526706189361181),(1200,111225640025575111036100625),(1207,13356523699727839789130),(1208,279803768576604378913216659487),(1209,14315123807345938333762),(1210,131948912058401),(1214,118211593576471),(1225,8486371567602402451558),(1235,1116991675178483829),(1251,783705507583754289),(1252,1080969473349263407),(1253,12322934001327489499206),(1254,116010759012502),(1255,55616380669045303061651592),(1256,125359158403281),(1257,1661872248266997774),(1258,1085473624679514269),(1259,1080916691489513504),(1260,940909693458729988909940834361),(1261,576496490458251296),(1262,66497856761726133561598091),(1263,3449209),(1264,1026940026482163865),(1265,3383599),(1266,13872496542763753201752),(1267,10589007612394074669088),(1268,1026919682631073959),(1269,316949224343213723158590046230),(1270,117657945587801),(1271,576527280542253112),(1272,576527279736946744),(1273,576514084523606048),(1274,11585118260681968443421),(1275,1080943081916342302),(1276,4722884455657577693222),(1277,100949475365906288218857486),(1278,1085463728873414795),(1279,2373289537630070031098943830769682),(1280,100617059221639),(1281,3547423),(1282,11142297321521979711530),(1283,963853889651286074),(1284,11806425149669892284448),(1285,3506304),(1286,14206428078128464511811598),(1287,8855301932278463569979),(1288,55315034689386229911437448),(1289,108205613165563492789141574),(1290,118210990121095),(1291,11142315338119512449038),(1292,12886081569),(1293,316949224232501746713751838752),(1294,7121235940555579719776),(1295,11437526296992653131814),(1296,16617114724944771795730637837180223498),(1297,14020088512500382261301),(1298,105563317608481),(1299,16443138194),(1300,96768768565387),(1301,7748497284557959864409),(1302,7084207325725359611937),(1303,10551974489564368805902),(1304,576478346570022926),(1305,11142698173774585741350),(1306,247617025508219547944967749660),(1307,1044962122311065775),(1308,559606930624056423382736355374),(1309,1121523864993988761),(1310,100953275899579284265820174),(1311,75264524637588223646154927),(1312,6752269527285920596103),(1313,3514721),(1314,2892097),(1315,36558171682005433899783182154179158156),(1316,1085473625417785504),(1317,3449143),(1318,9187564022331163779168),(1319,3416379),(1320,2580767),(1321,1572993),(1322,80273610948732),(1323,1080925489730166817),(1324,11437526317883373985814),(1325,3481903),(1326,316932297315451575566598406158),(1327,284752808613717738307371589654),(1328,1292563883072208918),(1329,869291496716894365),(1330,26296202859679909463449626),(1331,1121514516997619865),(1332,9187577558973267247304),(1333,56825306493165181198278796),(1334,1040432131183337622),(1335,1117010367546597430),(1336,3416445),(1337,3514655),(1338,1121530462063755417),(1339,1116998272918749241),(1340,2434136759790973803798492227059736),(1341,131949784834078),(1342,1121515067424448672),(1343,1085495066498539680),(1344,316950433158321367939996409888),(1345,824241204979908742),(1346,1085473625686343855),(1347,3383631),(1348,34155733468823776454246414),(1349,1121524408642306150),(1350,11693407059938073197408824780746662272599322976290),(1351,9150666051479267647654),(1352,2031745),(1353,1425454),(1354,1040432130981970062),(1355,276877924064535709366595673838073737355698426647740450),(1356,13208413754460270542886),(1357,11806479192865622065184),(1358,63228831621150),(1359,1035933474257379361),(1360,126451555524704),(1361,7563885732483294199948),(1362,14508844000472858901004302),(1363,11806353092076122857497),(1364,96218408665226),(1365,100617059246215),(1366,126454307012635),(1367,576514084792107040),(1368,309519165923789306371334471709),(1369,3481969),(1370,111838108835827811588161620),(1371,1116994424628682904),(1372,10551893420373096783894),(1373,6494024117452704669832),(1374,132502963200105),(1375,1085469226834428073),(1376,65289669010057027776749704),(1377,8412584594056007590023),(1378,15906472108),(1379,2028404386284037923462673126735878),(1380,123314123386405015691821122),(1381,113643749955256794804297784),(1382,13208332681418425950255),(1383,136347294523422),(1384,3416435),(1385,11142315338119445266446),(1386,455612715245090992391564951686),(1387,427413596380040555867525794764878065762329),(1388,12886179873),(1389,1085463728604979342),(1390,1819518574713471015),(1391,16616688715104353277841031299877453839),(1392,136351119769643),(1393,309521584070553912365539541018),(1394,11585073225236054728730),(1395,3416427),(1396,1085494517279613073),(1397,7121235940555042791538),(1398,18180337976085584042765346105809986261731377621192816791379986),(1399,4722848401019082522671),(1400,114852565094406983399596124),(1401,16643956814),(1402,132506654875817),(1403,91282385702903913231278094),(1404,960678044181140015910979174434),(1405,475421870977296535680889659425),(1406,13577366650333239574576),(1407,7084252354570109820987),(1408,8321884203),(1409,85770565034012),(1410,13355924648406880313355),(1411,15906463915),(1412,1080922741420982302),(1413,1121523865061097589),(1414,869298093920813089),(1415,1035933475129811008),(1416,1121523865060548665),(1417,136903694680169),(1418,869298093920854161),(1419,8486322008206566809616),(1420,1040450275608043655),(1421,8412584596254762442899),(1422,106115020226720),(1423,58337054090517623562469515),(1424,74960522106096258303393944),(1425,136904768684244),(1426,7261870236196289693586831184281622),(1427,118761685573767),(1428,119311374540934),(1429,8523359628592948756625),(1430,1056846),(1431,869293696008462448),(1432,563016481593032760),(1433,10551803340134145040406),(1434,14020088512500852293692),(1435,132498466873425),(1436,16107020384),(1437,13356005721448725102666),(1438,109412682498185),(1439,1121528813870252208),(1440,869298094524833945),(1441,123616834470152191827386402),(1442,123616539322239865447612450),(1443,544971292731113504),(1444,576491542320398358),(1445,13577312604388730871887),(1446,61057026490673648194666635),(1447,1085494518957400233),(1448,12987052816778052313120),(1449,869295894494970001),(1450,616566985941785177053134708909),(1451,708174244735713846544371671072),(1452,3408000),(1453,1427417853830132464298362339972439721984213026),(1454,55616491349509745386070151),(1455,563013732679901244),(1456,576493191252230170),(1457,1035946675981140168),(1458,4722911466257004249113),(1459,100957481266335730660638790),(1460,118761685926023),(1461,8855473083357954695207),(1462,576490992228941846),(1463,1121528812863496361),(1464,1966209),(1465,111225344855148633803726895),(1467,1630361895557636173),(1468,13208413754460270772294),(1469,13208413748962376736809),(1470,95662813470735),(1471,1044962122311319752),(1472,1121530463808970968),(1473,106390195037559124419862560),(1474,4462667441652123926058495919726737),(1475,36574286156395326617550880),(1476,1085497266327126161),(1477,7302553858654636807934968194465862),(1478,127008761258150),(1479,10551929453568162258958),(1480,9187514494833447813320),(1481,52174511276858908223245567086349860904),(1482,11437373169657520209951),(1483,576493741612089370),(1484,100949475365906288218857546),(1485,279803768576604364068803043350),(1486,1121528814205984976),(1488,10551893412126692425745),(1489,96718234826095207838384153),(1491,13651707639209487368242),(1492,1040450275608019079),(1493,145657470096019569166547312004427082432546),(1494,8296332496021207130562548075782162),(1495,576478346570055702),(1496,576496490458316832),(1497,74960116007446329566691358),(1499,4722722293080878473238),(1500,563012083009781840),(1501,2434166482744992868098160277864488),(1502,277330306866150144393750085666),(1503,544999334170386520),(1505,106115221422141),(1506,871568124268244830591187165214),(1508,9187564043226314358984),(1509,10551803352778528759833),(1510,136903694131257),(1511,36574175444400737622622240),(1513,544988887132012576),(1514,118211594018951),(1515,14462706768234112671750),(1516,544988887400448032),(1518,508960090381549647),(1520,576496490189815840),(1521,70427898814747242860322966),(1522,307042983687456028022492430370),(1523,28455182449),(1524,563012083009732650),(1525,8412584596254762442891),(1526,4612194960923368480800),(1527,1085494518957662409),(1529,1085473625686147217),(1531,1121523315976626377),(1532,1085495067505336465),(1533,1040450275608289415),(1534,972895730301067417),(1535,174245343079359018887799839951105105870879),(1536,63144374267366975972841018894749884426),(1538,1085473625417687185),(1539,576487143736950822),(1540,4722830383871055749134),(1541,15052975560844150145052),(1542,13577366650333038387277),(1543,132506654998729),(1544,3288653839),(1546,576493741612023834),(1547,125359158263965),(1548,1441187618913386528),(1549,4722722284834474082321),(1550,13651113095329265180691),(1551,136354006221005),(1553,4722848400468722704410),(1554,871584749912845593437014818848),(1555,8560329705972183711912),(1556,100616455241874),(1557,1121523315238314134),(1558,4464621008333423632416),(1559,508942496047685664),(1560,12618090908207934595091),(1561,1085492868750647441),(1562,2535581006945450578930107907694606),(1563,4722884429816101527578),(1564,1121502421899804825),(1565,19647258394216945615552526),(1566,136905372664009),(1567,1121502422705111193),(1568,1121523865061171353),(1569,11806479192865622130720),(1572,5755960637590354518038),(1573,14362001441),(1574,810742502202212376),(1576,136904768463029),(1577,2535600817311215543840439949131810),(1578,972895730300936330),(1579,819740900598718518),(1580,114852675792881974466011165),(1581,131947905556510),(1582,2535600816102142132265419658395682),(1583,100059182391311),(1584,684613671464960032),(1585,123615100291544634567647238),(1586,11806479223652350337056),(1588,117269494144196338226946082),(1589,96718788228419618550841369),(1590,122105197422654854925770786),(1591,100059182276633),(1593,118210788769939),(1594,1085463729074946190),(1596,12322888959833724805134),(1597,106114483200145),(1598,8657977441),(1599,235301998436383),(1600,7121294492848293650486),(1601,1049465169229701254),(1602,1080963972637270070),(1603,869296444452053046),(1604,85771571437601),(1605,477896845173195353846318374943),(1606,1012672735531866483567863734306),(1608,13651113095330338922551),(1609,9150670557827942441133),(1611,98416425255046),(1612,114852675792886373519155245),(1613,1035946125889290374),(1614,576509136654090262),(1615,589390329183402365469699661432475378507790),(1616,1035913684591624253),(1617,1040432681274695830),(1618,788210208669253766),(1619,8523413684433464967302),(1620,8486322025807343861928),(1621,69519950035413760782499974),(1622,32340979549720044529565710),(1623,8523422700980582056135),(1624,8486326528305781686406),(1625,75264044855604722401665196),(1626,891425033308082321392344514600),(1627,11142914363599129722894),(1628,15369437304),(1629,576524531696025650),(1630,10551893412126692392977),(1631,11437499272096421175334),(1632,29922832695026112912244742),(1633,128107534688406),(1634,13060772240176380764199),(1636,8486326528305781686415),(1637,118207567044679),(1638,127008760782983),(1639,66496823744058005491163275),(1640,1080926589241925649),(1641,1878064273109434418),(1642,1035927976296177703),(1643,1121528813870399654),(1644,10551974491763392094230),(1645,11585118260682304167978),(1646,123314123386405014953541657),(1647,1040432681274703918),(1648,9664061455),(1651,12617969311018801094687),(1652,14020088508102268911676),(1653,10469621787),(1654,131951865233435),(1655,2271889873847502041422045460684834),(1657,1121515066753458342),(1658,15503769766),(1659,105557411618831),(1660,797233348962942992),(1661,98967590600818),(1662,1121523862846480534),(1664,98967590600762),(1665,8412526042313250930856),(1666,98967590600734),(1667,864790096045736000),(1668,132506721845420),(1669,1040455773099180166),(1670,62675317153807),(1671,13577348635934797389872),(1672,127008760971335),(1673,65289410570967669760229511),(1675,1121515066820583590),(1676,15200626076826045120544),(1677,131949046538321),(1678,12322785372643577421855),(1679,1504264953073811470),(1680,968374535333167218),(1684,8855486620552029077654),(1685,7969961829223346929810),(1686,1040455770549117063),(1687,788210208870621214),(1688,1040432681274704047),(1690,130304208887976),(1692,1085466478122246174),(1693,65289410557456870878118033),(1694,1121528814205984944),(1695,11585037196439035723823),(1696,13355929156955920621615),(1697,15053101674829869383732),(1698,136904701386921),(1699,10551803340134145040398),(1700,62678673006609),(1701,684613670324084766),(1703,1012654900665982928595003195398),(1704,16443400371),(1707,6936696433976766726283),(1708,37781108803955435071840278),(1709,9187577553474769576146),(1711,83570534850647),(1712,96768768655499),(1713,101167352152230),(1715,869298643206905886),(1716,1085473625149415454),(1717,1121502422503882782),(1718,128104850071694),(1719,136905372336297),(1720,1085481873164337325),(1721,6936696433976766767243),(1724,819734303528853558),(1725,8892199938323725557814),(1726,7121262966551994310710),(1727,100059182276625),(1728,65288783476248604570755208),(1729,567622228614437842636289078378078121730074),(1730,119311374590104),(1732,9187564045974489211056),(1733,13208386729564038815782),(1734,247606446115881703097323814922),(1737,130303940485286),(1740,108202698242195238399959087),(1742,126449676247070),(1743,16175112368),(1744,297137347494716231541116469282),(1747,544988887400505424),(1749,1040455772025577647),(1750,869296444452053106),(1751,75264635363083714307678375),(1753,75264635363083714307678358),(1754,1080927140004159539),(1757,106114684551225),(1758,1117019159747502185),(1760,16107307089),(1761,563003285104230429),(1762,1117019159076413545),(1763,8412584591307564245134),(1764,1116991675178483832),(1766,10551749296938616569873),(1767,1085473625417834557),(1768,96218408632335),(1769,1080899647985541163),(1771,16443400372),(1772,1044962122311319761),(1774,819684821075894287),(1775,9150404784419448447030),(1776,1116998272918601785),(1777,1012654900665982928595003260938),(1778,869298093518168209),(1779,1085463728873414798),(1781,1932092074401251350),(1783,10551893420373029634070),(1784,8412710711340798935190),(1785,1080943078694838302),(1786,62127843033105),(1787,968375087236792467),(1789,62870636662092568835793031),(1790,563016481593065532),(1792,136904768422068),(1793,7121294487350735511648),(1794,72845344589573134576918664),(1795,11437499272096421175318),(1796,98967590600810),(1797,1026919682631098536),(1798,98967590600782),(1799,1035927975088218151),(1800,828762948898177171),(1802,15975362285431414972430),(1803,12987016787981637378080),(1804,59822521210098784730594229708680224808),(1806,100059182391339),(1807,8892199941622327533721),(1808,4722830402015615115286),(1809,98967590600800),(1810,64474048483590812123112580156039102481),(1811,792729753228730503),(1813,96718788228419618752159773),(1814,1035926881885814886),(1815,8523413676186657964167),(1816,96768768704678),(1817,8855270421928506237040),(1820,3367548648892260790728930442054176270729756678),(1821,869298093987987513),(1822,8855405529915917942896),(1823,3408064),(1825,6442835983),(1826,1288129556637212686),(1827,62871263855890825760309384),(1828,864774695634083871),(1830,277331515939638287204440408098),(1831,4722884429266077171738),(1833,1121523315305357481),(1834,11142342363015744405542),(1835,455617247535904041732648722458),(1836,109412398870107956040917039),(1837,869298093920878737),(1838,869298093786661009),(1840,24294293571),(1842,3383424),(1843,15975425339125202829350),(1844,9135121246392914320891094153031535434934031302662),(1845,122408351372412926619615298),(1846,1085473625149415538),(1847,4612194984015663063088),(1848,562985691509030944),(1849,12886147105),(1851,123315045737123898500644930),(1852,1657456611247792158),(1854,13429788193594314154028),(1855,411078048925814595148352666896638757109794),(1856,10847144907794660253719),(1857,74962256293718159898493070),(1858,123617129618052973334986786),(1859,111225787599529898595065903),(1860,1360184397399408654),(1861,3506368),(1862,1288115263656689678),(1863,4125806661722910743014263376384913609589063714),(1864,1040455773099180175),(1865,1914089222441812010),(1867,12618009843414642122777),(1868,2069018727022511956627962493747206),(1869,20771641885508748052392930660361502754),(1871,117570471193471488694116358),(1872,1121530463808970936),(1874,127008760971369),(1876,9187564043776405405867),(1878,1085494517279621265),(1880,562985691509047338),(1884,549957784193497929607120731413282958934050),(1886,106115020071065),(1887,20771215915288153484462606280588328994),(1892,9187564043776405471408),(1895,11437526291494759424041),(1896,16616688732437931716369072554770653190),(1897,6288294709540321106910483858055195),(1900,436884902009831455),(1903,127007955665030),(1904,1121523314298642585),(1905,1010267275345448851108805279782),(1906,487304290122605574901487157182466651111458),(1909,16616688747293212372292601788047179791),(1915,9150404801458388541468),(1917,1116958680366063631),(1918,66497856833793073716871316),(1920,163425615864559321056148537350),(1924,108202661326189092844003375),(1926,1602473784304346536324238242103311),(1927,1121528813870096557),(1929,9187527987483609186358),(1937,16617053857906804222867422093791944710),(1940,132502963167313),(1941,828762946549137542),(1945,1693423836756484184),(1946,1121528813870317752),(1948,6493974569610130817105),(1949,4381530368342877992106098368331910),(1950,20771215915288153484462613428554760226),(1951,702630268997738589),(1952,7859033637662647066764),(1953,55617266144289887205113992),(1955,86322065752142),(1957,2434178864865653283477311055216692),(1962,113643491624268673533354039),(1963,13208332681419566997542),(1969,1080962878159519856),(1970,594245071879327059109264850984),(1971,132506721951920),(1976,1026919682966642856),(1977,702614872076328991),(1978,108203104088588605979025455),(1984,869298093987930257),(1986,1414266632906145839),(1989,131948911910955),(1993,1085473625417654417),(1995,3892699151),(1996,13577312603837364043806),(1997,68175022907407),(1998,72539497140423885949485070),(1999,1080943080641011759),(2000,708160039082574618359302152209),(2006,7121271967153038532638),(2009,83569393803297),(2011,1116976276981882958),(2015,810742502202146832),(2018,85768417288270),(2019,869295894763380881),(2020,1080949679992873053),(2022,1121502421430018193),(2029,103916198355110),(2043,1117012018358452376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcea26ecb4309b9 0xbb46218b97030a 0x1bcc397875106ae 0x27d42b94b75876a) (w 0x1e543af82f7095a 0x1bcc3608b4309ba 0x15ce5ba869d08e2 0x2d6c31f8f4b0c55)) (q (w 0x2acc66d85ff1d62 0x1bcc3608be70f7e 0x11c41da8b5f09ce 0x2eaa5cfc6070d3a) (w 0xd742388b9f087e 0x2acc2ce88c10c56 0x139c379875117ce 0x181c34e83b516be))) (q (q (w 0x17ec248896a973f 0x5c2854ba58ef2 0x118426686b5092a 0x2e943238b3b01a6) (w 0x234c3af843b0882 0x1e3c3bc89a112ae 0x2b445f387bf1416 0x139c310874516b2)) (q (w 0x181c34e83b516be 0x1e243b8892b049a 0x2ddc2cb83f681a7 0x1efc31380d30802) (w 0x13745a1869d17ce 0x24ac31087450c0e 0xaf446982b903b2 0x15cc44e40d39342)))) (q (q (q (w 0xbdc57280d31772 0x234c5cf8b5b09ba 0x1bcc36089a112ae 0x2d7c27386210e8a) (w 0x26dc303869d076a 0x2dd444e40d39256 0x24ac310874501a6 0x63403e8e9e81a7)) (q (w 0x3004376418d8322 0x17fc2fe81cb00ae 0x1c64391870103da 0x168c2e482c10e2a) (w 0x1efc5388263044e 0x1a545ac88c11772 0x73c2ff42c18c0e 0x3a6c5c344018396))) (q (q (w 0x3b4226ec6230c4a 0x31f44c5457398d6 0x189e73683f48c4b 0x243c07f81a31461) (w 0x1c060498c7d004e 0x138c236843912e5 0x1a943ea84c31a3a 0x189a38cc0930946)) (q (w 0x26ec4ea8ebd1b5a 0x3a7c43b81b90e32 0x290c085818f1a8e 0x282c5188a730ef2) (w 0x24c3808853004a 0x25544678c7d1136 0x24a4013890f133a 0x189e4b4898b11e6))))) (q (q (q (q (w 0x345a380c0ff1571 0xf545c9471983de 0x1c8c62189c28e47 0x270a3a2c941133a) (w 0x1d444a081b31536 0x2d6e3138a530de6 0x270c1da8ad71885 0x9245ad82a70556)) (q (w 0x26d44a081b3133a 0x294c37986c10ea2 0x214c49488f30c4e 0xaac1b78be08367) (w 0x6ce0d9898a95af 0xacc3798d0d193d 0x23cc4ce8955119e 0x189c4a0802514a6))) (q (q (w 0x2dd61d68bb096b7 0xe1c11e80f30aa1 0x28440398cfb1482 0x6dc01c802d018a) (w 0x6dc523402d8366 0x1e1c01680c2948f 0x6cc0db80ef027a 0x1d7426d8414805b)) (q (w 0xdac0a08c6d0082 0x5f41d68ed906aa 0x39145238069005a 0x27842a6897b1382) (w 0x2edc07c899f170a 0x1bcc4aa8c9f054a 0x63c0a6899d119e 0x6dc53988f30126)))) (q (q (q (w 0x127c24d84990366 0x163c2b2896913e6 0x294c5058a431316 0xb63138941004a) (w 0x5140be835516e9 0x1cc0218cfa827b 0x30c0628415005e 0x6dc4cf80391c0a)) (q (w 0x33ec30d84888087 0x17c020803f082a 0x1e1c03480c1018a 0x3bc07980f10086) (w 0x12642b2802d027a 0x262c4cf89f30b1e 0x3e45218b5b1376 0x255464f82a5176e))) (q (q (w 0x5344ce88cf0de6 0x23cc4b48093031e 0x282c5398941004a 0x6cc0db862714a6) (w 0x9fc0ba8070805b 0x10401f841519f6 0x304062805d00be 0x30cc021878700d2)) (q (w 0x267c07780f301e2 0x305c09e4043836e 0xb429180431a76 0x26ec0d9899f036e) (w 0xa945db80f916b6 0x233c3798955193e 0x24c0c7814d133a 0x250401288f312d2)))))) (q (q (q (q (q (w 0x189c5298a0b14e6 0x21dc6a38928805b 0x29cc4b48093005a 0x9452988f31416) (w 0x14ac285402d8c4e 0x233c48d4043883e 0x294c479899d12aa 0x20ac3138941004a)) (q (w 0x19b45dd402d805a 0x226a09ec2290882 0xa4c684402d805a 0x6ce518889a82eb) (w 0xd541b08d31121d 0xb47388bb1054a 0x24a44e183b50c4a 0x27d45288d4684ff))) (q (q (w 0xa7c11f8c1489b7 0x226c0a983bf005a 0x24a44e1862510ee 0x360c2b7898a8c37) (w 0x25046e383eb07d2 0xb44cf8b591ce2 0x186c0ca8153054a 0x21dc44d86251386)) (q (w 0x5c46a343e99252 0x21dc44d819500f2 0xfa649483e90c4a 0x1e1a1f5c4a31b85) (w 0x305230dc15f02c2 0x20aa313c625076a 0xfa40dd889b1742 0x23ce3128c148cdb)))) (q (q (q (w 0x18941f981710cd9 0x1a2c316417192d2 0x26ec73286bf0f96 0x121c0b882a505aa) (w 0xeb41df8877162a 0xb4313894111e6 0x5c64e1898b0c4a 0x1252312c38b0699)) (q (w 0xb5466846278a06 0x19b6016894119f2 0x189e35284a30c4d 0x3372479c31b14d9) (w 0xc545d84a479a9e 0x29465a188d516be 0xeb430d8efd1951 0x25ec5af84ef19f6))) (q (q (w 0x1924193839509fa 0x19e43408b231abe 0x19942ec85b11882 0x21dc2b28523005a) (w 0x39ac3db85c71b86 0x39dc5288941004e 0x255435f89f30882 0x1f2c57e8bb9044e)) (q (w 0x31f44da89c31cca 0x13be467899d004a 0x25a444d8083094d 0x16fc5af84170582) (w 0x13bc4e08dc50cce 0x11041138e7714a2 0x270c5dc8afd0b8e 0x2554467859b136a))))) (q (q (q (q (w 0x1f2c0168281133a 0x27cc34a87771cca 0xb0663e80250d7e 0x3aa2277c1b915d5) (w 0x107c04b46798bba 0x39dc4bd86c918c6 0x105c21c801b18aa 0x95431a85c70b72)) (q (w 0x26744aa88cf04e2 0xa840f785230502 0xa7c11f8171009a 0x94016892900f2) (w 0x32641128722812f 0x25043f08c431ce2 0x16e419880270872 0x389c2e3830b0432))) (q (q (w 0x26b404b8d0919f6 0xa8411f81ef0cf2 0x26744aa8079053e 0x39943f887470f5a) (w 0x19944da8b59149e 0x138c2b58d6f1252 0x26ec01687ff13e6 0x9435f89c30582)) (q (w 0x99c391409798fa 0x39c4324868f044a 0x250433e83b51886 0x864198802706fe) (w 0x33ec12c80051ac2 0x1d1c012802d133a 0x2d645278e650fe2 0x6ca364c23f1252)))) (q (q (q (w 0x105c62a897b0a06 0x1eb401281ef0b72 0x6ce2918c7d0ffe 0x147c39c8d211955) (w 0x148c20b831f12f6 0x347c05789ad005a 0x5fc2e381b30542 0x95413786390c6a)) (q (w 0x534364827104da 0x1a543bb823f02e2 0x35bc49485650a46 0xb44f98dc310ee) (w 0x1afc4e182c11376 0x26b404b8c7d004a 0x1a3c2fb8744812f 0x19f42db86491932))) (q (q (w 0x39c41aa813d044a 0x9c4a083b51886 0xa6c65481ef0662 0x26744aa89ad012e) (w 0x39943f887470f5a 0x26d42918b59149e 0x138c2b58d6f1252 0x26ec01687ff13e6)) (q (w 0x9435f89c30582 0x13f413e409798fa 0x105430d8f671a12 0x34b42ee8d3d1702) (w 0x267c61e80970902 0x26ec4f985650a46 0x21dc2cd802d0582 0x9435f89c31b86))))))) (q (q (q (q (q (q (w 0x3af467d409798fa 0xb413f89410192 0x214c0168067004a 0xd845d840678a7a) (w 0x6e425840af91aa 0x5408f8a0082e3 0x310c18083388367 0x2bc1b08a5903ea)) (q (w 0x944ce88cf18ca 0x39943a387ff1496 0x250406484ee815f 0x26b40d9890f015e) (w 0x39dc38f889b00ce 0x14e44bd88531cd6 0x25c4e0852b0a7a 0x166c4e18dc310ee))) (q (q (w 0x26744aa82c11376 0x9435f89f3005a 0xc2c62e406798fa 0x26ec67d862f0c5a) (w 0x233c16a82c7059a 0x25e152802d12aa 0x25044ed8c8d17c1 0x25544678e77012e)) (q (w 0x138c73287cb133a 0x14e403382a50d7e 0x270c0128c7d13e6 0xe3c58940979382) (w 0xb344dd8cfb0c5e 0x1f2c01682d5058e 0x31f44f985231cca 0x25c03382a5004a)))) (q (q (q (w 0x270c54d8928812f 0xa9404b8941015f 0x39943a3802500ce 0x1d1c057406798fa) (w 0x25e0128c7d1cca 0x31ca057c48b12d1 0x1e1c44d8a3101f2 0x9401680990136)) (q (w 0x18044da41b398fa 0x25ec0d9829f047e 0x105c057841f091a 0x26b463e86950f7e) (w 0xb431c8605167e 0x25a424c8097054a 0x1cea057c067090e 0x1aac35b82630e2a))) (q (q (w 0x28c402a801d1982 0x1e1c44d80c7031e 0x125c69a809b0616 0x304414d8d610542) (w 0x16e42da81ef043a 0x25a424384a5015e 0x18e431d89ad0b8e 0x2554467870b167e)) (q (w 0x1eb40128281133a 0x1ddc73287f10ffe 0x31f45058a730d2a 0x25c15280670932) (w 0x52057c02d1386 0x14cc55741b384fe 0x12ac0ec8e6b0eba 0x319435182b7095e))))) (q (q (q (q (w 0x52137ce650e8e 0x24a213ec20d041e 0x1d1c01283611886 0x26c0d9427f9cca) (w 0x9fc487827d0542 0x2bc4e0826f1056 0xb44ce8955119e 0xa940338c7d004a)) (q (w 0x19c68d89c3012e 0x2c7460283e8812f 0x5ac1388d351966 0x18ec3858b3f0c72) (w 0x346c013802d133e 0x19c33684991056 0x19c6a480971282 0x6ec79f8c60815f))) (q (q (w 0x25c4a08025037a 0x33ea012c0af1382 0x9458e8bf304f6 0x26ec31c84871386) (w 0x19b44a089690946 0x960338499012e 0x3e4c44d8a2f10a5 0x946b6823900f2)) (q (w 0x121c25189bb0c76 0x282c539802d12d2 0x243c336849918fa 0x19c04b8941004e) (w 0x2ec41cf8b48804b 0xb61e98a53175e 0x262a033c789099d 0x19a45d84025804a)))) (q (q (q (w 0x190a04bc3d314a6 0x228424a40af8d0e 0x2a3c49886950eee 0x36ac20b820f14a6) (w 0x237c698859b00f2 0x220468541b3804e 0x19dc01388df041e 0x166c6668a370366)) (q (w 0x77401388df1a62 0x1746668d9304b2 0x237c2cd820f052a 0xcc67941b3804e) (w 0x237c2cd8dab041e 0x67c65e4033804e 0x280c443883f033f 0x24c468586f3023e))) (q (q (w 0xcc2f982d7102e 0x140058c2901f2 0x6cc1508aa91ee2 0x83c49c8a53089a) (w 0xce01388df0b36 0x221c60d811f1001 0x38bc52989311a16 0x17cc16b881701f2)) (q (w 0xcc14d859b024e 0x6ce01388df041e 0x9fe10781211a15 0x24c440b8773094d) (w 0x9fc45780990583 0xcc40d986651472 0x28dc2e385b114a6 0x166c7178dab082e)))))) (q (q (q (q (q (w 0xa6c1528a9500f2 0x9c46f820f0066 0xb24160893e8367 0x29b418d8d070a1e) (w 0x1e415281b31946 0xcc54a829b024e 0x28dc6d585c7082e 0x83c49c8a530b36)) (q (w 0x191a019c02711be 0x1aac3ac82f30992 0x18645f287c10f86 0x6c13382270c46) (w 0xa44603843b00a2 0x1ebc37987131b16 0x11bc5ac8ad10d2a 0x37f2093c5970c06))) (q (q (w 0x192c5af41b3877e 0x182c12285fe84ff 0xafc0d28e708583 0xed44ec8c4285e7) (w 0x20c51e8cbc8603 0xfa60688646863f 0xbdc65f82830749 0x122e17b8eb0890f)) (q (w 0x2ffa253cfb3108d 0xbd457644ab8492 0x1c4c3df82f705da 0xbd637986950956) (w 0xfd458e822d1a05 0xbdc255883905a6 0x31ec012883d109e 0x20d441988570d36)))) (q (q (q (w 0x65442588491082 0x20fc013883b108e 0x211c0d58801094e 0x132634d8856894f) (w 0x20b2267cddd1025 0x2f4c44744ef9df6 0x132442344fd913a 0x20b40d3898c8993)) (q (w 0xe3c197450f913a 0x2144081890c8b6f 0x17ce35085928207 0x2c02242c485130d) (w 0x1214124891d0d36 0x388c34d88d88bef 0x261434d89b08c37 0x20bc34d881e8cdb))) (q (q (w 0x176e3d985da8cef 0x9c481869b1225 0x43c0a346a194a6 0x3fc0a346c98d42) (w 0x1b244228a750992 0x7e43868a4b067e 0x3a8433686a1140a 0x2a4430d838f0642)) (q (w 0xb8415282eb004e 0x2dc42fb8a5305b6 0x6660cc84f88d93 0x238c27cc0931659) (w 0xe5c26481470d42 0xfbc0ca83551522 0x1b241758a5307e6 0x1c366a8851a8d93))))) (q (q (q (q (w 0x19b227cc4f9028d 0x32b41e881f91e1e 0x1c8e3508a91075a 0x1a6e48e869b1259) (w 0xf343368af50c35 0x1a6c656872303f2 0xbac52984f90d42 0x1214364831d075a)) (q (w 0x166c31e46c996e2 0x2cb239dc0270e47 0xd541cb84c90736 0x51c1f983ef032a) (w 0x294c54886a103f2 0x1d16581887a8737 0x132440080ff1549 0x19243ec80248eb3))) (q (q (w 0x1d143ac80f10b6e 0x186c040869b0332 0xb8417282db0cee 0x294c0fc839b054a) (w 0x2a4424286c90bee 0x294a1cdc1470d42 0x68c52645b78e76 0x13e4506819500b2)) (q (w 0x16dc33681f914a6 0x3fc14085f71522 0x1b260a386a10992 0x1a6c1e581990e89) (w 0xb84172861b0cee 0x66652982a504e6 0x37343a281530d35 0x3e4c0ca81b90cee)))) (q (q (q (w 0xa443888a7307ea 0x1b241cb819909f2 0x16dc33681f90736 0x294c54886a1028e) (w 0xe920ccc5f70502 0x6645b8439b958e 0xedc17883a68333 0xe541c7861a89f3)) (q (w 0xb545b845b794a6 0x19de7878ca88bef 0x2a440138d6f1951 0x294c0cc8a9305aa) (w 0xd5407083ee8d93 0x6443718a4b067a 0x12042f784c901fe 0x2a440ca86c90bba))) (q (q (w 0xa6c0f78d9f028e 0x2a4c16a829f00f2 0x17be3508a530332 0xfcc49986770b6d) (w 0x2a4401385ef07ea 0x6645498a5305aa 0x7f456345ef96e2 0x9b4659467783ea)) (q (w 0x17bc54883f507e6 0x2a4c52982d51b3e 0x1b446c546c98332 0x1cac47187af00f2) (w 0x9540ca8e0705ee 0x171c1aa84850d36 0x9c469e866d0c6a 0xe5c26480ff05aa)))))))) (q (q (q (q (q (q (q (w 0x2a4c2f7826d150a 0x1b243508a530332 0x12165b880251522 0x19f45b7832b0c35) (w 0xb5454885b707de 0x294c0cc8a9316e2 0x2a120a3c147090a 0x294c13682711b12)) (q (w 0x17bc54881991526 0x38451f4147828e 0x16dc1f78027090b 0x294c0cc8a93028e) (w 0x2a4c2fb8b711522 0x20b20a3ca530332 0x9d4505419985a6 0x283c0d789da84eb))) (q (q (w 0x13260a38927127e 0x128431783db13e1 0x51c73287cb0ba6 0x51c04982748943) (w 0x39242a7805884eb 0xb4c61c45b7832a 0x246473789268bdf 0x22122fbc92d124a)) (q (w 0x186e443889f0b3a 0x115a336c06d02fd 0x99c30b4457828e 0x7340e487288d37) (w 0xd5c3a946a18396 0x32f2364c22505ee 0x1c460a384a513ce 0x19ea394c0991699)))) (q (q (q (w 0xa245b6467b833a 0x1cae0a38e4f05ee 0x25b23a2c2d919c1 0x317c7cb82f7088e) (w 0xbdc5e18b968eb3 0x9c1c78f9718be 0x128c7214773828e 0x32fc0ec822908ae)) (q (w 0xefc1d282890482 0x1dcc0aa86b5113e 0x2244444887d10b2 0x22c04880931132) (w 0x292c36088c90eb2 0x3e5c17b87ff0de6 0x51c0138c5f0616 0x6541f58f9a82ab))) (q (q (w 0x216444588991c86 0x346479147598376 0x39945d785350a76 0x3fc4b681470d32) (w 0x22cc4b388671086 0x24c046894712be 0x6ec0de8e430eb2 0xb9462f8155032a)) (q (w 0x338401282a5004e 0x2bcc7e2879c82ab 0x25ac7db884306ce 0x316c29e84fc8eb3) (w 0x1d64049889d1066 0x1d66721802718be 0x1d623b9cd4b1139 0x5540ca81bb037a))))) (q (q (q (q (w 0xf8a3accce105ca 0x51c1ee43e3828e 0x164e0a3859287bb 0x19ca2c7c1470b1d) (w 0x51c33a4673828e 0x19be0a3866e8ceb 0x18b2338c1470ce1 0x51c314462d828e)) (q (w 0x1a4e0a386928c53 0x1a3a315c1470c55 0x51c2c8468f828e 0x16360a3858c8b23) (w 0xf7a348c1470d21 0x51c31743df828e 0x1e1e0a38a308c5f 0x2aba3cec1471595))) (q (q (w 0x51c3c547b3828e 0x1f0e0a38b488f17 0x1fba3ecc14716c9 0x51c73247e1828e) (w 0x20ae0a389ee8fdf 0x1bca110c1470441 0x51c3ff46f3828e 0x20b60a38b588fff)) (q (w 0x1a5241cc1471415 0x51c5b04695828e 0x214e0a38bae9083 0x1c22433c14718d5) (w 0x51c4f94709828e 0x21ee0a389f890ef 0x1afa211c1470845 0x51c2bf46bf828e)))) (q (q (q (w 0x22860a38b968aff 0x276a464c14715dd 0x51c5ff48cf828e 0x16160a3858491ab) (w 0x2eca46fc147180d 0x51c79948e3828e 0x24a60a38c08921f 0x2eda3e2c1470f89)) (q (w 0x51c60a4939828e 0x1bd60a386f49283 0x30924aac1471835 0x51c52e4969828e) (w 0x262e0a38c3692f7 0x31624cec14713e1 0x51c624499f828e 0x6b60a381ac935b))) (q (q (w 0x1c3a1a9c14706a5 0x51c64f470f828e 0x26ee0a38be0936b 0x38aa4e0c14715ed) (w 0x51c72749c3828e 0xea60a383a893b3 0x3892402c1471009 0x51c71049db828e)) (q (w 0x27ae0a389ea93cf 0x2e0a301c1470c05 0x51c1c849ef828e 0x27c60a38c9c8723) (w 0xc24f9c1471cad 0x51c65d4031828e 0x282e0a38c9893f3 0xe12186c1470619)))))) (q (q (q (q (q (w 0x51c5d84385828e 0x14c60a385309463 0x308a462c1471189 0x51c2f44a39828e) (w 0xf860a383e08bd3 0x9920cbc147032d 0x51c3a64265828e 0x1ff60a387fc8e9b)) (q (w 0x246a51fc14715ad 0x51c3d8491b828e 0x23c60a388f08f63 0x2a0223cc14708f1) (w 0x51c0df4a4d828e 0x294e0a38b9e837f 0x15ca50dc1471435 0x51c5464573828e))) (q (q (w 0xcce0a3833294b3 0x29420d8c1470361 0x51c1374a51828e 0x22360a3888c84df) (w 0xc02093c147024d 0x51c2554301828e 0x51e0a382f48957 0x24d217aca0f124d)) (q (w 0x6dc5514a0f93ae 0x2a066708cb694bb 0x299c08f854b0e19 0x2a12386c38b14ea) (w 0x2afa070c2d501c2 0xd7c51841e183c2 0x19fe291867e951b 0xb3e16782c90019)))) (q (q (q (w 0x2a3e34a85971d25 0x3422548c96312ca 0x9c16a8d611906 0x18fc3474aa5800a) (w 0x2a9449d8eb1076a 0x17fc2cb881d1362 0x1fbc34a87f10f7e 0x181412c82570c3a)) (q (w 0x136231fc271047e 0x187c5628563081e 0x1366030800b04e2 0x1a3a557c27104b2) (w 0x2a94325893d076a 0x964302861d1372 0x1fbc3f8827104ae 0xbfa55fc63f124a))) (q (q (w 0x213c4668897011e 0x242c2be8a670d6e 0xbac17b82fb0ace 0x24f44c38eb10d3a) (w 0x18744dc8469154a 0x231c4a88995158a 0x9c412c804904ae 0x249441c877914e6)) (q (w 0x8fc54889a9155e 0x2afc4db8b070c0a 0x33cc2bd42ff8c7e 0x30a42898d350c62) (w 0x28dc6d5844d0542 0x174005859b041e 0x373a02ec27104ae 0x32fc1d2851386aa))))) (q (q (q (q (w 0x19e231fc72f0d82 0x2442149ccd70526 0x1f9a245c92b0916 0x1a3a466c6710fde) (w 0x85c1da87ef0fe2 0x5d42e04a6787a6 0x192c53388cc82eb 0x399c379448b8916)) (q (w 0x24b448989c505ee 0x18fc379448b8916 0x24b4489894505ee 0xd546e789428c7f) (w 0xbdc65f86ad074a 0x19c4289868e919b 0x377c48888fb0a27 0x277c3ed87f1119a))) (q (q (w 0x1ffc3f7872f0d82 0x1fc428948cd8de6 0x1ffc3f7864b13be 0x18fc466892b122a) (w 0x18c46b081ef0916 0x131414981750b8e 0x187426c856300ba 0x2c1c11f86050c3e)) (q (w 0x95c03082ff0b36 0x18c42e0405d84e2 0x17412c41759b26 0x248a02ec02504e2) (w 0x3502138c92510f6 0xa4e44a8897153a 0xbc469f831713f1 0xfd217fc6f30d82)))) (q (q (q (w 0x13660de848b85a6 0x198a289c5c91b15 0x131420b85050a42 0x3dd447c450581f2) (w 0x5a230fc9251246 0xbdc47a4169895a 0x3dd447d463191f6 0x246231fc93b127a)) (q (w 0x2336493891d0d4a 0xd7c533c2f70f85 0x2a4649f8851121a 0x2a96439819d112d) (w 0x64a557c2f71471 0x6744414abf811e 0x2b1e35288fe958b 0x2432565c4091fed))) (q (q (w 0x6ca56bc8ff0d4a 0x17b44f341b38ade 0x2b1434c45ed9212 0x244c43085231206) (w 0x24442728b30958b 0x148c3d94aeb8a46 0x23ea576c5651206 0x68c0d4883b187e)) (q (w 0x35f401f8e4695df 0x204c0bb83cb1902 0x69c577883b11f6 0x2b1457681a30352) (w 0x241c4e888831206 0xef41dc86ea82ef 0x2cc46fe866f0452 0x148c45289051bbe))))))) (q (q (q (q (q (q (w 0x6a4375c9131222 0x1fbc3d987e70346 0x240c291856502ee 0x1baa0bbc8f91106) (w 0x240c29187b30346 0xfd2375c7ef0fce 0xbc454b4aed9af6 0x2efc13f85d30c26)) (q (w 0x1a3c576890d18ba 0x24141f883ad0796 0xd5411488fd114a 0x2cc42b585670cde) (w 0x23ec37589131bbe 0x24444818ac50a46 0x1f6c3f787f10fce 0x2b5c48145d38ffe))) (q (q (w 0x244a375c5230c27 0x1f9c488866f0c96 0x26ea54bc7ef0a46 0x19a43af83b1168a) (w 0x25e326864f012e 0x241435c8e771225 0x19a648188fd114a 0xec460c82a50c75)) (q (w 0xdac1b886eb0cd2 0x171c21f80971056 0x1ecc24c8471152e 0x1e642e981a90fd2) (w 0x241448887ef0e8e 0x240c29188fd114a 0x20ea04bc8f91106 0x67448145d398de)))) (q (q (q (w 0x204a334c8611106 0x39bc61a46eb9afe 0x243446d88ff18be 0xc4c47d82e505a6) (w 0x241c0a589e1108a 0x240c1528913032a 0x2bb618988fa952f 0x2bde0788aef9afa)) (q (w 0x2f40618075152e 0x2bb254bc669032a 0x19a40ca817307da 0xc4c1fa88fa9607) (w 0x2de05b8195160f 0x2bb4589c3cb1af9 0x241c0a589d10172 0x2ec57b8669032a))) (q (q (w 0x19a40ca8a97016e 0x2dc0588b06816f 0xac45340b1832a 0x29aa05cc05b01be) (w 0x19a40ca80c51626 0x274405583f493a3 0x229c06f831311f6 0x6540a0802b0162)) (q (w 0x5dc012402b816e 0xac034805b02f6 0x2dc33481950296 0x65458180c48057) (w 0x3c4577802b0162 0x60a015c6690056 0xe4c6be8c8102de 0x19a40ca8907071a))))) (q (q (q (q (w 0x321c039813f0272 0x2ae015866915da 0x19a40398c8715d9 0x9cc1e740b18056) (w 0x2ec05c8178816f 0xe341c98d7d1902 0x2bb40988669032a 0x3e02058c02b0162)) (q (w 0x23ec1c98d7d1902 0x2ac05883250626 0xae33481950056 0xfc3348c8115d9) (w 0x305c33440ab8056 0x2c60158041120e 0x3c409d8d7d07d9 0xfb205cc669032a))) (q (q (w 0x60c03980b3190e 0xc4c47d80b90162 0x19a40ca802b0156 0x1e1a015c5d30dd6) (w 0xed451840ab80f2 0x2c647c802b1226 0x2e636f8a87063d 0x4e63a48a710d1d)) (q (w 0x1f7c3dc8e1908e9 0xd5c1ae86ef0d72 0x5de1558ee482df 0xd84338874b07bd) (w 0x174e30a86928627 0xcee19d8e810671 0x31230ac5711431 0x52a16ec2dd00e6)))) (q (q (q (w 0x32334cac30072 0x42375c38d0726 0x3412008c8bd034e 0x32bc65346ef8962) (w 0x1cac1c84749800a 0x1d2e0a681788e57 0x1acc0f882af051d 0xa323efc1891202)) (q (w 0xe8418883c904c6 0x166456e86428793 0xe94464824113a3 0x1ad43d487430792) (w 0x61c0ab81f903ee 0x1cac3e1833f02b2 0x1b04397871305ee 0xf263ff87db0de6))) (q (q (w 0xc5c65f8cc50c85 0x1ad43ef87a90622 0x262c4ec8241048e 0x42c08281851472) (w 0x1c4c39787db0792 0xf2617b86f30ffe 0x8823a1c3551885 0x10fc3ae87a98f6e)) (q (w 0x11c42b389df0cde 0x377c3d987ff10ee 0x24142d8863d1222 0x240c291802b11fa) (w 0x21da3efc59b121a 0x240c291802b0932 0x148c2f68844952f 0xd544dd88fa95db)))))) (q (q (q (q (q (w 0x2cfc75082a505ca 0x2a5c20a84f515da 0x2434483854d0a86 0x23fc25288130946) (w 0x240c291802b10ee 0x306451f8f3c89eb 0x2fe415288db11f6 0x22944828b3f15d2)) (q (w 0x1fbc3a3802b11fa 0x204c27a84530bda 0x128c252849f121a 0x21dc3d98a9711fe) (w 0x211448185230056 0x241c2a6883b0a86 0x131c273842288a7 0x114e229891289cf))) (q (q (w 0x13d621f841d0b69 0x9fc79e831106e9 0x1d7439b87b70442 0x2cc4337843f0452) (w 0x229448285671bbe 0x11c4481852311fa 0x377c3d442299222 0x244447e89051cd6)) (q (w 0x267421f879286eb 0x241457584e50f3a 0x277c562816311fa 0x1ecc43b84710ffe) (w 0x244401585231206 0x13940dd8d7889cb 0x2b1448389e1012e 0x148c481887708a6)))) (q (q (q (w 0x114c04b44e58056 0x25c0db8d78812f 0x21dc56284e50aaa 0x114c48185230056) (w 0x4ac2cb8228812f 0x101c3c28ab51596 0x24444ef866f087e 0x23f4234890510ee)) (q (w 0x1ecc2b387ff0fb6 0xac29189031bbe 0x242c04b8c1f09fe 0xac56342299226) (w 0x21a221fc9030a46 0x114e21f89130fbe 0x242c3ef88111211 0x1f6c3d682290cca))) (q (q (w 0x114c4168ae70ffe 0x101c3c28e6b0f6e 0x21dc21f88ff093e 0x148c3d98567120a) (w 0x11a448989030056 0x3c4a114c8fd012e 0x120221fc5c711d6 0x1294486881305ae)) (q (w 0x229a229c8ff0946 0x37ec272c15f02c2 0x204c16b81b7170a 0x159435284a5121a) (w 0xac43b84990f66 0x8a456288ff0a46 0x103c20485530aab 0x2fa2a9c903012e))))) (q (q (q (q (w 0x1e4412c829d045e 0x243403a809b05ae 0x23fc0d886a51026 0x20ec2078409000a) (w 0x8be01588770932 0x1c2c16b82190e65 0x8bc6bc802b15ae 0x152c43b849908a6)) (q (w 0x2b1401585230aa6 0x86611480971206 0x86404b85551595 0xc7418240979206) (w 0x8a601586128433 0x75a01dc03b0281 0xb2c79a8b81064e 0xd841ef422f85a2))) (q (q (w 0x1bcc3a883dc853b 0x2f242fa8c3c8597 0xf76252859285a3 0x2512229c7f10d21) (w 0x20b22a9c3c515fe 0x17b6674855594e2 0x12fa2fac607151d 0x10343198d9f05ae)) (q (w 0x10362d685ab0822 0x236468381d51ce1 0xa940f581e903ca 0x233a208c9211b3e) (w 0x7ac0f28d0703aa 0x48c50044bf83d2 0x29440508e768b5b 0x253445f859f0c0e)))) (q (q (q (w 0x79468382bd1306 0x10444cd81e903d6 0x341c5268a9b132e 0x10444cd89211306) (w 0x7ac0f481e511b2 0x1fbc3a387cb03aa 0x7ac0f481e51c5a 0x2a4c15984be8c27)) (q (w 0xd5433f8592897f 0x294c19c81d502d2 0x170448381ef05ee 0x167c2d785a9146e) (w 0x184c4a688bf0b56 0x9fc4d188391486 0x1cbc5af86530ace 0xed44cb85ed0de6))) (q (q (w 0x10444cd89211a0e 0x7a40f288d91306 0x10444cd84bf03d6 0x79468388d9076a) (w 0x9449081e903d6 0x10461c58a3a83ab 0x12cc2b38c5d0c5d 0x37f413f868f0ea6)) (q (w 0x2d0426c83ad1046 0xd6c0d9884b10de 0x32e4325836706ca 0x253445f859f06aa) (w 0x1f2c48382f711b2 0x9449087ef0fe2 0x9c0f486f30d82 0xa040f281eb03aa))))))))) (q (q (q (q (q (q (q (q (w 0x190c735830e8967 0x17d42cb80a1048a 0x22fc2cf89970c0e 0x1f2c17b88d9129a) (w 0x1f6c01289210fde 0x170471681f50ffe 0x7a42d485ab03de 0x9c48381eb03ca)) (q (w 0x33c35a430f83aa 0xef4126864703b2 0x17b42fa85970ca6 0x253445f859f0686) (w 0x754013890705ee 0xc3c4cb87ff0fb6 0x7bc2e08e2d03ea 0x32fc00e85a90b56))) (q (q (w 0x1cbc48384b31c0e 0x248401380250de6 0x7ac0f481e511b2 0x1414356430f83aa) (w 0xcfc1aa8cb91532 0x309c71681f9197e 0x16ac2d4830f1526 0x241c01282f711b2)) (q (w 0x1eb4379872f1242 0x9c0f487ff0fb6 0xc3e0f281eb03aa 0x309c71688b1132d) (w 0x367c20682a51526 0x1bcc389830f1336 0x241c2d585a91242 0x7a40f281d5004e)))) (q (q (q (w 0x22f20eac98303d6 0x37ac41c41e5945a 0x7ae0db8cce83d3 0x204c4128f75104d) (w 0xd0e27589c4861f 0x103649a888d1285 0xf162a983c51229 0x2c22259c6870749)) (q (w 0x225c40588991bea 0x13ae0dc817a897f 0x20f2008c0110edd 0x20ba282c8850346) (w 0x20844068827028e 0x11e22a9c8151032 0x167e44c88870416 0x278403781b91545))) (q (q (w 0x4a4099816103aa 0x4ce0138005024a 0x6e411ac23507e9 0x9c0028125026e) (w 0x16ae0ea8bea8b53 0x9c1848661065d 0x11411d840b1882 0x5e4036800d00d2)) (q (w 0x6e409b85a90b56 0x4cc0138005024a 0x2c7c375404583aa 0x4940dc80450296) (w 0x7540998027000a 0x270438986f2808b 0x754549859b0e92 0x5fc2ae8064826f))))) (q (q (q (q (w 0x1b41358fc7013e 0x52e0dc83ed058e 0x9ae0138465026d 0x19209bc06f026d) (w 0x9ac09b806584ae 0x3416682a501e6 0x6e409883ed01e2 0xa3a09bc1d5004e)) (q (w 0x1de438984951c1e 0x4da12bc8390de6 0xb34549809f19c2 0xfb40a5800d1bca) (w 0x3c409881b90252 0x9c0028125008a 0x105c12b413783aa 0x9c152823708b2))) (q (q (w 0x2dac14182b48297 0x2a044e084bf061e 0x1ffc3d68ce1004a 0x8f42e386f30e26) (w 0x14013821b0296 0x13045498ce10b56 0x10ac2f3414b9b82 0x52e26085ab0296)) (q (w 0x52c20a846500c9 0x12c40ea83cd013e 0x4c409981b90252 0x1409280f3025e) (w 0x4dc0b985ab004e 0x4dc2d58b53008a 0x4940dc80450262 0x1160b08027000a)))) (q (q (q (w 0x6e4032c3931491 0x4a62d58b40813f 0x4c4375806d1aad 0x11404f85ab0252) (w 0x9c00281250372 0x324681404583aa 0x4740ee409f83aa 0x19d432583428253)) (q (w 0xb94702412f8ce2 0xb6c6b841318376 0x4de0ea84148267 0x3a0a5c1d513c1) (w 0x754006400f83aa 0x260ea8008801b 0x305a0b9c1d50a85 0x7542a641dd83aa))) (q (q (w 0x8de0ea8d028437 0x382a135c1d51be1 0x75411842b583aa 0xc260ea8c328463) (w 0x3dc2187c1d51965 0x75422a432f83aa 0x10560ea89e88817 0x13ca22ac1d51585)) (q (w 0x7540eb445983aa 0x12fe0ea8b1a83af 0xe02167c1d5059d 0x754334438183aa) (w 0x13ce0ea86ea8983 0x8da0eac1d5045d 0x8be58e83f5045a 0x380a2a1c6770679)))))) (q (q (q (q (q (w 0x153c1fa83f1059a 0x24740a981968a9b 0x388c2a785b710d6 0xf4c1c78397072a) (w 0x54c4c54197804e 0x21ac012855d923a 0x65c1f8854d075a 0x65e44780271206)) (q (w 0xb4c03c88010f0d 0x26122a6c29b0546 0xa9414a8d0f1d06 0x165458e898d1312) (w 0x2ce42a6823f0bfe 0x1f2c573833d03de 0x1ffc3f7882d1496 0x240c1c6884701fe))) (q (q (w 0x65c0138987111e 0xeb41f9429586aa 0xb1c4c7802504fe 0x261c4c482951c46) (w 0xa561168197131a 0xa941698dc115f9 0x9413f83ad07da 0xa544c787ef0f96)) (q (w 0x261c4c48197131a 0xa5617b8024832f 0x27c43581530e4e 0x223c01389030732) (w 0x7bc48e8355075a 0x8b4711826d0536 0xb541f98b1d07ea 0x34f40b54399832e)))) (q (q (q (w 0x388c31a826d0732 0x2c741fa822d0646 0x9c0cb82d507e6 0x292c0ac8542832f) (w 0x24743ff87c310a6 0x240c4c0894b130a 0x29840c8432384b6 0x31d414d807903de)) (q (w 0x211c07f83230cf2 0x240c1aa830f072e 0x65c0ca888f004e 0x1214542430f85aa) (w 0xc3e16a8027061e 0xc4191c3370ce1 0x1e40c880250c96 0x171c6b68a7313be))) (q (q (w 0x3d9c2f888390ffe 0x6544478903131e 0x263401382d5032e 0x9b40b54031861e) (w 0x9c16a8f670062 0xa5426d4031950a 0x2474435816b80f2 0x240c3f687d3131e)) (q (w 0x65c0ca888f004e 0x5ac14f4295950a 0x5ac11f894082d7 0x24741e5886b02a6) (w 0x240c4c78af51c46 0xb540cb8195111e 0xc454283ad004e 0x192c0124031852a))))) (q (q (q (q (w 0x7bc42380ff13d6 0x388c71885c71c3e 0x9c44789031a12 0xf9c1aa830f131a) (w 0xb540f0898f032e 0x262c012416b8062 0x21ac1df81531206 0x24740b58ab70192)) (q (w 0x9c187888f131e 0x165c16040318062 0xd8c1ac82010d66 0x9417b8e07067e) (w 0x63403e86af0df2 0x6e40dd8847103e 0x2ccc0ac815710d6 0x252c45d88530f0e))) (q (q (w 0x65401389031302 0x292c41c8a73123a 0x26244168ae70ffe 0x3e8440f407d930e) (w 0x29cc07f8847037a 0x9c481883900fa 0x223c140895d123a 0x1bba018c031032e)) (q (w 0x1f60dc80c91d7a 0x180a0b5c3371375 0xffc1fd8a930492 0x153c1174197922e) (w 0x8fc32e849683c3 0xa5641c86030ef2 0xfe40cb82d5128e 0xa520cbc3ff07f6)))) (q (q (q (w 0xa561ff83fb07f2 0x18145a38b9d12ad 0x12447308499014e 0x20b43bc8ae7092e) (w 0x24bc1fd83f91072 0xa9416b8819032e 0x5b444440a7852a 0xfec1fc8e8b0ef2)) (q (w 0x65c0538a93052b 0x3af404f40a7928e 0x57c0be409f82e2 0x29c4a8417183ba) (w 0x124459b85fc814f 0x1eb43bb87bf0b6a 0xfec1fc87ff0d2a 0x2544053894f07fe))) (q (q (w 0x97c12940a7928e 0x1de44e5894a832f 0x29c4a983fb07f2 0x20b2053c839128e) (w 0x941fe83ff19a6 0xb061d9895a84a7 0x6a4467839f122d 0x94c4a5892f1112)) (q (w 0xc3e05388fd004e 0xa9414382a111c1 0x1e42dd81ef061e 0x1ffc3c388530f5a) (w 0x22240d483ff07f2 0x29c47e8027125e 0xa1e07c894f1296 0x1ffc17587ad1425))))))) (q (q (q (q (q (q (w 0xfe44a7828704a6 0xa1e05388fd07fe 0x29c47e80270529 0x3e40554295928e) (w 0xbac11f8a6d152a 0xffc1fd82530c06 0x9c49788890352 0xa1c4a580a711fa)) (q (w 0x29e4a8829511c2 0x378a055c1bd1871 0x18e2129c0a701f6 0x15474c42878612) (w 0xc34065801f0876 0x24c4b88b9b1512 0xad2065c0a70946 0x6944dd429586fa))) (q (q (w 0x131428e430d857e 0xc3e2da8647082e 0x2df219bc1a3131d 0x1e445a876f194a) (w 0xcde19b889e86b3 0x24344de8297124d 0x11e21b1c9bf127e 0x26d21ccc9671bc2)) (q (w 0xa3c0e4816b120a 0x296c37989390126 0x24020b5c0a70d2a 0xf9e053827500a6) (w 0xfe608581fd1649 0x173c2da84390cdd 0x168c2d085b487f7 0x73c7ab88c287fb)))) (q (q (q (w 0x223444e43ff8392 0x15bc1df8740890b 0x150e50186f28923 0x2f5a2a6c1bd0bdd) (w 0x124c24b86af093e 0x20e43c387790216 0x29c51045a9814e 0x16be7088d628b57)) (q (w 0x3a2a2ddc1a71131 0x26222f3cd1d0ef2 0x17b643a8899033a 0x17be49f82f51461) (w 0x232c4df804b1311 0xbdc43a88991332 0x2434053815f124e 0x89456f8d468be3))) (q (q (w 0x132453982f104ba 0x214c45089410bde 0x22644cc88cb1072 0x6bc17a8875124e) (w 0x940d7c0a7127e 0x57c0a680c7004e 0xd9435d89bc8993 0x1aac35981f5197e)) (q (w 0x1f94085804f12f2 0x21442f688531a8e 0x292c1dd83b711ba 0x1ffc45089d914e6) (w 0x232c06382f71072 0x39c06f814d1332 0x57c43a89271132 0x29c264890d1356))))) (q (q (q (q (w 0x29b42f840e7804a 0x37e07380e501be 0x37c549827512cd 0x17b444c814d004a) (w 0x8945c940df82be 0x1d443608c1907be 0xede4ba893e81cf 0x13264f8848d10ed)) (q (w 0x214408087870f3e 0x17be4c481a912f2 0x249c17a8ced1141 0x2cac0d642f5804e) (w 0xd041c58e331312 0x6dc04285790816 0x1c0058c9701b6 0x17c606f8303004e))) (q (q (w 0x20e43bc8dc118f1 0x2aa2309c9671356 0x20c0058613041e 0xbd42f88829026a) (w 0x22644bc896705d6 0x37f41c589bc85eb 0xed42b285790816 0x21d40db89bf010a)) (q (w 0x1bcc52787f50582 0xbd45498427105a 0x36c17580df1132 0x249c003800b192e) (w 0x9c49f8303004a 0x20c26d89be85eb 0x259c49388751132 0x3afa181c1951052)))) (q (q (q (w 0x1bd438882b70576 0x43c04183b51876 0x22644df893f1312 0x2b540ca83030372) (w 0x266446580071052 0x29c4868967124e 0x6dc6ac8874856f 0x17b46ac42bb832a)) (q (w 0x504020817110ea 0x325c06d82eb0576 0x26fc44c80070016 0xbac15b8899021e) (w 0x1c0058c9701b6 0x78c10c890d124e 0xbd4182831b0616 0x2ca467a42b792f2))) (q (q (w 0x26f419f8b6b0cfa 0x8543ff87d91496 0x214417580071526 0x25e415b8103121a) (w 0x856182831b03c6 0x26243cf81b11051 0x259c42883ef05a6 0x40c18d82151522)) (q (w 0x944938219060a 0x125a081c2b712f2 0x36cc2d583411ba2 0x19444de860d0bf2) (w 0x31c3488b350d26 0x2c64b89991196 0x9c49f83b5000e 0x8564d98927049a)))))) (q (q (q (q (q (w 0x36ac6c28a69174d 0x158c23384090862 0x26fc75882150aca 0x1fc43bc8ad10b36) (w 0x37c3f78839105a 0x3a4003800b05d6 0x25e44b38025124e 0x40c013893f056e)) (q (w 0x29cc2c08898842b 0x24fc10a8a931d16 0xadc4288103004e 0x15ea081c96712f2) (w 0x3ac47c58a930dd2 0x16c42cd89bf089a 0x9c47b8881127e 0x325c49382eb0662))) (q (q (w 0x157a10ac0070016 0x2a9c42842bb8456 0xed415d854b1312 0x243428d89bf0a46) (w 0x37042c942bb87a6 0x65416985231312 0x24fc1f883ef0a36 0x1fbc3a387990576)) (q (w 0x1d6474442f5924e 0x24fc1f883ef1f16 0x1d1c52d8a930576 0xc6c3f7869505ea) (w 0x40c10a8219060a 0x3a4003800b192e 0x7f435a40e9924e 0x43c5ca833f15ba)))) (q (q (q (w 0x33b40d74103814e 0x2b4c77588de835f 0x866053869514b6 0x68607f81a10e49) (w 0x3a607483210609 0x12fa0d0c35f0341 0xaee0dc8b410962 0x85449f82b70bdd)) (q (w 0x22644b380e9004e 0x150c2648a2e81d3 0x68c49f8027121a 0x21442f7879f0202) (w 0x26244bc889912ce 0x107c37d86be842b 0x1bf456482010936 0x23c26486b50d6e))) (q (q (w 0x24e4429878702b2 0xade05388390ef2 0xbd621382bb1525 0xfb2181c3ad0749) (w 0x1632156c29b055a 0x2d424d89bf1cee 0x232c4f885090832 0x29c41c878f1332)) (q (w 0xde41858f62860b 0x148c1c1852b1ca6 0x3a7c6318731060a 0xaec54981f716d6) (w 0x3f1c17a839102b2 0x6a40d3893f1052 0xcfc43a821f056e 0x29cc525835519b2))))) (q (q (q (q (w 0x20e43ff87c30f32 0x266446580c70fde 0x854095898912ce 0x9449382f70662) (w 0x29c44c8979021e 0xa944768e328577 0x26d40db8041139e 0x2a4c05184270fea)) (q (w 0x2664465800b000e 0x9c49f81171132 0x18940d642f5814e 0x1d452e430594da) (w 0xbd409b84270fea 0x3ac18284d51526 0x6a437981af01de 0x24340138117127e))) (q (q (w 0x1c4c482150576 0x226401280df018e 0x39cc621411781d2 0x37dc07789bf06aa) (w 0x38f449f81af01d6 0x37c063800b004e 0x1d1c08b84d701d2 0x31e49380250fde)) (q (w 0x68c5ab848b1525 0x20a41aa81bb1312 0x67c3e18a9110ea 0x226442880ff1796) (w 0x243417b883914e6 0x21d44fa89be81d7 0xbdc07584b901de 0x20b452780c7121a)))) (q (q (q (w 0x94493896701be 0x45c26b80e91132 0x37e08c851a818f 0x1ac2074c0a70495) (w 0x29c00140eb814e 0x45e05386b48007 0x23420cfc0a70d6d 0x29c3c94215814e)) (q (w 0xaee05384068497 0x25ca17ac0a70eb9 0x29c3af4305814e 0xc8605386f08637) (w 0x1aba1a0c0a70d55 0x29c5d64383814e 0x7fe05381fe880f 0x314a204c0a71469))) (q (q (w 0x29c631440b814e 0x7ce05381f28917 0x39aa26ac0a710b9 0x29c71c44db814e) (w 0x16060538e768abf 0x15f2025c0a70095 0x29c46a457d814e 0x17be05389008b57)) (q (w 0x15a22f8c0a71d3d 0x29c7804569814e 0x189605387c48c27 0x26d2319c0a71e19) (w 0x29c66e4639814e 0x13ee05384fa8cbb 0xea2330c0a71291 0x29c73443a9814e)))))))) (q (q (q (q (q (q (w 0x53e053814e8cd3 0x150233ac0a70d79 0x29c5644541814e 0x25605380948cef) (w 0x17a20b4c0a702d1 0x29c1f045e9814e 0x996053826487c3 0x23c233cc0a71235)) (q (w 0x29c52946ab814e 0x1ac605388b88d5f 0x15ca09ec0a70279 0x29c26e4573814e) (w 0x1ad60538a5889bb 0x51a0c6c0a70319 0x29c0934147814e 0x9be053826e824f))) (q (q (w 0xe6a35bc0a71e79 0x29c523439b814e 0x12ae05384aa8d7b 0x1e5a053c0a70791) (w 0x295c49f43c9818e 0x1bae0138c808dd3 0x1da2022c00b0089 0x168c09e405980b2)) (q (w 0x1bbe0138a2a827b 0xa32378c0271641 0x1c9660c87118742 0x29cc3a88713031e) (w 0x12f2393ce8b0de6 0x240a1bfccfd06fe 0x23e443089130cf6 0x7841e844bd9216)))) (q (q (q (w 0xf461698e5b163a 0x24f44928297136d 0x202a33dc9b91216 0x22722a9c8290aa6) (w 0x2264405889512c2 0x37cc4fb8f988e63 0x1cde0d38899112e 0x5fc1fa83cd09e5)) (q (w 0x21646e1889e8e83 0x14941254749911e 0x1afc3f486fb0a52 0x1fbc3cc86950eee) (w 0x1d6607c81908ea7 0x127c18b82631779 0x20ac4ce8ed91376 0x333218bc1a9111a))) (q (q (w 0x11547a1475d8b36 0x2ec16f82d911b2 0x20bc4a2803900ea 0x263c36381a70352) (w 0x12523afc89f032a 0x12fc06c47699996 0x1d7c05d8a55007e 0x215c0d48945032a)) (q (w 0x69c41780750346 0xfe363889f131e 0x13ac1d6856d1259 0x29542bc80ef01b2) (w 0x9c48980750136 0x3664a286f30d82 0x654060847f007d 0x263c0d3882f00ea))))) (q (q (q (q (w 0x26fa01fc6c7113e 0x1d7409889b111ce 0x36454980a30046 0x215c3638195007e) (w 0x26e40d3882f0346 0x9c48987ff0f5a 0x227c4c781a9128a 0xa32011c025138a)) (q (w 0x24c249862d0bf2 0xb4c4df8a930946 0x1ddc01182a505ca 0x1fbc34a87130f96) (w 0x20bc4b689b90de6 0x263c0d48945034e 0xcb46eb4023913e 0x146c33e8145007f))) (q (q (w 0x215c011854b072e 0x263c0d481a3128a 0x2952011c89f032a 0x3cc06e8137085a) (w 0xa42698a548147 0x28c69d8143026e 0x654363851f0a36 0xcdc42b80230296)) (q (w 0x20bc0d3898e8047 0x1a52011c89f0046 0x28c2051cd8b0f5e 0x1ddc34a40d986aa) (w 0x1294052844918f2 0x11c43aa40dd92fe 0xdc43594145886e 0x319446789bb0786)))) (q (q (q (w 0x2b6a196c7ef0e8e 0x30c4319447f8136 0x117c58244bf883e 0xe9402983a689a7) (w 0x228419a8852874f 0xb3c0788a6a866b 0xef41308692859f 0x13ae1a086b284c3)) (q (w 0x27a2b6cb1d1899 0x16ec414409f85aa 0x153c2588fbe8b77 0x26c57d454f9d7a) (w 0x24540d488848137 0x227c0d489448ebb 0x37ec0348a2c8ebf 0x20dc51281950182))) (q (q (w 0x28641848a190136 0x381c1eb83a48137 0x1ffc3798a4b0d82 0x181c3d040c185ee) (w 0x1e7607c833e8f27 0x12da3cfc127151d 0x20e23bec3210efa 0x1bca3d0c41f11ca)) (q (w 0x36d448647a98e5e 0x1f162208da08f7f 0x30641f18e170622 0x2e023e9c7470f32) (w 0x3b223ecc48102e6 0x5cc79a47df8bba 0xc9c3ec47e98902 0x23cc65143278fd2)))))) (q (q (q (q (w 0xd540f783388fd3 0x8fc1f7829b0673 0x1cf457283ab075a 0x19c21d5c2f70e5a) (w 0x11b435f43ef977a 0x20e43bc849b0926 0x18b413487d28e7b 0x3ec08b42698c5e)) (q (w 0xb5c0b58a928c5b 0xe0c08a47ed854a 0xec410e88ee822b 0xa745a38a1f075e) (w 0x84c21785c48feb 0xb241638a189023 0x3224645807c8593 0x12c41f982d30592))) (q (q (w 0xe419242c9832a 0xb5c04d4325823a 0x20667b988848137 0x208e42a81a31139) (w 0xac1b38b31066d 0x208c3b98025004e 0x3f347d643378346 0x6ac411cc7b1ad6)) (q (w 0x6540d183371002 0xb4c096856c8357 0xfb2096c801032a 0x129a19bc2df072a) (w 0x169c35941ab8356 0x90412386430682 0xc2253c1cb05ee 0x31ec50e456d8356)))) (w 0x414c1ab032a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413281),(10,1035928528602734689),(17,968356392518778913),(18,114),(19,1581239),(21,12214255649),(22,19647221536770239666315286),(24,12953444448),(25,127005874454574),(26,109413756493959),(29,55616823422429918951276679),(31,16443400341),(33,103367622153040725921095702),(34,106113409409163),(37,309515236545769524621889232925),(44,10470228001),(46,1941675),(50,1085473624411078809),(51,123323051687096784127180818),(56,72845898136035275971076235),(62,869290945887281182),(63,103375628089503363965288518),(66,66498004439264813470924948),(74,193132550029904561722414415878),(75,119309226369078),(77,596751179088330802360975368225),(79,1085473624813707417),(80,13577312604388663763017),(81,517972787999858726),(83,1382802750975056106364868270753813430200950812),(84,1116976274834145337),(85,1121502421899747473),(86,4381495708741934918596408827347078),(87,111830250518345513156714546),(88,100059920662582),(90,2332724718724998253256490438705158),(91,105565801316529),(92,1022603762376443580140264611857),(96,34759015656392788417978390),(99,16107331696),(100,869290946961055897),(101,153825078034754829045910159355506726273055),(105,9150148076491640414263),(108,101709188136992),(110,7895764966532841070609),(111,972895731106128019),(112,9187564043224099520687),(113,120959970500755),(115,71946777714161043026866710741162213408),(116,264949393471234821048244518918),(117,1787947744971800582),(123,12282355847),(129,421969577030705656456758333513648002187274),(138,212942008510136900825406062598),(139,1823976541990764550),(147,168799163856272483143475468774585410043938),(148,7932879158553416450186),(150,75262753502447621003026456),(151,113648177592672550789120056),(152,8892253987565024190600),(153,1085481873164476589),(154,9866182799),(155,14228750536),(156,1445724207648178236),(158,4132543599405718667321),(162,2028471242300673572443619741220870),(163,2535581007247792588184223685558303),(165,119311441690777),(167,1012721392360838498943123038222),(168,309519165923789313519502458912),(170,9187347842953120178191),(174,10404224894390000377866),(180,2292159902540046377447467346436130),(181,55009039670789640770813983),(182,12322780866295170981919),(183,276899572657911084732245871725231149004965029429477410),(184,7379544394185233825939),(185,136903762043084),(186,8892398123648451731622),(187,32702437332454480851705718958408879864043574444066),(198,963203790936997240536834424849),(199,1288047087694594062),(200,1288047087694561294),(201,1288046537603203086),(203,2150183024433192946639856491315210),(204,9150454352606544199696),(207,1841990940500246534),(208,37783174906860529969782809),(213,106113073422369),(214,9150666050926625734753),(215,8855301932278665314322),(216,436897547668365329),(217,4612231017210728374301),(223,436899746691670033),(224,515041091275998237371667669128),(225,96218408640561),(227,80273610948643),(232,8117432186925086769185),(233,64986515114354248252702858),(234,9187564043225642967215),(235,9187564043223227007144),(236,14905419600110310195234),(237,92918531571846),(238,14832697501),(239,99515601338502),(240,869291496851112093),(242,864771402066083873),(244,47834259308566),(245,66496713050082214595928203),(246,194621209362531),(249,255045873156951779398740230154),(255,465561775549407417096910745160570840039455),(256,10847144907794660253702),(257,10847144912192706764806),(259,136352327729185),(261,1116998272918429726),(264,1040455773166362759),(266,1012721393541430119660534218762),(267,1116998272918437945),(268,145657469710611690690499720103245050535954),(269,136903761952921),(272,931039717331005828323848421448),(276,131953609867318),(277,9150666030035837517881),(278,12416573609),(279,869291496851210400),(280,8892118859784725340299),(282,869295894494969993),(283,810744701695393960),(285,128102769434758),(293,37480390175749196260900892),(295,247605539200129040543652315146),(296,10994736874783114616842),(297,15089589791725851959306),(299,69519949603010464140615694),(300,11544125578),(304,114859537981668596111482906),(306,47688082829932397421023843468236267546),(308,37637770661741593314939815535254050536326334529568),(309,995413729243398294),(311,20771641853318679663110293528640749585),(312,1035891140911906854),(314,355810211233259546),(315,1121528813870252205),(316,1012669107979486758199131250722),(318,824254950284402785),(319,4612231017211802509372),(323,1085497266796888209),(329,109416272695371181439967262),(330,6826119560573819879577),(331,96718677800160054364004384),(334,11806461178467179749408),(342,6369154516018870414313640757256242),(346,98967590625448),(347,1115169303941853391809273635642691675551350802),(349,1805998431794724936),(352,11584848044704326213661),(356,7121289985399368458273),(357,35738154893360),(359,3813531289156718643737033710862475),(360,1121528813870399702),(366,72845455256526777952116872),(371,96768768434215),(372,1080969475833340048),(377,4612194960923368349713),(378,1824012830304206920),(382,11289668611578937106450),(383,4243233067197262110767),(384,7708108006276379231926934898696224),(385,1414234190802993194),(386,1747451636638908488),(387,12081062034),(388,132505379938449),(390,508942495779119121),(391,61484056442545548688442607980019204146),(393,36574286156377732552253472),(395,164715276850721171678163831122545554505759),(396,127243722429311588778786836),(397,1837523629186318408),(399,6775032974612055878588697816588305),(400,1769969634775760968),(401,113643491678315715204800535),(402,65289927174381174294454407),(403,9187564043225575891120),(406,960679253881880512021227913248),(407,98967926169768),(409,37782879758955350617096239),(410,18136064266755552825303066),(411,9187347846800874930321),(412,1396217600518053938),(413,767611684168065468537604784168),(416,1751918947952836614),(417,136353804157017),(419,64986551913254707258335368),(420,824256599686324359),(425,4685689757393953241241532473016346),(428,80273610948623),(433,96723216235200369814011936),(438,614090803521092503120124436513),(441,1116976274834137118),(442,4192877687674215211631825992392432482469347382),(443,614054529363309102598229131288),(445,131957033328807),(447,9187523502031762809013),(448,64987289796530653948436616),(449,1769933346462318598),(450,508942496047562769),(456,17044175241230),(460,614090802119094916422413180960),(461,52174227224088951577941800193437548550),(467,1414163272303001611),(468,145657469609199642671983077534381105168402),(469,1059735010793124028277760385050),(475,131954281152545),(482,12886179901),(483,8892371075658583056529),(484,131950657454192),(488,869290946893971601),(494,12986944725439192760337),(495,1441187618913452064),(496,67797767440828522424378891775988981789),(497,1441187618644951072),(498,136353803870266),(499,7890052946971171092316472484290583),(500,13651108582383788711955),(501,4612194978516896579613),(503,511804786775564539324151757568452537450530),(507,297137347494716228791800496162),(508,7261870236196289693586831184224263),(509,113652235457531251960594505),(510,196819494412358),(511,1612415116274950179),(512,199018853261347),(515,1012735900393213761052850970642),(516,30226687684108831536250908),(517,309521584144435491191459741730),(518,9150449799522517778464),(520,1121523864993980569),(521,128108541304966),(522,98967590600871),(529,63779392733266),(530,136349643407449),(531,131948911910927),(532,12027736550504451858438),(542,810745251450986526),(543,61149538703032508463458321038026858550),(545,127243279833567804797796360),(547,1414216053290549298),(548,79173159346191),(550,127008761110697),(551,131957033410763),(552,9187559539076260069576),(553,1855551773738762300),(554,869296444452053127),(555,62129386946608),(556,1121528813870358728),(560,1486230763086635018),(561,1486246156249423882),(569,1630361895557537869),(570,921139219441970303187357696050),(572,508942495779250208),(573,66498668621138906093764750),(575,1085463728604979335),(576,1121528813870227632),(578,9150021957557917319198),(579,6369444173129812637842476311650351),(581,15089702383366206349318),(584,309521584070576445756839034909),(585,1504246261309063182),(586,1504246261309030414),(587,1504245711217672206),(590,13577366650333038239821),(592,36574175403863393710907425),(595,503637012683250568798615480422418822086662),(597,2535566149850188328264132368547871),(600,869290946692645017),(601,94905289052747901348233258),(604,64987511238522682488291475),(605,864786790261981206),(606,6715317466499922706463),(607,465525387689586840804952077868457921830927),(608,534848433988481306033139097735),(609,12987016787981905813536),(612,29319698144468330805903375),(614,1522263958689046546),(615,819734300642762767),(617,13355924648407215857675),(618,299613227610234533879222730786),(620,869295894897565841),(621,14942425704640249831496),(622,170161290386944800003544725980745203728416),(626,819741454247182390),(627,517967839459205205),(628,10884029392041627942946),(629,247603725516224686323537100806),(630,911193692718559914615343013959),(631,1116971880478400527),(632,869295894494912657),(633,869296444452053131),(634,13208332681419567013961),(636,11585073224685896048666),(637,2535600816101810032318700593831970),(638,1116941091468476446),(642,83569393745953),(643,12618608874393092939858),(644,1540279456911474710),(645,1540279456911376406),(646,1540278906820018198),(647,136349106503713),(648,810742502202245148),(649,108203325485551235583762470),(652,972895731307823254),(664,64684246648839161850224670),(667,12618036865563303231567),(672,297135835857889432578000748568),(673,287),(678,1121502421832638609),(679,58337127877493918333534224),(680,1117020815256895700),(681,1080943079097491472),(682,381),(683,75264229273503114548084790),(684,10470162465),(686,4243183515506464514077),(687,411077715827796721407849408258558233034758),(692,15052993577442286829597),(694,106114617376801),(696,106115019964449),(697,3568255355512842314900971159197495528282857478),(701,74962256293718160435437736),(702,67797402372312751034157163526645973002),(703,29319845686869884500394006),(704,15053106169082507141192),(705,26296202859679909463449614),(706,355801964828901393),(710,1585320401323098192),(711,1585320401323098144),(712,1585320401323032608),(713,1585320401054597152),(716,194620672491619),(717,227),(718,11806479192865622130736),(719,74962256118053576584200222),(724,1137470048974230552620429335710878773922611210),(725,2535548806298001085418097323819039),(726,118209782341767),(727,101167352037523),(729,16443408573),(731,6457139632101057110047),(733,1080943082923106337),(737,127558852591782),(745,14020088496555383291949),(747,13282160193960348811304),(748,13282196222757367775272),(749,960749673774033640112840310822),(752,515043206896254627164032450700),(754,1121523315976364201),(755,7083910055710064762911),(756,1010265462141132823407404638240),(758,131951865233441),(759,14351814606019314769930),(760,14351832620417824284678),(761,12987052816778656350240),(762,4612203994514123972650),(763,131947905368112),(769,58830449360938),(777,17530678889124769464139782),(778,12147884065),(779,277331515939561726010775109666),(780,13429788193594314162220),(781,1441257437633314846),(782,16108069036),(783,108207347177501578609770543),(786,63140865388219903370051416335550390344),(787,826978101976098343806891646990),(788,1657386792527921232),(789,1657386792527921200),(790,122404993754203550075928582),(791,1657386792259289136),(792,69520318997284393587310651),(793,195612056885992719552767737871),(795,1085481871217631337),(796,8782530966035846037480816169443342),(798,9187564043226314096814),(799,886434588447329560670866243631),(812,279807093454649707523289243680),(813,13724936101522781667380),(814,15052993577442018426905),(815,65288746528717261354746001),(816,263428181326936634102202956220395304184451595774312454),(817,1753174),(820,1115125743146102711470055765401584230054576134),(822,66497856833787026402918539),(823,1693419988130267224),(824,1693419988130267192),(825,1693419988130136120),(826,2028436574538595664740951072702495),(827,15052993577442018517068),(828,30225543778783187941187601),(829,11807033205447031865376),(831,1121530463204606041),(833,1080969470195408960),(836,1080980472493310064),(838,1504280895925338182),(839,1711436585663037500),(840,1711436585662906428),(841,1711436585126035516),(842,424),(843,563016481593196636),(844,563003285641101341),(845,277331515939561726011110653986),(846,563009333223759931),(847,544997684231733304),(848,247723820377620494),(849,11806461178465904492561),(850,508960090113040416),(851,96722588789153246367678496),(852,309521583406471128460841713695),(853,30225359365397192252907546),(854,13651153631026661179442),(855,170161124172583240076370522944585802842146),(856,34714767393886764328940354632340517085829843591202),(857,14315123789751604543522),(858,170161290386944797283461793993909961416738),(859,2535548817784198423395765091368994),(860,15089887040847405711394),(861,1121514518809354390),(862,16617317561419300461217300369379508230),(863,53332488618016),(864,3547451),(865,954879131560116373),(867,10469998625),(868,427413762655321143917864083924467887513646),(869,1080917242319331386),(870,203417369329699),(872,96216798019623),(875,3318043),(876,3350811),(877,64473683330876377718920003313610309666),(878,1666466566462398514),(879,3383583),(883,9187559539076192723097),(884,1080969471202172961),(885,869298643206905910),(886,14647165183078376472610),(887,7748456752161313529945),(888,9150454358654194024600),(889,432),(890,3579060206902842753046),(891,3186983),(893,1504253408134668358),(895,3350823),(896,86441110935733452277014553),(899,37363136977816041433670095416128460935327885131810),(900,19647258394225192691040270),(901,1121528812326477993),(902,136903627563161),(903,463901001343385614),(904,91276150149420264703877134),(905,3547439),(907,118477091726176767405522960),(908,1121515066820583463),(909,3186995),(912,3350835),(913,1121528813870039214),(914,6491118808599484406086204083363854),(915,475388622307086762605864542222),(916,61057211016662830317445259),(917,34758794277445106609111062),(919,3547447),(920,911198831170329051800814346270),(921,1085481871218172070),(923,111230030490272940467429393),(924,118761685377159),(925,1121528813870129326),(926,436892599731879950),(927,13872496542762679066649),(928,4462608010857171378351591249772683),(929,11806749441829015871520),(930,869292046471782415),(932,85767275937822),(933,6936696433976766726171),(934,64475265903537215234865257122017591328),(936,3547457),(937,168796671310341946628724083309066154401820),(938,2028471242300489109506482273075206),(939,3219787),(940,1288112508703596558),(941,3285329),(942,105559626301473),(943,105561438560289),(944,3318091),(946,511845831598309714870363812961930837426223),(947,3318099),(948,100953238713362108937527310),(949,80273610948709),(951,80273610948638),(953,1116976276981882910),(955,3481935),(956,3514703),(958,277328795487568756363026300944),(959,1035908187906162790),(961,3187027),(963,17594266599438),(965,3579064710499651502097),(966,3449175),(967,3514711),(968,1121528812594897041),(969,309519165923820841466545692704),(971,1080944184179867760),(973,435807790716356108556700885127),(974,1396198901304148006),(975,20605366676720917908702815054700265506),(976,463918595677175822),(977,13577366650333239771216),(979,1116972981198831736),(980,311),(982,3449191),(983,3481959),(984,481918149437284378),(985,53332488683552),(989,1085494517749522601),(990,2973999),(991,1080963973845483571),(993,30790016974870),(994,297137347494792792734781767714),(996,80273610948714),(999,1085468127255666827),(1000,7969930299079226622057),(1001,4594116865210905763658227894359473756846702624),(1002,12322934001327489499150),(1004,9187577559523090161840),(1005,3449203),(1006,35063091916325800731099158),(1007,1121528813870055600),(1008,396364600662482975),(1010,10551929453568162258970),(1012,1040432131384664214),(1013,101167352111273),(1014,596742111591146225603048636447),(1015,413),(1017,12323321301549594304543),(1018,29233489526839107420737750233111232384594627264528),(1020,309519165813032273038830600224),(1021,1121523313090437255),(1022,3800385095994014294027),(1023,420),(1024,10201727009),(1025,11437373171306787553299),(1026,11806208973589243494429),(1028,1612345298024603689),(1031,1035945574924869696),(1032,1040455773166428295),(1036,85768417001505),(1037,79171347398689),(1038,126451555524666),(1041,9187347831406906712094),(1044,58337164807010862704500769),(1045,66528238829624),(1046,416),(1052,428),(1056,32438948806682),(1058,14362787926),(1065,17594266632214),(1071,37783396483986388673036367),(1074,477899263172476094639711199263),(1075,11806208973589042167833),(1076,1035927977571672118),(1083,53332220182560),(1085,517972787932479526),(1087,12885540897),(1088,118761685704851),(1094,544988887064903712),(1097,12885770273),(1104,32989308665882),(1105,118761685434439),(1107,819735405792378934),(1109,80273610948666),(1111,864771402066083904),(1112,91277847448039477437923375),(1114,80273610948686),(1115,972895729294188615),(1120,563012083009585200),(1122,34156139261156903793066016),(1124,481918149437308975),(1126,131947301388320),(1127,35738154827808),(1132,98967590600828),(1135,26391433527334),(1137,9150404751430273728542),(1140,1121530462130856089),(1141,111225787599529900205940815),(1142,53199119357155448965939336),(1143,2271877479334687806636249575604240),(1146,1035933475196633138),(1147,126458267099283),(1159,206716307021912),(1172,463901001410535438),(1177,1121528811319795872),(1180,355810211233259542),(1184,32989308600346),(1194,355801964828868625),(1196,74961887183172657987985472),(1204,106394622792095407274688544),(1207,13356523699727839789130),(1213,19647258394225192422604814),(1214,118211593576471),(1221,517946946456313882),(1225,8486371567602402451558),(1230,66527433523256),(1231,14020088505352482938909),(1235,1116991675178483829),(1238,702587382540787734),(1245,35737886392352),(1249,11806208973589243486237),(1251,783705507583754289),(1252,1080969473349263407),(1254,116010759012502),(1256,67133519155187911042231414372339908647),(1257,1661872248266997774),(1258,1085473624679514269),(1259,1080916691489513504),(1260,517946396431958042),(1261,7870367244415686452791706793541649),(1262,66497856761726133561598091),(1263,3449209),(1265,3383599),(1266,13872496542763753201752),(1267,463919145969901590),(1270,117657945587801),(1271,12987052816778924843040),(1272,48384350666774),(1273,55617339480852335115362330),(1276,63779392602162),(1277,100949475365906288218857486),(1278,1085463728873414795),(1279,2373289537630070031098943830769682),(1281,3547423),(1282,11142297321521979711530),(1283,963853889651286074),(1284,11806425149669892284448),(1285,14020088509751536082989),(1286,14206428078128464511811598),(1287,1080969470128021536),(1288,55315034689386229911437448),(1290,118210990121095),(1291,11142315338119512449038),(1292,12886081569),(1293,36574175444396339576037408),(1297,14020088512500382261301),(1299,16443138194),(1300,96768768565387),(1304,35738154893344),(1305,11142698173774585741350),(1307,1044962122311065775),(1308,481917599077490714),(1309,1121523864993988761),(1310,100953275899579284265820174),(1312,6752269527285920596103),(1313,3514721),(1314,2892097),(1317,3449143),(1318,37783101264017565820608544),(1319,3416379),(1320,67959316865511071794822338479277752352),(1325,3481903),(1326,61963241226527355190780044),(1327,284752808613717738307371589654),(1329,869291496716894365),(1330,26296202859679909463449626),(1331,517946396499173398),(1333,56825306493165181198278796),(1335,1117010367546597430),(1336,3416445),(1337,3514655),(1338,1121530462063755417),(1339,1116998272918749241),(1340,2434136759790973803798492227059736),(1341,131949784834078),(1342,1121515067424448672),(1343,1085495066498539680),(1345,824241204979908742),(1347,3383631),(1348,34155733468823776454246414),(1349,1121524408642306150),(1350,292766964819165209),(1351,517973337956999210),(1353,1425454),(1354,1040432130981970062),(1357,11806479192865622065184),(1358,63228831621150),(1359,1035933474257379361),(1360,126451555524704),(1362,85769021300769),(1364,96218408665226),(1365,100617059246215),(1366,126454307012635),(1367,4243233054552609906714),(1368,309519165923789306371334471709),(1369,3481969),(1370,111838108835827811588161620),(1372,10551893420373096783894),(1373,6494024117452704669832),(1374,132502963200105),(1375,10551893411576601034759),(1376,65289669010057027776749704),(1382,13208332681418425950255),(1383,136347294523422),(1384,3416435),(1385,11142315338119445266446),(1386,455612715245090992391564951686),(1388,12886179873),(1389,1085463728604979342),(1390,1819518574713471015),(1392,136351119769643),(1393,309521584070553912365539541018),(1394,11585073225236054728730),(1395,3416427),(1400,114852565094406983399596124),(1401,16643956814),(1404,960678044181140015910979174434),(1408,8321884203),(1412,1080922741420982302),(1413,1121523865061097589),(1414,869298093920813089),(1415,1035933475129811008),(1416,1121523865060548665),(1418,869298093920854161),(1419,8486322008206566809616),(1420,1040450275608043655),(1422,106115020226720),(1425,136904768684244),(1427,118761685573767),(1429,8523359628592948756625),(1431,869293696008462448),(1432,563016481593032760),(1433,10551803340134145040406),(1434,14020088512500852293692),(1436,16107020384),(1437,13356005721448725102666),(1438,109412682498185),(1439,1121528813870252208),(1440,869298094524833945),(1441,123616834470152191827386402),(1443,544971292731113504),(1445,13577312604388730871887),(1447,1085494518957400233),(1448,12987052816778052313120),(1449,869295894494970001),(1450,616566985941785177053134708909),(1454,55616491349509745386070151),(1455,563013732679901244),(1457,1035946675981140168),(1459,100957481266335730660638790),(1460,118761685926023),(1465,111225344855148633803726895),(1467,1630361895557636173),(1468,13208413754460270772294),(1469,13208413748962376736809),(1471,1044962122311319752),(1472,1121530463808970968),(1476,1085497266327126161),(1477,7302553858654636807934968194465862),(1478,127008761258150),(1479,10551929453568162258958),(1480,9187514494833447813320),(1482,11437373169657520209951),(1484,100949475365906288218857546),(1486,1121528814205984976),(1489,96718234826095207838384153),(1491,13651707639209487368242),(1492,1040450275608019079),(1500,563012083009781840),(1502,277330306866150144393750085666),(1503,544999334170386520),(1506,871568124268244830591187165214),(1508,9187564043226314358984),(1510,136903694131257),(1511,36574175444400737622622240),(1514,118211594018951),(1516,544988887400448032),(1518,508960090381549647),(1521,70427898814747242860322966),(1524,563012083009732650),(1526,4612194960923368480800),(1527,1085494518957662409),(1531,1121523315976626377),(1532,1085495067505336465),(1533,1040450275608289415),(1534,972895730301067417),(1538,1085473625417687185),(1541,15052975560844150145052),(1542,13577366650333038387277),(1543,132506654998729),(1544,3288653839),(1548,1441187618913386528),(1550,13651113095329265180691),(1556,100616455241874),(1557,1121523315238314134),(1558,4464621008333423632416),(1559,508942496047685664),(1560,12618090908207934595091),(1564,1121502421899804825),(1565,19647258394216945615552526),(1566,136905372664009),(1568,1121523865061171353),(1569,11806479192865622130720),(1573,14362001441),(1576,136904768463029),(1579,819740900598718518),(1581,131947905556510),(1583,100059182391311),(1586,11806479223652350337056),(1588,117269494144196338226946082),(1590,122105197422654854925770786),(1596,12322888959833724805134),(1597,106114483200145),(1599,235301998436383),(1602,1080963972637270070),(1608,13651113095330338922551),(1609,9150670557827942441133),(1613,1035946125889290374),(1616,1035913684591624253),(1617,1040432681274695830),(1620,8486322025807343861928),(1624,8486326528305781686406),(1626,891425033308082321392344514600),(1630,10551893412126692392977),(1631,11437499272096421175334),(1632,29922832695026112912244742),(1633,128107534688406),(1636,8486326528305781686415),(1642,1035927976296177703),(1643,1121528813870399654),(1644,10551974491763392094230),(1645,11585118260682304167978),(1647,1040432681274703918),(1648,9664061455),(1651,12617969311018801094687),(1652,14020088508102268911676),(1653,10469621787),(1654,131951865233435),(1655,2271889873847502041422045460684834),(1659,105557411618831),(1662,1121523862846480534),(1664,98967590600762),(1666,98967590600734),(1667,864790096045736000),(1668,132506721845420),(1669,1040455773099180166),(1671,13577348635934797389872),(1672,127008760971335),(1673,65289410570967669760229511),(1678,12322785372643577421855),(1684,8855486620552029077654),(1685,7969961829223346929810),(1687,788210208870621214),(1688,1040432681274704047),(1692,1085466478122246174),(1693,65289410557456870878118033),(1694,1121528814205984944),(1695,11585037196439035723823),(1696,13355929156955920621615),(1697,15053101674829869383732),(1698,136904701386921),(1699,10551803340134145040398),(1709,9187577553474769576146),(1712,96768768655499),(1713,101167352152230),(1715,869298643206905886),(1716,1085473625149415454),(1717,1121502422503882782),(1719,136905372336297),(1721,6936696433976766767243),(1728,65288783476248604570755208),(1733,13208386729564038815782),(1734,247606446115881703097323814922),(1737,130303940485286),(1740,108202698242195238399959087),(1742,126449676247070),(1744,297137347494716231541116469282),(1747,544988887400505424),(1749,1040455772025577647),(1751,75264635363083714307678375),(1757,106114684551225),(1758,1117019159747502185),(1760,16107307089),(1761,563003285104230429),(1764,1116991675178483832),(1769,1080899647985541163),(1771,16443400372),(1772,1044962122311319761),(1776,1116998272918601785),(1778,869298093518168209),(1779,1085463728873414798),(1783,10551893420373029634070),(1790,563016481593065532),(1792,136904768422068),(1795,11437499272096421175318),(1796,98967590600810),(1798,98967590600782),(1799,1035927975088218151),(1802,15975362285431414972430),(1803,12987016787981637378080),(1806,100059182391339),(1809,98967590600800),(1816,96768768704678),(1821,869298093987987513),(1823,3408064),(1825,6442835983),(1830,277331515939638287204440408098),(1833,1121523315305357481),(1834,11142342363015744405542),(1836,109412398870107956040917039),(1838,869298093786661009),(1847,4612194984015663063088),(1848,562985691509030944),(1849,12886147105),(1852,1657456611247792158),(1854,13429788193594314154028),(1855,411078048925814595148352666896638757109794),(1858,123617129618052973334986786),(1859,111225787599529898595065903),(1861,3506368),(1862,1288115263656689678),(1863,4125806661722910743014263376384913609589063714),(1864,1040455773099180175),(1867,12618009843414642122777),(1874,127008760971369),(1878,1085494517279621265),(1880,562985691509047338),(1884,549957784193497929607120731413282958934050),(1886,106115020071065),(1895,11437526291494759424041),(1897,6288294709540321106910483858055195),(1900,436884902009831455),(1903,127007955665030),(1904,1121523314298642585),(1905,1010267275345448851108805279782),(1906,487304290122605574901487157182466651111458),(1915,9150404801458388541468),(1924,108202661326189092844003375),(1929,9187527987483609186358),(1940,132502963167313),(1941,828762946549137542),(1946,1121528813870317752),(1948,6493974569610130817105),(1949,4381530368342877992106098368331910),(1952,7859033637662647066764),(1955,86322065752142),(1962,113643491624268673533354039),(1970,594245071879327059109264850984),(1971,132506721951920),(1984,869298093987930257),(1986,1414266632906145839),(1989,131948911910955),(1993,1085473625417654417),(1995,3892699151),(1998,72539497140423885949485070),(1999,1080943080641011759),(2015,810742502202146832),(2018,85768417288270),(2019,869295894763380881),(2020,1080949679992873053),(2029,103916198355110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387161 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263c0a38f671311 0x8e41ca86f1123a 0x223c4c088bb1526 0x6541fa898703c6) (w 0x15b40d580270056 0x51c4c741e39052 0x24744c088bb130e 0xb944478a931312)) (q (w 0xac0d5856d03c6 0x6ae4008059004e 0x78e3958f970721 0x76e08e804503b5) (w 0xfd211cc5ef0721 0xb7e16f83958726 0x23622b6c1950356 0x6aa378c3cb079a))) (q (q (w 0x2cc46e448019f02 0x16241fa8355072e 0xf343788e23004a 0x6ac0ca88010796) (w 0x36ec70348018ada 0x2b8c3fb81850e5e 0xbdc0558dc9166a 0x359c3788d01004a)) (q (w 0x6ac1d683cb079a 0x15b40ca80270056 0x2ae0d58f811002 0x5c2378c11d16b9) (w 0x5c607883470082 0x1bc40b88d7303bd 0x1f220b8c38d01e2 0xf4c01280a7028e)))) (q (q (q (w 0x34040b180270056 0x3c00681c70ed6 0x2cbc68280a78012 0x15b40ca81ab02e2) (w 0x2ac1698a9305b2 0x359c0538b2e82e3 0xb6454981710796 0x29e2b680ab05a6)) (q (w 0x1444682819d1c45 0x2cc44be8e068157 0x71e17b89f882e3 0x6546f28e5d0155) (w 0x921a3c0a70356 0x227436388190366 0x216444781ab072e 0xb641fa4511814e))) (q (q (w 0x3412378c511032a 0x1444378819516a6 0x29c2b680aa8a23 0x15b655289868157) (w 0x1cbc14d81ef067d 0x22843798a93030a 0x216c43682f70956 0x9c015819d1032)) (q (w 0x1bc42ae886a8de3 0xeb4013802b0ada 0x1b1c13682d90a22 0x2ae1a380ab014e) (w 0x921a3c39309e1 0xe347c940ab8156 0x2c72278c1ab0156 0x2a92288c0ab032a))))) (q (q (q (q (w 0x9c01586c7028e 0xb4c54984f10bda 0x21b442d88190a22 0xa3a278c0a7033a) (w 0x1bcc35587131c86 0x24740a986c7077e 0xac278898110d6 0x2a4c05382a5004e)) (q (w 0x226a278c51105a6 0x114a288c89d0366 0x144453a86490fde 0x6ac1c683bf0ade) (w 0x216444286c7111e 0x29e05380ab09e2 0x7dc35985f10471 0xa3c123824103e2))) (q (q (w 0x2ae3798713051a 0x2211cc0a70ae1 0xee08e84550076 0x6ac08c80450021) (w 0x359a1dfc0a70ab2 0x15641e6839310ca 0x5840af801088a7 0x8d40a044558ab2)) (q (w 0xec1df845315aa 0x15640d58195079a 0x4da11ac239014e 0x50c01e80290a32) (w 0x47401d80770296 0x8d40be818308aa 0x29c2ac81ab032a 0x474689403b8472)))) (q (q (q (w 0x112c28f403d8a92 0x152401e83bf0286 0x15640d5819503ba 0x388a01dc03b014e) (w 0xb6c6b48fbf034e 0x34008403d85c2 0xf41ca80778012 0x6ac01d80ef032a)) (q (w 0x298c11c80a70ab2 0x156411c803d032a 0x10ac09b403d814e 0x20bc0d3889e846b) (w 0x76c5f142db931e 0x76e2a58c41072e 0x52428f80290475 0x8ec02281288477))) (q (q (w 0xe5c62081db00ee 0x3bc11c81950a96 0x29c2ac81ab0076 0x6ac08e83be8253) (w 0x195c1dc831883b7 0x2ac3ff835b05da 0x22ec4c0888f123a 0xf345a040818102)) (q (w 0xec077823900ee 0x8ee05381ab0ab2 0x207a170c7370aa5 0x1f2c170888f0102) (w 0xfd428782a50fde 0x3b409480270056 0x12c454980a70076 0xf40ca81ab0476)))))) (q (q (q (q (q (w 0x20940d387308103 0x1de424a8f9e81db 0x3704670883904ae 0x29c013803d1752) (w 0x20409f851f082e 0x8ee0ed81ab0076 0x15e424a8f4702fd 0x20e43bc8dc119c2)) (q (w 0x105c2ac8195026e 0x1f2c3b280ec84af 0x1dd454389df0f5a 0x3704670881b092a) (w 0x1b412b84350856 0x147c11d84170022 0x76c094850f01e6 0x16ec09f845306aa))) (q (q (w 0x1dc0648a93007a 0xec07780810726 0x29c2ac82390356 0x261c4e388c08023) (w 0x444c480a70062 0xf46e04011807a 0x1bca008c011014e 0xee4c3891d1c2a)) (q (w 0x46053801105b5 0xf606184830175 0x39cc56c8a1503b9 0x15845ea406d8022) (w 0x2b640a58075017a 0x28647398039032a 0x3c405b40818022 0x20452e80a782fe)))) (q (q (q (w 0x6540a58075018a 0x286401c8ad900da 0x2b02036c0111ce6 0x1cc09b8009085a) (w 0x1ce405e408180ea 0x50c0a480f30102 0x47401c806d064a 0x6547398ad91432)) (q (w 0x2a7c4c2406d8022 0x30e3ae891c8103 0x39ca076c0111431 0x3b600880ed0072) (w 0xa841518233065d 0x2da42b081d08253 0x8cc00482730906 0x4dc01e83250292))) (q (q (w 0x50c0798739142a 0x2b6473980ed023a 0x6540088a1900da 0x3cc50a81370af2) (w 0x3b40ca811d0286 0xf60088ad91ce6 0x1482076c8c1076d 0x4fe0088e73023a)) (q (w 0x1a7c22b83db1269 0x85a0a1c5c910be 0x84c262802b038e 0x171c21785c3027e) (w 0x192c0a1866f0102 0x1fbc01187e71662 0xc2443f83b7004a 0x148c2a58545040e))))) (q (q (q (q (w 0x39cc50c811d007a 0x44002806d0932 0x5fc1d6827e8047 0x65403481611126) (w 0x158a01eca1915b2 0x2ee2036c4d702be 0x29d42e3813b1e72 0xf4103854b1646)) (q (w 0xf3c13d8287076e 0x5fc07885b3016e 0x58444981eb1e82 0x9403681e500d2) (w 0x2b647398023032a 0x2a4a01ec0111432 0x1ca418a83db0156 0x61411f869114ce))) (q (q (w 0x228475887f1030e 0x24d41da82f70fde 0x2b6445d8981111e 0x2ae0088a190186) (w 0x1e41528a171125 0x26c05e80c51526 0x79403481950612 0x39cc0208ad90046)) (q (w 0x1f4204dc0111432 0xa9424a862f082e 0x2de05e80c500f2 0x3160088e6f1125) (w 0x16ac28f82830f39 0xacc44388ad126e 0x1cbc008887f018a 0xeb416740c58de6)))) (q (q (q (w 0x1ca411f8abb074a 0x2dc22280c51526 0x1b0404d86e90946 0x1bcc3e587790e26) (w 0xbdc05587ef1072 0x79403480c3032a 0x39cc0208ad90046 0x26e008887f1432)) (q (w 0xac08f855b04d5 0x52c2bb85650136 0x9473981dd0af2 0x8c0f28161007a) (w 0x34ea04dc01115b2 0x46407781dd0296 0x39cc01e85790136 0xf60088a1915b2))) (q (q (w 0xf404dc75f131d 0x4404d403d8022 0x1a405381ea8157 0xc2415280ec814f) (w 0x10405e80bb0932 0x11947a08893026e 0x39cc0ca806900be 0x2de0088a1915b2)) (q (w 0x15e40ee80410701 0x5f418e80848083 0x3bc26b84b90082 0x8c0ca80b703ca) (w 0x4450c8ad91ce6 0x5840af81e48083 0x2b6401e80ab0082 0x37f2008c0230022))))))) (q (q (q (q (q (q (w 0x34c4e24023876a 0x10607981ea807b 0x2a4a042c0f914cd 0x87c53c40ab8532) (w 0x2ee35c831a816f 0xe2c340837b1851 0x2a4a05ec11f17fa 0x16c0c040c585ae)) (q (w 0x2c02380f5017e 0x18e4379405b800a 0x98c34940d38566 0x18a431581d90b16) (w 0x1954606840b05ea 0x369c342862881db 0xd6c33780ed095a 0x29c43e587e706ca))) (q (q (w 0x14ac41687ef133a 0x213c0d1889681db 0xf3416f8e0881e7 0x3d644981950796) (w 0x159408ecbdd12c9 0x37bc4b2413b8a46 0x225c09d817d029a 0x50441c80f914e6)) (q (w 0x2cc54989b31b02 0x3c41f682d305ca 0x6540398e09071a 0x2ce44980f51bca) (w 0x3f1c01384c11e75 0x4ec291811c8277 0x3c44d981830aca 0x3f1c1f68e0905ca)))) (q (q (q (w 0x3d46f28011032a 0x3e0208ec0b31126 0x4741c68e0905b2 0x47644980f51bca) (w 0x474077815f14d5 0x2ce07980f50166 0x2cc41381a7112d 0xcac70440b3954a)) (q (w 0x3be1f8867d14fa 0x2ccc3e4804510e5 0x146c5b480f90232 0x249417b89f9098a) (w 0x1924012883914e6 0x2cc2a5839714ea 0x3ce44b80271216 0x2da408c80450f91))) (q (q (w 0x1ab44dc40f58a36 0x20b456880f5098a 0x9c485892505ee 0x1c14767825081eb) (w 0xeec2f781170d66 0x27644c584f9009e 0x351c0a9810b020a 0x21ca08cc2f719b2)) (q (w 0x231c492811901ea 0x9c48580b3132a 0x1b043978a03112e 0x3d607989b70de6) (w 0x26e208cc3650ce1 0x2cc04f88730922 0x3d429180f3136e 0x3ac3b68462823b))))) (q (q (q (q (w 0x5642d4810b0277 0x9d4049893902ae 0x231c08e8a9312ca 0x225c013890b0166) (w 0x3d40a5846909fe 0x1a944b2411d8b62 0x249209fc0b31366 0x3d4291813f023a)) (q (w 0x19458e8e08823b 0x4cc41381bd05ca 0x259443b8499094a 0x3d40a585230166) (w 0x2efc32589b88267 0x4744d481331366 0x3d429180f3136e 0xee405b40f3804a))) (q (q (w 0x2b94130833f13de 0x293c5388a4b0f32 0x299437086e30dbe 0x2de17b810f0fca) (w 0x1cd41de85d30575 0x1a4207ac37914f2 0x3d607a8311062a 0x163c10f85250a52)) (q (w 0x1e64703833f13de 0x1b8c36f8a711496 0x1f7208ec2f70dc2 0x4ce26386510a4a) (w 0x43c05986f512c9 0x9c48580f312ee 0x1ea419f4141912e 0x15540a080f5043e)))) (q (q (q (w 0x26e409983d30256 0x25dc087892505ee 0x9c485889701e6 0x45a0a0c8c7132a) (w 0x1cbc0ec833f0032 0xd6c59a87a5077a 0x15540a089ef06ca 0x55c0ac811d171e)) (q (w 0x26e41e9812b016e 0x25dc087892505ee 0x9c485889701e6 0x1f0c46389950166) (w 0x242c087892505ee 0x3cc4bb8897004e 0x209c2a68a92816f 0xc14245818d011a))) (q (q (w 0x265446385290cee 0x3cc4bb810f0166 0x47644b80271216 0x164c21b801b0ea9) (w 0x43c52f8ce70283 0x1e3c5328583009a 0xbdc5ca872d1486 0x14ac08e89b68287)) (q (w 0x29943968a730286 0x26544638b950b06 0x249417b81330166 0x225c013890b021e) (w 0x2dc2b580f312ee 0x4743f241439372 0x225c013890b0166 0x3cc4bb852b136e)))))) (q (q (q (q (q (w 0x249417b81330a86 0x225c013890b021e 0x2dc2b580f312ee 0x12344b2411d9372) (w 0x1e343cc850b0b26 0x52605986e30dbe 0x290c67381410a15 0x1f940ac88390f1e)) (q (w 0x43c059811d0292 0x231c44b80f312ee 0x9c4858925132a 0x4764dc80b70ad6) (w 0x19dc28584370b25 0x3ba0a0c56b0b02 0x148c29589b70192 0x840fb850b1526))) (q (q (w 0x242c0798977021e 0x860dc8897004e 0x2b941de83b90d71 0x87c0a080210916) (w 0x292c3c68799067e 0x1b8437186df149e 0x50c1aa811d171e 0x26e40258873016e)) (q (w 0x2654463892505ee 0x3cc4bb810f0166 0x8644b80271216 0x2de1c982cd07d9) (w 0x2aa2010c0210049 0x3260028b270e72 0xc6c077c08f0915 0x2594234878710a6)))) (q (q (q (w 0x2c8c0928cc3026e 0x26544638d2b09a2 0x242c44b80ff124a 0x1b4419f40f3909e) (w 0x1bcc3c3872f00f2 0x3fc079800b023b 0x14ec29a80b3112e 0x242c012892505ee)) (q (w 0x14f44db80c9004e 0x148c01089ed109e 0x3ce0dd81e08017 0x21ca09fc00b027d) (w 0x6c434c882701e6 0x26e409f82d512ca 0x2c010884f0166 0x21dc794899c8017))) (q (q (w 0x1c0444b40f386ce 0x242c059883914e6 0x2594010884f004e 0x2a4a005c00b1526) (w 0x6c43d40219b26 0x154301413f8032 0xbdc19f414380a6 0x41c28184068293)) (q (w 0x57e26487868297 0x1a9a0bec3b11831 0x1ad459841ab948a 0x257c4598144838f) (w 0x6c0af87b310ee 0x14244298787009a 0x27c400dc8390f1e 0x257400d850a828b))))) (q (q (q (q (w 0x74641c89e70f1e 0x7444b1815f1309 0x76e35b8a8c83a3 0x7ae24c82a5167d) (w 0x127c03f87830609 0x1e343bb86fb0ace 0x1ffc34a87b310ee 0x7446ce89f080ff)) (q (w 0x63c02a87a083a3 0x127c29b80b50112 0x280c3c687770df6 0x1a543d98877021a) (w 0x107c4f386f30ffe 0x8e608b86fc8467 0xf54364423b8402 0x2240ac839084af))) (q (q (w 0xd9410086f90706 0x1cbc17b8e07067e 0xec44ed42618de6 0x43408b834103b2) (w 0x1d4450186a30322 0x17cc0ab81590f4a 0x133c40984a50f16 0x9ae47f88a5120a)) (q (w 0x522139c44d0af5 0x11b40ff4149821e 0xa8e5cc84c30946 0x22741058bcf1131) (w 0x8cc47f42bb910e 0x43c482810f114a 0x258c35289aa859f 0x74616781d085b3)))) (q (q (q (w 0x16d41a085a30609 0x117c63c8597011e 0x128c15186fb1862 0xffc261841f1732) (w 0xb3e25688768547 0x7bc5478abd0145 0x95c62142db847e 0x293c3f787471ce2)) (q (w 0xb7e5f68257905a 0xbd60e581c90521 0x8a218cc5c70cdd 0x3c03b431d94de) (w 0x1de1368236801f 0x3b2094c1291945 0xe2c69840ed8b92 0x242c558890c846f))) (q (q (w 0xc9647f88f910c2 0x23e4537826b1221 0x1f82135c66311f6 0x2e3c277852b0036) (w 0x20e4539826b021e 0xed4471401b8cc6 0x24442778b8e84d7 0x20e4539801b18ca)) (q (w 0x6e33186f30ea2 0x6e00d826b1109 0x24c440b84a50819 0x25aa00dc6630036) (w 0xcea195c4c313de 0x52c33b432f89d2 0x9ae135889e86b7 0x1eaa073c2a701cd)))))))) (q (q (q (q (q (q (q (w 0x31946344367833e 0xa446e9828e86f3 0xdee48789a0851f 0x4a610787e90251) (w 0xe0603c8adb09dd 0x63c07c80790251 0xe3641c8a7310a6 0xfba1c8c2f70fe9)) (q (w 0xa5c4c743938786 0x14cc18d43959206 0xebc18982028777 0x31a437c85d70c9a) (w 0xd041c187b90636 0xc4e155801d033e 0x45c231801f02d9 0xa441d18eb90ec2))) (q (q (w 0xf0c29f8bbc82db 0x28c44dd8b310ce2 0x1f9c454883d0152 0x2a6495864b0fde) (w 0x48461d81c30f4d 0xd4c1c080f90246 0xed45724121841e 0x48e4a18911138a)) (q (w 0xa5209ac1351851 0xf1c698829b1656 0x25b20e1c2d7041e 0x24644b588ff052e) (w 0x2cc449642959262 0x39c21dfc92b042e 0x2a4a073c6f301ce 0x1aca1e5c275071a)))) (q (q (q (w 0xba46b143cf8bde 0x2a4c1aa820f1a62 0x247c40a8679061a 0x1f0a174c9271152) (w 0xc3617b898b07ae 0xf5e25187d30c5d 0x4a610781350251 0x5640ab831302d9)) (q (w 0xbd43c388390ef2 0xa9c15586f30e26 0x4d65a8873d04ea 0x5b624d856b0b21) (w 0xda435c865d0bd1 0x31b44bd43ef82da 0x101e1b783690406 0x290c0b686bd0bd1))) (q (q (w 0x1be42038c430e9e 0x3f41298383022e 0xfbc1bb4407876a 0x15bc6fe440b85e2) (w 0x10364968863078a 0xb5c69887431389 0x25b44d28134885b 0x185a09ac7ef0f32)) (q (w 0x31946fe868f0ad6 0xa9c09a83b50c96 0x1d4417a87250556 0x1fbc3f886f30e26) (w 0x17c41bc8e70826b 0x2344af88b312da 0x393434743798126 0xed43258c651bfa))))) (q (q (q (q (w 0x4d415582a7131e 0x1d441bc82f50e4a 0x1fbc3f886f30e26 0x148c44083e4826b) (w 0x39c45a38912885f 0x11162f7818c886f 0x112e12881170e09 0x280c3bc8523063d)) (q (w 0xc7e379883910ee 0x4d200dc4a50036 0x4d613a8e3f15a2 0x1f9c29c83c10725) (w 0x22a43f783bf1462 0x24ac496864b042e 0xe4e0cf8580842f 0x30721ebc7cb07ad))) (q (q (w 0xc6c42980cf0c9a 0x1acc35c85f10682 0x23404383b115a2 0xdac1b884a9095a) (w 0x286c0698c2f1c7e 0x1ac4489444d88f2 0xd843358905114a 0x11561398a9288a7)) (q (w 0xec41d782bd065d 0xc5c2f88af88907 0x1f9c389837b05ea 0x1bcc08682ab054e) (w 0x57c13a87270fde 0x19da18bc52b0126 0x23c3cc848b02da 0x1e1c0af87ef10a6)))) (q (q (q (w 0x14ac35283168923 0x2240478668862f 0x19d43c382b9057a 0x1d1c0be83d68953) (w 0x24ac206891c82fb 0x25b40498e8c87af 0x34c45498f851bfa 0x29cc36082a506aa)) (q (w 0x20e437988cf1462 0x12e62b283c50963 0x247449384a317b1 0x244a260c9191256) (w 0x54c57281231bfa 0x1bcc51886c11dee 0x15941eb83c5098f 0x27bc48e44b98972))) (q (q (w 0x24c56944c99256 0x2b4a278c96b136e 0x13c44f789871c86 0x1bcc3cc87130992) (w 0x28dc0f78a930fde 0x2fbc2ef8b8d0cc6 0xf941df44c98b36 0x2714087849089e3)) (q (w 0x26844698911131a 0x13e44f7839489f3 0x1fbc3a38799052a 0x2fbc264866309e2) (w 0x15245fe44c98b36 0x36ac54989d712d2 0xcac4de442b8856 0x2bc44c4432b93de)))))) (q (q (q (q (q (w 0xcac4c3898d131e 0x1e643f8842b0cc6 0x263a195c59b0fde 0x19ec261898d15e2) (w 0x1e643f8829506c6 0x132419587ef0e8e 0xcae2b284b903ba 0x81c0d48023131d)) (q (w 0x8e2b2832b0186 0x1cf417a886d0625 0x54c0ac815715a6 0x4d41e5809316a2) (w 0x1fbc3cc85b11f8a 0x1ec2195c6f30e26 0xcac4c3886b02a6 0x34c45498f85135a))) (q (q (w 0x28c436082a506aa 0xf1437984b1119e 0x22aa195c62107ae 0x20541d68bfb13ba) (w 0x6fc6fe8523085e 0xf2c0a6891d0f66 0x57435643639256 0x2fec45584c50092)) (q (w 0x884291842f0dde 0x160426d86d90f6e 0x58c2d8811f06c6 0xf2c325891d123e) (w 0x1ffc3ed87ef0fce 0xc645bf415d9256 0x2d44054815d07ca 0x1d4452187e718ca)))) (q (q (q (w 0x1bcc63f864b0fde 0x2464495891d125a 0x2a62cd86210b62 0x27320aec01d0229) (w 0x3e409442218a2a 0x1d44501842d0322 0x158c22d84970ef6 0x53420b83810442)) (q (w 0x4860908dab041e 0x1d1c3cc83ef1885 0x2b4c203815c8633 0x48454980931272) (w 0xf2c1da815902ae 0x25ac4c689b7138a 0x166c2d889a111a6 0x13fc37987130662))) (q (q (w 0x2a540318aa88243 0x119c16b8b8880c7 0x5d4031805f013a 0x9f40a682210ac6) (w 0x166c408838d1b56 0x7411c8202813b 0x285c17a815d843a 0x24e4569815902ae)) (q (w 0x16c409a83cb0126 0x4d637987130662 0x17c410c801d0f0d 0x250463482fb06f2) (w 0xed47388c651d62 0x22cc4b2896d0492 0x1fbc3a3813512be 0x116c3468062826b))))) (q (q (q (q (w 0x105c110895d0ac6 0x36ac107809d029a 0x48409a8a93071a 0x1de4011859b0c42) (w 0x19dc2f4409d9072 0x5640c582150243 0x27141e5849102da 0x2684469896b131a)) (q (w 0x20e453987ef0f32 0x36ac01a843082eb 0x4d40978a9306aa 0x198c5bf85c702ea) (w 0x18843f787e7013a 0x8c19580a90b36 0x177c6ec8c0e8047 0x8e2cd802317de))) (q (q (w 0x244443c82f70581 0xa7462b40359256 0x1d1c1e2840d098e 0x1bcc36080350fde) (w 0x23bc052801a806b 0x3ac41128357048a 0x19d41da8c431192 0x24444c689c505ee)) (q (w 0x18844d088d31256 0x1fbc3a3867b052a 0x85c5a3401b8046 0xc7a04ec91d11f2) (w 0x26941c840a9894a 0x23ba09ac91311ae 0x282c48288a506e2 0x192c14b8c4318ca)))) (q (q (q (w 0x101455a4135826a 0xc4c3c285a70b42 0x740ac81570006 0x2b4c13a82f50e7a) (w 0x2a409a80931272 0x1fc43cc874716a2 0x1ffc3ed8a4b0fde 0x10dc27f86f30e26)) (q (w 0x19ec00d809d072a 0x1d1c31085b1052a 0x4d200ec0230fde 0x1d1c18b888d094a) (w 0x1ffc52587ef0fe2 0x6c2788395086e 0x7433182950cf6 0x188401187ef0e8e))) (q (q (w 0x278c146401b8b62 0x2b8404982b302fa 0x25ac495898d137a 0x286a00eca9311a6) (w 0x246448e89270946 0x26cc1898ad28047 0x5640ab82b31332 0x2d4439382f50e7a)) (q (w 0x16c404983cb1272 0x1fbc3cc86f30e26 0x22cc2268966813b 0x34a04ec09d12be) (w 0x22ec4c089891c86 0x2a4c00e8023013a 0x6c2cd85b104e6 0x244401e89bc803b))))))) (q (q (q (q (q (q (w 0xaf435b892c8047 0x13045a88b47053a 0x246448e892711f2 0x1e643a3891f1152) (w 0x9d419d409d8fde 0x87435986f70be2 0x32fc1d883af0216 0x1efc5a3829d005a)) (q (w 0x232c4cc890d0456 0x292c3f7874712ce 0x13b437d41358ffe 0x16945a5417588ee) (w 0x310c12542178b46 0x85c01a845302c6 0x130c35284e302ea 0x1e643a3859b16a2))) (q (q (w 0x1de43f787f10f96 0xd62d881351072 0x3b641f182f70905 0x22cc6f088ff0732) (w 0x1fbc3a3803512be 0x16c409a87ff1496 0xbdc241829c806b 0x240c53b8c2d168e)) (q (w 0x4d401a88bb1302 0x1d1c5258023013a 0x6c00e87ef0ffe 0x3e4599401b8b62) (w 0x54c2b7835304ca 0x231c1c9401d876a 0x3a940974023932a 0xec56983db03de)))) (q (q (q (w 0x166c0e18a930126 0x1c4c3f787e70352 0x299a01ac0110de6 0x312c0158a77021e) (w 0xea04ec0110186 0x9cc54980930566 0x6a404e80351312 0x81c50c889310fe)) (q (w 0x166c00d8e730186 0x285c0ae8ad28037 0x33dc49c815902ae 0x16c419880330796) (w 0x1bcc3898931115a 0xc6c29985e8806b 0xcea04ec16d16a2 0x3a143388cbf0446))) (q (q (w 0x282c255809d0dfe 0x251409ac2f70c96 0x1ffc525803511f6 0x1fbc3cc87e70fe2) (w 0x24544a1893d1262 0x24d42d888ad126e 0x28444d3415d8036 0x46c014866f11da)) (q (w 0x17146858e910b8e 0x2b4c15281ef0b82 0xcc5a78cf7142e 0x24f44a189150b36) (w 0x1bcc38987ef0fce 0x984255809a8053 0x339c3f084cb0842 0x20e43c782f7021e))))) (q (q (q (q (w 0x13a20bac0111896 0x108405a820305fe 0xaa422e845f0832 0x1f5456985e7055e) (w 0x33dc49f8683142e 0x5d401580330052 0x39cc56c8a190a56 0x5740ca80111896)) (q (w 0x20e437987790e26 0x250c49e89351262 0x6c4568937122a 0x9141d2401b8b62) (w 0x83c2d78f2a8053 0x5d62558a9282bb 0x2b4a00dc01b0049 0xcd44e142038f7a))) (q (q (w 0x1fbc3a381530766 0x8e608581908457 0x232a139c3b5131d 0x214a14ac1c91caa) (w 0x67a077c78701de 0xa5e077810b020a 0x34a160c3a3067d 0x3e5c06942ff8126)) (q (w 0xc4e48f88a9124e 0x25b218bc5f118d1 0xc7e213809317da 0xa62195c88d0cc5) (w 0x5219aca93047e 0x2240c743538b5a 0xbee17d81f286c7 0x20ba1bcc69b0d1d)))) (q (q (q (w 0x9f41a9847f01ba 0x17c435940dd802a 0x14e4358867086a7 0x1f2c3f387f10a66) (w 0x172432587ef177e 0x24ac493892d1246 0x12d21c0c91f1152 0x1a5c35f860d04de)) (q (w 0x1d6c26d809d065a 0x1c7438f87210e36 0x135423986be84df 0x19c41e186b70a66) (w 0xd8414e8b7b077e 0x35413782fd0662 0x2b9c63283fb0c86 0x290c3f387ad0fb6))) (q (q (w 0x1ffc71f86210ea2 0x192c41c84230fde 0x248c40e83810de6 0x22a44958925125a) (w 0x3744b6426f923e 0xa9c30c40dd9362 0x24c2f887270f82 0x180c237896d04ea)) (q (w 0x3745498b011a82 0x235c31080150026 0x2b9c4d889b90b2e 0x4144ff40dd9c7e) (w 0x191c32183af0762 0xa745bd87c3172a 0x37448982f706c2 0x1d4439787ad0fb6)))))) (q (q (q (q (q (w 0x26e437985970ffe 0x26c44e289a511ae 0x190a06ec01b04de 0x234c4d08a0b0816) (w 0x91430785fe853b 0xfbc329837685fb 0xa7646989a1053a 0x55c17881f30431)) (q (w 0x2b843d888c902b2 0x26dc46989a11526 0xcc414e896a8433 0x28c411287ff0fb6) (w 0x23ba14ece71076a 0xd5c0ac86b3088a 0xa0414e89110246 0x2b9c11282fd0432))) (q (q (w 0x29cc52187f10d82 0x1bcc71f8e711462 0x26dc41c87ef0b2e 0x18844d088d3135e) (w 0x6c13780dd076a 0xdac1b883788247 0x1aa451887f10ad6 0x231c1da87ef1ce2)) (q (w 0x9f46498e308433 0x55c0e684ea853b 0x2a4c3d888c902b2 0x16941338219053a) (w 0xdac1b8868f0c0a 0x39c451887f1054a 0x188400a80130fde 0xfec05d429d876a)))) (q (q (q (w 0x21a44848905114a 0xd841b583711416 0x1fc43d6856b0ace 0x1aa451882190fce) (w 0x192c1da87ef0ffe 0x374091864b053a 0x37600d826f0c42 0x148c1a18bfd0849)) (q (w 0x48c352896c8247 0x1314291851c8247 0x191c5e7812f01f2 0x244c17b83610f86) (w 0x36f45bc84170246 0x27144dc89bf0b2e 0x1eb43f787e71362 0x1602091c7ff0fb6))) (q (q (w 0x2944303812f8142 0x26dc4de8ce90433 0x1f2c4d088d3135e 0x137214ec7ef0fe2) (w 0xfea196c9b3118e 0x9fc4d58f650b2e 0x15ac2b38267065a 0x192c63286a90d1e)) (q (w 0x39c46218225053a 0x1fc43d68123076a 0x1fbc3ff87470fce 0x37600d826f01ba) (w 0x8945bb84df0175 0x37f463283fb1416 0x1fc43d68ae71462 0x39c421187470fce))))) (q (q (q (q (w 0x1fbc3ff8e3f076a 0x26344c2898f0c96 0x261c48e88bb1302 0x37600d80dd1542) (w 0xe742ff8e7d0c05 0x1ae43e387e308ea 0x1ffc3ed83af0762 0x89c10e80a28247)) (q (w 0x165c51889bb0246 0x45c03d818e84df 0x63407e80fb0ae6 0x1ee0ec86b311de) (w 0x4e6302813907bd 0x1ee112836900f5 0x228406682f10751 0x3744a240cd90a6))) (q (q (w 0xa761528334831b 0x87c47d88b70b71 0x160441f81d91d0a 0x14e429e866309b6) (w 0x19c433785230a56 0x15ac2b383bd09aa 0x22b434b868f1446 0x1f9c3258915126e)) (q (w 0x1ffc3d687ef0fe2 0xe7c3aa8dfc865b 0x159c26a433582b2 0x3e4377858f0cde) (w 0x1834009833510a6 0x24dc456832d002a 0x282c3f387991276 0xbc43f787f10c96)))) (q (q (q (w 0x18c449a84c5122a 0x1eb43f383fb127a 0x2c3c211893b0ffe 0x6343f7864b11ea) (w 0x6c06e89151286 0xae433440dd804a 0x63633a8089057a 0xcb6518835513e5)) (q (w 0x125c23580550275 0x1694347413b98f2 0x34431943358b4e 0x63a068c7c30f0e) (w 0x11c4314426584ca 0xf6c68743698c12 0xdde4f2869f0d0a 0x44625852f0941))) (q (q (w 0x1024271837686f3 0x1f2c1bc849d09f6 0xdde2e487ef0fce 0x14bc293846b0ef9) (w 0xddc4f38c790f42 0x20e43bc80111896 0xda61b4831a86f3 0x61c04d837910fd)) (q (w 0x2040cd81a5030a 0x6a44c088bb040e 0xde604d80dc830b 0x1434044852f0169) (w 0x107c0c989e7157e 0x1e842fc88928703 0x1a3c23b83810312 0x44625864b1bfa))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c53987ef0fe2 0x19a1c0c0811072 0x143404480d5033e 0x1e3c5398193157e) (w 0x12dc2fd84f480cf 0x67c3b8878108c6 0x31e43d0846b00ae 0x19c0c4810d020e)) (q (w 0x312c20f83770702 0x1de40cd81a50022 0x2043ff87ad1072 0x22840d489811176) (w 0xde443f83b51282 0x6a448e8207030a 0x8f2033c01b01ba 0x82432f84f70aa2))) (q (q (w 0x341c52082e3070e 0x1a0c01c82dd1422 0xac63c89590932 0x1f843bc80f90312) (w 0x24ec0ca883913ce 0x24d42958a191ce6 0x203c4988c4b1286 0x19c00d8ad90022)) (q (w 0xbd431c406781ba 0x1cf42ba40d58e26 0x1fbc3e540dd8f2a 0xaf41f14185842e) (w 0x171c3d189248313 0x94c04781908327 0x24620cdc1590916 0x1e8c5b341a58d96)))) (q (q (q (w 0x1d5c19084390882 0x6261ae81888353 0x7ca103c08f0471 0x2c420f9c15902ae) (w 0x2ee45af8c430b8e 0x14a41514209876a 0x28f40c842398cc6 0x1e6454387a51406)) (q (w 0x5cc6eb851a847b 0x35216ec4810fb2 0x34743bd82dd054a 0x10541a282770932) (w 0x179466b837f1c02 0x16fc20b8a371526 0xb4413bc5dd0b36 0x166c51b8a931f2e))) (q (q (w 0x19c2ee8919123e 0x64c20b89d285c7 0x1f5a0c9ca371b56 0x2a4c1598e870c72) (w 0x64e454891f0326 0x1e4c1a2c5650ac5 0x2aa42e3822100c2 0x28dc6d58a9500c6)) (q (w 0x1e47cb8a93041e 0x24942cd892d0326 0xb8c0d289271232 0x5740db80a680c3) (w 0xe2c5558237078a 0x15945038a930d4e 0x21dc1898747029a 0x1fbc1e582e90d7e))))) (q (q (q (q (w 0x249c48c806700c2 0x3502030c2e3034a 0x16842d289950406 0x7bc549809304ee) (w 0x17742cd8cd7146e 0x5762cd82d0814f 0x29e0338061014e 0x310c15283550fbd)) (q (w 0x1d1c4b681939536 0x18403380a70fde 0x80e1328874814f 0xf140d5423799da) (w 0x6ae2b281dd0986 0x18bc4d280d50fad 0x9de04982b30ff2 0x30ec2b1807900c5))) (q (q (w 0x21d4152816103ba 0xed400e8d6101f2 0x266454587971852 0x178c2d880c71196) (w 0x280c3ac401d841e 0x1254291877b0a36 0x11ea063c4a31512 0x31c03c8a9500c6)) (q (w 0x105c110801d0356 0x166c10785ad1b56 0x8da00ec0670bc6 0x2664465856503ba) (w 0x33b47e4820280c7 0xf22063c9991196 0x79c02d41ab9022 0x1a24244861d04f6)))) (q (q (q (w 0x2fc02f856309a2 0x14023806902c2 0x17e11085c480b7 0x283405fc0fb080d) (w 0x113c2b1805f03de 0x584386885100b6 0x18c06381ab0092 0xed438482a51392)) (q (w 0x232c4cc8a8b1f16 0x166c2f285b10662 0x2a4c04980670bc6 0x16e03080a7003a) (w 0x2a4c02d84a304ed 0x29c03085c7003a 0x2ae436f8318803b 0x1c2405f82ab054e))) (q (q (w 0x6ac42883b50092 0x232c4cc8f8b137e 0x24c2cd85b10662 0x347420b85be80b7) (w 0x9dc2d180d50ef6 0x24c02d84a30566 0x166c51b8a930822 0x29c0308067003a)) (q (w 0x4342458120803b 0x26644df849102da 0x11dc300405b9196 0xe8412589b908ba) (w 0x85c2928529076a 0x16c35286a70986 0x1fbc3e587990e8e 0x2b9c33183cb02a6)))))) (q (q (q (q (q (w 0x29c030801d1c7e 0x1a9c1da896c803b 0x744b387ef0e8e 0x28a00ec061014e) (w 0x9540f78d090b8e 0x22ac49289fd1ac2 0x3b8a02dc5ad05ae 0x30a441e81ef04a6)) (q (w 0x249440e81430e1a 0x24e431c80f90556 0x16c5498f9704ea 0x199447b80a9102a) (w 0x1bcc454891f0c42 0x16e49187ff0f5a 0x165c0ff85870c49 0x23a43da86491716))) (q (q (w 0x149450385290642 0x198c119841f0a46 0x1eb4496816d00b6 0x1e643f887790f1e) (w 0x248c3f788390ffe 0x1884332891f1152 0x2ab4132405b80ce 0x17e4c888c310e2)) (q (w 0x27f416b805d050d 0x2d8a02ec8250efe 0x156c3d98523187a 0x13445c840618aca) (w 0x5ec19486c280c7 0x584037856302fe 0x15bc438406f88ca 0x714037405f80be)))) (q (q (q (w 0x18c02e8137014a 0x151c61e406f8efe 0x174041805e814b 0x19c03189b100de) (w 0x7c01189b880bb 0x33f42e385b90146 0x126424f8071001a 0x119429188770f66)) (q (w 0x2a0c28f81ef040a 0x3e40ac81571852 0x29cc2d68787031e 0x363ff87ad1072) (w 0x7e18482d70381 0x310c17e822507dd 0x203440385971ce2 0x7c413882f1042))) (q (q (w 0x1e41ac87cf008e 0x38fc0548ae7001a 0x1743f787470f32 0x16b438680610866) (w 0x18c09b88f700b6 0x36033801d014a 0x45456989950ae5 0x32c4614801303de)) (q (w 0x3e415582a705ea 0x1d1c389815902ae 0x1bcc13a89390e4e 0x3454980930fde) (w 0x16c19884ff11ee 0xc044d2400d803a 0x1d1c3d985230cee 0x26c2011c7ef0fe2))))) (q (q (q (q (w 0x158a02ec9910242 0x21ec22d81ef139a 0x17420f87a10276 0x53424580230aca) (w 0x63c07c8107021a 0x1fbc3cc873d0f0e 0xffc41c877914e6 0x67a02ec7ff0f5a)) (q (w 0x126c24680231862 0x23c41c878f0d7e 0x62c19640238112 0x26444d883b50922) (w 0x17e3ff87ad07fe 0xff4030c6770465 0x107c37d8c31033e 0x23c044802300be))) (q (q (w 0x20e43c7877900ba 0x198c3ff87ad07fe 0x74033805b001a 0x1d541f4819e801b) (w 0x94c0c88853011e 0x249440e8b770cba 0x22ac41e80490a76 0x247c47b85ad017a)) (q (w 0x21dc29186bf1152 0x1f6c41c8a73034a 0x1eb457382390ffe 0x138c3cc87790f1e) (w 0x20e43ff8e3f1526 0xc4c35f88770fde 0x19c4918927034a 0x16e1c487ea8047)))) (q (q (q (w 0x26a45a183f706d1 0x2f442688670a76 0x148c27182bd0572 0x26ac16c817d0986) (w 0x23dc33289911186 0x1fbc3e587990e8e 0x148c451887a80bb 0x1e6426187b31366)) (q (w 0xc547b2406f8fde 0xbf4320841b044e 0x28c7388c430ace 0x26cc4df859710f6) (w 0x1ffc3ed87ef0e8e 0x128c3b486a480e3 0x13140f7806f00e2 0x1e1c07c8c9b1852))) (q (q (w 0x20e43bc88f70e7a 0x17c4196406f8b5a 0x26644df83b50e9a 0x1e643a384c31196) (w 0x1c52038c7ef0fe2 0xcb411282c30be2 0xed47388c4305fa 0x232c4d989bf0b2e)) (q (w 0x1602053c7ef0e8e 0x219c29d8e711686 0x2fe463884f1372 0x215c35e80ef0cb9) (w 0x165c1048b7711ae 0x85c29180bd017e 0x2a405384a30d4a 0x1c43f787cb0e8e))))))) (q (q (q (q (q (q (w 0xa04037808f0112 0x17471f8ae711ee 0x19c00e800d0046 0x214407e857280bb) (w 0xacc15582a71332 0x9d449c82f50e4e 0x17454986e70126 0x1fbc37987470e26)) (q (w 0x74006802300ce 0x1de4313878680bb 0x26ac02f806f9072 0x122c4cc806080bf) (w 0x1e1c0c7806f021a 0x1c641c8a730e7a 0x1840b1849b0ea5 0x107c6188999035e))) (q (q (w 0x1d4a053c8390f1e 0x29c251821707c2 0x107c3f787cb0f32 0x5b419a8060814f) (w 0x2240cf80a7076a 0x107c6188071011e 0x1e3c3f787f10f32 0x1eb41ff805f1072)) (q (w 0x8c02e86630ffe 0x1ea006c01d001a 0x39c4621859705fa 0x1c344b689651086) (w 0x1d1c459895f0502 0x20e453989190fde 0xbc40f940238c42 0x2594464805d95a6)))) (q (q (q (w 0x63c153896d076a 0x20e453989190e4e 0x8c54986f30e26 0x257c4b18e3f15ce) (w 0xbc418b405f80ce 0x39c41428eb11282 0x17c046896d076a 0x257c4b180231526)) (q (w 0x38fc57388b31232 0x32d41a8402380ce 0x1e1c10a80f90f72 0x1ffc3d6883914e6) (w 0x30442f885da80bf 0x20240ac805f027e 0x310c2cb832d06aa 0x25b44b283b51ce2))) (q (q (w 0x1eb43f787471166 0x8c33186210ffe 0x24644b180670cca 0xe7c06c834c8047) (w 0x326c262864705d6 0x29cc3c3818f01f2 0x1c63ff87db1072 0xbcc19681570129)) (q (w 0x1c409f896d076a 0x22d402489650b2e 0x24644b182810b5a 0x29e47b89671166) (w 0x15cc0ec862d10a5 0x21c1b783af0762 0x11e46178843011a 0x29c54986e701a6))))) (q (q (q (q (w 0x1d1c459895f00ce 0x8c4b389190fde 0x172c2568442810f 0x160401b8677083a) (w 0xbcc52682bd0ad6 0x122c362896d1ce2 0x63c08681010be2 0x24644af89630f0e)) (q (w 0x20e453987ff1166 0x4fc383403792ce 0x55c0c580950282 0x293419682b902b2) (w 0x25b41da8e7105e6 0x22cc4af8281006e 0x24644b187ef0f32 0x1bcc36088390f1e))) (q (q (w 0x21c331802312ce 0x34a01bc01d001a 0x259c01b8a93063e 0x257c48c88b30046) (w 0x36012801d001a 0x1fbc3a38193131d 0x262413986a6803b 0x19c3f78747003a)) (q (w 0x211a00ec00d123a 0x2474140807b0e1a 0x8e31089811176 0x2a4c721805d1a7d) (w 0x2a8406682fd0046 0x39c46218225130e 0x260445d898f076a 0x29cc48e87ef0e8e)))) (q (q (q (w 0x1bcc36087131072 0x36bc14c4023930a 0xa941aa823f0c92 0x39c462185f50d1e) (w 0x1e44c78b39076a 0x16b44c38aa100e2 0x8c4c482ff1526 0x1d1c4ae89811176)) (q (w 0x2b9c48e87ef0fe2 0x3400e89851c7e 0x304402f402380ce 0x261c550815910f6) (w 0x261445d8665065a 0x310c1aa82250c42 0x1d1c4c783b51ce2 0x198c20f891d0fde))) (q (q (w 0x102201bc98512ba 0x16d422e84e70b96 0x261c550896f19d2 0x263c1da832d02a6) (w 0x198c20f80371312 0x38fc3d68ae70046 0x26143f787f10ffe 0x260448e8067003a)) (q (w 0x36012800d12ba 0x370c00ec0d110a5 0xb7424c835501f2 0x1fb459f87df064e) (w 0x22a40548815125a 0x19c0ae88f91232 0x192409c8d3c8047 0x2e040ea83b506aa)))))) (q (q (q (q (q (w 0xde04b89131e6a 0xc9c16e83550109 0x2a441782d70fbe 0x1fbc3a3819312da) (w 0x8c0338723006e 0x209a011c06702ba 0xf8201bcb1715a6 0x12fc0cf80b50936)) (q (w 0x14a461881e90112 0x43c5c787e5040e 0x246447c81d1083e 0x1e6448f88a91246) (w 0x20e43c78a730fde 0xadc2d0847480bb 0x55c10f83570fc6 0x1f940a48b9501de))) (q (q (w 0x20e453982f7021e 0x17e3ff87db1496 0x3634127825d119d 0x17f4051845f03ea) (w 0x18142e3830b151e 0xa1c3c8863b1a02 0x247c14082d70e16 0xf9c2ed40718612)) (q (w 0x1c3c0b589390556 0x1c45498f9703f2 0x2a440a8925103a 0x22a4491891911f2) (w 0x1ffc3d686210cca 0xc2c477407180c6 0xbf440487910aae 0x204c4348b231ce2)))) (q (q (q (w 0x25c489890b0162 0x18844848905114a 0x1ee14087ff0f5a 0x894042c35711dd) (w 0x39c4621859705fa 0x2094410880d104e 0x21e3f78747105e 0x28e4ca82571371)) (q (w 0x165c137824502dd 0x1eb44d889a5151e 0x29e20087ff0fb6 0xcd4112825d0109) (w 0xed47388c431d62 0x18140518401014e 0xbdc04382d7050e 0x1d1c310866500f6))) (q (q (w 0x1ee14087ef0fe2 0x17ac209802f0bc1 0x2184591851f00ea 0x159c3a6402f812e) (w 0x26544dc857d076a 0x3ac44d840859352 0x214124870f010f 0xbc17b82970bde)) (q (w 0x3e417a80370612 0x24c152815302b2 0x2a4c0b582751272 0x1fc43a380a900f6) (w 0x1c4c41c87790fde 0x4dc23480710de6 0x29d2017c0a500c6 0x190c42183550c92))))) (q (q (q (q (w 0x165c17b81a11886 0x25944b188ff12da 0x1d1c0528071005e 0xbe3ff87db0fde) (w 0x17c1da83350921 0xde3f787f1021e 0x4342458363033d 0x5b424886771862)) (q (w 0x241448981d1083e 0x1e641ff80371212 0x20e43c78a730fde 0xa7202fc7ff0f5a) (w 0x3ac403c81ef1c1e 0xbdc5c781491ce2 0x17402f88ff12da 0x292c573802f0cc6))) (q (q (w 0x20e43ff8e3f14e6 0x3403386650046 0x1f2c13488ce8047 0x2e40be402f8fde) (w 0x5f44cc4071857e 0x63a03dc7ef0cea 0x29cc103818d0916 0xec433440859072)) (q (w 0x34c6178159011a 0x1fbc3a38189155e 0x150412980ee814f 0x21427180dc8163) (w 0x61435284c3031a 0x81c11587ef0f32 0x205ec83914e6 0x184426184410ace)))) (q (q (q (w 0x196411e80cb12f6 0x13fc04982770566 0x1042334001876a 0x146c2b180e3024a) (w 0x1060ee813709a2 0x29c46218bcd0d1d 0x23ac3eb87cd0ea2 0x181c1da8b230b8e)) (q (w 0x12f42728041081e 0x166c5fb82111216 0x1c440980011526 0x25c489890d190a) (w 0x199447f88f9114a 0x19c00685b10046 0x2ee422085d88003 0x159c0d487b5124a))) (q (q (w 0x6940b681890986 0x247c49688cd124e 0x1e643a385b10cca 0x20e43bc87ef0f96) (w 0x10600080670046 0xd5c12e815709d5 0x3ac44c583a706ba 0x26fc03d83b51886)) (q (w 0x1fbc3a388cb1332 0x29cc10386f30d82 0x28a038c2f71072 0x1d1c17f80bd0412) (w 0x1ee0c284a30fde 0x73c4638be911ad 0x148c03d40bd8396 0x1c403dc6a5017a)))))))) (q (q (q (w 0x42d886650082 0x822020c0670046 0x210c1ab854b02d2 0x29347388c430ace) (w 0x25b44b381a105be 0x1044af89191166 0x8c00087ef0e8e 0x5b41ad400180ce)) (q (w 0x244c1148c850922 0x23fc48288f9114a 0x20e43bc87ef0f32 0x7413c86768083) (w 0x6941f5816d005e 0x247c454892d124e 0x7608787ef0f32 0x740a481c9006d))) (q (q (w 0x43c0a287ff1496 0xe1400c8094803b 0x52418f8157076a 0x2464459896d12ce) (w 0x2e3c3f2804d003a 0x1ffc5398a4b0082 0x16c400086631072 0x8c00680670cca)) (w 0x3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69822550150436427130994719),(1,1805962143481282566),(4,98967590600839),(5,12952879201),(6,864791738131415071),(7,810742502202146849),(8,1761313),(10,1035928528602734689),(13,136354945564703),(15,4888585659091605959962711001489544),(16,130303940411438),(17,72844864699473000067760159),(18,114),(19,1581239),(20,11585037196439035723821),(21,12214255649),(22,19647221536770239666315286),(24,12953444448),(25,127005874454574),(26,571986333341177440529937596447),(29,52779779743758),(30,1116958685869383735),(31,16443400341),(32,72542264228617576994045983),(33,103367622153040725921095702),(34,106113409409163),(37,309515236545769524621889232925),(44,10470228001),(45,136901480013993),(46,4665404853774380450047725104529439),(47,313090019938341401189310503728436683735071),(48,555359932556746787041540696226421193048095),(49,1121522765482598600),(50,1085473624411078809),(51,16644571167),(54,990910129078771859),(55,34155733464320174276730894),(59,6973680004563905896616),(61,41374554125713694730729675630984822815),(62,869290945887281182),(63,2535583481012140424776713698328608),(64,126456722931745),(66,67959073444400923181320958101361524767),(67,8485961676806473269290),(74,193132550029904561722414415878),(75,119309226369078),(77,12885917729),(78,1010265462141227400649450840096),(79,1085473624813707417),(80,13577312604388663763017),(81,34760528316430630261211168),(82,136905372655817),(83,156548666299537590375664429372917676245023),(84,7932536844291819167761),(85,792727004046802990),(86,4381495708741934918596408827347078),(87,111830250518345513156714546),(88,306061097247628114807143644967526469986597267774365706),(89,7114334241),(90,2332724718724998253256490438705158),(91,7121289985400442716313),(92,1022603762376443580140264611857),(93,247613398103517349159771635746),(94,925731),(96,34759015656392788417978390),(97,12885377057),(98,132503030603822),(100,118761685639303),(108,101709188136992),(111,972895731106128019),(112,9187564043224099520687),(113,120959970500755),(115,20771499876441781920070138920570273824),(116,264949393471234821048244518918),(117,1787947744971800582),(118,20771641885506934774380013500949086241),(119,123615579906890551083130902),(121,596740296136165299568834248729),(122,34712057846536005809471313895814696332731686862872),(123,12282355847),(129,421969577030705656456758333513648002187274),(138,212942008510136900825406062598),(139,1823976541990764550),(140,13872496542763148828713),(142,52895596157229839673450518),(145,33067857354168633469377840186987115144480955891746),(147,168799163856272483143475468774585410043938),(148,1040432130981806224),(150,75262753502447621003026456),(151,8276134279941896886416015664881757),(152,8892253987565024190600),(153,37783175050991113221849110),(154,156341816625520319638839257157122638013287611293731922079295733791),(155,14228750536),(158,4132543599405718667321),(159,517972787932028935),(161,58830448975883),(163,2535581007247792588184223685558303),(164,93695994163116321102151711),(165,8296332498741585417643786171047959),(167,1012721392360838498943123038222),(168,309519165923789313519502458912),(170,9187347842953120178191),(175,29319698144468330805977110),(182,12987070831176561827872),(183,276899572657911084732245871725231149004965029429477410),(184,6288079354822128305727094372368439),(185,136903762043084),(186,3529448788387667288084236778881055),(187,32702437332454480851705718958408879864043574444066),(194,62129185759311),(196,11806425149669825126432),(199,1288047087694594062),(201,792356889667285430367330721824),(203,2150183024433192946639856491315210),(204,9150454352606544199696),(205,8296213653474466247241273599811609),(207,1841990940500246534),(210,131947905556538),(212,534985032062155697479901878469187024314444),(214,9150666050926625734753),(216,436897547668365329),(217,4612231017210728374301),(223,436899746691670033),(225,72846303991414398905426065),(227,170161290386949752972738570264342558072866),(233,64986515114354248252702858),(235,9187564043223227007144),(236,14905419600110310195234),(237,170157800778040553344680790671031628202009),(238,14832697501),(239,99515601338502),(240,869291496851112093),(241,4242998860773306089494),(242,864771402066083873),(245,1121528813869211697),(246,194621209362531),(256,10847144907794660253702),(259,10551893424771143294983),(260,53174170686215824254681170998230212640),(261,1116998272918429726),(264,1040455773166362759),(268,33615931609011085644674712373973603488201722576928),(269,136903761952921),(276,131953609867318),(277,2398342472198974070813),(278,12416573609),(279,869291496851210400),(280,8892118859784725340299),(281,19109741775214669350266416369177460767),(282,1040449725651321031),(285,252553672137058329290067755014),(286,874050957662197947152369704974),(296,10994736874783114616842),(297,15089589791725851959306),(300,11544125578),(304,1349351631349145734466019032249844137680060422),(309,9150404751430206619678),(311,33067857354168633469377841093755266830647962124320),(312,1035891140911906854),(314,355810211233259546),(318,824254950284402785),(319,4612231017211802509372),(327,11142914320168420425742),(329,109416272695371181439967262),(330,11142914320168420458531),(331,1012658830597341971164761939978),(337,2194797043434361205291775286313058706965465491044688986143),(342,6369154516018870414313640757256242),(346,98967590625448),(349,614090802119094926869317025822),(352,93693927983656080322551830),(356,7121289985399368458273),(357,35738154893360),(359,508960090112991264),(360,1121528813870399702),(365,72844274655902706757886055),(367,2535585960821560004709234644541472),(368,111230030490272941004415009),(371,96768768434215),(378,166029410197518),(381,19109741775203183226652356906829799434),(382,13356005718149585920045),(385,1414234190802993194),(386,1747451636638908488),(387,12081062034),(390,34759015656392787813941270),(391,61484056442545548688442607980019204146),(397,1837523629186318408),(398,1117024663346004022),(400,1769969634775760968),(401,113643491678315715204800535),(402,72542264494350848615694368),(405,963836847220981792),(407,421967084667289578646179748031015021772834),(409,37782879758955350617096239),(410,208915598712892),(411,9187347846800874930321),(412,1396217600518053938),(413,767611684168065468537604784168),(416,1751918947952836614),(417,136353804157017),(418,115462278168669),(419,106114214731921),(420,824256599686324359),(425,2028387053007461865898507810070534),(435,1598796560622239750),(438,614090803521092503120124436513),(441,1116976274834137118),(442,4192877687674215211631825992392432482469347382),(445,206724829847640),(449,1769933346462318598),(450,508942496047562769),(461,52174227224088951577941800193437548550),(467,1414163272303001611),(469,1059735010793124028277760385050),(475,131954281152545),(477,123314898163171308555829320),(483,8892371075658583056529),(487,2028377149487147582856308617043978),(488,869290946893971601),(494,12986944725439192760337),(495,1441187618913452064),(498,136353803870266),(499,7890052946971171092316472484290583),(501,4612194978516896579613),(503,3925101312742167678799194081404364583195639833),(508,7261870236196289693586831184224263),(511,1612415116274950179),(532,12027736550504451858438),(542,810745251450986526),(543,61149538703032508463458321038026858550),(547,1414216053290549298),(548,79173159346191),(549,262457192598933338477446643718),(552,9187559539076260069576),(554,9150666051479267631150),(555,62129386946608),(556,1121528813870358728),(560,1486230763086635018),(561,1486246156249423882),(572,508942495779250208),(575,1085463728604979335),(576,1121528813870227632),(578,9150021957557917319198),(579,6369444173129812637842476311650351),(581,15089702383366206349318),(585,1504246261309063182),(586,1504246261309030414),(595,503637012683250568798615480422418822086662),(596,18777373877036475300431007980816949270),(597,2535566149850188328264132368547871),(601,94905289052747901348233258),(605,864786790261981206),(609,12987016787981905813536),(614,1522263958689046546),(615,819734300642762767),(617,13355924648407215857675),(620,869295894897565841),(621,14942425704640249831496),(626,819741454247182390),(629,247603725516224686323537100806),(631,1116971880478400527),(633,869296444452053131),(638,1116941091468476446),(642,83569393745953),(643,12618608874393092939858),(649,108203325485551235583762470),(664,64684246648839161850224670),(667,12618036865563303231567),(672,297135835857889432578000748568),(678,1121502421832638609),(679,58337127877493918333534224),(687,411077715827796721407849408258558233034758),(692,15052993577442286829597),(703,29319845686869884500394006),(704,15053106169082507141192),(706,355801964828901393),(710,1585320401323098192),(712,1585320401323032608),(713,1585320401054597152),(716,194620672491619),(717,227),(718,11806479192865622130736),(719,74962256118053576584200222),(724,1137470048974230552620429335710878773922611210),(725,2535548806298001085418097323819039),(727,101167352037523),(731,6457139632101057110047),(747,13282160193960348811304),(755,7083910055710064762911),(756,1010265462141132823407404638240),(759,14351814606019314769930),(760,14351832620417824284678),(762,4612203994514123972650),(763,131947905368112),(769,58830449360938),(777,17530678889124769464139782),(778,12147884065),(781,1441257437633314846),(783,108207347177501578609770543),(789,1657386792527921200),(792,69520318997284393587310651),(793,195612056885992719552767737871),(795,1085481871217631337),(798,9187564043226314096814),(799,886434588447329560670866243631),(813,13724936101522781667380),(814,15052993577442018426905),(816,263428181326936634102202956220395304184451595774312454),(817,1753174),(822,66497856833787026402918539),(825,1693419988130136120),(826,2028436574538595664740951072702495),(827,15052993577442018517068),(829,11807033205447031865376),(831,1121530463204606041),(833,1080969470195408960),(841,1711436585126035516),(842,424),(846,563009333223759931),(848,247723820377620494),(850,508960090113040416),(854,13651153631026661179442),(855,170161124172583240076370522944585802842146),(857,14315123789751604543522),(859,2535548817784198423395765091368994),(860,15089887040847405711394),(861,1121514518809354390),(862,16617317561419300461217300369379508230),(863,53332488618016),(864,3547451),(870,203417369329699),(875,3318043),(877,64473683330876377718920003313610309666),(878,1666466566462398514),(885,869298643206905910),(886,14647165183078376472610),(889,432),(893,1504253408134668358),(895,3350823),(902,136903627563161),(903,463901001343385614),(904,91276150149420264703877134),(905,3547439),(907,118477091726176767405522960),(908,1121515066820583463),(917,34758794277445106609111062),(919,3547447),(921,1085481871218172070),(925,1121528813870129326),(926,436892599731879950),(927,13872496542762679066649),(928,4462608010857171378351591249772683),(930,869292046471782415),(932,85767275937822),(933,6936696433976766726171),(936,3547457),(938,2028471242300489109506482273075206),(947,3318099),(951,80273610948638),(953,1116976276981882910),(955,3481935),(956,3514703),(963,17594266599438),(966,3449175),(967,3514711),(973,435807790716356108556700885127),(975,20605366676720917908702815054700265506),(976,463918595677175822),(982,3449191),(983,3481959),(984,481918149437284378),(985,53332488683552),(989,1085494517749522601),(991,1080963973845483571),(993,30790016974870),(994,297137347494792792734781767714),(1002,12322934001327489499150),(1005,3449203),(1007,1121528813870055600),(1008,396364600662482975),(1010,10551929453568162258970),(1015,413),(1017,12323321301549594304543),(1021,1121523313090437255),(1022,3800385095994014294027),(1023,420),(1025,11437373171306787553299),(1026,11806208973589243494429),(1028,1612345298024603689),(1031,1035945574924869696),(1036,85768417001505),(1038,126451555524666),(1041,9187347831406906712094),(1045,66528238829624),(1046,416),(1052,428),(1056,32438948806682),(1058,14362787926),(1065,17594266632214),(1076,1035927977571672118),(1083,53332220182560),(1085,517972787932479526),(1087,12885540897),(1097,12885770273),(1104,32989308665882),(1107,819735405792378934),(1111,864771402066083904),(1112,91277847448039477437923375),(1122,34156139261156903793066016),(1124,481918149437308975),(1126,131947301388320),(1127,35738154827808),(1135,26391433527334),(1141,111225787599529900205940815),(1142,53199119357155448965939336),(1143,2271877479334687806636249575604240),(1146,1035933475196633138),(1147,126458267099283),(1172,463901001410535438),(1177,1121528811319795872),(1180,355810211233259542),(1184,32989308600346),(1194,355801964828868625),(1207,13356523699727839789130),(1221,517946946456313882),(1225,8486371567602402451558),(1230,66527433523256),(1231,14020088505352482938909),(1245,35737886392352),(1256,67133519155187911042231414372339908647),(1258,1085473624679514269),(1260,517946396431958042),(1267,463919145969901590),(1271,12987052816778924843040),(1276,63779392602162),(1277,100949475365906288218857486),(1281,3547423),(1282,11142297321521979711530),(1284,11806425149669892284448),(1285,14020088509751536082989),(1287,1080969470128021536),(1288,55315034689386229911437448),(1291,11142315338119512449038),(1292,12886081569),(1297,14020088512500382261301),(1299,16443138194),(1300,96768768565387),(1304,35738154893344),(1305,11142698173774585741350),(1308,481917599077490714),(1309,1121523864993988761),(1313,3514721),(1317,3449143),(1318,37783101264017565820608544),(1320,67959316865511071794822338479277752352),(1325,3481903),(1335,1117010367546597430),(1337,3514655),(1338,1121530462063755417),(1340,2434136759790973803798492227059736),(1341,131949784834078),(1343,1085495066498539680),(1347,3383631),(1351,517973337956999210),(1353,1425454),(1358,63228831621150),(1360,126451555524704),(1365,100617059246215),(1366,126454307012635),(1367,4243233054552609906714),(1369,3481969),(1372,10551893420373096783894),(1374,132502963200105),(1382,13208332681418425950255),(1383,136347294523422),(1385,11142315338119445266446),(1388,12886179873),(1389,1085463728604979342),(1390,1819518574713471015),(1395,3416427),(1401,16643956814),(1412,1080922741420982302),(1413,1121523865061097589),(1414,869298093920813089),(1415,1035933475129811008),(1418,869298093920854161),(1420,1040450275608043655),(1422,106115020226720),(1425,136904768684244),(1432,563016481593032760),(1434,14020088512500852293692),(1436,16107020384),(1437,13356005721448725102666),(1438,109412682498185),(1439,1121528813870252208),(1445,13577312604388730871887),(1448,12987052816778052313120),(1450,616566985941785177053134708909),(1455,563013732679901244),(1465,111225344855148633803726895),(1467,1630361895557636173),(1469,13208413748962376736809),(1479,10551929453568162258958),(1482,11437373169657520209951),(1484,100949475365906288218857546),(1486,1121528814205984976),(1489,96718234826095207838384153),(1491,13651707639209487368242),(1492,1040450275608019079),(1506,871568124268244830591187165214),(1508,9187564043226314358984),(1516,544988887400448032),(1518,508960090381549647),(1524,563012083009732650),(1526,4612194960923368480800),(1531,1121523315976626377),(1532,1085495067505336465),(1538,1085473625417687185),(1541,15052975560844150145052),(1557,1121523315238314134),(1559,508942496047685664),(1564,1121502421899804825),(1566,136905372664009),(1568,1121523865061171353),(1569,11806479192865622130720),(1573,14362001441),(1576,136904768463029),(1581,131947905556510),(1583,100059182391311),(1586,11806479223652350337056),(1590,122105197422654854925770786),(1596,12322888959833724805134),(1597,106114483200145),(1602,1080963972637270070),(1608,13651113095330338922551),(1609,9150670557827942441133),(1616,1035913684591624253),(1620,8486322025807343861928),(1630,10551893412126692392977),(1631,11437499272096421175334),(1632,29922832695026112912244742),(1636,8486326528305781686415),(1642,1035927976296177703),(1643,1121528813870399654),(1645,11585118260682304167978),(1647,1040432681274703918),(1648,9664061455),(1651,12617969311018801094687),(1652,14020088508102268911676),(1653,10469621787),(1655,2271889873847502041422045460684834),(1659,105557411618831),(1664,98967590600762),(1666,98967590600734),(1668,132506721845420),(1669,1040455773099180166),(1672,127008760971335),(1678,12322785372643577421855),(1684,8855486620552029077654),(1687,788210208870621214),(1692,1085466478122246174),(1694,1121528814205984944),(1695,11585037196439035723823),(1696,13355929156955920621615),(1697,15053101674829869383732),(1698,136904701386921),(1699,10551803340134145040398),(1709,9187577553474769576146),(1712,96768768655499),(1713,101167352152230),(1717,1121502422503882782),(1719,136905372336297),(1733,13208386729564038815782),(1740,108202698242195238399959087),(1742,126449676247070),(1744,297137347494716231541116469282),(1757,106114684551225),(1760,16107307089),(1761,563003285104230429),(1772,1044962122311319761),(1779,1085463728873414798),(1783,10551893420373029634070),(1792,136904768422068),(1795,11437499272096421175318),(1798,98967590600782),(1799,1035927975088218151),(1803,12987016787981637378080),(1806,100059182391339),(1821,869298093987987513),(1823,3408064),(1833,1121523315305357481),(1834,11142342363015744405542),(1836,109412398870107956040917039),(1847,4612194984015663063088),(1848,562985691509030944),(1849,12886147105),(1852,1657456611247792158),(1855,411078048925814595148352666896638757109794),(1859,111225787599529898595065903),(1861,3506368),(1863,4125806661722910743014263376384913609589063714),(1867,12618009843414642122777),(1878,1085494517279621265),(1880,562985691509047338),(1886,106115020071065),(1895,11437526291494759424041),(1897,6288294709540321106910483858055195),(1900,436884902009831455),(1903,127007955665030),(1904,1121523314298642585),(1906,487304290122605574901487157182466651111458),(1924,108202661326189092844003375),(1929,9187527987483609186358),(1946,1121528813870317752),(1962,113643491624268673533354039),(1971,132506721951920),(1995,3892699151),(1998,72539497140423885949485070),(2019,869295894763380881),(2029,103916198355110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387161 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243464282091215 0x1d1c47c80971226 0x76c2a0401d8fde 0x18c228402f89c6) (w 0x624261802f086a 0x2334493816d0a46 0x199448f88a9125a 0x13fc3f787990e8e)) (q (w 0x9741a94037803a 0x3ac44c5835d06ae 0x26fc33a83b51886 0x1fbc3a388cb1332) (w 0xbdc41c8a73040e 0x1d1c10482de80e3 0x1ec03840bf8fde 0x86201bc01d006e))) (q (q (w 0xb7c5268e710312 0x2464459896d12ce 0x7401b896312be 0x763f787cb0e8e) (w 0x55c1da83850129 0x259c00c8e0f009a 0x2e3c3f288b312da 0x174020805f0292)) (q (w 0x29cc525801d0cc6 0x8c00088390ffe 0x600680670cca 0x72411d4037804a) (w 0xc45494041843e 0x17e2a6883a80bb 0x12942ee8bf91025 0x9c47f8499190a)))) (q (q (q (w 0xc40ba898680e3 0x263c17b89811176 0x4d204ac91d00f7 0x94427784491042) (w 0x3ac14f870305a6 0x8fc12f804f00f2 0x27644c5818f0396 0x1f9c3cc810b020a)) (q (w 0x20e453987ef0fe2 0x31e54987ff1496 0xc1432686511389 0x12542f885a7093e) (w 0x131420b86cd0c8a 0x20e43bc851b0a3e 0x20d2065c7ff0fb6 0x336465885b013e))) (q (q (w 0xc6c322864d1389 0x33424587550b02 0x21dc3d9837b093e 0x1cf406585230d4a) (w 0x31c0ac818b02a6 0x42c07c85b11526 0x1f9c05482f701fe 0x31e3ff87db0fde)) (q (w 0x1a9426184e30ae9 0x98c1628185028e 0x23245698a1703e2 0x1e5438a85a908c6) (w 0x122c2f881590ee2 0xbd413a873d1a8e 0x1c4c06380cb8126 0x1bcc054879914e6))))) (q (q (q (q (w 0xf4c17b87ef1072 0x42c082810f0b62 0x69404f8862818f 0x2240c78661029e) (w 0x247c496809d033e 0xc8a068cb511152 0x14c5fc82910b8e 0x19840cf8499034a)) (q (w 0x22a448f809d0c96 0x3e5c13a892d16a2 0x1c4c40a80d11526 0x1e643f38a730ef2) (w 0x1fbc41c86f30152 0x20f4495810b020a 0x2540878663018e 0x134411a405381fe))) (q (q (w 0x662063c51b0a3e 0x7bc0e482a104c2 0x23c0ab8a93067e 0x24e452580790106) (w 0xbdc3ff878710a6 0x27449640d18b62 0x7bc19f82f9033e 0x2a4c40a82d30542)) (q (w 0x1e40448083011e 0x1e1c49c87991496 0x22a448f87ef0ffe 0x25402980d11256) (w 0x21dc26c8dc080a7 0x5c428d83550a46 0x111c356809f098a 0xbdc4ae896b12da)))) (q (q (q (w 0x1ffc3ed8a4b1232 0xd9a041c6f30d82 0x16ac3218599048e 0x257c4b68af30956) (w 0x1ffc3ed82f71166 0x210c0418a93011f 0x41408580ff0cc6 0x24642d880f9021e)) (q (w 0x23c100408380a6 0xd9400c83830df2 0x1f0c19f804d02ae 0x292c041878710a6) (w 0x246445982f70ffe 0x942d8805312d6 0x29d436e851a80a7 0xbdc041c3970a96))) (q (q (w 0x153a047c91d108e 0xf4204ac8070372 0x25604a81bb18f6 0x212441a804b1061) (w 0xfc056404b90ae 0xe5c2a58a750a36 0x166c10880950096 0x2a4a01fcc2b1a8a)) (q (w 0xf4c17b803f0196 0x1c4c3f787990b62 0x20e453982070de6 0x1fca01fc6630152) (w 0x3cd428f8a93034a 0x20541cb854b0a9a 0x23c054803f107a 0x43c08280ff0cc6)))))) (q (q (q (q (q (w 0x1f6c41c877901f2 0xcfa01fc0530ffe 0xbdc70381570082 0x1efc1f586328083) (w 0xcfc1aa82f90fbe 0xb4c15081ef067a 0x1044548815125a 0x1e40448a930062)) (q (w 0x1e1c4298939197a 0x16c40138207007e 0x1ffc525883914e6 0x20c421403f80a6) (w 0x3e408780ff0cc6 0x3832025c91905ee 0xeb41f6833702aa 0xa247e381bb074a))) (q (q (w 0xd5400c804119c2 0x381c19f804d19d6 0xbdc025878710a6 0x1f6c360803f1232) (w 0x16c43ff86f31496 0x20ea01fc02500a6 0x94c0dd85790e82 0x28a40d9809d10c2)) (q (w 0x229448282d31226 0x1260358049004e 0x6ec2bc87411679 0x21843dd82e50262) (w 0x351c0a68499190a 0x2a4c62f82751a3a 0x135c453806b0092 0x147c28d8813082e)))) (q (q (q (w 0x23fc5d480a9018e 0x1fbc3cc8911012e 0x9c41c877914e6 0xdd4489404981f2) (w 0xc7453789ef0c42 0x23e42d880490cc6 0x1fbc3cc8b510fce 0x9c48888ff1206)) (q (w 0x2744894049807e 0x1fbc3cc804901de 0x241447f89031222 0x9c01f88a511f2) (w 0xb4c05c88128093 0x16f44758d610f96 0x2c8c48985c71e26 0x12e2d880271216))) (q (q (w 0x2c8c485843f1225 0x2a4c68e8a870f96 0x105c26b88a70096 0x31c28f851b081e) (w 0x9c47f85b11752 0x1bec18d404b80e2 0x149429485030296 0x20e435f88770ef2)) (q (w 0x23fc07c804b0cc6 0x1c404b88a5120a 0xfc01389030092 0x1ae3758b1480a7) (w 0x20e0a9856f0afd 0x1b4071847d0301 0x77402288a701ae 0x20c43084e50dd6))))) (q (q (q (q (w 0x166c064891317ee 0x25c729807111f2 0x4c0924045804e 0x135c3b1812b0852) (w 0x11b428b83210a82 0x347424984170872 0x16442c9877709c6 0x317c55c823d0dca)) (q (w 0x13fc02580451526 0x25c48288ff0b62 0x240c02480710cca 0x116029803f004e) (w 0x14b4409805f1525 0x198c0af89551272 0x240c0248053008a 0x94013803f11fe))) (q (q (w 0x1162a58c40807f 0xee50b80b30075 0xb4c1638615001d 0x3e0ca83f5059a) (w 0xe5c0d185b70259 0x129a024c00f0062 0x1f6c1468a170b32 0x12e37987130ffe)) (q (w 0xa94141830307d9 0x166418a864280a7 0x1eac0298a170096 0x5240fb81f10916) (w 0x1c4c36083550d42 0x61c0ab8a4b0fb6 0x78c3ff86f30f86 0x43c0ca85b105ee)))) (q (q (q (w 0x4462580270056 0x11b43aa404b807e 0x2f7420c842119ce 0x15441c878f0fc2) (w 0xbe432489f880bf 0x10841cb86130cfa 0x347429183e50a02 0x1de43ea805500be)) (q (w 0x67428281e31072 0x249c7cb891d0946 0x12c48f88a91232 0x312c013802b021e) (w 0x3a025c03f0022 0xbdc3e1805f86aa 0x312c013802b021e 0x192c0e3406d8022))) (q (q (w 0x247449583e5125a 0x247c4548919124e 0xfc015801100da 0x1240258a93004e) (w 0xfc1e9804b1526 0x45c3d589d08093 0xe940ab848b0482 0xbdc4c58d3f074e)) (q (w 0x1bcc36087ff0fb6 0x1c42025c1f70392 0x12c395806d830e 0x5240078a9300a6) (w 0x292c38986c106aa 0x6543ff86f30f86 0xbdc0088c4b021e 0xfc2d880270056))))))) (q (q (q (q (q (q (w 0x24b46dd8b308097 0x166c5e4892b07ca 0x69c40a82e51d5a 0x12c48e8011032a) (w 0x261a01fc03f0092 0xfc01240498166 0xd540f782ac807f 0x1ffc52587c3067e)) (q (w 0x3402025c6f30d82 0x205463d8ebd068e 0x14e40c8505034e 0x243470e8be91225) (w 0x261a038c8691216 0x12ac4d8400b8016 0x3b4c0e481f91322 0x1c4041c2f7155e))) (q (q (w 0x1c4c3ff8a4b0492 0x9c01f800b0de6 0xcf2038ca93004a 0x22c40fc82a51c76) (w 0x33a42628344811f 0xe8c1d0845b0c8e 0x242443485f51676 0x24340058025029a)) (q (w 0x1ffc3ed87ef0fe2 0x244c01f882d15ce 0x30e44884095804e 0xb4c0dd85c91076) (w 0xc94475816d0d7a 0x93447f8229099e 0x1c4018800b0bea 0x243445289051212)))) (q (q (q (w 0x1fbc3e58799004e 0x63c0128017007e 0x29cc489809510a6 0x264a04ac0271072) (w 0x21340dc81e11d7a 0x133204bc03f155a 0x276323864309c2 0x122c3c480970b2e)) (q (w 0x1f6c087810b01fe 0x2f417b81570ffe 0x182c1228a8e812f 0x1042cb864315ba) (w 0x381c19f8019022e 0xa0405e80970f0e 0x5643ff87db1496 0xa020c2f702ae))) (q (q (w 0x1384266878507f2 0x191c32181030c92 0x26fc5d3859705fa 0xbdc02089ab1196) (w 0x1ffc3ed87ad1496 0x56401f882d15ce 0x1c4005802502ae 0x34a40224041812a)) (q (w 0x175408c4097935e 0x1acc05b80970c96 0x328442683b90372 0xeb433189911362) (w 0x1e1404e85971356 0x72c12683410006 0x262c17b89d904be 0x1f6c3f787e7004a))))) (q (q (q (q (w 0x41408580ff0ffe 0x1043f2885301f2 0x20e453980710016 0x381a020c03f012a) (w 0x44625810f00be 0x1c401280270056 0x10602087ff1496 0x72c027825f0895)) (q (w 0x5c4c589d9020a 0x17e29c82ce802f 0x1c3a038c27511fd 0x43c0c381f90582) (w 0x312a04ac0111896 0x213204bc01101da 0x2742cb8aad013e 0x3fc066848b0f12))) (q (q (w 0xfc310810f0216 0x2760ab815305ee 0x27408e82e7067d 0xb543ff8a4b0fb6) (w 0x104005809d85ee 0x2ce11f8840815b 0x29cc0c78079053e 0xb5417b80ad0756)) (q (w 0x66c32e40ad8082 0x23fc267873d0362 0x29cc40988a5120a 0x218404f883b1072) (w 0x63a05bc02702a6 0x20e453980b7099e 0x940208027015a 0x1e40598de6815b)))) (q (q (q (w 0x2741d58a73031e 0x1aa04ec2d505ee 0x2a3a035cc05045a 0xb6c6f340b3957a) (w 0x21846a3807915b6 0x242441c8a7300d6 0xb5401f8027013a 0x2c02080ad004a)) (q (w 0x292c124808280d7 0xfc37987130ffe 0x27654980250107 0x2b617883b91191) (w 0x2a4c0138c5f15a5 0x18435e8114816f 0x118448989390bd2 0x5640ab848b0ee2))) (q (q (w 0x1fbc3cc88a5120a 0x9244848a8f08de 0x7ec038803f004e 0x1bcc3018713016e) (w 0x2424549824910d2 0x94013803f013a 0x240a030c00b00d6 0x94030802700f6)) (q (w 0x10416a804a80c3 0x44625810f032a 0x12e01380610056 0x2c02580831525) (w 0x9c030802b05ee 0x8b403b8ca88097 0xb5400783f3163a 0x1ae0ca803f004e)))))) (q (q (q (q (q (w 0x1eac16281ed05f9 0x17c424589b10e2a 0xa3456981f103ee 0xf4c0c380950d42) (w 0x9240158c4b021e 0x1bcc38987ff1496 0x9c008882d15ce 0x23c4b14071807e)) (q (w 0x1c43d88def075a 0x1bcc5398a4b0e26 0x1ac54988390ffe 0x65402086210016) (w 0x44625810f007e 0x1840d380270056 0xeb44a040418096 0x1c4c1248095011e))) (q (q (w 0x1ffc3798a931496 0x43c0ca800b0062 0x9c01580111896 0xfc0308041130a) (w 0x125421c85688083 0x69446684c30c26 0x1e6448e891f1232 0x249c41c87790fde)) (q (w 0x414085819f0316 0x249440e814311f2 0x173438b404b9152 0x17d447581a904ba) (w 0x249448f892d0bee 0x20e43bc87ef0f96 0x2ddc0d28919124e 0x2334261895509c6)))) (q (q (q (w 0x1e6448e83d31232 0x249c4168ae70fde 0x1044918925103a 0xfc013804b007e) (w 0x12e01282810082 0x15341828b511255 0x20542718b770bde 0x23342c284c30112)) (q (w 0x2474454891f1232 0x2b9c3f78799124a 0x29cc0c78927105a 0x214c07f883d1072) (w 0x207401388f90096 0x12e0128041007e 0x3a2030c5f50f3d 0xcfc04682f905de))) (q (q (w 0x1ae3ff8a4b0f0e 0x3fc33180451079 0x24ac030806b021e 0x9c428985c70b9a) (w 0x2494454891f0c3e 0x23e40fc87ff0f5a 0x9401f8923004e 0x104493804b1526)) (q (w 0x116020891d00a6 0x1c541628569037d 0xf9c1138613033e 0x1c3c49481430486) (w 0x10ec48c8f9704ea 0xf4c0fc861f04e2 0x247449188a9123e 0x18843ff87ad124a))))) (q (q (q (q (w 0xfc012881d008a 0x10447c81050216 0x370c496404b804e 0x67a030c7330932) (w 0x2a3c2fe856900ae 0x18d424c86050d7e 0x362c21d85c70c76 0x218c03081ef04e2)) (q (w 0x12c54982d5013e 0x42c07f8105107a 0x23e449188a9123e 0x1ffc3d68925123a) (w 0x114013882d15ce 0x10401f8025103a 0x8fc0598d8a8097 0xb54150829f03de))) (q (q (w 0x1e1c03c8f971526 0x249449180250096 0xfc02087ff0f5a 0x10448e8053008a) (w 0x63c02a87d4807f 0x1cec53d40418112 0x1f44194045913e 0x2b3c0d9873f10b2)) (q (w 0x782025c89f113a 0x165c0574053854a 0x2b3202bc8950526 0x165c0fc8061824e) (w 0x1ffc3d688950526 0x21f4448882d15ce 0x194682406b8492 0x216441989d51d7a)))) (q (q (q (w 0x227456781b30e7e 0x19644f87ef0fce 0xfc2038cc5b0909 0x29fc0eb838f18a2) (w 0x37a03bc9330bba 0x182c35c407989ae 0x138c5a5831b0c9e 0x17c5bd8b770c86)) (q (w 0x2a7435284c30b92 0x225444c889d05ee 0x224443e88851116 0x1fbc3e588391486) (w 0x2b9c3ff87db0f5a 0x17e005803f105a 0x27ec294813f0169 0x19242628d5b0cc6))) (q (q (w 0x134c5bb86430c8e 0x1a942618a9d0a46 0x222c44a889905ee 0x1de4448887d110a) (w 0x1ffc3ed88391486 0x17c03dc82d15ce 0x350202fc00b007e 0x92472c806180c2)) (q (w 0x26145508a9319aa 0x247445d89890062 0x1eb400580271302 0x17c4168ae70ffe) (w 0x17e01f88848063 0xfc442c866d09e5 0x2abc1d68167029a 0x1dbc0258a931a7e)))))))) (q (q (q (q (q (q (q (w 0x1f9c37986c100f2 0x2c642b282f70fde 0x1a9426185230ee6 0x20e4521888b1132) (w 0x2c018805f007e 0xc403886628063 0x14c7374031807e 0x2c01f889f0e92)) (q (w 0x35ac3a28f9c80a7 0xeb41f983f1054a 0x2c0298a931a7e 0x17c17b86f30d82) (w 0xfc445889918b6 0xc601f888f0062 0xfc4428065111d 0x3d9c5aa8d6a80a7))) (q (q (w 0x9c16a83f507e6 0x2a4c02b8d3e80bf 0x221444f82f700be 0x1f6c5738053007e) (w 0x1bcc3ff882d0d82 0xb54117405f8016 0x17c03b805280cb 0x15c03540318062)) (q (w 0x1ffc3ed82f71192 0x762029c82d15ce 0x199c26d8a231416 0x2d4426186070baa) (w 0x227444f8e790d4a 0x21f4442888b1132 0x1f2c41c8a431122 0x9202bc7ef0fe2)))) (q (q (q (w 0x336c05d40318062 0x138c22082af0552 0x2c2473786c10ad6 0x224437986a50d7e) (w 0x227c44c824910fa 0x9c018888280bf 0x15bc4cf4031807e 0x1bfc1aa833a80d7)) (q (w 0x20cc32e86810b62 0x15ac2e3822700f6 0x15c02f8e6f178a 0x1f2c005889f1cf2) (w 0x1afc2918a430e5e 0x1a9441c86f30fde 0x222c44c8c5b05ee 0xfc4488885111e))) (q (q (w 0x2a3a02bc0250062 0x35bc654823f0966 0x2a4c32182d50096 0x9c0298a9d05ee) (w 0x1f9c37986c1112a 0x227c3ff87db0fde 0x202c25287488097 0x92029c1bd0372)) (q (w 0x15c01f88850096 0x1dcc079404b8016 0x17e17281bd1066 0x17c3b981b11015) (w 0x38202fc833113a 0xbdc31e8cd70672 0x17c01280270b36 0x222c37980530e5e))))) (q (q (q (q (w 0x12c018803f110a 0xc601f888f00ae 0xbdc70380f9061d 0x1eb4379872f153a) (w 0x3242025c7ff0fb6 0x221444a8a9d159e 0x15e1068a9280a7 0x2a4a02fc29b1525)) (q (w 0x83c54940718542 0x1e604c8a9280ef 0x332203dcc931525 0x3584549407d8502) (w 0x22614084ba8107 0x2a4a046c0f71525 0xa0431e408f8462 0x2665868a92812b))) (q (q (w 0x2a4a04ec1d31525 0x34bc549409f9952 0x2ce3cd8a92815f 0x2a4a05ac43d1525) (w 0x9f454940b79556 0x3261648a928173 0x2a4a065c47f1525 0x7c549406580ca)) (q (w 0x1161408044803f 0x2a4a066c1291525 0x70c549405b80b6 0x3e0078a9281a3) (w 0x227a069c0111895 0x2264448887d012e 0x22740188895111e 0x9ec03d4097807e)))) (q (q (q (w 0x223c0ca80650192 0x16043494065807e 0x33040cf8267077a 0x1ff466d85cf0ba2) (w 0x9244588d991e12 0x10c067811100ca 0x227c44585070a62 0x224443e8011004e)) (q (w 0x1fbc3f88897112a 0x1e3437986c10e26 0x14ac44287ff0f5a 0x34c01f888f113a) (w 0xe6a021c0970062 0xaa415783ed075a 0x9244588091054a 0x1444198397001e))) (q (q (w 0x36744fd8b991d2e 0x22440ca88991116 0x1c4c44b8895111e 0x1ffc3c686f30d82) (w 0xc406988390ef2 0x196021803f110a 0xa942e38f6707d9 0xe5c00788b11b32)) (q (w 0x222c6ce8e971066 0x1e343d6804300ca 0x225c37987ff0e26 0xfc442888f112a) (w 0x10e01880d3032a 0x35ac02c83cd0131 0x9202cc89d072e 0x227c02c852b1662)))))) (q (q (q (q (q (w 0x34c01f800f06aa 0x285a007c05d0062 0xfb40ad82a5009a 0x1bb426583550da6) (w 0x2b450586ad1662 0x224443e889f159e 0x1bcc38987ef0fe2 0xeb444e87ff0fb6)) (q (w 0x232476781651192 0x2c0ca82f7155e 0x227429586f30e5e 0x221401280d3111e) (w 0x16601f8031001e 0x216404a882305c1 0x1146a0806b0b2a 0x223c0ca8027113e))) (q (q (w 0x1fc43e588850016 0x3c4168ae70fde 0x10c02c8031007e 0x2e01f80271106) (w 0x157a007c017031d 0xcfc40181cb0222 0xe7400bc1f9140a 0x28140278196804f)) (q (w 0xc645489231252 0xec400b88c31d1d 0x11e4188803105ee 0x1d1c1598c2f0312) (w 0x1bcc39787130fde 0x190a00bc7ff0fb6 0xd4a018c5a70b42 0x5243f280190392)))) (q (q (q (w 0x171c5854019971e 0x105c26285b913f2 0xcfc07c851f0a36 0x1ffc3d686f30e5e) (w 0x24740008884807f 0x3a021c00b122a 0xebc08586b30be2 0x3b644dd802d04c6)) (q (w 0x1f6c01886f31406 0x227a007c2f70ffe 0xfa016c89917da 0x7e4422803f8a96) (w 0xd544d8801710ae 0xcc423c8bed1746 0xc43f787470cca 0x5e17b87ff0fb6))) (q (q (w 0x200c08883a70681 0x9a022c6db067e 0x26ec502831106ba 0x1bcc3978713119e) (w 0x24540118884804f 0x4da011c00b123a 0x13e0b98c3d00c6 0x1624294821f01e9)) (q (w 0x1f840a48b950266 0x34c49a8887021e 0x1fbc3f88e730256 0x1f6c01886f30e5e) (w 0x1b5202cc2f70ffe 0x424088815b0006 0x1b043e188a1074e 0x2c061405d8de6))))) (q (q (q (q (w 0x223c29582ba80c7 0xaec4474065913a 0x8740e4832e80d7 0x26ec65f83b1075e) (w 0xc4379872f1462 0x1ee17b87ff0fb6 0x1cbc36084870b39 0xcfa048c3b50ea2)) (q (w 0x227a04bc11103ee 0x257204cc6f30122 0xacc31540c98952 0x2c061804281ab) (w 0x1fbc3a3819281af 0x280c020829681bb 0x37e41c87790de6 0x211429185c90095))) (q (q (w 0x82c032806b1132 0x19c44e8895110a 0x130a025c3310016 0x24f430380df025e) (w 0x251449f8931110e 0x1e64456893b126a 0x302a032c7ef0f96 0x214323845d09be)) (q (w 0x2574550896f0d3a 0x22ec59c898f1312 0x2b9c198801d0456 0x1f6c17b8031105a) (w 0x172c017401d8ffe 0x2934352818902da 0x21f4445889f1cf2 0x7444a888f1132)))) (q (q (q (w 0x1f2c3cc874709fe 0x19402586650fde 0x1ffc3ed82f70062 0x262200ec00b01ae) (w 0x408788bb0192 0x1f6c17b80310016 0x148c05f402f8ffe 0x222c62d889f0d4a)) (q (w 0x2114017888f1132 0xc403280a3003a 0xcc400580d705ee 0x7602587ff0fb6) (w 0x40c53c81590619 0x5245ca81c9043e 0x34c379872f021e 0x1ffc3ed82f70062))) (q (q (w 0x1abc1ed805c805f 0x221c44c887d076a 0x192c17e8653005e 0xc4321882d15ce) (w 0x1f6c2cb86470996 0x26c06982f70ffe 0x2b6473981630256 0x74449808100c6)) (q (w 0xae43e2401d8016 0x2c0338ace8097 0x88c0fe84ea80cb 0x194c43d85b50996) (w 0x203c17e84d30c8e 0x24c449e8b0f0c62 0xcc4456893b128a 0xc44168ae70f5a))))))) (q (q (q (q (q (q (w 0x1ae3ff87db05ee 0x18fc45886231a81 0x24ec49f893d161e 0xf5465f40858662) (w 0xbdc46481f91162 0x2c0428914817f 0x1ffc3d686f30e26 0x21600e882d15ce)) (q (w 0x2cec147848f1231 0x249c49681f9159a 0x1c4c491881d124a 0x2b9c3ff87ad0de6) (w 0x326042801d105a 0x2c4d980170cf5 0x743f787470662 0x21a00bc0c9010a))) (q (q (w 0x21e17b8249017e 0xed40fc804501a5 0x26e44d480170122 0xbdc0188087118e) (w 0x1f6c00e80850192 0x1ffc389872f0d82 0x11042c040178de6 0x130c0208297003b)) (q (w 0x24d44988b4b1c2e 0x280c3f787cb0f32 0x22b441c87790de6 0x24f44438607127e) (w 0xc40058945127e 0x1ffc3ed80d705ee 0xae41d383ce808b 0x257435783b50952)))) (q (q (q (w 0xdc45d8989131e 0xc437986c10016 0x2163ff87db05ee 0x39c473c804b1c2d) (w 0x223c43e88991116 0x5c2d88085113e 0xd843f787cb0f32 0x1ec051835d06ae)) (q (w 0x5c06b80450b62 0x7bc6888058808b 0x221c03381490cca 0x34c2cd800b115a) (w 0xf2025c6f30e5e 0xed402483b704fe 0x2c022809b00c6 0xf6c5ca805c807b))) (q (q (w 0x34c5af86530d5e 0x1f6c01886f30e5e 0xed456c81630ffe 0xbdc04d8eb10396) (w 0x12c01e8665076e 0x5c005809b0092 0x251201ec04500c6 0x24fc49e8887028e)) (q (w 0x2c48a88ad126e 0x6c2cf4045807a 0x12b46d0401b8016 0x3a1c06a83570786) (w 0x24b43038a09185e 0x16c44548925124e 0x1143f787cb0e8e 0xcc400b801b0cca))))) (q (q (q (q (w 0x5e005803d141e 0x2f45f680a71371 0x1ffc3ed82f70062 0x26fc25589b28037) (w 0xb4018801b1196 0x1ffc3ed801705ee 0xa5200bc045007a 0x7c4275401b8396)) (q (w 0x39541d783b10212 0x2abc464804d0182 0x1c4c024803b0492 0x25c3ff87db0062) (w 0x34c379872f05ee 0x1b444c402d8566 0x26cc55788c907b2 0x6c06b82f7005a))) (q (q (w 0xf43798713008a 0x19c4434017802e 0x310c44f401b8016 0x5e00b8024805b) (w 0xf608881f70679 0x11612182a71409 0x13643b81eb1375 0x7d4137800f130d)) (q (w 0x1cbc65f807b0392 0xc44168ae70de6 0x3e3ff87db05ee 0x165c091802902dd) (w 0x2b9c3d686f30d82 0x1f6c17b8031105a 0x182014c35d0ffe 0x24ec587824903f2)))) (q (q (q (w 0x2b9c3d688ad127a 0x1f6c17b8031105a 0xf541d340598ffe 0x44440180270682) (w 0x213c36d803f108a 0x7e405f833f118e 0x1b0439787130662 0x1f6c17b80310de6)) (q (w 0x9e1af83550ffe 0x1f6c005806700a5 0x8c00b403f8ffe 0x211435d883e8047) (w 0x381c5ca80f901fe 0x1332029c2f70662 0x3fc3b3885302ae 0x202453c801903b2))) (q (q (w 0xbf432384c500a6 0x251444386510ca6 0x24f447a893b161e 0x1bcc3978a03115a) (w 0x19944168ae70f5a 0x1ffc3ed82f70062 0x310c007889e8033 0x26c2007c7ef0e8e)) (q (w 0x27a014c8d70052 0x3ac4152823f1ade 0x28c00780291ce2 0x199431083310032) (w 0x5c005802305ee 0xf040bb400f807e 0x1fbc3a383df1376 0x3b9200cc7ff0f5a)))))) (q (q (q (q (q (w 0x11400c835706ba 0x2074491892d03f2 0x22a448f8925122a 0x1c4c00b86210016) (w 0x663ff87ad0de6 0x16446486871a81 0x2b9c49e88f5161e 0x242011c2f7105a)) (q (w 0x21c4dc89a9004e 0x199400780190046 0x1bcc389872f007e 0x66031800f8016) (w 0x262c56e86d702b5 0xed4017805d10f6 0x132c1ff84d3083e 0x21fc035864b0ca6))) (q (q (w 0x4ac17e86430c8e 0x2b64739859702c6 0x44005809b0102 0x1eb4007804901a6) (w 0x20b457387ff0fb6 0x3e012801905ee 0xcc4005806704d5 0x6c0058067110a)) (q (w 0x23bc12d8d088033 0x171c11386730cae 0x18840da8f550a56 0xa9406987ef0fce) (w 0x224444f861b111e 0xcc4105889d10fa 0x1fbc3a3800b00ce 0x8e00d8019002e)))) (q (q (q (w 0x7c44ce822711bd 0x18c00c402786ca 0x1ae42018d428053 0xb2c17682a719de) (w 0x100c32d402f9192 0x1ae43dc87e30bae 0x9c01783b1075e 0x263c1a18f550ce6)) (q (w 0x1fbc3f388d7134a 0xe6a013c24906c2 0x1eac0f68143007a 0x1ec419a81cd0d72) (w 0x3ac466d82a70556 0x2640138333076a 0x18841b080290492 0x2c033800f0b62))) (q (q (w 0x1b0439787ef0fe2 0x34c00880170de6 0x64024801b0046 0x660058067113a) (w 0x21dc40b84a51261 0x3cd43ef8523018a 0x335c0f78cbf06aa 0x94379872f0b36)) (q (w 0x3c00c8915126a 0x3a00dc00b002e 0x2c4a289150096 0x34a00dc0250036) (w 0x1a2c35f858d0cee 0x7c40fb86b90736 0x24d450b828b00a2 0x2e7469e8499054a))))) (q (q (q (q (w 0x350430186050c1a 0x9242ca8cdb05fa 0x1b04573801b012a 0x1bcc41687990e26) (w 0x24dc49e89450fde 0xcc40058915115a 0x6e00c800f002e 0x2cfc24080c71bb1)) (q (w 0xcf429182a501f2 0x177400d804d1376 0x335c0f786f30e5e 0x6400780170b36) (w 0x205425786b68047 0x31443b87b3119e 0x3cd43ef8523054a 0x2474011835506ba))) (q (q (w 0x6c454891f125a 0x8e0078019002e 0xd7c42b8a3b05a1 0x8c06e807b06aa) (w 0x166c00d85dd0b62 0x6e00c800f002e 0x166c00d801105a1 0x9400b8019001e)) (q (w 0x6c2cd80948037 0x64198800f002e 0x5e2cd8454801f 0x237a00cc3b501cd) (w 0x4481401b83de 0x3c00588fb1106 0x105c28f86628003 0x179c03780f90a46)))) (q (q (q (w 0x24c444380890d4a 0x1602011c00b19ee 0x181c05082a30162 0x2ddc2718041128a) (w 0x1de43c78ae70f5a 0x38fc3ff86bf14e6 0x20e443b87990f96 0xcc49d8b0f0fde)) (q (w 0x24c449f8937115a 0x19c3328683127a 0x1a0c011800b110e 0x4005893f126a) (w 0x294400e40238086 0x224443e86a51612 0x226415e889f0946 0x29ec1da8151118a))) (q (q (w 0x128c44b8043113e 0x3444c888f1116 0x94000800b0046 0x2cc12c80aa8003) (w 0x1405780b50172 0x46c01c8a11000e 0xdb40ca800f0056 0x2b6450c8c5b035a)) (q (w 0x3c015888f1ce6 0x19c44e88870002 0x5c01540058016 0xb2a00bc001001e) (w 0x175473f836b075e 0x2dcc12484570c16 0x2acc52d80170566 0x223c62d88930d2a))))))))) (q (q (q (q (q (q (w 0x2214000889d001e 0x222c443889110fa 0x142d8800b00ce 0x1600580671132) (w 0x3e4513867f13cd 0xd441a585af0b8e 0x21ec2cb81ef0b6a 0x107c739838b1126)) (q (w 0x20434a87af10fe 0xac00280d30016 0xd4200bc00f0002 0x9200ec11b00ae) (w 0x2c50c4017802e 0x3b7a013c0010047 0x5c0088077003a 0xac0058e730716))) (q (q (w 0x76002800f0002 0xbac034874b1471 0xd2c2d780f103be 0x28cc0f78fdb1ac6) (w 0x6543fd88930492 0x30c56c8027002e 0x3c0158e730716 0xedc34a8a5b003a)) (q (w 0x6002800b0002 0xe41a78a11060d 0x65400382130236 0x32a002c00f0056) (w 0x1f447640178172 0x469c83490012 0x46c5088007060e 0x1e00788830072)))) (q (q (q (w 0xed459a84db18d9 0x5a004ce7118ca 0x3c4418015000e 0x19c44e8001111e) (w 0x36c0bc40078016 0x274057807301ca 0x20c1be82b504da 0x337c02f80d100e2)) (q (w 0xf1c44e80b9018a 0x3c00580671106 0x2444f401d8002 0x290c3a387f116a2) (w 0x227400e8e8b0fde 0x221c448887d110a 0x19c003888f1116 0x2c033889b0016))) (q (q (w 0x28c41da889e800f 0x2214003800986e6 0x1e0058067110e 0x221400381b70011) (w 0x1e0058067110e 0x220c44780b70029 0x2c033889d001e 0x241b9802c8013)) (q (w 0x221c44287ef0e8e 0x2ea00ec00b00ce 0xdc41d885390a66 0x39c444f402786d6) (w 0x221c442880b0562 0x1c00e800b00ce 0x220c08f80cc803b 0xa6252832b001e))))) (q (q (q (q (w 0x202c445889d111e 0x740058067000e 0x221c0168884803b 0x1dcc1ee402d8016) (w 0x1d3c521802f911e 0x221c00e8373005a 0x19c003880b1116 0x9c467401d8016)) (q (w 0x227427e89bb0e7a 0x1294447889110fa 0x33844458885111e 0x202c443801d0562) (w 0x1e0058067000e 0x5e44780170029 0xecc518800906e5 0x2c0338885110e))) (q (q (w 0x31406c8cde8013 0xa4405401d8002 0x3c441889d003a 0x221444383b31116) (w 0x19c00388590012 0x2c033888f0016 0x74017880a804f 0xecc445800f1106)) (q (w 0x20143a78a430012 0x2214443802706e6 0x2c033800710b2 0x1ecc24d83ba8013) (w 0x223c5a8856917b2 0xdac1b882a70d72 0x3a2c51888cf1486 0xecc448887d113a)))) (q (q (q (w 0x19c4458885110e 0x2400388590016 0x2862003c00b00ce 0x220c44e8001002e) (w 0x1c007800b00ce 0x5e0058e728013 0x2450c80d10001 0x2c0338883002e)) (q (w 0x260038011001e 0x1e841ec80551281 0xc123808b051a 0x14dc06781130d9e) (w 0x1bcc4f3878f0e26 0x34c007800b1d16 0x223c00a852b0026 0x22140078883113a))) (q (q (w 0x34c445888710fa 0x19c44a8009000e 0x1c739812b0016 0x19441540038016) (w 0x2c033889d0a56 0x92400d8d0a8027 0x4400588930b36 0x4c1aa83db000a)) (q (w 0x2b640698887110a 0x2c0338a19111e 0x1c00580671136 0x1c73980030012) (w 0x1c642dc40038016 0x8cc29186810b8e 0x203c01286950f5e 0x24ec1c5870d0cc6)))))) (q (q (q (q (q (w 0x24dc49888fb126a 0x16007800b115a 0x2c00680371205 0xc0028007801e) (w 0x11c03c801e800b 0x29440b88af081e 0x24d405488f7009e 0x24c4002805b011a)) (q (w 0x3c00588fb0002 0x14b411940098006 0x22b401280090cc6 0x20fc49a8931126e) (w 0x1c005893b000a 0x1af42f489448013 0x290c07e81590916 0x3a2c04482750e7a))) (q (q (w 0x24c449b88ad122a 0x2c41f8cf7126a 0x160048007000a 0x310c17e880907dd) (w 0x21f444f8897153a 0x1fbc3cc87471122 0x2b9c01286950f5e 0x2c44388851c7e)) (q (w 0x1c3441988951116 0x14001800f1106 0x18d2004c005111e 0x16d40f785c70042) (w 0xa9444b8a9d10f6 0x221c442889f1ce2 0x434a87af0016 0x134c17d400d804a)))) (q (q (q (w 0x2b4464887b0023 0x39c41538897153a 0x2244442889f076a 0x2c71f8ae7110e) (w 0x22544458d9d001a 0x4e00280090cc6 0xa0c292813d0b71 0x6403f8c4302da)) (q (w 0x34009889f1ce2 0x22140008621001e 0x225444588871122 0x1e643a386631b3a) (w 0x1a543d7800b0fde 0x1444780050012 0x23ec01a893c800b 0x1406b800b001e))) (q (q (w 0x227a003c025000e 0xc002800101ba 0x1c0058887110a 0x7bc2d781e4800b) (w 0x107c449887b011e 0xe2c05b8ad90102 0xc007802b002e 0x1443f8a1901a6)) (q (w 0x16d2003c0010016 0x165c6a082a50c6e 0x30c00088930076 0x107c63c84990016) (w 0x2b9c74587790102 0x1c4c34a87af1c7e 0x21fc04980d30de6 0x26003800b000a))))) (q (q (w 0x2b417e80111191 0xed44498a9d10f6 0x221c4488885113e 0x2b9c6ce88951116) (w 0x34c00580091c7e 0x60a003c007000a 0x86c62880f100ea 0x3b8479a8e0108b2)) (q (w 0x2c7398ad90716 0x3c002802b032a 0xc00080070bba 0x28023004a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h55 h59 h79 h95 h97 h103 h109 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2387161 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,Z940,(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z308,(R Z3963 u79 79),Z308,Z308⟩,Z1129,(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1260,Z2172,Z3517⟩,⟨⟨Z722,(R Z4133 u112 112),Z722,Z722⟩,Z1425,(R u63 Z2399 63),Z3696⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3910,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z973 18),Z1764,Z2859⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3981,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R (R Z1180 u95 95) u119 119),Z2017,(R u63 Z3270 63)⟩,⟨⟨Z554,(R Z4058 u93 93),Z554,Z554⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3561⟩,⟨⟨Z783,Z4149,Z783,Z783⟩,Z1455,(R u34 (R u18 Z2551 18) 34),Z3762⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,Z1025,(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z403,Z4003,Z403,Z403⟩,Z1203,(R (R Z2061 u103 103) u112 112),Z3339⟩,⟨⟨Z612,(R Z4076 u121 121),Z612,Z612⟩,Z1369,Z2247,Z3601⟩,⟨⟨(R (R Z826 u79 79) u112 112),(R Z4165 u121 121),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,Z1513,(R (R Z2642 u119 119) u123 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3944,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R Z1874 u45 45),(R (R Z3012 u121 121) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,(R u34 Z2125 34),Z3462⟩,⟨⟨(R u109 Z653 109),(R Z4107 u103 103),(R u109 Z653 109),(R u109 Z653 109)⟩,Z1401,(R u125 (R u109 Z2321 109) 125),Z3642⟩,⟨(R u82 Z906 82),(R Z1630 u31 31),Z2680,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,(R u98 Z1735 98),Z2756⟩,⟨⟨Z315,(R Z3967 u79 79),Z315,Z315⟩,Z1141,Z1955,Z3196⟩,⟨⟨Z528,Z4044,Z528,Z528⟩,(R (R Z1287 u93 93) u121 121),(R Z2193 u59 59),Z3536⟩,⟨⟨Z729,(R Z4137 u112 112),Z729,Z729⟩,Z1429,Z2448,Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z1770,(R Z2880 u55 55)⟩,⟨⟨Z377,(R Z3985 u93 93),Z377,Z377⟩,Z1186,Z2025,(R u63 Z3274 63)⟩,⟨⟨(R Z564 u79 79),(R (R Z4062 u93 93) u121 121),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u82 Z1331 82),Z2228,Z3575⟩,⟨⟨Z787,(R Z4153 u117 117),Z787,Z787⟩,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3773⟩⟩,⟨⟨⟨Z194,Z3932,Z194,Z194⟩,Z1038,(R u98 Z1828 98),Z2965⟩,⟨⟨(R u1 Z408 1),(R Z4008 u117 117),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1211,Z2074,Z3390⟩,⟨⟨Z616,Z4081,Z616,Z616⟩,(R Z1388 u95 95),Z2258,Z3615⟩,⟨(R u18 (R u1 Z833 1) 18),Z1526,Z2652,Z3823⟩⟩,⟨⟨⟨Z275,Z3950,Z275,Z275⟩,(R u18 Z1094 18),Z1905,Z3086⟩,⟨⟨(R u65 Z452 65),Z4026,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1234,(R u34 Z2137 34),Z3467⟩,⟨⟨Z694,(R (R Z4111 u103 103) u121 121),Z694,Z694⟩,Z1406,Z2342,Z3661⟩,⟨(R u82 Z912 82),Z1646,Z2690,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3900,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z962,(R u98 Z1740 98),Z2767⟩,⟨⟨Z319,(R Z3973 u79 79),Z319,Z319⟩,(R (R Z1155 u31 31) u55 55),(R Z1979 u55 55),(R Z3200 u61 61)⟩,⟨⟨Z532,Z4048,Z532,Z532⟩,(R u18 Z1299 18),Z2200,Z3542⟩,⟨⟨(R Z749 u31 31),Z4141,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1436,Z2459,Z3726⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R (R Z1794 u97 97) u103 103),Z2898⟩,⟨⟨Z389,Z3991,Z389,Z389⟩,Z1190,Z2030,Z3321⟩,⟨⟨Z594,(R Z4067 u103 103),Z594,Z594⟩,Z1341,Z2233,Z3581⟩,⟨⟨Z795,(R Z4157 u126 126),Z795,Z795⟩,Z1502,Z2594,Z3792⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3936,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1046,(R u98 Z1838 98),Z2971⟩,⟨⟨(R u1 Z423 1),(R Z4012 u121 121),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1215,(R u109 Z2091 109),Z3434⟩,⟨⟨Z620,(R Z4093 u117 117),Z620,Z620⟩,(R (R Z1392 u95 95) u123 123),(R Z2270 u112 112),Z3619⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1551 u93 93) u126 126),Z2656,Z3829⟩⟩,⟨⟨⟨Z283,Z3955,Z283,Z283⟩,(R u82 Z1109 82),(R u34 Z1916 34),(R Z3093 u59 59)⟩,⟨⟨Z497,Z4030,Z497,Z497⟩,Z1242,(R u98 Z2152 98),Z3493⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,Z1412,Z2348,Z3670⟩,⟨Z922,(R (R Z1655 u95 95) u128 128),Z2697,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3904,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,Z1751,Z2779⟩,⟨⟨Z329,(R Z3977 u79 79),Z329,Z329⟩,(R Z1176 u95 95),Z2011,(R u63 Z3266 63)⟩,⟨⟨Z542,(R (R Z4053 u93 93) u103 103),Z542,Z542⟩,Z1311,(R Z2218 u111 111),Z3547⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,Z1444,Z2511,Z3758⟩⟩,⟨⟨⟨Z172,Z3922,Z172,Z172⟩,(R u82 Z1011 82),(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z399,Z3996,Z399,Z399⟩,Z1197,Z2053,Z3328⟩,⟨⟨Z601,Z4072,Z601,Z601⟩,(R (R Z1363 u31 31) u59 59),Z2240,Z3589⟩,⟨⟨Z815,(R (R Z4161 u117 117) u126 126),Z815,Z815⟩,Z1507,(R (R Z2619 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3940 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1074 u93 93) u117 117),Z1850,Z2989⟩,⟨⟨(R u65 Z437 65),(R Z4016 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R (R Z2114 u97 97) u121 121),Z3449⟩,⟨⟨Z632,(R Z4101 u126 126),Z632,Z632⟩,Z1397,(R Z2275 u112 112),Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),Z1620,Z2671,Z3835⟩⟩,⟨⟨⟨Z300,Z3959,Z300,Z300⟩,(R u82 Z1119 82),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,(R Z4034 u93 93),Z512,Z512⟩,Z1251,(R u98 Z2160 98),Z3500⟩,⟨⟨Z718,Z4120,Z718,Z718⟩,Z1420,(R u109 Z2364 109),Z3686⟩,⟨Z935,(R u34 (R u1 Z1663 1) 34),Z2710,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3885,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z941,(R u34 Z1720 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z309,(R Z3964 u79 79),Z309,Z309⟩,Z1130,(R u98 Z1944 98),Z3192⟩,⟨⟨Z522,(R Z4041 u112 112),Z522,Z522⟩,Z1264,Z2179,Z3521⟩,⟨⟨Z723,(R Z4134 u112 112),Z723,Z723⟩,Z1426,(R u63 Z2401 63),Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3911,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),Z1765,Z2872⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3982,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1181 u95 95) u119 119),Z2019,(R u63 Z3271 63)⟩,⟨⟨Z558,(R Z4059 u93 93),Z558,Z558⟩,(R u82 Z1325 82),Z2223,Z3566⟩,⟨⟨Z784,Z4150,Z784,Z784⟩,Z1464,(R u34 (R u18 Z2557 18) 34),Z3763⟩⟩,⟨⟨⟨Z186,(R Z3928 u103 103),Z186,Z186⟩,Z1027,Z1824,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z404,Z4005,Z404,Z404⟩,Z1205,(R (R Z2062 u103 103) u112 112),Z3341⟩,⟨⟨Z613,Z4077,Z613,Z613⟩,Z1370,Z2252,Z3603⟩,⟨⟨(R (R Z827 u79 79) u112 112),(R (R Z4166 u121 121) u126 126),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,Z1515,(R Z2644 u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3945 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R Z1877 u45 45),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R u65 Z447 65),(R Z4022 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,(R u34 Z2128 34),Z3463⟩,⟨⟨Z671,(R Z4108 u103 103),Z671,Z671⟩,Z1402,(R (R u109 Z2324 109) u111 111),Z3644⟩,⟨(R u82 Z907 82),(R Z1631 u31 31),Z2681,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3897 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u98 Z1736 98),Z2757⟩,⟨⟨Z316,(R (R Z3969 u79 79) u103 103),Z316,Z316⟩,(R (R Z1151 u31 31) u55 55),Z1959,Z3197⟩,⟨⟨Z529,(R Z4045 u117 117),Z529,Z529⟩,Z1288,(R Z2195 u59 59),Z3538⟩,⟨⟨Z735,(R (R Z4138 u112 112) u121 121),Z735,Z735⟩,Z1430,Z2450,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3915 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),Z1780,(R Z2881 u55 55)⟩,⟨⟨Z382,(R Z3986 u93 93),Z382,Z382⟩,Z1187,Z2026,Z3317⟩,⟨⟨Z565,(R Z4063 u93 93),Z565,Z565⟩,(R u82 Z1332 82),Z2229,Z3577⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3933,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1039,(R u98 Z1829 98),Z2966⟩,⟨⟨(R u1 Z417 1),Z4009,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1212,Z2080,Z3399⟩,⟨⟨Z617,(R Z4085 u112 112),Z617,Z617⟩,(R (R Z1389 u95 95) u123 123),Z2259,Z3616⟩,⟨(R u18 (R u1 Z836 1) 18),Z1538,Z2653,Z3826⟩⟩,⟨⟨⟨Z277,(R Z3952 u112 112),Z277,Z277⟩,(R u82 Z1103 82),(R u34 Z1906 34),Z3087⟩,⟨⟨Z455,Z4027,Z455,Z455⟩,Z1235,(R u98 Z2145 98),Z3488⟩,⟨⟨Z695,(R Z4112 u103 103),Z695,Z695⟩,Z1407,Z2343,Z3663⟩,⟨(R u82 Z914 82),Z1649,Z2691,Z3861⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,Z963,(R u98 Z1742 98),Z2768⟩,⟨⟨Z320,(R Z3974 u79 79),Z320,Z320⟩,Z1156,(R Z1982 u55 55),(R Z3201 u61 61)⟩,⟨⟨Z533,(R Z4049 u126 126),Z533,Z533⟩,(R u18 Z1302 18),Z2205,Z3543⟩,⟨⟨(R Z750 u31 31),Z4142,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1437,Z2460,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3919 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),(R (R Z1795 u97 97) u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z391,(R Z3993 u103 103),Z391,Z391⟩,Z1191,Z2031,Z3323⟩,⟨⟨Z595,Z4068,Z595,Z595⟩,Z1343,Z2235,Z3582⟩,⟨⟨Z796,(R Z4158 u117 117),Z796,Z796⟩,Z1503,Z2597,Z3793⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3937 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,(R u98 Z1839 98),Z2972⟩,⟨⟨(R u1 Z424 1),Z4013,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1216,Z2094,Z3445⟩,⟨⟨Z621,Z4095,Z621,Z621⟩,(R (R Z1393 u95 95) u123 123),(R Z2271 u112 112),Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),Z1606,Z2664,Z3830⟩⟩,⟨⟨⟨Z287,(R Z3956 u117 117),Z287,Z287⟩,(R u82 Z1113 82),(R u34 Z1917 34),(R Z3094 u59 59)⟩,⟨⟨Z498,(R Z4031 u121 121),Z498,Z498⟩,Z1245,(R u98 Z2154 98),Z3495⟩,⟨⟨Z714,Z4117,Z714,Z714⟩,Z1413,(R Z2351 u45 45),Z3680⟩,⟨Z924,(R (R Z1656 u95 95) u128 128),Z2699,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3906 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,Z1752,Z2795⟩,⟨⟨Z332,(R (R Z3978 u79 79) u121 121),Z332,Z332⟩,(R (R Z1177 u95 95) u119 119),Z2013,(R u63 Z3267 63)⟩,⟨⟨Z546,(R Z4054 u93 93),Z546,Z546⟩,(R u82 Z1316 82),(R (R Z2219 u111 111) u123 123),Z3553⟩,⟨⟨Z780,Z4146,Z780,Z780⟩,Z1446,Z2512,Z3759⟩⟩,⟨⟨⟨Z175,Z3923,Z175,Z175⟩,(R u82 Z1012 82),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z400,(R Z3999 u112 112),Z400,Z400⟩,Z1199,Z2056,Z3333⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,(R (R Z1364 u31 31) u59 59),Z2241,Z3591⟩,⟨⟨Z817,(R Z4162 u121 121),Z817,Z817⟩,Z1508,(R (R Z2620 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3941,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z1852,Z2990⟩,⟨⟨(R u65 Z440 65),Z4017,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,Z2117,Z3452⟩,⟨⟨(R Z640 u45 45),(R Z4103 u103 103),(R Z640 u45 45),(R Z640 u45 45)⟩,Z1398,(R u125 (R u109 Z2308 109) 125),Z3637⟩,⟨(R u82 Z901 82),Z1623,Z2673,Z3837⟩⟩,⟨⟨⟨Z302,(R Z3960 u126 126),Z302,Z302⟩,(R u82 Z1120 82),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,Z1254,(R u98 Z2161 98),Z3503⟩,⟨⟨Z719,(R Z4121 u121 121),Z719,Z719⟩,Z1421,(R u63 Z2388 63),Z3688⟩,⟨Z936,(R u34 (R u1 Z1666 1) 34),Z2719,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,Z948,(R u34 Z1726 34),Z2753⟩,⟨⟨Z310,(R (R Z3965 u79 79) u93 93),Z310,Z310⟩,Z1132,(R u98 Z1948 98),Z3194⟩,⟨⟨Z524,Z4042,Z524,Z524⟩,(R (R Z1283 u93 93) u121 121),Z2185,Z3524⟩,⟨⟨Z725,(R Z4135 u112 112),Z725,Z725⟩,Z1427,(R u63 Z2402 63),Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3912,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),Z1768,Z2875⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,Z1182,Z2020,(R u63 Z3272 63)⟩,⟨⟨(R Z559 u79 79),(R (R Z4060 u93 93) u117 117),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1328 82),Z2224,Z3572⟩,⟨⟨Z785,(R Z4151 u126 126),Z785,Z785⟩,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3764⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3929,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,Z1208,Z2064,Z3351⟩,⟨⟨Z614,(R Z4078 u126 126),Z614,Z614⟩,Z1375,Z2253,Z3613⟩,⟨⟨(R (R Z828 u79 79) u112 112),(R Z4167 u126 126),(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,Z1516,(R (R Z2646 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨Z244,Z3946,Z244,Z244⟩,(R u18 Z1088 18),(R u109 Z1887 109),Z3071⟩,⟨⟨(R u65 Z449 65),Z4023,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,(R u34 Z2132 34),Z3464⟩,⟨⟨Z674,(R (R Z4109 u103 103) u117 117),Z674,Z674⟩,Z1403,Z2329,Z3651⟩,⟨(R u82 Z909 82),Z1643,Z2682,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3898,(R u65 Z29 65),(R u65 Z29 65)⟩,Z960,(R u98 Z1737 98),Z2761⟩,⟨⟨Z317,(R Z3970 u79 79),Z317,Z317⟩,(R (R Z1153 u31 31) u55 55),Z1965,(R Z3198 u61 61)⟩,⟨⟨Z530,Z4046,Z530,Z530⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3539⟩,⟨⟨(R Z747 u31 31),(R Z4139 u112 112),(R Z747 u31 31),(R Z747 u31 31)⟩,Z1432,Z2456,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),Z1781,(R Z2883 u55 55)⟩,⟨⟨Z386,Z3987,Z386,Z386⟩,Z1188,Z2028,Z3318⟩,⟨⟨Z588,(R (R Z4064 u93 93) u126 126),Z588,Z588⟩,(R u82 Z1334 82),Z2230,Z3578⟩,⟨⟨Z792,(R Z4155 u121 121),Z792,Z792⟩,Z1500,(R u98 (R u82 Z2586 82) 98),Z3787⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3934,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,(R u98 Z1836 98),Z2968⟩,⟨⟨(R u1 Z420 1),Z4010,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1213,(R Z2086 u45 45),Z3424⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,(R (R Z1390 u95 95) u123 123),Z2265,Z3617⟩,⟨(R u18 (R u1 Z838 1) 18),Z1540,Z2654,Z3827⟩⟩,⟨⟨⟨Z281,Z3953,Z281,Z281⟩,(R u82 Z1107 82),(R u34 Z1910 34),Z3091⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,Z1236,(R u98 Z2148 98),Z3489⟩,⟨⟨Z702,(R (R Z4113 u103 103) u126 126),Z702,Z702⟩,Z1410,Z2344,Z3665⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1653 u95 95),Z2692,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3902 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,Z964,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2773⟩,⟨⟨Z323,(R Z3975 u79 79),Z323,Z323⟩,Z1158,(R Z1983 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z536,(R Z4050 u93 93),Z536,Z536⟩,(R u18 Z1303 18),Z2211,Z3545⟩,⟨⟨Z777,(R Z4143 u117 117),Z777,Z777⟩,Z1438,Z2488,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3920,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1799,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z392,(R Z3994 u103 103),Z392,Z392⟩,Z1192,Z2034,Z3325⟩,⟨⟨Z598,(R Z4070 u112 112),Z598,Z598⟩,Z1344,Z2236,Z3585⟩,⟨⟨Z797,(R (R Z4159 u117 117) u121 121),Z797,Z797⟩,Z1504,(R (R Z2615 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3938,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R u98 Z1840 98),Z2977⟩,⟨⟨(R u1 Z426 1),Z4014,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1217,(R u109 Z2097 109),Z3446⟩,⟨⟨Z624,(R Z4097 u121 121),Z624,Z624⟩,Z1394,(R Z2272 u112 112),Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),Z1617,Z2665,Z3831⟩⟩,⟨⟨⟨Z288,Z3957,Z288,Z288⟩,(R u82 Z1114 82),(R u34 Z1918 34),(R Z3096 u59 59)⟩,⟨⟨(R Z509 u66 66),Z4032,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1247,(R u98 Z2157 98),Z3496⟩,⟨⟨Z716,Z4118,Z716,Z716⟩,Z1415,(R Z2354 u45 45),Z3683⟩,⟨Z926,(R (R Z1657 u95 95) u128 128),Z2706,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),Z1754,(R (R Z2801 u117 117) u126 126)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z3979 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R Z1178 u119 119),Z2014,(R u63 Z3268 63)⟩,⟨⟨Z547,(R (R Z4056 u93 93) u112 112),Z547,Z547⟩,(R u82 Z1319 82),(R Z2220 u123 123),Z3559⟩,⟨⟨Z781,(R Z4147 u121 121),Z781,Z781⟩,Z1452,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3760⟩⟩,⟨⟨⟨Z176,(R Z3924 u93 93),Z176,Z176⟩,Z1021,(R u34 Z1810 34),Z2920⟩,⟨⟨Z401,(R Z4000 u112 112),Z401,Z401⟩,Z1200,(R (R Z2058 u103 103) u112 112),Z3335⟩,⟨⟨Z606,(R Z4074 u117 117),Z606,Z606⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3595⟩,⟨⟨Z820,Z4163,Z820,Z820⟩,Z1509,Z2630,Z3803⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3942,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),Z1855,Z2991⟩,⟨⟨(R u65 Z441 65),(R Z4018 u93 93),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R u34 Z2119 34),Z3456⟩,⟨⟨(R Z643 u45 45),(R (R Z4105 u103 103) u112 112),(R Z643 u45 45),(R Z643 u45 45)⟩,Z1399,(R u125 (R u109 Z2310 109) 125),Z3639⟩,⟨(R u82 Z902 82),(R Z1628 u31 31),Z2678,Z3840⟩⟩,⟨⟨⟨Z305,(R Z3961 u79 79),Z305,Z305⟩,(R u82 Z1121 82),(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z517,Z4036,Z517,Z517⟩,Z1256,(R u98 Z2163 98),Z3505⟩,⟨⟨Z720,Z4122,Z720,Z720⟩,Z1423,(R u63 Z2390 63),Z3690⟩,⟨Z937,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u34 (R Z1729 u2 2) 34),Z2755⟩,⟨⟨Z314,(R Z3966 u79 79),Z314,Z314⟩,Z1135,(R u98 Z1949 98),Z3195⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R (R Z1286 u93 93) u121 121),(R Z2191 u59 59),Z3525⟩,⟨⟨Z726,(R (R Z4136 u112 112) u117 117),Z726,Z726⟩,Z1428,Z2446,Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3913 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),Z1769,Z2878⟩,⟨⟨Z362,Z3984,Z362,Z362⟩,Z1184,Z2021,(R u63 Z3273 63)⟩,⟨⟨(R Z560 u79 79),(R Z4061 u93 93),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u82 Z1329 82),Z2226,Z3574⟩,⟨⟨Z786,(R Z4152 u126 126),Z786,Z786⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3765⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3931 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1037,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,(R Z4007 u117 117),Z406,Z406⟩,Z1210,Z2067,Z3385⟩,⟨⟨Z615,(R Z4079 u103 103),Z615,Z615⟩,Z1381,Z2257,Z3614⟩,⟨Z830,Z1521,Z2647,Z3817⟩⟩,⟨⟨⟨Z247,(R Z3949 u103 103),Z247,Z247⟩,(R u18 Z1089 18),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3085⟩,⟨⟨(R u65 Z450 65),(R Z4025 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1231,(R u34 Z2134 34),Z3465⟩,⟨⟨Z681,(R Z4110 u103 103),Z681,Z681⟩,Z1404,Z2341,Z3654⟩,⟨(R u82 Z910 82),Z1644,Z2683,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u98 Z1739 98),Z2762⟩,⟨⟨Z318,(R (R Z3972 u79 79) u112 112),Z318,Z318⟩,(R (R Z1154 u31 31) u55 55),Z1971,(R Z3199 u61 61)⟩,⟨⟨Z531,(R Z4047 u121 121),Z531,Z531⟩,(R u18 Z1297 18),Z2198,Z3540⟩,⟨⟨(R Z748 u31 31),(R (R Z4140 u112 112) u126 126),(R Z748 u31 31),(R Z748 u31 31)⟩,Z1433,Z2458,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3917 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),Z1792,(R Z2884 u55 55)⟩,⟨⟨Z388,Z3988,Z388,Z388⟩,Z1189,Z2029,Z3319⟩,⟨⟨Z593,Z4065,Z593,Z593⟩,Z1337,Z2231,Z3579⟩,⟨⟨Z793,Z4156,Z793,Z793⟩,Z1501,(R u98 (R u82 Z2587 82) 98),Z3789⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3935 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1044,(R u98 Z1837 98),Z2969⟩,⟨⟨(R u1 Z421 1),(R Z4011 u121 121),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,(R Z2089 u45 45),Z3427⟩,⟨⟨Z619,Z4091,Z619,Z619⟩,(R Z1391 u123 123),Z2269,Z3618⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1548 u93 93) u126 126),Z2655,Z3828⟩⟩,⟨⟨⟨Z282,Z3954,Z282,Z282⟩,(R u82 Z1108 82),(R u34 Z1911 34),(R Z3092 u59 59)⟩,⟨⟨Z486,(R Z4029 u117 117),Z486,Z486⟩,Z1239,(R u98 Z2151 98),Z3491⟩,⟨⟨Z703,(R Z4115 u112 112),Z703,Z703⟩,Z1411,Z2345,Z3668⟩,⟨Z917,(R (R Z1654 u95 95) u128 128),Z2696,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3903,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,Z1746,Z2776⟩,⟨⟨Z326,(R (R Z3976 u79 79) u117 117),Z326,Z326⟩,Z1161,(R Z1984 u55 55),(R u63 Z3265 63)⟩,⟨⟨Z541,(R Z4051 u93 93),Z541,Z541⟩,(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3546⟩,⟨⟨Z778,(R Z4144 u117 117),Z778,Z778⟩,Z1439,Z2499,Z3756⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3921,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u82 Z1009 82),(R u34 Z1800 34),(R Z2908 u119 119)⟩,⟨⟨Z395,Z3995,Z395,Z395⟩,Z1196,Z2037,Z3327⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,Z1349,Z2239,Z3586⟩,⟨⟨Z814,(R Z4160 u117 117),Z814,Z814⟩,Z1506,(R (R Z2616 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3939 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1071 u93 93) u117 117),(R u98 Z1841 98),Z2978⟩,⟨⟨(R u65 Z434 65),(R Z4015 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u109 Z2103 109),Z3447⟩,⟨⟨Z630,Z4099,Z630,Z630⟩,Z1395,(R Z2274 u112 112),Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),Z1618,Z2670,Z3832⟩⟩,⟨⟨⟨Z293,(R Z3958 u121 121),Z293,Z293⟩,(R u82 Z1115 82),(R u34 Z1922 34),Z3117⟩,⟨⟨(R Z510 u66 66),(R Z4033 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1248,(R u98 Z2158 98),Z3498⟩,⟨⟨Z717,(R Z4119 u117 117),Z717,Z717⟩,Z1418,(R u109 Z2362 109),Z3684⟩,⟨Z934,(R Z1658 u128 128),Z2707,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3909 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),Z1763,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z3980 u79 79) u126 126),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R Z1179 u95 95) u119 119),Z2016,(R u63 Z3269 63)⟩,⟨⟨Z548,(R Z4057 u93 93),Z548,Z548⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨⟨Z782,(R Z4148 u121 121),Z782,Z782⟩,Z1453,Z2541,Z3761⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,Z1023,(R u34 Z1811 34),Z2921⟩,⟨⟨Z402,Z4002,Z402,Z402⟩,Z1202,(R (R Z2059 u103 103) u112 112),Z3337⟩,⟨⟨Z607,Z4075,Z607,Z607⟩,(R (R Z1367 u31 31) u59 59),Z2243,Z3596⟩,⟨⟨(R (R Z825 u79 79) u112 112),(R Z4164 u126 126),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1510,(R (R Z2641 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3943,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),Z1868,Z3007⟩,⟨⟨(R u65 Z443 65),Z4019,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,(R u34 Z2122 34),Z3460⟩,⟨⟨(R u109 Z651 109),(R Z4106 u103 103),(R u109 Z651 109),(R u109 Z651 109)⟩,Z1400,(R u125 (R u109 Z2319 109) 125),Z3641⟩,⟨(R u82 Z903 82),(R Z1629 u31 31),Z2679,Z3847⟩⟩,⟨⟨⟨Z307,(R Z3962 u79 79),Z307,Z307⟩,Z1126,(R u98 Z1942 98),(R Z3121 u123 123)⟩,⟨⟨Z518,(R Z4038 u103 103),Z518,Z518⟩,Z1259,Z2170,Z3506⟩,⟨⟨Z721,(R Z4123 u126 126),Z721,Z721⟩,Z1424,(R u63 Z2392 63),Z3692⟩,⟨Z938,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
