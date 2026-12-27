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
private def s2569988 : Store4 := (node (node (node (node (node (lf 155659) (lf 1360112928808026126) (lf 990912328639266970) (lf 3416479)) (node (lf 11879424137) (lf 31339772813337) (lf 68727060930637) (lf 1335392)) (node (lf 17044376608779) (lf 106115489988768) (lf 942139) (lf 128655746220096)) (node (lf 1482921) (lf 62128917192781) (lf 3506497) (lf 131957099724906))) (node (node (lf 9597689991) (lf 106114751783081) (lf 1585320401323098192) (lf 128653061865496)) (node (lf 5570453523) (lf 101717107875993) (lf 132506722107568) (lf 117659421818926)) (node (lf 85837127663781805736280084) (lf 98531217785703672605851654) (lf 3285391) (lf 786510)) (node (lf 100617059360903) (lf 1744981) (lf 3490127) (lf 100617059360903))) (node (node (lf 1812062219) (lf 102816485367955) (lf 2007269) (lf 133051376877596)) (node (lf 30238650343447) (lf 103916399583387) (lf 68727597867123) (lf 119858981978166)) (node (lf 1288047087694594062) (lf 1663051) (lf 3408159) (lf 136353804124246)) (node (lf 15637815465) (lf 1540279456911474710) (lf 3539297) (lf 15637815465))) (node (node (lf 13758603405) (lf 12685058227) (lf 136905372803303) (lf 15704342558)) (node (lf 84628054252200188107210772) (lf 103916399599773) (lf 1761463) (lf 12483076154)) (node (lf 12953329817) (lf 15906480331) (lf 3457327) (lf 1015904)) (node (lf 3288703019) (lf 119311441764505) (lf 3482023) (lf 3288703019)))) (node (node (node (lf 1335431) (lf 96218677297294) (lf 53332555817037) (lf 10939990040)) (node (lf 936836692953890952) (lf 66524816023607) (lf 132507057627309) (lf 16107044899)) (node (lf 50029859659787) (lf 680003) (lf 13946297028757492023354) (lf 12885917760)) (node (lf 1876149) (lf 1728595) (lf 3227973) (lf 133057014022256))) (node (node (lf 11208351879) (lf 132504104607919) (lf 12986944727638820388896) (lf 10469228572)) (node (lf 14161207443) (lf 106115288604825) (lf 7852679219) (lf 15369355310)) (node (lf 103914386186381) (lf 7047028807) (lf 3449251) (lf 16107044942)) (node (lf 8486322021408760414342) (lf 5973385237) (lf 3342675) (lf 8486322021408760414342))) (node (node (lf 5033385995) (lf 133603213598867) (lf 1612345848116297766) (lf 11677319198)) (node (lf 30238650327059) (lf 103366643761306) (lf 136905641320661) (lf 126456051843126)) (node (lf 18144022470681) (lf 129207314784459) (lf 3522847) (lf 126458467762266)) (node (lf 25841543503883) (lf 1777753) (lf 3342691) (lf 25841543503883))) (node (node (lf 43433863536651) (lf 16443220149) (lf 132506789159081) (lf 1015838)) (node (lf 101715094462601) (lf 864795044384964764) (lf 66527500640313) (lf 131953878499386)) (node (lf 811043) (lf 15906611405) (lf 3277107) (lf 16107044965)) (node (lf 7315267629) (lf 136903761928345) (lf 3252619) (lf 7315267629)))) (node (node (node (lf 89070240874630) (lf 35737416622121) (lf 53332555767837) (lf 105563317338136)) (node (lf 1204243) (lf 35737953542169) (lf 1657386792527921232) (lf 16644333688)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 8389501021) (lf 15435874371)) (node (lf 56628540153895) (lf 50033618214931) (lf 3162439) (lf 16241361010))) (node (node (lf 13356032135) (lf 16174686381) (lf 1089997568963535010) (lf 102265050841116)) (node (lf 7748434236364146507923) (lf 9150418326558640242840) (lf 16443662547) (lf 133052584837166)) (node (lf 121508719730829) (lf 7047159881) (lf 3383707) (lf 119861129461846)) (node (lf 3825606697) (lf 14832804051) (lf 3490135) (lf 3825606697))) (node (node (lf 10403045515) (lf 3825639475) (lf 15503777959) (lf 548894)) (node (lf 47830836371463) (lf 35738221912093) (lf 2040039) (lf 136351656640566)) (node (lf 53328528793625) (lf 1679437) (lf 3309861) (lf 136354072559706)) (node (lf 129204361732267) (lf 66526963769431) (lf 3506535) (lf 129204361732267))) (node (node (lf 11745222795) (lf 1396146674501828646) (lf 7315742795) (lf 12215148598)) (node (lf 6789122479188201341064) (lf 1441187618913386528) (lf 1693419987324829752) (lf 12885450816)) (node (lf 1859747) (lf 1504246261309030414) (lf 3473719) (lf 16644874360)) (node (lf 15906218155) (lf 6241869851) (lf 3473785) (lf 15906218155)))) (node (node (node (lf 1543626759) (lf 62126769446953) (lf 121510733455517) (lf 119856968712216)) (node (lf 3422740499) (lf 106115288719541) (lf 132507057856689) (lf 102266258800686)) (node (lf 120409073868939) (lf 125358554317000) (lf 3187075) (lf 16643981379)) (node (lf 100617059377319) (lf 120410819158163) (lf 3342667) (lf 100617059377319))) (node (node (lf 11342651529) (lf 16174817457) (lf 958565) (lf 119857237147676)) (node (lf 954862087519248530) (lf 3959840811) (lf 16309182643) (lf 105565330604086)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 3244315) (lf 126458199326806)) (node (lf 12416524455) (lf 14832803989) (lf 3408225) (lf 12416524455))) (node (node (lf 13624369291) (lf 3825639445) (lf 66527500755017) (lf 786462)) (node (lf 118207768879251) (lf 106115557187765) (lf 1990871) (lf 12482887738)) (node (lf 53330676293657) (lf 5436448781) (lf 3309867) (lf 15704342624)) (node (lf 129205167055019) (lf 53332287332377) (lf 3285391) (lf 129205167055019))) (node (node (lf 11879440525) (lf 100617327796375) (lf 129758144512170) (lf 12886237248)) (node (lf 7969822190145161576584) (lf 106115288670369) (lf 1024091) (lf 12885688384)) (node (lf 1384611) (lf 62127843434573) (lf 3350935) (lf 131956831289446)) (node (lf 1433647) (lf 120410684874907) (lf 3187075) (lf 1433647))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768688294) (lf 120410617757850) (lf 3383707)) (node (lf 14027202701) (lf 66524279136309) (lf 68727060930605) (lf 15436374118)) (node (lf 32437673631771) (lf 106115221553312) (lf 876635) (lf 131954281152576)) (node (lf 1876137) (lf 62128917192777) (lf 3522881) (lf 133056611369066))) (node (node (lf 10134560903) (lf 11879702697) (lf 1585320401323098144) (lf 133051108442136)) (node (lf 12013707411) (lf 106115288703129) (lf 1990771) (lf 119858445107246)) (node (lf 85837127663781805736280076) (lf 118210990497927) (lf 3293443) (lf 1876046)) (node (lf 127005875364007) (lf 5973385299) (lf 3539279) (lf 127005875364007))) (node (node (lf 2885804043) (lf 133603213615283) (lf 1892455) (lf 10469998620)) (node (lf 47830836387863) (lf 102816351084699) (lf 68727597867093) (lf 12214599734)) (node (lf 1288047087694561294) (lf 50033081294923) (lf 3440927) (lf 14362312790)) (node (lf 15637881001) (lf 1540279456911376406) (lf 3162467) (lf 15637881001))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 132506789404841) (lf 16107044894)) (node (lf 84628054252200188107210760) (lf 106115557138589) (lf 1117025763931635894) (lf 15369453626)) (node (lf 319523) (lf 14832771277) (lf 3506479) (lf 15435874405)) (node (lf 4094009387) (lf 119311441666201) (lf 3506545) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 1450033) (lf 68725987057755) (lf 95667712540696)) (node (lf 936845489046913160) (lf 31339772715033) (lf 1067481769849749676) (lf 16241279011)) (node (lf 85232590957988797898440714) (lf 811075) (lf 8389566573) (lf 639043)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 3260741) (lf 136355548954736))) (node (node (lf 13355835527) (lf 16174686383) (lf 1859683) (lf 10940022812)) (node (lf 12013756563) (lf 136902151184553) (lf 7718330419) (lf 126455514972206)) (node (lf 121508719763613) (lf 5973352521) (lf 3482023) (lf 16241279054)) (node (lf 8486322024707295297670) (lf 7852499029) (lf 3359063) (lf 8486322024707295297670))) (node (node (lf 5033517067) (lf 8929043885775664726162) (lf 1612345848116068390) (lf 12214255646)) (node (lf 47830836371475) (lf 102816283967642) (lf 1117027414004498644) (lf 128655075131446)) (node (lf 35736342749213) (lf 129207314768011) (lf 3178789) (lf 128657491050586)) (node (lf 90068884532266470469812234) (lf 53332287348821) (lf 3359079) (lf 90068884532266470469812234))) (node (node (lf 25840603750407) (lf 9002857885867424759956) (lf 9150666052579048063176) (lf 11677319203)) (node (lf 101715094446217) (lf 1581121) (lf 1693419988130267224) (lf 133053390143546)) (node (lf 1368227) (lf 14832738445) (lf 3309875) (lf 16108003440)) (node (lf 11879686315) (lf 1117012018962530504) (lf 3375481) (lf 11879686315)))) (node (node (node (lf 1105927) (lf 62125695688745) (lf 68725987057741) (lf 10201096216)) (node (lf 1812111379) (lf 66524816023605) (lf 1657386792527921200) (lf 1015843)) (node (lf 120407060603019) (lf 1679561) (lf 8389369917) (lf 15704342595)) (node (lf 56628540203047) (lf 102158438020455122562727954) (lf 3211591) (lf 16644014200))) (node (node (lf 7305658333200028598407) (lf 12953460905) (lf 827491) (lf 105563585773596)) (node (lf 86321931657363) (lf 1531963) (lf 16443662515) (lf 136351119769646)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 3424537) (lf 14362083414)) (node (lf 7046832169) (lf 14832836821) (lf 3539287) (lf 7046832169))) (node (node (lf 11476787339) (lf 4094074931) (lf 1908841) (lf 639006)) (node (lf 47832447049751) (lf 68723839311917) (lf 2040023) (lf 12214829110)) (node (lf 53330676293663) (lf 5436448843) (lf 3326245) (lf 14630748250)) (node (lf 102815948431499) (lf 53332287348761) (lf 3539303) (lf 102815948431499))) (node (node (lf 11745222791) (lf 1396146674501828630) (lf 7181262891) (lf 12482723875)) (node (lf 7969714099905612644488) (lf 1441187618644951072) (lf 1121530463204868280) (lf 12885540928)) (node (lf 434221) (lf 1504245711217672206) (lf 3506487) (lf 1015909)) (node (lf 12685025453) (lf 6107521051) (lf 3506553) (lf 12685025453)))) (node (node (node (lf 2617368583) (lf 106114751783085) (lf 121510733389981) (lf 10201333784)) (node (lf 5570224147) (lf 101717107974297) (lf 132506990739664) (lf 105564793733166)) (node (lf 981870491076804746) (lf 1630279) (lf 3195139) (lf 1015875)) (node (lf 96218610196615) (lf 120410953375891) (lf 3359055) (lf 96218610196615))) (node (node (lf 13490135177) (lf 1466419) (lf 1876195) (lf 10469769244)) (node (lf 1237015) (lf 3959840795) (lf 133605898215603) (lf 12214362166)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 3326235) (lf 128657222615126)) (node (lf 11342766217) (lf 1761367) (lf 3440993) (lf 11342766217))) (node (node (lf 13624500363) (lf 7852204085) (lf 66527500754985) (lf 827422)) (node (lf 100615582834823) (lf 106115557187757) (lf 1990839) (lf 117660227125306)) (node (lf 10805813401) (lf 7315628109) (lf 3326251) (lf 16107044960)) (node (lf 129204361715851) (lf 66526963769417) (lf 3375473) (lf 129204361715851))) (node (node (lf 14026924173) (lf 828762948696850582) (lf 129758144315562) (lf 1335374)) (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 1024059) (lf 12885729344)) (node (lf 1417379) (lf 53331750412361) (lf 3375425) (lf 133056342933606)) (node (lf 1360113478899417126) (lf 120960977617098) (lf 3219847) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 96768768688270) (lf 1810525) (lf 85772107743256)) (node (lf 14027202721) (lf 35737953558569) (lf 132507057873101) (lf 15704342563)) (node (lf 50029859676187) (lf 581699) (lf 876603) (lf 133053792796736)) (node (lf 1482925) (lf 16174948557) (lf 3547567) (lf 136355146301546))) (node (node (lf 11208302727) (lf 132503030849705) (lf 1585320401323032608) (lf 136349643374616)) (node (lf 10403111059) (lf 136902151184565) (lf 7852679267) (lf 11677728814)) (node (lf 86322065875085) (lf 126457260597382) (lf 3326211) (lf 15435874382)) (node (lf 127005338427527) (lf 6241820755) (lf 3277139) (lf 127005338427527))) (node (node (lf 5033287691) (lf 102816619585683) (lf 57731273252903) (lf 286750)) (node (lf 30238247673863) (lf 103366643826858) (lf 68727597867061) (lf 12214640694)) (node (lf 1288046537603203086) (lf 50033081278475) (lf 3473695) (lf 14630518874)) (node (lf 8560118009301034123400) (lf 1540278906820018198) (lf 3260771) (lf 8560118009301034123400))) (node (node (lf 1171471) (lf 12685090997) (lf 136905372803273) (lf 16241279006)) (node (lf 84122774184073) (lf 106115557073053) (lf 2039929) (lf 126456320278586)) (node (lf 352291) (lf 15906513101) (lf 3522863) (lf 15436914790)) (node (lf 4094042157) (lf 136903762043033) (lf 3539313) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 35737416622125) (lf 53332555816989) (lf 100065759117336)) (node (lf 936845490254889096) (lf 66524279136297) (lf 1080994217999302828) (lf 16241680498)) (node (lf 102814874558611) (lf 696393) (lf 8389566557) (lf 14362001475)) (node (lf 1368103) (lf 63227757764691) (lf 3293509) (lf 16107143280))) (node (node (lf 11208417415) (lf 12953460909) (lf 106994141370980030466244642) (lf 95667980976156)) (node (lf 14161240211) (lf 136902151184537) (lf 7718199347) (lf 128654538260526)) (node (lf 103914386137229) (lf 7047094345) (lf 3514795) (lf 16643981390)) (node (lf 1384489) (lf 6241820693) (lf 3424599) (lf 1384489))) (node (node (lf 9597722763) (lf 8929061901273685835922) (lf 1612345298024710182) (lf 12482723870)) (node (lf 47832446984211) (lf 1548349) (lf 1117027413064843444) (lf 131953610063926)) (node (lf 53328528793629) (lf 119860459298954) (lf 3195173) (lf 131956025983066)) (node (lf 102816082665643) (lf 66526426882133) (lf 3424615) (lf 102816082665643))) (node (node (lf 43432789794823) (lf 1499191) (lf 9150634525732254580904) (lf 11678277678)) (node (lf 119307280490633) (lf 1441187618913452080) (lf 1693419988130267192) (lf 136351925076026)) (node (lf 1400995) (lf 1504246261309063238) (lf 3359031) (lf 16241279077)) (node (lf 12684992683) (lf 1794139) (lf 3424633) (lf 12684992683)))) (node (node (node (lf 1006706695) (lf 62126769446959) (lf 53332555702301) (lf 10201186328)) (node (lf 3422724115) (lf 66524816023593) (lf 1657386792527724592) (lf 1335420)) (node (lf 120409073885339) (lf 1745097) (lf 14020088509751603462204) (lf 16107044931)) (node (lf 56628003266567) (lf 120410953392339) (lf 3162443) (lf 56628003266567))) (node (node (lf 10268778631) (lf 132504104607913) (lf 860261) (lf 10469531676)) (node (lf 99516339658901) (lf 4094124083) (lf 16309313747) (lf 11677958190)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 3522841) (lf 14362124374)) (node (lf 7046897705) (lf 16443449557) (lf 3318163) (lf 7046897705))) (node (node (lf 13624270987) (lf 7852171315) (lf 66528037642343) (lf 14362001438)) (node (lf 47832446984199) (lf 68723839311901) (lf 2039991) (lf 105565599039546)) (node (lf 53328528777241) (lf 6241755211) (lf 3326247) (lf 1876064)) (node (lf 129205167038635) (lf 66526426882073) (lf 3211625) (lf 129205167038635))) (node (node (lf 95667109314694) (lf 1396146674501730326) (lf 130307900137643) (lf 12483584058)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 1024115) (lf 117660629778496)) (node (lf 827437) (lf 1712209) (lf 3522871) (lf 1876092)) (node (lf 15906250925) (lf 121510733439179) (lf 3539321) (lf 15906250925)))) (node (node (node (lf 4764852231) (lf 11879702701) (lf 121510263619740) (lf 15369175064)) (node (lf 3422773267) (lf 106115288719529) (lf 132506990739632) (lf 11677491246)) (node (lf 1286173) (lf 47834058006599) (lf 3227907) (lf 14362001486)) (node (lf 127005338443943) (lf 133605361344659) (lf 3440975) (lf 127005338443943))) (node (node (lf 13490266249) (lf 92487031319405306755432466) (lf 1908965) (lf 15369207836)) (node (lf 17044108140563) (lf 3959775259) (lf 1099011914909499570) (lf 12214452278)) (node (lf 17044242358287) (lf 14564270217) (lf 3391773) (lf 131955757547606)) (node (lf 15637749927) (lf 48934106587159) (lf 3490145) (lf 15637749927))) (node (node (lf 10537246859) (lf 7852236853) (lf 108807456308923179341512744) (lf 1875998)) (node (lf 118207768879239) (lf 106115557187741) (lf 1892567) (lf 119859250413626)) (node (lf 106113677893785) (lf 14027432139) (lf 3359023) (lf 16241279072)) (node (lf 129205167022219) (lf 53332287234073) (lf 3441009) (lf 129205167022219))) (node (node (lf 14027071631) (lf 1515577) (lf 129207784521898) (lf 14362001443)) (node (lf 1269787) (lf 106115490054320) (lf 942187) (lf 15369502784)) (node (lf 1482915) (lf 62127843434569) (lf 3440961) (lf 136354877866086)) (node (lf 1360113478899417102) (lf 120960977617050) (lf 3342715) (lf 1360113478899417102))))) (node (node (node (node (lf 1204359) (lf 96768768655502) (lf 53332555817045) (lf 10200793112)) (node (lf 792721504878035080) (lf 35737953558553) (lf 132507057873069) (lf 15704809578)) (node (lf 32437673615371) (lf 614467) (lf 745531) (lf 136352327729216)) (node (lf 1876141) (lf 16174948553) (lf 3178821) (lf 15704490090))) (node (node (lf 10134610055) (lf 12953460911) (lf 1585320401054597152) (lf 10201563160)) (node (lf 12013723795) (lf 136901614280857) (lf 7852679251) (lf 11677769774)) (node (lf 103914386186389) (lf 1646665) (lf 3350935) (lf 15704342606)) (node (lf 8486285992611741450374) (lf 7852433491) (lf 3293523) (lf 8486285992611741450374))) (node (node (lf 2885902347) (lf 133603213631667) (lf 1612345848116297798) (lf 1335326)) (node (lf 47832447000599) (lf 103366643826842) (lf 112434676543674628493180980) (lf 15369420854)) (node (lf 1318945) (lf 99740291233316286277107722) (lf 3490079) (lf 15369715802)) (node (lf 1400875) (lf 972895731106496662) (lf 3309923) (lf 1400875))) (node (node (lf 43432789794827) (lf 12416622741) (lf 136905372803241) (lf 16643981342)) (node (lf 101715094462613) (lf 851282596235411612) (lf 66528305946681) (lf 128655343566906)) (node (lf 417827) (lf 14027432077) (lf 3162419) (lf 15705350250)) (node (lf 3288702989) (lf 136903762026649) (lf 3309941) (lf 3288702989)))) (node (node (node (lf 1335443) (lf 62125695688749) (lf 68725987057749) (lf 102264782405656)) (node (lf 936845490254872712) (lf 66524279136281) (lf 1974385) (lf 16643981347)) (node (lf 120407060603027) (lf 696397) (lf 8389566525) (lf 786499)) (node (lf 30239724216359) (lf 47834460741651) (lf 3342661) (lf 136355683172466))) (node (node (lf 13355901063) (lf 132504104607917) (lf 1053968771944571042) (lf 100066027552796)) (node (lf 14161436819) (lf 136901614182553) (lf 63228563054643) (lf 131953073193006)) (node (lf 121508719730837) (lf 5436416009) (lf 3547567) (lf 1015886)) (node (lf 3825541159) (lf 14564368595) (lf 3473751) (lf 3825541159))) (node (node (lf 11476770955) (lf 1482805) (lf 15504007335) (lf 12885426206)) (node (lf 30238650327047) (lf 68723839311925) (lf 2040051) (lf 133053121708086)) (node (lf 35736342749209) (lf 128656552321162) (lf 3260709) (lf 133055537627226)) (node (lf 96218878664843) (lf 53332287348809) (lf 3457383) (lf 96218878664843))) (node (node (lf 43433863667727) (lf 31339772796951) (lf 1925227) (lf 12214255651)) (node (lf 119309428007061) (lf 1441187618913452064) (lf 1693419988130136120) (lf 12483264570)) (node (lf 1466531) (lf 1504246261309063182) (lf 3424567) (lf 16242221170)) (node (lf 11611234445) (lf 6241869899) (lf 3449251) (lf 11611234445)))) (node (node (node (lf 2617319431) (lf 62126769446957) (lf 68725987057693) (lf 117657945423896)) (node (lf 1812127763) (lf 66524816023577) (lf 1657386792259289136) (lf 100067235512366)) (node (lf 120409073868947) (lf 1745101) (lf 3162371) (lf 16241279043)) (node (lf 88859811084653856798556166) (lf 133605361361107) (lf 3244363) (lf 88859811084653856798556166))) (node (node (lf 13490004103) (lf 16174686377) (lf 893029) (lf 117658213859356)) (node (lf 117108525703317) (lf 4094124059) (lf 16309313715) (lf 102266795671606)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 3162395) (lf 15369683030)) (node (lf 11879653543) (lf 16443482325) (lf 3375457) (lf 11879653543))) (node (node (lf 11476885643) (lf 4094107701) (lf 62129454243913) (lf 14630469662)) (node (lf 100615582834835) (lf 95509714816837451367415836) (lf 1990887) (lf 12482797626)) (node (lf 53330676293661) (lf 6241787981) (lf 3162411) (lf 15435874400)) (node (lf 102816082649227) (lf 66526963769429) (lf 3309929) (lf 102816082649227))) (node (node (lf 9597722761) (lf 1396146124410372118) (lf 129758144512202) (lf 12885426211)) (node (lf 7969822186296669536392) (lf 106115557105825) (lf 1024107) (lf 119859653066816)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 3277117) (lf 128658296356966)) (node (lf 15906349229) (lf 121510733439131) (lf 3162491) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 53332287299617) (lf 126454038577176)) (node (lf 5570256915) (lf 106115288719513) (lf 132506990543024) (lf 11677581358)) (node (lf 51129237069845) (lf 56630687948871) (lf 3260675) (lf 14630469710)) (node (lf 100616656707719) (lf 1089988771796639890) (lf 3457359) (lf 100616656707719))) (node (node (lf 1138699) (lf 102816619602099) (lf 1941733) (lf 128653330300956)) (node (lf 30238247673875) (lf 103916399648939) (lf 2007157) (lf 117659958689846)) (node (lf 1288047087694594070) (lf 8560262142083443769480) (lf 3359007) (lf 133055269191766)) (node (lf 12416589993) (lf 1540279456911474758) (lf 3514795) (lf 12416589993))) (node (node (lf 11611119757) (lf 12416622771) (lf 108807751488355205353373736) (lf 15435874334)) (node (lf 963870385950048390) (lf 103916399665309) (lf 1892535) (lf 12483035194)) (node (lf 12953329821) (lf 14832738507) (lf 3440943) (lf 16643981408)) (node (lf 8633859947400709554314) (lf 66526963769369) (lf 3457393) (lf 8633859947400709554314))) (node (node (lf 14027202703) (lf 35737953558581) (lf 1941613) (lf 14362632278)) (node (lf 17044376608787) (lf 106115490054304) (lf 942171) (lf 126456722931776)) (node (lf 1417385) (lf 62128917192783) (lf 3473729) (lf 15436054630)) (node (lf 1360113478899384334) (lf 120960977551514) (lf 3391869) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc623cac37f06d9 0x180c2e54797866e 0x14fe301853e8f33 0x1e7609f879b8af6) (w 0x15ea3cfc5ef0abd 0x14ac2f847a18c06 0x160a2f8c5cf09da 0x1e8e17985838a5e)) (q (w 0x1e962e685ef0a85 0x151c179852d0b01 0x1ea607e82c68f4f 0x15f43d5c5ef0bd9) (w 0x17723d7c4ed0f5b 0xf8c18c47b18bde 0x1ece301855c87c7 0x17b43dac5ef0b75))) (q (q (w 0x1ee627784270f6f 0x13aa3ddc153084d 0x14fc2db47bd88aa 0x17aa3e0c1430f7f) (w 0x17b427747c38c06 0x1e642f545ed8a52 0x1f1622a87bd088e 0x173a3e3c5ef0af9)) (q (w 0x1e842ae45cf8a56 0x1f0e3e1856c8f43 0x15223e4c6030bb5 0x76410445498a5e) (w 0x1f360c981fa8f97 0x15123e7c21505e5 0x19323e8c5610bc2 0x125a3e9c64903b2)))) (q (q (q (w 0x176c179842709d2 0x423eac57b0b6e 0x159a3ebc16f0492 0xa2413845678bf2) (w 0x172e3e485ca8fb3 0x5023edc3330649 0xb343d447dd8fa2 0x15ec2a282ef0282)) (q (w 0x15742b085310a56 0x54406081428a63 0xbc43cd81428abb 0x1c2416e86ee8f53) (w 0x1f86151818a8fbf 0x16f23f1c67f0021 0x1f9e2c087e58b7e 0xc0a2cfc5e10b3d))) (q (q (w 0x16fc2d045e1846a 0x1fa6294856e8b43 0x1bba3f5c7bf0849 0x423f6c6dd09f2) (w 0x19e400847ef8d2a 0x1a0634080108cf3 0x163a33ac6750021 0x1fc62a983110a4e)) (q (w 0xf8a3f0c2a90fc1 0x14ac2b043e187c2 0x15862bf81ff07c7 0x13ba2b6c6030ad9) (w 0x15b42bd47ad8f5a 0x15ca3fac2750fe7 0x151c13a87f78a5a 0x1fee2f785ac8ff3))))) (q (q (q (q (w 0x1ffe1e187fd8a86 0x150a400c6030b55 0x1fdc13b48038fd2 0x29406f48058a8e) (w 0x19c63388010900f 0x1672297c52f0ac9 0x86c18045658ff6 0x1afc14487409013)) (q (w 0xf44368480b8dea 0x16da406c6c30d7e 0x18042ff480f9002 0x14b629685468bff) (w 0x1b0c37c82890ebd 0xb64110818a8a8f 0x1b6c39b867f0d42 0x1a543f0481183e6))) (q (q (w 0x86c0c548138eea 0x20563ba86950d6a 0x153c11e85210ad1 0x205411086b48a43) (w 0x1cdc33f818a902b 0x205e2c383108cff 0x1a563ba86950315 0x149e0bb85270aa5)) (q (w 0x96618882590b1e 0x80a2a9c7e705e1 0x1584178477583b2 0x206e301859a9033) (w 0x207e1b8881d8b6e 0x1512410c5cd0895 0x14a441048238b3e 0x1cf423087388a53)))) (q (q (q (w 0x1e7e3cf856e88c3 0x50a410c22f0601 0x17bc2ce48258ffe 0x20a622a844a904f) (w 0x423d3c7a70285 0x19ec008482b8cda 0x7fc3e881428cf7 0x1f6e3ed84a0905b)) (q (w 0x11b20d3c16b034d 0x20be24f849d0672 0x20c619b833b0941 0x1aca419c52b0bbd) (w 0x11ea41ac6a107a2 0x1d2241bc1ed03ee 0xf1a41cc6c10326 0x1edc214483b87c2))) (q (q (w 0x122e21f848a8853 0x20f626e84d90ef5 0x20f439c84d70e7d 0x97c13282c6907b) (w 0x21063cf8200907f 0x152c421c5f90a2d 0x13ba422c1770006 0xa24380484787be)) (q (w 0x134c39f48498f0a 0x13643a0484b899e 0x1cfa426c84b0f1e 0x1b3a427c6bf09b6) (w 0x213e42784e109b2 0x21460fe87a105e1 0x145e28c85170005 0x146613a87c309e1)))))) (q (q (q (q (q (w 0xbba429c3b10839 0xa243124855859a 0xa2434d4857850e 0xc6c1e348598d2e) (w 0x217614784ee90b7 0x10a4423c28f108d 0x64c226442987be 0x5c421d843090bf)) (q (w 0x15c02c847c90c3 0x16623f847880af 0x218e029805508f9 0x15fa3e4c7c90b35) (w 0x193a295c5df0a56 0x133c21845df8512 0x137c218486589a2 0xe6c201486789b6))) (q (q (w 0x1fcc1394869822e 0x3641e3486b85de 0x45c1fe486d87c2 0x7b40f9820490df) (w 0x21ce119808690e3 0x15be2b787c705dd 0x1cba2cac5f90b29 0x17bc2e647c78982)) (q (w 0x21de1d9831890eb 0x126c24f81c108d9 0x1826304801090f3 0xc0243dc7e904e5) (w 0x161a43ec30304ca 0x210e18880031086 0x4243fc2690999 0x6fc158417982f2)))) (q (q (q (w 0xc62440c30105fe 0x91c16548838672 0x1fc63f88176848f 0xc62217c43b085d) (w 0x108a01ec183007a 0x16fc2f145538aa6 0x221e1e98422910b 0x5da444c7f305e5)) (q (w 0x95425485218a42 0x22363fe83c09117 0xd7e201835f07f9 0x10c626c84dd0861) (w 0xd0e1a183451085 0x223e13988030285 0xbba448c2d505dd 0x203c21347ad8f5a))) (q (q (w 0x57417f48938786 0xe441c58842912b 0x226602d834e912f 0x5043dfc7bf084d) (w 0x2276081813e9137 0x227e18c83950699 0x1ad2442c8850b79 0xdb2450c6a309f2)) (q (w 0x16c2451c427103a 0x200c13947f78fee 0x229611c869a9007 0x1ed62d687b50845) (w 0x12423dfc7bf027d 0x1ffc09f48a786fe 0x91a454c0d30fff 0xdec21348ab83ba))))) (q (q (q (q (w 0x22be1198302915b 0x1ad2458c40b0d69 0x69a459c69909f6 0x53431648b5836e) (w 0x171c2168446916f 0x22ee27d86989173 0xc4245ec2dd1129 0xd4078458f8b1e)) (q (w 0x45445b813e917f 0x22dc21148c181fa 0x111a45bc4050832 0x16c22e5c4910b96) (w 0x1f8418148c38b7e 0x231641a86a48fc3 0x1a8a2bac5850ae9 0x221421048c789f2))) (q (q (w 0x70c18148c98922 0xff2465c2350942 0x16dc2a188b71182 0x16ac2d686030bde) (w 0x1a5c32480d30786 0x22de35088351176 0x1a7c18f86b50d4a 0x136426786a11142)) (q (w 0x22ee26b86ab09b6 0x102c41a837f1191 0x1a8c34f84550d4a 0x136426783fb0d66) (w 0xda41b0847f0d56 0xc6435a84850d5e 0x22ee26b86a91176 0x161a460c0d3027d)))) (q (q (q (w 0x10b418885c30bf2 0x1ef4223837d0986 0x176c2f585d10922 0x16ac2d886030b7e) (w 0xdf618f8455077e 0x12422c3c455088d 0xefc1bc85ad0f62 0xde622a831f06fa)) (q (w 0x1a6c30582390fc1 0x19b40a3815302a2 0x1fec1e0437d8d52 0xe5c46345ad8b76) (w 0x16c624283190d6a 0xc42305c147011d 0x23141bc45898b12 0x19ac34e86b50d3e))) (q (q (w 0x1aac23f846f0d4e 0x128c35786b30d42 0x136426b88bb0712 0x1aa445d85b1099e) (w 0x115c2da88b886f3 0x6400188970a46 0xefc1e183450722 0x166c2d5879506e2)) (q (w 0x16dc2df86030ba2 0xdfc18f84210b7a 0xf0c4078420868b 0x16362c6831088af) (w 0x10922d8c14d0845 0xe2c1a1466d903a 0xefc22c801f0722 0x16ac223844d06da))))))) (q (q (q (q (q (q (w 0x16fc30185d10b36 0x108422b85bd0b6e 0x207c2134343863e 0xe460a988a48717) (w 0x224a2cdc1190805 0x9ca2d5c0c302a2 0x142c3e245bd81a6 0x1abc22a837f0b96)) (q (w 0x16c1a645bf8d56 0x17322e5c47908ee 0x22c41a145cd904e 0xd0e353866b0d3a) (w 0xdf41c8817f105d 0x10ac1a143918d52 0x1a7c2e5837f0c07 0x1aac1bc86af07da))) (q (q (w 0x20d418b86b30d42 0x1ec626c84cf0d4a 0xfb434f86030b95 0x180e16e82c68b97) (w 0x1ec443c83750b95 0x1a8435583790d52 0x1a9441a83170d66 0x1ad22e5c4d9099e)) (q (w 0x1a84267831f116e 0x1a7c26d86ab09b2 0x172e2e586a30d4a 0x1a7445883450d3d) (w 0x1a8423786a70cd6 0xd1635586af06a2 0x10ac34f831f0b7d 0x1a8c1a484770d6a)))) (q (q (q (w 0xd1635086ab068a 0xfec21583430d45 0xd741b1869f08ee 0x20d41a2887906ea) (w 0x1aa42e583190d4a 0x1a8435583790946 0xd0e26786b309b2 0xd0a1a2c31f0f29)) (q (w 0x5c4217434389ae 0x6ae0b581aa86a3 0x92a1bcc4410995 0x5b40ef424b82de) (w 0x6a60b581a883bf 0x1332126c16f0499 0x10f4235442f8882 0x123621f848c88d7))) (q (q (w 0x2192236c43d08d9 0x5c443344cb82e2 0x16fe1db887e899b 0x1172218c1710861) (w 0x10e4263445d886a 0xd1e1838346898f 0x117a0e5c1650395 0x59c11e445f886a)) (q (w 0xe4e1848392847b 0xc820cbc163032d 0x5a42164321860a 0x10e621c888a885b) (w 0xa291c5230005 0x146c00145258a4a 0x147628e80028a37 0x5da001c51f0005))))) (q (q (q (q (w 0x15340bb451f8a96 0x15362a781768a97 0xc420bbc55102ed 0x17f428443118b16) (w 0x14262fb85088a9f 0x14ca29ec6010a79 0x161429a45338bde 0x15462fc85c28a6b)) (q (w 0x14da2c2c5f90b21 0x17e42ab45378bf2 0x14262fc85088aaf 0x152a28dc5fb0a35) (w 0x17a428e454b8bf6 0x16262f485888a3b 0xa2c5c5d90b89 0x17642a640038bb2))) (q (q (w 0xc462ec83108a9b 0x148a2c8c5b50b4d 0x16d42c645238b6a 0x14ee2bc853a8b1b) (w 0x156a2aac5790aa9 0x15e4292455b8af2 0x5ae0b580108a4b 0x420bec17d0021)) (q (w 0x5b4008417182e2 0x5be0b7801082db 0x420bdc17b0021 0x1a0c00845798c8e) (w 0x16d634680108b4f 0x422e1c62b0021 0x1a1c00845c58d22 0x26004818a8023)))) (q (q (q (w 0x62a006c00d0315 0xc2c216400f801e 0x11042df418b8866 0x10ce0b38438885b) (w 0x10e6006800902dd 0x110622c845b0fe1 0x15aa22cc52b0929 0x208c0a0445b8a46)) (q (w 0x149a2dfc3730a57 0xb9418045cb85a6 0x116622c82f08bb3 0xb7409c80830601) (w 0x17be23f84768bd3 0xf022fbc1f10919 0xa40b545f9818e 0x17f62c685d68bf7))) (q (q (w 0x152e2a585d508b9 0x175611782db0601 0xbba300c1b508b9 0x137443c462b82b2) (w 0x1a0e1be86488c8f 0x126a343c2390601 0x1272346c3350666 0x171a348c49f0672)) (q (w 0x8e425045c78b22 0x13c412d84c68d47 0xd541b6425b89d6 0x6429246a786ae) (w 0x16a41b8836d008a 0xefc1e1809b0726 0x1ec61b0834e8137 0x1aa418c83970685)))))) (q (q (q (q (q (w 0x13ac30084ee8687 0x12141a484768c03 0x1aa6171800c890b 0xdc41b68045068d) (w 0xbbc3f384228f8b 0x4641a583fe8fc3 0x203e1a0836e8fe3 0x207e35884f50d69)) (q (w 0x16b4211482789ae 0x136c45486968b5b 0x4543168649029a 0x1aac18f83fd01fa) (w 0x20d440f88271166 0xe9c3de48658d42 0x20043d5809b077e 0x10842db85bb1036))) (q (q (w 0xdf2433c31f06fe 0x16ec2118391090e 0x192406983c30ff6 0x1abc26d8697063e) (w 0x209c355840510ce 0x1a8441a83ed0946 0x1ab434e866b0d66 0x1ad4432881f09ee)) (q (w 0x192420b85b086fb 0x2321c8c1150c5a 0xbbc17681470416 0x1a6c42c84ef0a1e) (w 0x20042f585b30b06 0x121c0af806285db 0x8e4348808d0116 0x1941ba803705da)))) (q (q (q (w 0xdcc1b683430d5e 0x136c1a08349068a 0x1acc3f8882b07fe 0x16bc2cf881f073a) (w 0x1a641c884f70d5a 0x1fec2dd86b509f6 0xc7c1be8389077e 0x20d435088270d56)) (q (w 0xb1c41b8682806f 0x1ab427d86990972 0x101421186b509ee 0x219c35787fb0b76) (w 0xdc20283f507ee 0xc7c1be8389077e 0x207c25188270d56 0x1acc335869d07da))) (q (q (w 0xde45088350d42 0xb24176c2610495 0x136440f43438596 0x1fac09f4037806e) (w 0x11dc0ea848c86fb 0x754164439188fa 0xd041ff43f585b6 0xde01b86a487ef)) (q (w 0x106e20d84190631 0x17da2d8c2390605 0x17de23b847d06d2 0x16563e28595102d) (w 0x1082316c4650631 0xc62324c40f0796 0xc0a1f3c3e907ce 0x16641a343e9855a))))) (q (q (q (q (w 0xecc1b187968cd7 0xb24055824a86c7 0x14942cc4683858a 0x12441a085ee8d33) (w 0x17be1ba84a08923 0xda34dc0c1027d 0xd1a01bc81f099e 0x64187838f0d32)) (q (w 0xdc404d83bf008a 0x16dc40d88010f2a 0x1161bf842108ae 0x147a187c2db05f9) (w 0x1a660c5838f8aa2 0xffa2fcc3d30bf1 0x1edc21146a58836 0x1ab606981428d57))) (q (q (w 0x1abe28f809d0a2d 0x125a3cac2490595 0xb8c0994797910a 0xde01b869e8f6f) (w 0xc0234fc0c1111d 0xea412c47eb845a 0x4840d881e706b2 0x54c32541218246)) (q (w 0x79e14b86d08247 0x1af212cc1d90595 0xa5c3f0435980de 0xb3c17743a987be) (w 0x84428f47e18526 0x8440bb481f841a 0x9841654177841a 0x3433848278592)))) (q (q (q (w 0x20ae00486c7001e 0x81a41ac22b0941 0x4f4449485980e6 0x21961158204827b) (w 0xfea433c1d90591 0x2092056c3ff015a 0x12f427148258186 0x90c162487986a2)) (q (w 0x11e41b0834c90ff 0x20741b7434d88fa 0x20ae363882a910b 0x222e32581510d85) (w 0x8cc44bc2a90605 0x229615182fe9143 0x8b42ec48b185c6 0xb94171882a8bb3))) (q (q (w 0x114622881a89167 0x1ef245bc1bd0351 0xdfc35e48b98f56 0x23160ce82029177) (w 0x231e16480ab0589 0x232615182a91055 0x131a082c1050281 0x15ac2f3823d09f6)) (q (w 0x87c41744c784aa 0x98417448cd82fe 0x1fd63fa82f2919f 0x2112468c0a702dd) (w 0x75c1a1484583c6 0x5b40b5820891a7 0x1fd614387f491ab 0xb2416582d90495)))))))) (q (q (q (q (q (q (q (w 0x23662ab851e91af 0x12323d0c7a103f5 0xec41ff48db83ee 0xe7a46ec59b073e) (w 0x64c3ab439f8762 0x11e41b0847c91bf 0x1bdc27c870886c3 0x1d8427c874491c3)) (q (w 0x1cbc27c871e91c7 0x239618f83708e3f 0x1d363c684f90e99 0x109a46fc8df0d85) (w 0x239e1bf8885910a 0x1952474c0d30781 0x54432a48eb80de 0x23be27c86d291db))) (q (q (w 0x13e43bf48f18d82 0x13ec3b047498e92 0x105c21148f38dbe 0x23de243847891eb) (w 0xb2247cc37f06dd 0x236e1b0847911b6 0x193a294c5290b39 0x156247dc6f300de)) (q (w 0x89c38248fd8a46 0x3400485b491ff 0x86c00449018ede 0x2433a49038442) (w 0x80a33ac6e3001a 0x34004816d02d6 0x241e32e800c920b 0x15e2484c65d0011)))) (q (q (q (w 0x17ea483c909120e 0x17ee102820300a2 0x17ea33ac00f0ce9 0x3c48248c7918e) (w 0x231e46382c8920b 0x241e32e800f120d 0x127425083650915 0x1aae35584ee86cb)) (q (w 0x242637f831f0de9 0x80a132c2650589 0xb22485c1bf0372 0x992438c1cd10e2) (w 0x1034321426584be 0xd7c1a7440d8816 0x92c163434f8806 0x18e420b8752921b))) (q (q (w 0x1f1c395440d881a 0x1f1e18f86bc8c73 0x21c046836700c5 0x244616c82fe921f) (w 0x812489c03901e1 0xd3248ac1d700e2 0x76423e434d83b2 0x21e626b8878922f)) (q (w 0xb6c16c890b1209 0x246615583029217 0x241c42cc19b10b1 0x246e0e681d702da) (w 0x80c039807102d5 0x23da48dc91b040a 0xdfc212491d83a2 0x248622a8492923f))))) (q (q (q (q (w 0x248e1df856506d9 0x1e8a492c3870631 0x13e433447a38416 0x13ec33449278cae) (w 0xf5430d49298c9a 0xf4c3af492b87a2 0x185a495c92b0c4a 0x24ac3a0873307be)) (q (w 0x188c1e9875c9257 0x24be11382fc925b 0x241a498c0530405 0x81a499c2e505c6) (w 0xa9448349319262 0x135c33249358556 0x1a6e0a4869a926f 0x176c21085110929))) (q (q (w 0x108249cc81b0b6e 0x156c2cc493b8a22 0x13ec02583470396 0x170429781fd09f2) (w 0x125424084831276 0x156c0ba81ca8903 0xd1c2cb85990b12 0x1924210804b0826)) (q (w 0x1f940fe84f909f6 0x12042f285e30a5e 0xdbc1b88307063a 0xbfa0bac37f1272) (w 0x5d2240c2ad05ba 0x13ec369448389ee 0x22ec366455b8d6e 0x178e03781448b13)))) (q (q (q (w 0x192611682331055 0xc62415c0b501f5 0xdfc21348bb80c2 0x24ee03788e69273) (w 0xa9e1f382a71055 0x1332265c43b0995 0x10ec21844cd8876 0x232614f88c88863)) (q (w 0x2282458c15d1161 0xc422848a182c2 0x11460ae84808063 0x131a21cc00f0871) (w 0x134c32344818952 0x16ae1e985aa898f 0x1102153c189054d 0x61c4664441886a))) (q (q (w 0x233600588d28c8f 0xea22f4c15f0bd1 0xb6421743a982b2 0x1d840a6864291a7) (w 0x19d63718674927b 0x112a189c3130915 0x634103448b863e 0x24fe27d87428dc7)) (q (w 0x250621e843f0939 0x250e397831f0efd 0x69e0c084df034d 0x25160d18199105d) (w 0x1e4a189c31308d9 0x12324a3c77f08aa 0x1e3a4a4c47906c2 0x23524a5c77b08aa)))))) (q (q (q (q (q (w 0x240c00688d5801e 0x1712481c21b0442 0x1dc4004800d001e 0x1cfc2608742929b) (w 0x253e03e84a08983 0x80a4a8c1d9118d 0xb64482495383a2 0xc7c36c495585b6)) (q (w 0x256605282c692af 0x5c24adc36307f9 0x10ec004800d001e 0x257e11f843892bb) (w 0x15da4b0c00f02d5 0x89c463454d8a9a 0x40407f85248aef 0x259608a83fe92c7))) (q (q (w 0xb6c16c8233120d 0x55c32782ff0606 0x58417f4967828e 0x25ae1a5859a92d3) (w 0x257a4b6c31f0ca5 0x25be16582c905c2 0x8124b8c0730411 0xc7c1e24973843a)) (q (w 0x25240fa847892eb 0xc4e189836492ef 0x19924bcc4f70cc1 0x25ee33484db09ea) (w 0x181a4bec2211189 0x18a40aa89670552 0xb6c16c890705ba 0xf4426c865492cf)))) (q (q (q (w 0x260608b85fa92ff 0x194c04dc31f0135 0x199c261897f1307 0x197c26c8655099e) (w 0x13d427c866509ae 0x194424e847f0a2a 0x241c11a82cd0c8a 0x200440d82db05b2)) (q (w 0x10942dc85ff0b6e 0x196420b896706ea 0x16e616e86290cd2 0xf4427584c31305) (w 0x13e433284d90caa 0x118c333865f09ea 0x1eac2dc845308ce 0x16dc2dd881b1002))) (q (q (w 0x19143288375084a 0x105c16d82d9120e 0x259c16e86290cd2 0x58430345b98cb2) (w 0x16ec3d584f1051e 0x136432a83d10846 0xc0c33384f50cca 0x128422981c308ce)) (q (w 0x105c4bd864b0b72 0x8d416e86290cd2 0x259c16d82d9120e 0x133c33345b98cb2) (w 0x195418f804507a2 0x13dc27c866509b2 0x194c322865109ea 0x18a43348659082e))))) (q (q (q (q (w 0x197c2dc866305ba 0x16e627a8936808b 0x25f2022c669008a 0x31c28c496783b2) (w 0x182228cc28f07aa 0x2430e800d001e 0x2400846098c3a 0x18763b3800f001a)) (q (w 0x25f6007800902d9 0x3c00680090cf5 0x64c35e497f8e46 0x17f422f49838e4a) (w 0x17f64a0890488bf 0x261606980c10c2d 0x3400780090d01 0x183406186be930f))) (q (q (w 0x1d544c34985930a 0x26263f4859c930f 0x3400780090b4d 0x3c48047658eca) (w 0x262e0c9882c9203 0x263636881930ef9 0x136c36d80d30d6d 0x1bc3e0498f89b2)) (q (w 0x1bc1b94991923e 0x9d24cac31f1327 0x13dc3b0499781a6 0x129422449998eb2) (w 0x19640378720894b 0x267610a82f09337 0x1d724cfc06f1059 0x1d824d0c76109ea)))) (q (q (q (w 0xed41bc49a389ea 0x26960cd8206876b 0x1cfa4d3c37f0e39 0x54c32a49a989ea) (w 0x1a624d5c6f50e66 0x103c2c64699898a 0x172e16785ca935b 0x1d0a4d7c1f7118d)) (q (w 0x10c0e549b189ee 0x26d64d487429367 0x103e209840f0b1d 0x7fa4dbc34b08f9) (w 0x22b24d9c1fb1366 0x104c4d648ad87b6 0x26e612082c6935b 0x26ee14682830a4d))) (q (q (w 0x7fc475c8eb0e39 0x24fe49f86da937b 0x1f8a4dfc4f70e75 0x1bc38e49c1821a) (w 0x45427c87309387 0xe5e1cb8318938b 0x8124dec1931379 0x87c33f49c783b6)) (q (w 0x10ac02c49c9844a 0x272e0c6827680b3 0x202a4e6c2a90cfd 0xccc25049cf899e) (w 0x274e067851693a3 0x22da4eac0b301bd 0xad443d48b78052 0x13ca15ac13f0a86))))))) (q (q (q (q (q (q (w 0xc62279c2af08ce 0xda624f883106d2 0x274a418c15f05f5 0x261432a487b8192) (w 0xda61d9836893a7 0x11ea4ebc7d103f9 0x18b20fac1eb03ea 0x122624f84a10912)) (q (w 0x19fa316c3851249 0x80a492c2370462 0x82c2f74945928a 0x7d602a81f48bdf) (w 0x27663c284f70f25 0x1d2a4edc28905dd 0x1d3a3a5c4f709f2 0x116c11e49dd89ea))) (q (q (w 0x1e4c205875088b7 0x27860e6836493bf 0x42a3e0c7c1084d 0x1e9a29cc51d0a72) (w 0x1f4410049e380de 0x1cba4f2c1430fa3 0x13e43a849e780de 0x27ae27e878693d3)) (q (w 0x16a24f6c4f50479 0x27c1c9810b0a76 0xc1418483c48a77 0x59c04e845a8b53) (w 0xb5e2a682d688b7 0x1e0a2a6c4f913b9 0x217a4eec4f709ea 0x13e436049ef863e)))) (q (q (q (w 0x25c60ec897093e3 0xc741e7837b1125 0x150c3f489ca863b 0x27ce1e884229397) (w 0x15343a984ff0f21 0x27d627a86688a9b 0x13dc36949f78cca 0x27ee4f5879093f3)) (q (w 0x192a4b9c1cd12e5 0x25e4334435986b2 0x215c0f3860c92f3 0x2614063860683cf) (w 0x13d431148578776 0x27fe037814293fb 0x27f431340c38186 0x25f6006897c9403))) (q (q (w 0x46e007800d0235 0x8c611882370871 0x240212ac25508b5 0x11d43d849018ede) (w 0x1e5c48f47b180b6 0x1f9c3e7479786fe 0x25f41654a03923e 0x10442c74a058872)) (q (w 0x1e7c3ec4a07882a 0x27a43c9479f8402 0x282627d872e93d3 0x1c22505c79b1121) (w 0x72a506c6d509f6 0x13ec3a948fd91fa 0x284627d8792941f 0x1a0a3f9c7f3132d))))) (q (q (q (q (w 0x1fcc1794a1383aa 0x14343d64a1582a6 0x4444e04a178a26 0x286601c80869383) (w 0x19ea50dc4f70e4d 0x4233dc119022e 0x14e2008c7ef09ee 0x13d43c44a1d808e)) (q (w 0x16d427a87ee943f 0x27764ee89fa9443 0x27ee3c684fb0dd1 0x1baa511ca090db1) (w 0x141c5074a2589ea 0x289e27c8792941f 0x1992420c84104ed 0x200404d4a2989fe))) (q (q (w 0x64c2454a2b9036 0x1e3427b87808917 0x1d4c28187868f03 0xf4427845038e96) (w 0x90c163474b8512 0xb8416f8906945b 0x28c61b18134945f 0x1cb2519c2df0cfd)) (q (w 0x170a51ac6bd0512 0x170e0068009001e 0x1c2251bc0690a45 0x9da51cc70109ee) (w 0x13d43844a3b8476 0x18ca51fc705147b 0x13ec36a4a41829a 0x29160f5897c9487)))) (q (q (q (w 0x1cea523c14d0c61 0x27aa524c73f09fa 0x40c0a049eb89ea 0x1b9e27d86e69497) (w 0x293628284f70ddd 0x1872527c93d0cd1 0x141436f4a5189ee 0xb6c3f54a538eb2)) (q (w 0x16c60b085b08fd7 0x295636c806f0c99 0x199252bc06f0cd1 0x283c3f64a598a02) (w 0x19d427d86948fdb 0x140427d87908ceb 0x283c51286ee941f 0x25c06788fc944b))) (q (q (w 0x16e433448fd8096 0x296e1a581788b73 0x1baa499c93305fd 0x1842375c4ff0a0e) (w 0x1d3a52ec15302a2 0x1b7637586dd0a02 0x1bae0a981590c0d 0x18260a8822d0c11)) (q (w 0x297e0a8814d0c09 0x297c30381550c51 0x298618f877894bf 0x298e31383df0f25) (w 0x299631380c30cd1 0x299e31383d30e85 0x2462534c4f51201 0x1cba535c23302be)))))) (q (q (q (q (q (w 0x1782532c74314ca 0x8b417d45e1853a 0x2402537c15f14db 0x29343734a7185c6) (w 0x209426f89428dcf 0x29ce0a8872f00de 0x209253ac15f0d0d 0x1dec53bc06f063e)) (q (w 0x29cc26f84f50e56 0x29ce26d83d302a2 0xffc20184bb0bed 0x293437387868977) (w 0x29be1728a6e949b 0x176253cc4670389 0x29a434a45d982be 0x1aa617286a894d3))) (q (q (w 0x1e32508ca110dd9 0x282452a4a1f943e 0x13d43974a0980de 0x29f626d8a2494f7) (w 0x1f0253fc2cd026d 0x1a523e0c06f06fe 0xb744184a8189ea 0x2a0e27a87429063)) (q (w 0x29cc13684e1109e 0x2a160ee847c94e7 0x2586006800912c1 0x25ea543c15f026d) (w 0x13ec313497b94e6 0x1aa417d4a738c1e 0x136c4fe46a982ba 0x25aa4bdc97b0c4e)))) (q (q (q (w 0x15344ee87f1073e 0x2a260b088ae93fb 0x16c23eec7dd03f9 0x170a545c97b053e) (w 0x7544bb45c38c7a 0xb644b4430f861e 0x2a2c4ee830f14d2 0x21844bd829f14fa)) (q (w 0x25ec45084df09b6 0xb740ae82fa861f 0x25ee16d8a6c92d3 0x215a410c2e51041) (w 0x29c4ac485784da 0x18263048a5c92b3 0x20ba4fec00b13f9 0x61c244482f9282))) (q (q (w 0x27f64fe8a248913 0x23721b4c94106d1 0x18e43de4a6d80aa 0x25f231cc7290e4a) (w 0x2c53641f183e2 0x136c18789a094db 0x25b64b6865e9343 0x9ea4abc9570dc9)) (q (w 0x190a0d3c261034e 0x2532130c6690292 0x2402545c2db05b2 0xb22546c2db05b2) (w 0xbea547c2dd022a 0x8cc17d4a9185c6 0x2a562d4870c9527 0xda54bc1f71291))))) (q (q (q (q (w 0x6643ba4a998442 0x1b6c1e886de9537 0xbe44a88a248db7 0x27744d08037125e) (w 0xb6c0ec8948925f 0x21844ee8a25153b 0x24bc4d0803709be 0x255454d89dc953f)) (q (w 0x2a7c4d080371282 0x20ba17bc92f05ee 0xbdc51243138626 0xbfc14c8a6885ef) (w 0x277214cc21b0442 0xa664308299153a 0xc0c16d829d14d1 0xa6614c887d0602))) (q (q (w 0xda14ec3d11171 0x268417b84df0532 0x21f42fe4299944a 0x17862f080370452) (w 0xdc0fb81ed1289 0x17840c3822f0602 0x7de4d082f70532 0x8be3b083d10e85)) (q (w 0x20220fbc4db03ed 0x13d43c6429985ca 0x178627a879285ef 0x1d820a4c1490c75) (w 0x89c10145fd94c6 0x25341e889869013 0x2964326482f8cfe 0x1e3c28086ec9173)))) (q (q (q (w 0x1b6e36d86ec925f 0x25f24a2c2210605 0x1c44e3494d839a 0x271e0b689489343) (w 0x193a52cc37f11c9 0x18e2375ca5d0dd6 0x18e63d587e51272 0x1bca531c1d911b5)) (q (w 0x54c4fb49099212 0x2a760a9866293ef 0xbc42be86390b01 0x153408b82c7059a) (w 0x13844fe8a21048a 0xdc0fb8a3f042a 0x287c0fb8a3f13ee 0x277402b88da8c73))) (q (q (w 0x298a4fec86103ae 0x28842a689dd022e 0x18e631c886113fa 0x138442784f5045d) (w 0x9b631c83d104da 0x154e287850d0aa5 0x136c51284db04d9 0x71c166885084db)) (q (w 0x5b231cc2cb058e 0x27f616482c7048a 0x16b23d0c7a105e1 0x100c1ff8389080a) (w 0x28fe520864e8b5b 0x4ca0edc1db136d 0x91416549b782b6 0x5b41654a4183b2))))))))) (q (q (q (q (q (q (q (q (w 0x54c3144a6382de 0x194a0abca3f02ae 0x197a314c6f302a6 0x15e251fc6ff02a6) (w 0x1e122bcc67902a6 0x1e3c46e84fd0696 0x289c3a8800b09b6 0x1a9c33544fd9422)) (q (w 0xc7c48f83450a4a 0x206c3f2872d00d2 0xbc40ca857b0b02 0x85431c87a108de) (w 0x1c6434786b303be 0x171404887410efa 0x65616581c707da 0x7b40ca8a4113b1))) (q (q (w 0x27f412282cd0596 0x1c1c27e89e90b8a 0x656136878b03ee 0x1cb448f881d0689) (w 0xff420184050682 0x27a40ca892f073a 0x1e2c3a084fd0b8a 0x656270826d0efa)) (q (w 0x171227ec26d13d1 0x9b427e81170232 0x6561368a11032a 0x65427ec1530ccd) (w 0x6560fb826d0e0e 0x163a136c31f0e55 0x1c443246398812 0x69e41f81a68cd7)))) (q (q (q (w 0x29040ec816f0595 0x9b6136877a82df 0x66611281990405 0x1532323c4870c8d) (w 0x2c46e468f89b6 0x16e4fe82c900b6 0x1a4445a81bf04f5 0x11d453481830632)) (q (w 0xe6416581a703da 0x27f453182450152 0x28941fe83ff0fe2 0x2a643089dd090a) (w 0x242427a83a90c45 0x2ec06b83c314ca 0x69c09782e88d23 0x91416581ed0162))) (q (q (w 0x1a444d48a648163 0x17042db85491002 0x35c49580d70846 0x138453182cd0162) (w 0x28944ee896b13fa 0x1a3c0548405006e 0x9b2058c1f7032a 0x1ed41df894309ea)) (q (w 0xe2427089b507a2 0x65405484050162 0x76c0b740a98d1e 0x1a3c51289dd0152) (w 0xf419f40a990c2 0x136c054403d88d2 0x250c27d89568153 0x1c2420b86328163))))) (q (q (q (q (w 0x153408b8a2081af 0x277443080a900ae 0x13fc38240a9944a 0x69e3d185c0832b) (w 0x2a2122ca091251 0x65437b40a989b6 0x28a432b419582a6 0x136c0fb80a9032a)) (q (w 0x16c27a87de832b 0x27dc38284e10566 0x1404382405b82ae 0x2a40ca805b0daa) (w 0x54c45c426d83ee 0x2a40ca805b04da 0x15e202dc4db03ee 0x55c02d8113021e))) (q (q (w 0x16e05481f7032a 0x2a632e81530df9 0x81c10481bf1299 0x10f421f849a832b) (w 0xcd619a832484db 0x10f63e782150ac1 0x124a2b0c39b10dd 0x215c4e94493842a)) (q (w 0x5c40bd89c68af3 0x3e413380b882f7 0x262c35c40b981e6 0x1a4632788fb0dfe) (w 0x1c02314c6290e41 0x1bda353c75902a6 0x198232bc65702a6 0x195c3a246a78d4e)))) (q (q (q (w 0xa340c882748caf 0x54406089908323 0x1d1615489448d67 0x1be431d814b0cb1) (w 0xdfc331414b82ae 0x161c32f41578ca6 0x18ee0f382f28b0f 0x10e23d0c2331231)) (q (w 0xb241638243039a 0x17402f81de8f47 0x44408681708f6b 0x1fc6154896882e3) (w 0x23a40ec1d702d9 0xb34463412b8256 0x14c242bc2ef0416 0x1b32298c79f0476))) (q (q (w 0x4ca45ac7790326 0x1fe44ff48b981ce 0x215e42b82f28ff3 0x1b0a27ec4fd0ebd) (w 0x6fc48041238246 0x2466102803691bb 0x15e64c285790c95 0x2092497c1931081)) (q (w 0x1ff41e2494580de 0x6a601481a8929b 0x8124abc193133d 0x1ce245bc203116e) (w 0x25a632a86bf1316 0x1e4208dc11b1409 0xf742c74985882e 0x1bc39543d987b2)))))) (q (q (q (q (q (w 0x10924c5c66507bb 0x1e224d4c3770812 0x4544b749c78456 0x7ae0f588dc92df) (w 0x50a46ec1530cc9 0x24c42149d393ae 0x6bc42243ad875a 0x7f404b8047003e)) (q (w 0x14bc0a1814103fe 0x14920d7c2570a92 0x7f404b801f008e 0x1ecc4ff814103fe) (w 0xbc200fc06f0a7e 0x11e2c182f3035e 0x2f40708093027d 0x2dc31680888127))) (q (q (w 0x13443bd40bd81ca 0x4a44398900835f 0x240212bc2e505c6 0x2d40438a6f0466) (w 0x1b72421c0e501ce 0x2402088c1110226 0x8cc07d81138546 0x21c09d8363045a)) (q (w 0x1b763b788430112 0x9aa422c3ed0a99 0x1d3c08a824d076a 0xa8c15380fb108a) (w 0x17c12b82331202 0xed6320812500c2 0xbec089c2a90225 0x95c36e805f076a)))) (q (q (q (w 0x16d401380db0046 0x188c38280a50222 0x20c451240238c82 0x95e02f81118226) (w 0x11bc395806f02e9 0x29c12688d70f6a 0x1cfc3c8837904d6 0x2a1c1e483b307c2)) (q (w 0xb8c153882b061e 0x1ac43c48901016a 0x89c11c82330102 0x18408982570416) (w 0x1904332876f00be 0x24041198a1882eb 0x210c09982e505c6 0x3ea0bac64102ea))) (q (q (w 0x1eda126c13506c6 0x1e41198901016a 0x22e453741118222 0x5d4088805f05ca) (w 0x53431186410046 0x1c140a3866502a2 0xb1c512402391ba 0x4cc14f80b30496)) (q (w 0x61402f82e514de 0x8cc3f88a248223 0x5d608880b51202 0x3c4099803914e1) (w 0x5d6088811302ea 0x4b412bca931201 0x2402135c113016a 0x3c401c80811522))))) (q (q (q (q (w 0x444089817504d6 0x51c332814d0c82 0x44601188dd0e0a 0x49417d808101e1) (w 0x106c2a641258252 0xec48082e30276 0x44c3b780f10072 0x49c05a825682eb)) (q (w 0x1764089812502ea 0x5d64898900824b 0x51c0a681250c81 0x44401188dd0e0a) (w 0x54433240238cca 0x4ea011c0230c46 0x3b404741118106 0x1d72076c061026a))) (q (q (w 0x15240a140238046 0xfcc1ff874e824b 0x11ec0e387dd01fa 0xd0401184710f06) (w 0xaf42a7413588fe 0x7f40a0847307e6 0x176c2978549003e 0x1c5c09a84950bca)) (q (w 0x4d61b780230d16 0x96a12bc37f0715 0x205a12dc58f065a 0x1fa44cb426b8a12) (w 0x7d4104429f8a86 0x75c13c895f0406 0x82602d870683eb 0x235213cc94d0289)))) (q (q (q (w 0x1a0a172c00d0012 0x133443c430f84ca 0x14ac1b7432d897a 0x3e401689d486f3) (w 0xe426981c501f6 0x119c26a8237055e 0xe2e2028424846f 0xed6060814f0fe9)) (q (w 0x1bca1f9c02b0f95 0x242c1814471946a 0x11ce0ec8229118e 0x26e223dc4db139d) (w 0x1cca266c7e31382 0x18dc154861702aa 0x185c476873282ab 0x51c16c82ff0546))) (q (q (w 0xb740aa4509927e 0x19fc11983010606 0x51c49f87eb0a12 0x271449f41559356) (w 0x14ae15488bc8a13 0x153e39e8925011d 0x28ca284c5090e85 0x1ec51842e185c2)) (q (w 0x147c2b389ec80f7 0xbbc12981e505ae 0x37c29f80910af6 0x9c0a1888f0f4e) (w 0x3ec079827d0176 0x1afc0aa867d0e6a 0x1bd40d6811d0566 0x19432a893f0a56))))))) (q (q (q (q (q (q (w 0x5041f887308123 0x1f54202853f12ca 0x18b439e82151406 0x1c74350874106ea) (w 0x9f415781bf011e 0x3e402e807100aa 0x55439b80df02f2 0x195449f852b0dea)) (q (w 0x24405980b700ca 0x1b760ad87330072 0x1d3e047833f1175 0x50406483f11439) (w 0x280c0fe853f13fe 0x1cf410a87d50f66 0x1d043a783750c5a 0x9f415781bf0386))) (q (q (w 0xac350871d01f2 0x1b740098073004e 0x1c3433e8091016e 0xacc35f81550e6e) (w 0xe4399815b023a 0x195449f852b0dea 0x7c2c7409180ca 0xbcc277857b0756)) (q (w 0x3b41f387411016 0xddc202873d124a 0x108c1ba837b06fe 0x11c2e085f5084e) (w 0x1cdc386867d0e6a 0x604399815b02aa 0x142449f852b0dea 0x2dc1f5401f8792)))) (q (q (q (w 0x3260e1833b01e2 0x714077807b0941 0x3b601c815b0192 0x1cf407682af14f1) (w 0x1c7400f820b042a 0x1cc01380290d42 0x14ac37a80390e6e 0x3b60328509127e)) (q (w 0x3be0308385011d 0x56c03d80b70c59 0x2ec09285f483fb 0x128422980c909e2) (w 0xf9c3a0880b03fa 0x56c0aa873701de 0x142449f852b0072 0x195404883c900ca))) (q (q (w 0x23140ec8a488193 0x154c3a1412589ae 0x1ce409286a1042a 0x55427784f108aa) (w 0xb342028136824b 0x160c3f282ef0846 0x202c09285f50be6 0x5e41f380b30e82)) (q (w 0x55439b804d00c2 0x14ac37a873302b6 0x3b41e48509127e 0x32439e86550122) (w 0x1c44ce86a0824b 0x170416681790b06 0x1ec3dd81390166 0x494047837506c6))))) (q (q (q (q (w 0x55439b80c90e7a 0x1bd401c873302b6 0xf24284893f0a56 0x1ee32a809101da) (w 0x88c350801f0e39 0x194048807b0416 0x269c213401f8caa 0x11a03dc73302aa)) (q (w 0x1cd403d85c11386 0x1bd40aa870d0cfa 0x82c32a893f0a56 0x243203dc2230d42) (w 0x1f3c166880b099e 0x1bd449f8155133a 0x9f407d80b30123 0x32637a81550f9e))) (q (q (w 0x66c01980e70389 0xc640bc83390666 0x116a076c0b70166 0x10400d825d0952) (w 0x50c3dc827304ea 0x2ec17787410f7e 0x3ec079827d055e 0x1c34064803701da)) (q (w 0xacc35f81550e6e 0x15d42a485830302 0x1bd41ba87bb0b82 0xbba064c93f0a56) (w 0xc6440580b714fe 0x3241b1833707ce 0x1843dd85c10b06 0x234043837500ba)))) (q (q (q (w 0x56c0aa873700f6 0x14ac37a80390e66 0x7c32a8509127e 0x4dc405885480f7) (w 0x55439b836307ce 0x65401b40c98dea 0x3cc0dc80bb13fe 0x160c2a480c901f6)) (q (w 0x1eec05b871d0b82 0x3bc04683750c5a 0x1cdc03d873d124a 0x604399815b02aa) (w 0x24fc29586f50072 0x1ee00f86550a12 0x6c02082530d5d 0x15d40a1827304ea))) (q (q (w 0x10941be85c10a92 0xb340f28137080a 0x18e2064c2f305de 0x10404e85390a4a) (w 0x9cc13a84250036 0x15b43f28143027e 0x3242bd85810a7e 0x2341ed83d706ea)) (q (w 0xabc0df80bb0e82 0x1cd407d80f304fa 0x1afc0aa870d0cfa 0x1ccc0ad811d0566) (w 0x14ac37a8039035a 0x7c32a8509127e 0xca076c07b0792 0x1840bc83190666)))))) (q (q (q (q (q (w 0x6fc0dc808700ba 0x2dc01c815b01ce 0x18444140338166 0x27fa073c087038a) (w 0x24438e857b0a7e 0xb407382230d42 0xcc07c80bb01be 0x55439b862d0e7a)) (q (w 0x24fc295818102b6 0x7c32a85090072 0x2cc05b807b0792 0xbc19f403381da) (w 0x18407c81790632 0x2240df81c100ba 0x2dc0598033011a 0x7c03d83c901da))) (q (q (w 0x7e01c815b0e6e 0xb8439b87a31491 0x7c1708867127e 0x280a017c509127e) (w 0x74c164403384fa 0x17c09980b30fc6 0x142449f801f05c2 0x69c046407b82b6)) (q (w 0x10141e483630846 0x4cc02e84cc8123 0x56c284867f016a 0x1ec49f801f05c2) (w 0xbcc10880c880bb 0x1ee21285c10b06 0x23410589e30e39 0xa8c37a807b06ea)))) (q (q (q (w 0x1c3433e873504fa 0x1a8432a86bf02aa 0x17c33f84050176 0x4cc09b805d006a) (w 0xb840ad802f0a12 0x1ee399893f003e 0x22f437a880b0121 0x19fc153807b1056)) (q (w 0x4dc099836b00be 0xb8439981550e6e 0x56c284893f003e 0x1c7203dc05d006a) (w 0x2f4202873d1322 0x2d433f805f0272 0x55439b80bb00f6 0x7c17086550e66))) (q (q (w 0xbc28486a1127e 0xcc37a407b82b6 0x8b407c873d0e3a 0x21c20283630c5a) (w 0x19fc02f81390112 0x55439b80b7016a 0x24437a403382b6 0x17c13e867f0546)) (q (w 0x4dc09980f101e6 0x17401a807b0066 0xb8439981550e6e 0x1424350893f003e) (w 0xb1a017c15b005e 0x9c4e080df014e 0xbc49f801f05c2 0x6cc28782d68067))))) (q (q (q (q (w 0xbcc17784f103ca 0x17042dd85830f56 0x1d0437a84230d56 0xa9c15183c904fa) (w 0x19fc07980f1049e 0x10141b5805f00ee 0x19f439a81370266 0x56c08e82b302aa)) (q (w 0x24fc00f82e10e66 0x153a019c033005e 0x1cf202ec37506fe 0x82c10a808f0c5a) (w 0x17421285c1008e 0xd403986a10e3a 0x1cdc386867d0e6a 0xb2202ec06502aa))) (q (q (w 0x1bd402e87e300a6 0x17c09c84050bb2 0x2dc05980b50cfe 0x195401785090066) (w 0x56c399801f05c2 0xb74164401f927e 0xce00f8616805f 0x231a02ec01f0c6d)) (q (w 0x1de0e682db0436 0x1ee16c82db0cfd 0x18da048c9b10e75 0xce16a82870066) (w 0x2f610281a90405 0xbfa064c0290355 0x23ac35040e780f6 0x39e11980e681db)))) (q (q (q (w 0x26cc13881730479 0x1f3c2bd87b30ada 0x39c1814125842a 0x15642b5812481cf) (w 0x40443d41258a46 0x19f432a89690282 0x147c35f81550e1a 0x14b400f863705a2)) (q (w 0xa1413f85630c2e 0x10f40ff8819050e 0x19f439a86f5042a 0x1afc0c9844302aa) (w 0x1acc38e41378d42 0x18dc30b8743082e 0x1ccc0af81610caa 0x1afc49f813701ce))) (q (q (w 0x26d2073c0ed0d42 0x39c076c73909ae 0x4de057824a81cf 0x27320b9c1610fd5) (w 0x15e43fc41958546 0x69e35f81550caa 0x39c0ca8173127d 0x1afc0c980ec82e7)) (q (w 0x69c38e41a98d42 0x9f435081730352 0x1a64276417381ce 0x15b42e785eb0892) (w 0x6409241ab8ae2 0x9c413a80430132 0x15b40d4843d03f6 0x15ec27a84f70f66)))))))) (q (q (q (q (q (q (q (w 0x5cc37a82150f9e 0x1a84073827d0e86 0x1afc0aa870d0cfa 0x148200cc93f0566) (w 0x17d42c182ef04a6 0x86410b843309da 0x112402c89208087 0x11543cc88330086)) (q (w 0x215c426857b0afe 0x9d404c809103b2 0x554159873904e2 0x215a021c7350cfa) (w 0x15ec048805983b2 0x11ec0aa80430ada 0x6435f873f09ae 0x10e54186f5127e))) (q (q (w 0x19439881050ca9 0x8144c086370a92 0x112440882dd0ba6 0x10ac22a8259058a) (w 0x1ce44a4884d096e 0xacc0aa84a309ae 0x1dc0ec81f9091e 0x24fc02180190122)) (q (w 0x25244b3886081cf 0x15dc03b81d900f6 0x10c04881d901ce 0x10e49f8019091e) (w 0x24fc00c81d91011 0x39e0488043031a 0x80c24784cb12ed 0x26c439d818d03b2)))) (q (q (q (w 0x41649f80190086 0x2484276850b0e85 0x26d426b873908aa 0x6340ec82030416) (w 0x15f43d587410086 0x202c02c857f1066 0x1bd44d8873b020a 0x24fc0aa801901ce)) (q (w 0x10e0d9854a8033 0x39e24e89af06c9 0x1bd440587af1121 0x1cf2082c4e502aa) (w 0xbca092c0190456 0x1afc0aa82f10066 0xf642e5862a8067 0x18dc00f8617050e))) (q (q (w 0x19f439a8413082e 0x17a20b9c6bf0e1a 0x1cf20d4c637022a 0x258a0d9c0190472) (w 0x6e60a08143019e 0x10ac24283970979 0x112439d87310476 0x1e6427b84f904e2)) (q (w 0xbbc0c9857b0ada 0x118c234880b0e72 0x1cdc35f815508ce 0x6439e8743136a) (w 0x15a20e0c6f508a6 0x26411e818b0b16 0x64c13882750892 0x128c27b883d03a7))))) (q (q (q (q (w 0x23da0f2c7990ada 0x93c215867f03da 0x1ce40c981d30892 0x15b422984a309ae) (w 0x15ec27b873b0f32 0x1d0c15981551122 0x11ec17086370dea 0x1cf44da86bf0382)) (q (w 0x706166893f0032 0x1d0414785b10c2d 0x6439e81c308ce 0x13140e941fd8d7e) (w 0x1eac3f4887509da 0x1ccc49588f4842f 0x85c2dd815502c2 0x128c15986bf03fa))) (q (q (w 0x1d042298743136a 0x24fc0e1830308ce 0x1cf42318739046a 0x18dc27b81fd8032) (w 0x1d0c0e0807b05ba 0x7644df41c1927e 0x1cf411580bc855f 0x26c439d81d90032)) (q (w 0x135c49f81c1006e 0x6f410142d1936a 0x1cec0ec82d1044a 0x24fc0e080371362) (w 0x18da0e0c0190e7a 0x1d0403d82e1020a 0x24fc39c846108c6 0x114c3a180190e7a)))) (q (q (q (w 0x15f203dc1c1097e 0x1bd440582ef042e 0x128c15986bf02aa 0x1d0449f8743136a) (w 0xb740fe863685a3 0x10bc18a846d05a2 0x9a41668453127e 0x7f603d84430382)) (q (w 0x7cc41b835d0911 0x1194264867f0632 0x1cdc39d81fd08ce 0x9a44da80190e7a) (w 0x2420fec9b10382 0xdc4e488b703b2 0x24fc00c873d03fa 0x1ec22181c104d2))) (q (q (w 0x1eac49584f080f7 0x20fc07e813f0a86 0x19540b085790562 0x55418082fd04fa) (w 0x1d0403d8453127e 0x13140f2857a8123 0x1afc0aa81051122 0x24fc3a189b50566)) (q (w 0x17602e86f508a6 0x9cc020809d0215 0x15242ba813f0286 0x13e428784ed0bea) (w 0x18ec448881f0a6e 0x116a082c2ef0fc2 0x13b4020801b098a 0x4fc0a1827304ea)))))) (q (q (q (q (q (w 0x15f429f856d0f56 0x1cd42bc81050af6 0x1afc0aa870d0cfa 0x1d0c4da84a30566) (w 0x1bd43a08453127e 0x1d0402e86551016 0xabc463405d9016 0x1d0c048805d006e)) (q (w 0x74a048c07b127e 0xb3c28781ab0be2 0x1a840c982d105a6 0x202c27b873b12a2) (w 0x70c39c82fd0dea 0x1d0404881ad08c6 0xacc35f867d0e6a 0x1cf43a189b50946))) (q (q (w 0x1ec229893f0032 0x41626789b48123 0x2464da84cf0121 0x6439e823900b9) (w 0xb1202ec1050122 0xdc4e48243055e 0x26d403d809100ba 0x24fc00c873d0e86)) (q (w 0x1ecc4de80ec80bb 0x1d0c35f80330af6 0x1bd409286a10416 0x1f6442640338366) (w 0x64c0ff855f0fd2 0x1afc4da84a311d6 0x5cc212407b8476 0x5542bd85b70f76)))) (q (q (q (w 0x23f41b740918e86 0x206c0a081430402 0x13dc048853f0f66 0x12841ba86550e66) (w 0x834108871d11d6 0x554386867d00f6 0x6439e893f0566 0x64c019805d0e86)) (q (w 0x16c42bc407b8d7e 0x9c413b827d0123 0x3b600c873d0d7e 0x109420284170351) (w 0x1284399837502aa 0x15cc3f284f90e62 0x6439e874301da 0x1bd4019805d127e))) (q (q (w 0x1afc0c9823b00f6 0x185c14381a680f7 0x1bd400fc01f0e3a 0x105c31b81150c06) (w 0x1cc42508375084a 0x1d0c0aa85c109f2 0x17449f80190e7a 0x41635f81930066)) (q (w 0x1afc0c9801f0d7d 0x18dc23d8890803f 0x26d40aa86f5003e 0x7e08285830e86) (w 0x55413789ff0ca9 0x64048873c8217 0x6540b085d48123 0x42c13a8091034e))))) (q (q (q (q (w 0x6439e80ed0e3a 0x7c49f86bf0326 0x1ccc08285490aea 0x135c39c401f80f6) (w 0x39a00fc9b5003e 0x434174407b93c2 0x1f5c3f184730596 0x2f40cd807d0302)) (q (w 0x128439b84d71342 0x80c24e848712a2 0x17403d81d9040a 0x6439e8033136a) (w 0x6649f801f0d42 0xc0417f81bf1489 0xce3ce82ee803f 0x17637682890da9))) (q (q (w 0xff203dca5d0df1 0x12cc25882c7085a 0x8540fd4091899e 0x3b611288c481cf) (w 0x1702082c2a71201 0x1bc10a891f008e 0x11c2d181348217 0x1db438b868b00de)) (q (w 0x6dc3e5410d8046 0x1f62092c1d9040a 0x109209ac2891112 0x204c44a41738fca) (w 0x3d419e8876832b 0x21408841a781e2 0x34c4a686ac810b 0xffc42984028223)))) (q (q (q (w 0x6ae472872e8353 0x10e20d6c36306d1 0x66410181b3843e 0x5444a241b7847e) (w 0x54430f41bf863e 0x1ea0e0c65f0eae 0x1bac30d8659029e 0x1e3410a870880f7)) (q (w 0x27fc41189928387 0x2a6054875483a7 0x1dfa0f2c1d908f1 0xf0a0fdc6e509f6) (w 0x7da0fec3d3018e 0x286c39741f789aa 0x9be160898084d3 0x1ef2153c1190b69))) (q (q (w 0x45c15342af87a2 0x11e0378046854f 0x36c0cf82a104f5 0x1ef422a84a4833f) (w 0xac626d89dc8543 0xbea0f8c43f03e1 0x2942160c2330552 0xb3e0fc88150442)) (q (w 0x13dc31f814d0eb1 0x454168c979149e 0xb4e5268503058e 0x293416982dd05a1) (w 0xb4e0a9876085a3 0xb5e168870912f2 0xb4416b84f70d4d 0xb5e0ea88f685a3))))))) (q (q (q (q (q (q (w 0x652160c1610581 0x25040d6419585ba 0x10e21a8042835b 0x8da01ec3150079) (w 0x54c085423782b6 0xb860ec82048217 0x29b202dc4e500b5 0xe1c01e433d8232)) (q (w 0xd7626c8018807b 0xb4415889dd1182 0xda647a875886cb 0x8ba1b5c4cf13b9) (w 0xe163c9837d8776 0x65c22e87c10641 0xe4c0508277088a 0x15542eb85a50b0a))) (q (q (w 0x281c2c68311102e 0xca42118415074a 0x13ac27781b50ec2 0x1ffc1c4832d097e) (w 0x128c3c983850782 0x4c1f682d113ba 0x14fc2db87e90f56 0xd942a187fb152a)) (q (w 0x3f408c81170022 0x45432183bb01a6 0x133c3b98503149a 0xf443ac419793ba) (w 0xaa415180088623 0xc4618887848653 0x13dc31f836b06d2 0xd9429f85b7032e)))) (q (q (q (w 0x140c08a80fd05a2 0x27e43654197949a 0x100418b889886cb 0xb1c165842d11a6) (w 0xb3411787ac870b 0xa2416384bf0f26 0x277419683850e12 0xd942818a4d05a2)) (q (w 0x23a2196c7930562 0x9521c2c3bb045e 0x265c2de84ef0036 0x75c35a401b8082) (w 0x2934009806b0022 0x14942f3825a84ab 0x3fc20882550a46 0x1c2430182cb0c86))) (q (q (w 0x109c1ab801b0512 0x1041be87610846 0x16dc2f588c10d5a 0x16cc40085490aea) (w 0xcb41c4839d070a 0xb444ee84a30f26 0xeec52682b30a06 0x1c6c1588365032e)) (q (w 0x277426787730d26 0x64c26b87768037 0x71c393806f13ca 0x293416889dd0596) (w 0xac41b280d3032e 0xda207fc01b09ee 0xc4212ac53f0b6e 0x230212ac25509a2))))) (q (q (q (q (w 0x21ac2bd845b0a7e 0x1e1431f82891122 0x128c12784cf05be 0x1c4c06982b313ba) (w 0x277212dc2cd09ee 0x24425e431189ae 0x1cc11189a48123 0x2774048839d0022)) (q (w 0x293416581d70a06 0x23041448a0a865b 0x133c31f81010f0a 0xcb430e82df04b6) (w 0x2441ce80110026 0x2774380831106a2 0x6c27b850305a2 0xb2c0eb82c703da))) (q (q (w 0x29341588365032e 0x216212dc0ff006e 0x2441ce8011059e 0x75c28189dd06a2) (w 0x6c27b876712fa 0xb2c16381ed05b2 0x29341588365032e 0x24612d80ff006e)) (q (w 0x81c03282550285 0x25f41678091033a 0x96c30182d90c7e 0xdc16382cb03da) (w 0x6c27b876701fe 0x2934168819701a6 0x27741ae82b106ca 0x120200dc9790562)))) (q (q (q (w 0x1aaa048c0950b1a 0x177c325409587a2 0x65e3f389f281ff 0x676327865905de) (w 0x23920f6c0d312e9 0x74a12ac31f0a52 0x52430d41d3863e 0x25dc102414994be)) (q (w 0x3d60b080f4840b 0x2f212dc15d0531 0x1e5c37941d183a2 0xb7e128845a85a3) (w 0x1c1a188c4f90d29 0x3fc333432d89fa 0x17602e86b681ff 0x1b3438182890f15))) (q (q (w 0xd7606087f886a3 0xda6331806f0e51 0x1d240c988ef1071 0x6ce11281b286fb) (w 0x100a1c2c31f077d 0x11f21c3c3ff073e 0x20a20f8c47703e2 0xf121b8c3710b9a)) (q (w 0x10921cbc2770fee 0x2984394439f8b6e 0x1b24069865e87b7 0x10062678a2487e3) (w 0x10563b984fb0dc1 0x19d2216c37f0dd1 0x10be0c48183030e 0x190a219c989132d)))))) (q (q (q (q (q (w 0x165221ec63109f6 0xd561b68355060e 0xefc47487c707e1 0xfc61df896d0782) (w 0xdfc39289210e59 0xdec207443f892a 0x482207c423084e 0x88c48341218656)) (q (w 0x26043ca432b843a 0x13d43e986651236 0x7e4334892712f2 0x111649482b30656) (w 0x297a22ec0450581 0x118632c807b05ba 0x15320c0c1810889 0xcac08a82c50486))) (q (q (w 0x25e43e9895110ce 0x1184195c2b303f2 0x118652f8658888b 0xb6c4834445888a) (w 0x89c22e830105b2 0x11160a384450296 0x6042228a2f0655 0xcae0e3847c8303)) (q (w 0x115447287c9092d 0x3e413380f2888b 0x199c4b6858681e7 0x90c00f42678cc6) (w 0x6a22ec2c70592 0xeb2231c9dd0486 0x10c423e432f865e 0x155c00081ca875b)))) (q (q (q (w 0x182a232c51f0a42 0x136437a44698416 0x27cc267870688db 0x1ae223dc3fb080a) (w 0xe24243c11109b6 0xdc4ca834108f6 0x14fc2cf85b700e6 0x193c03281410a8a)) (q (w 0x242437986ff0dea 0x11ee26b88e109b2 0x16dc0a183bd0845 0xdcc2d1881b0a92) (w 0x100c1fe8341080a 0x3f424383bd8712 0x1bd4327806508f6 0x238426c89090de6))) (q (q (w 0xb7a23dc6f909ae 0x5144cb83970092 0x100c06981930712 0x1b5426d81150d72) (w 0x167c1b984fb0682 0x16cc2d785490aea 0x4c37884a300ca 0x10ca1cbc4d90dea)) (q (w 0x107c07c88e504fa 0x34c0c983c30792 0x1c241cb84db0d72 0x1cc3798909006e) (w 0x51c37c814b00f6 0x238426c86f508f6 0x8426b86ff0c9e 0x19e2010c065004e))))) (q (q (q (w 0x962087c051021e 0x1d452183978fae 0x15403ac7090042 0x107e010810f0806) (w 0x64c1ba846903fd 0x14bc2cf803711ca 0x16cc2d780710076 0x34c08883c500f6)) (q (w 0x1002026c04d00ca 0x13435c82091156 0x193c01086f31212 0x1a9437c84430776) (w 0xe241ce867900aa 0x8437e810f083e 0x167c1a988e4809b 0x292c2df8545068e))) (w 0x14942cc814b0206 0x40c13c80cb01a2 0x193c1f686770de2 0x718c66)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,128652659474566),(12,14362787926),(13,1917106),(15,8412584595705812050080),(16,1094480272164970560),(17,16241279009),(23,869297543829495962),(24,109413622153383),(25,19647258430245742634549270),(27,1425454),(30,8892303533211192443049),(33,277330306866150144393750085666),(34,106115557187614),(35,71946493708433412669367604883407241247),(38,4929207431701592922517399925350464),(43,129207784136843),(44,96722736381154319414001696),(45,1035928528602734689),(46,9150449853955188408377),(56,20006444744859603951647890442071941340322997583882),(58,73450914376079166300831808),(59,106115422871725),(61,12886147105),(66,8117508748120295710868),(72,289708195437664667597495754773),(73,708186330525489717430808944659),(74,36574286124867380379582496),(77,3813882065134531181969828853543102339344777250),(84,15369502753),(86,120960977551507),(88,126456320155719),(92,534854175943384603354314457224),(94,8486322025807343861928),(97,86441406191725022686732313),(100,1035927981531652239),(107,864776896872423488),(115,11142342363015744405542),(118,1085494515534741673),(119,8892253978219376779400),(121,7969808679346279465096),(122,7969862735735947444372),(127,1116998272918429726),(130,41377130217061116285878842228112162930),(133,18777373921610477701906416211834716191),(134,329429887464653593155921912945421123444767),(136,26297162157928485549760526),(137,8929093428119875035250),(141,68916815340722098231640220),(144,25942769225122153660669548427196984680334556897306),(145,100059920646177),(146,1058448728514699406),(149,66800826230520022209495176),(154,36572404367797585294180384),(155,1089987120515678387),(158,1967611635298214628990811881299983),(164,85772107784223),(165,12886179873),(170,14362001441),(171,131947905556510),(181,91819019944070),(182,94018043199622),(183,71031291808897980798419078),(184,1022419930287661190),(185,1932097572630560800),(186,4908798740426169545816129722810482),(187,122105197422654854925770786),(188,92918531571846),(189,1080993112984207494),(190,99515601338502),(192,102816081518622),(197,194621209395299),(200,11437526317883373985814),(202,7121285480150742540412),(203,11843354684208932642848),(204,1085468127255675049),(206,475405548486222123813044486174),(207,824256599686324359),(211,564567458592767445992035500180),(212,986400482137440410),(213,12322983544222462377998),(214,132505983983792),(215,136905438937190),(217,8892357563211104788655),(219,596756014607177867081553363110),(220,8296213649545309759541139105619982),(223,255044967790932804961032200217),(224,126454038577185),(225,1080969472007086127),(229,10994736881380184383498),(232,71032878224385271357874344),(233,255041945144283810672975011862),(237,1058470171944280203),(239,1053937981860438154),(242,1062978719843836079),(243,1116992773347090489),(245,8929057396574412693618),(246,103366957998188231465033759),(248,1058470170803470504),(250,4766930814040091064588401508540555),(251,1581239),(253,15436562534),(254,12618009843414642122777),(258,8855495625549576224910),(267,573056277536748356194017755358364885770287),(279,117656066662489),(280,1085492866602918065),(283,9187564034976151478425),(286,11289920815357093109778),(290,12482633743),(291,1094477526070542490),(293,1089971177462849682),(294,37887237359087562859652910133361606792),(298,31435871731116696058249230),(299,34155733468823776454246414),(300,1058448728716075162),(301,869290946961055897),(304,85770228736025),(306,102816753819818),(307,108208011521560232057298974),(308,1917006),(309,20605346391834527115220600851666583610),(310,16175112400),(311,8080525187430506422427),(332,869290946961080477),(334,127243907148985244444270679),(335,10588822942266880737311),(336,931039112868091517959456620582),(339,8929210522808557289586),(343,113643491678320666228826199),(344,1917111),(346,151046518514938761147261861910),(352,106115489931417),(359,8633945520192078864556),(360,475403131077349805912721063968),(361,68174083268639),(363,1085496717980688557),(367,282270278373169389826809610246),(368,1058448728581857422),(370,8412526041763293757582),(374,1089975025887764626),(379,16107069552),(391,8929070911222122463402),(392,98967590600795),(393,74962293200719305290121384),(398,3579060206902842753046),(400,12027736546106405347334),(404,8412584594056007590023),(405,129207784521771),(406,136352327729185),(407,136128400686889749762659555718424179056646),(410,128108541304966),(414,8929210537654111821963),(417,8929066404872709161106),(418,100949475365906288218857546),(419,12175328519691929477130),(422,8670987648018593210506),(423,1053962723422060682),(424,9150666030035837517881),(426,55497419007054343473973257905663180870),(428,100059182391311),(430,195611453197918226425913270297),(431,120410617782426),(432,129207784546474),(433,125359158403281),(434,15704965174),(436,131948911910927),(437,2040042),(440,299615645461855750389538013198),(444,24181431311140196295327758),(446,1035947773276839975),(450,12618036865563303231567),(451,8929210537655118545042),(453,1585388571379499040),(455,13097638680886774136866),(456,8855495625551522644155),(457,12470512453668838203410),(459,73450914353572713774268550),(463,1855536378965262368),(468,4464548965583463874585),(470,129207046324394),(474,2398324453952576544793),(478,36390740115877699198442736758254985230),(492,123314123386405014953541657),(493,1080990361923018823),(494,1089933785140813839),(496,1026940026482163865),(497,3481903),(499,1121521666105114777),(500,1121502421899804825),(504,12618608874393092939858),(505,8670866033785418596487),(506,1058452027854921882),(507,120960977158219),(512,2039994),(518,119857237205085),(519,8276094665860160089353458796740640),(522,1523813),(525,1026942225773822109),(532,299616551934913576221182001177),(534,8855274878243026100282),(535,1876154),(536,1859799),(540,1026919683100868776),(542,12483526684),(543,111230326025496487961305136),(544,2454431560583041301546289728946210),(546,299615645461887276137289482254),(552,1121502422637977753),(555,29319845722928921377816598),(556,34156139261156903793066016),(557,282270278373146871828672757766),(558,73450656126184428645122202),(559,2434166482744992868098160277864488),(560,85772107784222),(561,15705006261),(562,18943649122958577466095747559420395554),(565,1117024664621465800),(566,133603548381248),(568,1116998272918601785),(569,72846451628422881728651424),(576,1819518576525467666),(577,2535581004225035443403865492676622),(578,1085496717980950733),(581,108202698242195238399959087),(582,131957301805228),(584,111229846392136172734906443),(585,13577312604388730609711),(605,73451099037210425460940954),(608,1089988765688963158),(611,8892393618398818992328),(633,9187577559522083152025),(641,1917146),(651,14351864145614343323654),(652,4464580488031405129753),(653,14499438098204019736582),(654,14647012050793696149510),(655,14315123789751604543522),(656,2312442300355490579888528234397714),(657,14942159955973048975366),(658,15089733908562725388294),(659,15089887040847405711394),(662,3514655),(663,3547439),(664,3378817448893738199450330722925631034622205966),(665,3449113),(666,3547417),(668,1825580289944514897476308764278790),(669,282277532887434866873424109578),(670,3416349),(671,3383583),(675,1116998272918749241),(676,3547423),(678,1982682),(680,3187043),(683,3186987),(685,12483739702),(686,10551974489564368805902),(688,990912328974688403),(690,2810191),(691,3186995),(694,3383607),(695,1400655222267117600),(698,3547447),(700,117659959230487),(705,3547457),(708,1080963972637270070),(710,14942313105852063088706),(712,3318099),(717,986403780672577675),(719,3481935),(720,3514703),(723,1035908187906162790),(724,188022327369750),(725,3579060207452397232153),(726,542278793642921171429886263318),(728,132504104665241),(730,1089951383434608754),(732,1892382),(734,11437373169657520209951),(735,23879015370781403396653070),(737,810742502202245148),(738,1116972981198831736),(739,2908499),(741,123617277192009961460531234),(742,2941263),(743,3481959),(746,1085473625619144864),(748,12953428125),(752,16643981427),(753,10551893420373029634070),(758,1896081971361808440),(759,132506721067057),(763,1080993118353596618),(764,12618009843415447429145),(765,792729753094414482),(766,136349643407449),(767,3416445),(768,931039717331005828323848421448),(769,869297544366366874),(772,54408192786748712834834463),(782,1053941280395296874),(788,12885540897),(790,132506453704913),(803,9150670557278186627245),(804,869294795721678902),(811,119859653066785),(821,132502896590987),(822,1508759207657734176),(824,819735405792378934),(826,102266662387880),(828,864771402066083904),(829,986391133134307406),(831,963869287847886934),(832,80273610948704),(833,8929070911221921120426),(835,132504104698016),(838,132506990485703),(839,1786039),(840,569510453225519528251844984854),(842,98967590600828),(845,10551785325185745502233),(847,16926990841650492131713038),(849,132506722107585),(851,128655746220065),(852,564558995374124356240726499467),(853,36574286124867380446691360),(854,10551929453568162258958),(877,1117010367815032890),(881,96768768458791),(883,15704998013),(911,1785934),(930,869290946692645017),(932,15436824678),(933,113643491624268673533354039),(934,16107913328),(946,1035926881885814886),(954,1058448728581857446),(960,16108044400),(970,1094477525197996179),(972,3383655),(973,2629919),(975,299601136580997818180438376462),(976,136902151053472),(977,73450656103665879947215002),(978,2941215),(979,19647110820264355939139598),(980,19647258394216945615552526),(981,3449209),(984,15906463915),(985,3383599),(993,3088695),(994,827043686533867342118183862342),(997,1058448728514674830),(998,11142297321521979711530),(1000,1292558934397468686),(1003,1094477525801844870),(1004,11437526296992653131814),(1005,8892375605098747134086),(1006,14508844018487257410519054),(1007,851266649557827642),(1008,11806479223652350337056),(1010,3514721),(1012,3449143),(1013,106115422855328),(1014,1786042),(1015,80273610948732),(1016,7121285482350571135129),(1017,11843201539279130247199),(1018,19647073926779507122053142),(1020,195611453197918226425913270294),(1021,3449175),(1022,2810143),(1024,3383639),(1025,1292563883072307222),(1026,1292563332980850710),(1027,963870386218524806),(1030,1117010367546597430),(1031,1504313881341321230),(1035,14315123807345938333762),(1036,19647258394225192422604814),(1037,3383631),(1038,842269349062525062),(1039,117269494144196338226946082),(1040,1085473624679514269),(1042,26599578080260235488075790),(1043,102816485294234),(1046,14508844000472858901004302),(1047,9150548929847785488473),(1048,869297544769175709),(1049,3481969),(1050,132506722107567),(1053,68916704763853643288092822),(1054,7651246166),(1055,102816753819802),(1056,16624574905800796888285198),(1059,13872496542762679066649),(1060,9150639008432972570679),(1061,16711041110),(1062,8053997654),(1063,7651115062),(1064,19647258394225192691040270),(1068,96768768680071),(1069,972895731106103367),(1070,13872496542762075086873),(1071,13208332681418425950255),(1072,16242229475),(1073,129207784038539),(1074,132502896590990),(1075,1058449279075868826),(1076,986406529451647123),(1077,19647258430258388293386262),(1078,68916704763853643288092819),(1079,990912328639144083),(1080,842269349196808334),(1082,3449191),(1085,117570471175457090184601610),(1086,106115020226720),(1087,1094478076094881962),(1088,74960522106096258303393944),(1090,29319698112943136232964110),(1091,12986944727638752886809),(1093,100059182276633),(1094,1292581477406097430),(1095,16926990841650492131688462),(1096,11806479192865420607517),(1097,29319698144468883111936022),(1099,869291496448458905),(1101,29319698112917294823981070),(1102,10551803340134145040406),(1103,68916704768357243251392650),(1104,12953395353),(1105,29319698112943136233275424),(1106,869298094323531929),(1107,13577312604388730871887),(1108,26599578080272879938953242),(1110,12987052816778052313120),(1111,106115221495968),(1112,106115020071065),(1113,7121294492848293650486),(1114,8855473083357954695207),(1115,8597218666330316988586),(1118,869297544769020057),(1119,6789122479188201341063),(1120,10551929453568162258970),(1121,3514711),(1122,1040428282691272873),(1124,869296444452053046),(1125,1085481872358973600),(1126,8929066404873044705419),(1127,864795044317855900),(1128,98416425255046),(1132,11031603344631304355874),(1133,8855495625550381531290),(1135,1035927976296177703),(1136,14631305280),(1137,1785952),(1138,12322888959833724805134),(1139,34155733468823776722681870),(1144,14631223350),(1145,1523808),(1146,12987070831177165439005),(1148,12322934001327489499150),(1149,105557411618831),(1151,1089968428347703360),(1152,1089970077414260850),(1153,8412584591307564245134),(1154,8412526042313250930856),(1155,98967590600734),(1156,1035945574924869696),(1159,53199082463666751589662856),(1160,869297544769216672),(1162,102816149790859),(1163,1058470170803527855),(1164,96768432914478),(1166,1085496717980590253),(1167,12987016787981905813536),(1169,26599578134329822517215302),(1171,1785886),(1172,1523742),(1173,136353804386393),(1174,1089954680358510679),(1175,31131869222130632009891854),(1176,96768768655499),(1177,7121271967153038532638),(1178,1121502422503882782),(1179,15503081502),(1180,12987016787981637378080),(1181,279803768576604378913216659487),(1182,85770228736031),(1183,14362820694),(1184,16175112368),(1185,126452159406151),(1187,1117019159747502185),(1189,9150675058121249792105),(1191,1085495065357590671),(1192,1058449279075877039),(1193,1058442681200779430),(1194,68915893012529460567990440),(1195,255039526407083772286255489046),(1196,103366643605651),(1197,8412701705241055862938),(1198,124806650757288),(1199,8412557571359201657000),(1200,1026919682631073959),(1203,8671010152272834715817),(1205,1058466323049701515),(1206,126449676247070),(1207,68916852234211894783967389),(1208,1058448728514674823),(1209,102816082665614),(1211,1080993118353236138),(1212,1916958),(1213,869297544769151136),(1214,1026919682631098536),(1215,98967590600782),(1216,8080516174183870578843),(1217,1035927975088218151),(1218,1089933788496764957),(1219,98967590600800),(1221,133048557756431),(1222,9150620988537844391975),(1223,1094476967924981783),(1225,12322780866295170981919),(1226,100949106358957323512569887),(1227,11437373169657520111647),(1228,1917024),(1229,6442835983),(1230,11806425149670160719904),(1231,23878056036510077672480790),(1233,942176),(1236,12986944727088460570656),(1238,122408351372412926619615298),(1241,747805852612901954708832616486),(1243,6936682921528952782988),(1245,123617129618052973334986786),(1251,1089968428347703408),(1253,1292624905967648790),(1256,1085495067035623600),(1257,14508844018487257410486286),(1260,16644915320),(1261,11806461178467179749408),(1262,1982698),(1263,1117012562409168989),(1266,14206428078128464511811598),(1267,68172875292687),(1268,16644784248),(1269,1917043),(1271,108202661326189092844003375),(1272,119858982264886),(1273,12987052816778924843040),(1274,942110),(1277,16107651184),(1279,10551893420373096783894),(1280,16241590296),(1283,123314123386407213708361757),(1286,12886425664),(1287,1982523),(1288,16644522104),(1289,73148682903179255057121453),(1290,240186664156269352916145717279),(1291,37783396393906147640672288),(1295,16242311280),(1297,1523790),(1298,1982650),(1301,562165413741641321675455296180960576946210),(1302,1094478076094881946),(1307,1002755310541277317199544049670),(1308,15705047104),(1309,1396214294466838550),(1310,12885844032),(1311,1035933474257379361),(1312,8670811988390866796691),(1315,6862891410292029530143),(1317,10551803340134145040398),(1318,1917114),(1319,10469998625),(1321,15704997984),(1322,102258474082319),(1323,68175022907407),(1324,100949475365906288218857486),(1325,8670956114573656211590),(1331,963853891463290969),(1333,136902151053469),(1337,12483493912),(1338,132504104698013),(1339,255042247670909137507758366745),(1341,942158),(1342,1523895),(1344,98967590600819),(1345,14362239062),(1346,1058470170803527819),(1348,106115221495961),(1349,9150454359204419666040),(1350,8929093430319905046642),(1351,986394433816969373),(1354,188030850195478),(1355,8855504637700055998634),(1356,106114751733806),(1357,8670811988390934077609),(1358,1080925489730166817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569988,get4 s2569988 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569988 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c35c814b0221 0x1bcc48480710daa 0x14c02a84030712 0x193c2378065007e) (w 0x1d402684430776 0x1be44f98706807f 0x16dc0568401080a 0x292c2df853f0682)) (q (w 0x1bcc484814b0daa 0x110c1dd864f00ca 0x19e408b86790c66 0x13401f80fd00a2) (w 0x135c37f40218042 0xdba010c46d0042 0xb64516403f8922 0x14e16c887e809b))) (q (q (w 0x118c4b088590fad 0x25cc103801b13ba 0x9ea038c91505c2 0x13e431340758536) (w 0x233c43340ad8c32 0x13d4321410f84b2 0x160c28782ee840f 0x2a5c23c42098b82)) (q (w 0x814029886084f3 0x76417082291206 0x186c28c875e840b 0x16441c9429b8d86) (w 0x17e413980a10902 0x20042e08575018e 0xb6c50940a18b6e 0xb6e0fb81130546)))) (q (q (q (w 0x3142408a370401 0x9d413881c7017e 0x245c3588193075a 0x14bc4ee87170d16) (w 0x1bc33240bf8aea 0x3163b784730d62 0xbd424e8475061d 0xd041b780c505f2)) (q (w 0x21844a58a1f017e 0x28426084dd0ef6 0x7dc36782db1402 0x13c417784530e0a) (w 0x13e451289dd04fa 0x160c26184e50a1e 0x1eac2db881b0b82 0x1e4428684230b76))) (q (q (w 0xa3c1ae40a18046 0x188c08985b0817f 0x8c0fb86cf017e 0x7dc36781930cca) (w 0x8a445b894e818b 0x31401b81d9040a 0xeec41e81f70ede 0x289421882d709ba)) (q (w 0xf7c05040c593ba 0x105c1ba8a010852 0xc0c32088cb0552 0x1a1c11c82dd151a) (w 0x7dc36787910eba 0x2132050ca250046 0x31639583bb018a 0xeec42680a10e55))))) (q (q (q (q (w 0x25dc4a840a1818a 0x25c2062c1d904f2 0x89c4a84271834a 0x3144308967151a) (w 0xbd60c981ae85b7 0xbe608983f513b9 0x58417c897b02e9 0x25ec457890082eb)) (q (w 0x1bc2ae875c85f3 0x15cc29683038e56 0x30417c827d04e6 0xbe60fb86cf0c46) (w 0x9da187c3dd0d3d 0xc0c2a187e905ea 0x51c187828f0f1e 0x5d431180c105f2))) (q (q (w 0x2ac05382410146 0x8ec0fb86cf0d62 0xf744e940a38cca 0x2ae0fb8343038e) (w 0xbfc0a382fd0416 0x199436786b10182 0x28c125825f05da 0xf4447a417583ee)) (q (w 0x2ec45f85b48483 0xd0c4ee80ab03ba 0x8c0b082fb0416 0x199435881750c46) (w 0x92c131825f05da 0x1e3a055c1f70146 0x9dc1478193035e 0x1a6c2a187e904e6)))) (q (q (q (w 0x5d60fb86cf0182 0xbfc0ba81610c45 0xbb4332823b0d62 0x7dc051824b04be) (w 0x153408a864101fa 0xa3c40140a38156 0x1cfa055c0c10d36 0x2a2454641758142)) (q (w 0x5843f5811305fe 0x84c12884648227 0x279413b8275041e 0x1fa43b6868b105a) (w 0x242107c1430a86 0x3841d583830702 0xf7c4238423084e 0xa3c34f875d051e))) (q (q (w 0x64c3bd84d10f1e 0x1eac29985b7041e 0x27742a1853f08de 0x1db438b80c10286) (w 0x188c15981f70d9e 0x1ac43c481130cca 0x188c0a8875c8123 0x44c048820f8cca)) (q (w 0x29d2048c6b11316 0x24b40ba421385ba 0x1524061866482eb 0x108c05085c10e7e) (w 0x188c3ae8175130a 0x1ac4089820f0122 0x28608a86028123 0x28432080910e55)))))) (q (q (q (q (q (w 0x2402048c54d0146 0x24451240a3849e 0x44e50b87908123 0xea40bac50f0f21) (w 0xa5c1ef81130d56 0x244382862302b2 0xbd41ae86648227 0x1c1414381590d62)) (q (w 0x1b3c395878f0122 0x188c089878f09aa 0x105c08641138eba 0x1a2c1bf810b080a) (w 0x8543ae876d0e2e 0x1cac35880910e0a 0x10141fb88f8821b 0x1bc023810b0b46))) (q (q (w 0x190451281150e56 0x1c5c345854d021a 0x854011875d0eda 0x42e35880910e0a) (w 0xac02f803d1201 0x3bc046808f0632 0xae0ad876f006a 0x64c39f80d313c9)) (q (w 0x16c20186cf0736 0x1d743588007022e 0x71c3bd854d0046 0xf64ee886108fa) (w 0x3e407981eb0055 0xe1c1d8815b07c2 0x1dbc20181a907fe 0x108a015c113006a)))) (q (q (q (w 0x16dc28a82ef09ce 0x105c16a85ff0af6 0x50432085410a7e 0x16d401580fd022a) (w 0x11f423b847f007a 0x1c14011875d150a 0x1ac4395806f0122 0x15344ee8861090a)) (q (w 0x28943c8810b0f12 0xc7c41d873e8057 0x3f41fc85bf0636 0x1bc08980230ede) (w 0x2184242877b0d62 0x42c3c4854d13ba 0x85c2af403d8682 0xcfc0e384530402))) (q (q (w 0x227c14481930686 0x1ac41e3884f09c2 0xf841dd80910e0a 0xd0a077c1130ede) (w 0xc8c27084c70f62 0x16d43bd876f01de 0x26542b2838481df 0x1bc18f83d1077a)) (q (w 0xddc2208446821b 0x103c212818b07ae 0x22b429389ad0aa2 0x8341088177103e) (w 0x160c02385b70fc2 0x1a2c1b985a31036 0x8c3ae876d0e2e 0x277423780910e0a))))) (q (q (q (q (w 0x3ba0acc6b100de 0x1dbc44f839b0076 0x17340ac40ef8226 0x3bc1e3831b06e6) (w 0xf4086873f07c2 0x283c01583410696 0x1d743b78791144a 0x1bc23781130046)) (q (w 0x12143bd86b10e56 0x1e242a689dd10c2 0xf441e1402b8216 0xd2c542403d863e) (w 0x1cfc06e80d90b6a 0x150c3fd8a25007a 0x218401580bb13fe 0x8c3ae81130ef6))) (q (q (w 0x1ac439589dd0a9a 0x83402184ec8057 0xbbc179817504a6 0x42c3458289111e) (w 0x1eac015844300de 0x16dc456857b0a86 0x1d7435889ff0a7e 0x24438280230e56)) (q (w 0x3bc26f86ce81df 0x34c41e40ef8056 0x110c07784df0d9e 0x203c1c3402b8056) (w 0x226c2db80fd1036 0xe6439f83d1084e 0x1534011875d072a 0x1bc3b7862d06ea)))) (q (q (q (w 0x42c3c4802b0e56 0x19b41b740ef8d62 0x100c1fe8341080a 0x14fc20b839e821b) (w 0x3f408a81410c82 0x1e4451280ef021a 0xac1ba872b00de 0x1534011875d0d62)) (q (w 0x16dc1c583fa8057 0x5041bc853f0682 0x9aa077c10d01fa 0x1db438b84170822) (w 0x15341f689dd08de 0x224409082f082b3 0x16dc0ac842305aa 0x150429f853d0af6))) (q (q (w 0x3f408a81410c82 0x1d743b687170d16 0x153404887050046 0x1e3c20087910566) (w 0x28c0bb41218056 0xedc40c858d09e6 0x190420e82d50742 0x1ac43b687170d16)) (q (w 0x1e4404887050046 0x2463b7811307ce 0x106c11b803b0209 0x64c16b809102b6) (w 0xf9c268877b10c2 0xdec09083fd06be 0x1dbc03780ef06ee 0x1534011875d0d62))))))) (q (q (q (q (q (q (w 0x277420084d50d9e 0x1e24015878f0226 0x6ba048c72b0216 0x8c4268111063e) (w 0xac3c784d50d9e 0x1cac03780910712 0x13a422f402b8d62 0x1992048c1b50662)) (q (w 0x82c3d4402b8056 0x49454d870500ca 0xd0c16681f503ee 0x2ec3b7886704b2) (w 0x28e01581d70016 0x8c05182a70a99 0x28e4ee80050cca 0xb601680270f95))) (q (q (w 0x16d446880a504b1 0xac05189dd005a 0x41614782748147 0x80c11d89cb0285) (w 0x1c40ec825900ca 0x2402038c0d313ba 0x42e015821d0446 0x16a089c15d0e89)) (q (w 0xaa090c1a10346 0x5664ee8a2505b6 0x4dc25083750219 0xb6403282cb037a) (w 0x7644aa87751302 0x1dbc512895105c2 0xac4ee854d0046 0x4360ac872b03ee)))) (q (q (q (w 0x1b3c3ec82890add 0x9640c681210476 0x7644c082cd0406 0x27742a6802312a2) (w 0x212c3c78a250056 0x43608687050776 0x290436780710cc9 0x260410180290b6a)) (q (w 0x289417081d9067a 0x8c3b7810d0e7e 0x1c601589dd0a9a 0x436015837f138d) (w 0x1e442c0851102e5 0x23fc3c482f108b2 0x82c011802b0456 0x1c408682cd00e2))) (q (q (w 0x42c038410d8e56 0x9dc0c689708243 0x34c46085430fd2 0x8c090823f0d9e) (w 0xb1411d82a701fa 0x43443381d90cca 0x4862a6802b13ba 0x188c3c783e501ed)) (q (w 0x63401283b5026a 0x8c01588ff12e2 0x1b3c051820b13ba 0x42c11f826504c6) (w 0x8ec33281210e7e 0x43443382c5054e 0x15344ee802b03b2 0x8e3ae8a2500e2))))) (q (q (q (q (w 0x8a012c499116d 0x102440b402b89ae 0x13640114071880e 0x3de3e185bc8147) (w 0x1d5c3ad84550535 0x7fa085c75f11be 0x1fa40c789970362 0x4362a283e30a86)) (q (w 0x12bc090c4cf0045 0x56618f836c826b 0x1c00d87d713b9 0x1e54011415b8016) (w 0x5d627b877682e7 0x636134831f1286 0x5940b381631081 0x63e10f895282cf))) (q (q (w 0x8a0d1c2a51221 0x90c01141af89b6 0x6d625e80228363 0x8a0dec7d70045) (w 0x12dc01141eb896a 0x83e251824a83eb 0x138a10bc4b90045 0x924011421d8946)) (q (w 0x8fe2518860846f 0x8a121c4a31199 0x128c5124249931e 0x93e25d80228497) (w 0x8a129c7a30045 0x128c3414247848e 0x98e251834284bf 0x2802135c4a30a99)))) (q (q (q (w 0x128c1c342978946 0xa9622e80228537 0x8a026c04d0045 0x84011405380a6) (w 0x8e1cb80228043 0x274209bc4a3026d 0xa9e1e38325066a 0x228a16ac8050289)) (q (w 0x53433042db86fe 0x13d436942ed8c7e 0xbe60a6864a85eb 0x183435c82ad05fd) (w 0xfa2156c15102a6 0xbe43614303828e 0xee40d342f98c5e 0xd6424141a7862e))) (q (q (w 0x89c36686970d7a 0x6409186b90472 0x1b1c07d83c907c2 0x1b0c10586d3028e) (w 0xcc609186b8861f 0xcfe05a833d8c92 0x2240468061061e 0xcc2030c2f9028e)) (q (w 0xbe40a3812d05f6 0xbec094895a8113 0x13e41d786b90d82 0x3ec19b83190246) (w 0x1b4c0a386c70112 0x20e04182f906ce 0xcc4046c2e30c91 0x1b1c07d8363010a)))))) (q (q (q (q (q (w 0x21c19f82f9028e 0xbe40a380610106 0xbd4015846a80c3 0x22cc01481c50672) (w 0x48c35c82fb05f2 0xffc4f84085828e 0x49c042867100aa 0x1ae417d8303025e)) (q (w 0x2dc059862d0246 0xbe4030807f0da6 0x19c203fc6c7028e 0x3c402880a5004e) (w 0x1b1c041807f049a 0x14603082f9028e 0x51c047808d136d 0x20c42ad407f85f2))) (q (q (w 0x48c35c807f00f2 0x14417c8671014a 0x1840a380f1004e 0x37c17a80a280f3) (w 0x3c401380790016 0x23a030c061028e 0x18402881470112 0xbe403080b5067a)) (q (w 0x4541fa836480a3 0x1b4c27c86c10ab6 0x48c35c80511192 0x22cc198405185f2) (w 0x1e62ec88c880c3 0x14401c806105f1 0x201c27f80a28073 0x39417d80810266)))) (q (q (q (w 0x48c35c803501d2 0x106c3608039028e 0x14401d86c705f2 0x1e603c82f880c3) (w 0x1e407a81a707d5 0xbd405181470d8e 0x51c361864b055a 0xec09186b90072)) (q (w 0xbea01dc06100a2 0x51c05a80eb0c92 0x232417d406185f2 0xec09d805f0102) (w 0xe409186b900c2 0xe617c814700a2 0xe601c888b0c19 0xee0af82dd0549))) (q (q (w 0x1460bf81cd0179 0x1d5432e814d0c79 0xa8c154800c80bf 0x1e6446814280c3) (w 0xdfc51583a70709 0xe941c2407f9002 0x20e54081208103 0x2160c381830312)) (q (w 0x1c8a044c19713b5 0xdd4136876b06fe 0x2a04015408d8eaa 0x23e0c381830312) (w 0x6240c181871501 0xd040ac8722814b 0x16dc3b3881b03e2 0x19fc417842709ee))))) (q (q (q (q (w 0x23c3b280a50146 0x1a543aa843b011a 0x2140c481870306 0x2262878088810b) (w 0x13c2046c2391281 0x28413e823b01ee 0x624483842f117a 0x7dc36381870306)) (q (w 0x60c0c38310814b 0xb7433a40b38312 0x2140a380a51102 0x1dac22a81f7105e) (w 0x23c3b2867f011a 0x1dc40c48183030e 0x21402f80b30e8e 0x28a02fc0850152))) (q (q (w 0x60c0c381891502 0x60c0c4808300be 0xb74180405f830e 0x21611787928107) (w 0x23632681510c1d 0x24c404381bb0d51 0x184027815d044e 0x2412030c05f039e)) (q (w 0x9aa043c05f04b6 0x2932047c9eb090a 0x17c18c40a588c6 0x2ce02f83e08153) (w 0x3a05ac05f10d9 0x17c006400f80be 0x2602f8008801b 0x106a05bc05f098d)))) (q (q (q (w 0x17c21c40bd80be 0x39602f890481bf 0x25f2074c05f12bd 0x17c12940eb80be) (w 0x3d602f823081e3 0xb9207bc05f0c59 0x17c08d40fb80be 0x48e02f896e8237)) (q (w 0x7a093c05f08e5 0x17c0db401f80be 0x4b602f83288253 0x812097c05f0365) (w 0x17c01d413380be 0x17e06381048077 0xd5c070832f01c5 0x4ee27b871a820b))) (q (q (w 0xc140acc9930e15 0x60e2d08651060e 0x61e08988b1010d 0x8ac44e82e10dad) (w 0x16a403285b30a92 0xc2418280d30222 0x62426e870c8313 0x4ec3898635029a)) (q (w 0x44c07241898e1e 0x184c114882110fa 0x51c0a981510de2 0x69e125802a832f) (w 0x444032822b05c2 0x6240cb84dd0e1a 0x1c4c18483050e1e 0x167c0ac413b8276)))))))) (q (q (q (q (q (q (q (w 0x62627a871a82b3 0x34c54a81590b5d 0x4ec34e84dd0e1a 0x4ee3288307060a) (w 0x111c1ba84531069 0x16bc2cf85cf06da 0xc1c18280d3152a 0x4ec388870d0616)) (q (w 0x624051870b0ca2 0x11340c185d082b3 0x1a740c983050616 0x4ee09d871102b2) (w 0xf4427a81210e31 0xc1c182837f1246 0x1c3438d870f0612 0x4ee09d87150e16))) (q (q (w 0x4ec38d84f50145 0x4ec0d786ba8277 0x45c0b5413b8312 0x5660d081db02de) (w 0x19e03381090281 0x1b4a084c1150d1d 0x1d820b7c28909c2 0xdfc3b0418382a2)) (q (w 0x1ecc2d085db007e 0x251c0e382010ac6 0x64c17b84d311b6 0x27ac11f80c5006e) (w 0xfe27a877f0496 0x31401b866900de 0x137412589eb047e 0x13d439784f50da6)))) (q (q (q (w 0x51c01a80b88313 0x190c34d81410c4e 0x8040e383608173 0xc5c05c854507c6) (w 0x64c11f83c913d6 0xe4427a84dd0efe 0xdc27a872f00de 0x27ac26e823f018a)) (q (w 0x24f42df40b98496 0xd041fc83c70636 0x45407e83c90172 0xdc397806f022e) (w 0x27ac26e823f018a 0x13d4135824b0cd2 0x112426989468173 0xb542a184ab10ea))) (q (q (w 0x1bc05c80bb028a 0x45c3f786690e5e 0xdc0c9818901fa 0x27ac13582f7018a) (w 0x13743bf823f0496 0x178205cc4f50da6 0x1cbc13080bf09a6 0x37401b82970326)) (q (w 0x13743bf89eb005a 0x9ac1258669022a 0x216c2df418989ea 0x71c23e834107f2) (w 0x5042a283e30402 0x65e07e819300de 0x8941e3803107e5 0x76448b85fb07f2))))) (q (q (q (q (w 0x6ce0cb872e8063 0x6240188037127a 0xf2412581150cd2 0x27ac27a86d30efe) (w 0x62626e823f04d6 0x281c40b83770849 0x40428b876107ae 0x1dcc34986430372)) (q (w 0x14c2080c13b00de 0x4040ca870902de 0x2fc4f280970c4e 0x14b419380130282) (w 0x1bc10085630fca 0x54c0ca87088203 0x24f43b085fd02df 0x98c2f081c70202))) (q (q (w 0xf1c1ca84d30152 0x8fc242824b05ae 0x27ac1e481890e5e 0x13743bf819304d6) (w 0x3ba080c4f50da6 0x24f43b080b706ea 0x100c05e82630f62 0xc8c054839507fa)) (q (w 0x1214125806f0202 0x62439784dd047e 0x19a427a826b13d6 0x76413140a989ea) (w 0xa1c3fc40b793d6 0x134c2fe40bd829e 0x2dc01b80a901ba 0x13d412587ef0312)))) (q (q (q (w 0x24f405f40a98172 0x1c2426986030bc2 0x29c14b8669017a 0x45c39780bb01b2) (w 0x2ee27a824b04d6 0x1ec4165882701e9 0xcd4199868d0942 0x64c05d83c7064a)) (q (w 0x137427a877f0792 0x45c1cd8403000e 0xf1a05dc26b0496 0x9409780bd8fb6) (w 0x9640f28827014e 0xe6c05d803703b2 0x2e40548007022e 0xf2412589eb04d6))) (q (q (w 0x13d436984dd047e 0x77408c82628153 0x27ac13580a90016 0x2f2005c4e10496) (w 0x314012812f035a 0xe6c26e823f08f2 0x209c05380070ac2 0x13841258259016e)) (q (w 0xa9a054c9eb04d6 0x158426e80f5035a 0x98c0538137000e 0x138412582cb104e) (w 0x13d416940a784d6 0x2dc3ef8a4e816f 0x1d8205bc50109ea 0x2c03780b711ce)))))) (q (q (q (q (q (w 0xdc27a872f0682 0x19a405382f70152 0x3740cb40a789ea 0x64c05f86270166) (w 0x2602054c72f0692 0x24f405480370456 0x134c3bf82790bc2 0x1fbc33484dd0862)) (q (w 0x92c0538115022e 0x9ac1a584e10da6 0xda053c4f513d6 0x2a405980dd0062) (w 0x1234055893d0c4e 0x11e42f081850476 0x134c12f82c50efe 0x138436984dd0862))) (q (q (w 0x3f405386690692 0x45c3f781150c86 0x27ac135834b0496 0x1eac42e403189ea) (w 0xb22054c5430952 0xc612580a70062 0x19a434d80a90155 0x9ac07e81150c86)) (q (w 0xeb2053c24b09ea 0x6ca018c9eb0062 0x24f431380b301ba 0x1b4c0058115014e) (w 0x5b40ec803709c2 0xc40ee826b10d2 0x10c427a84dd0efe 0x134c2f089eb0496)))) (q (q (q (w 0x108c0b78626814f 0x1f940d487610aba 0x1bc10085630a5a 0x29c1ff84050e5e) (w 0x7540e3800b04d6 0xdc26e877f0326 0x27ac125803103b2 0x19a427a84e10da6)) (q (w 0xa8417b40a789ea 0x1eac221823f011e 0x13743bf40a990ea 0x13d400580a90157) (w 0x157c26985e1014e 0x2a60c980aa814f 0xdc27086d3014e 0xc44f584f503b2))) (q (q (w 0x2a436940a78496 0x13d40ec803709c2 0x2ae125803113d6 0x2ac1008a570e5d) (w 0x76401b81c7014e 0xc44f5824b09ea 0x157c25485ec814f 0x1c2414482010f3e)) (q (w 0x134c24f85e10472 0xbdc44283750152 0x1384369800b1276 0x1bc3d88341038e) (w 0x92c01881d9006e 0x13d44f580a70e5e 0xd4079820e8017 0x45430180b301ba))))) (q (q (q (q (w 0x54c49e86270e12 0x92c005814702a2 0x29c1a484e109ea 0x2e00389eb04d6) (w 0x1d82054c0a913c9 0x2a2005c4f50016 0x2a6060818300de 0xc94199849b007d)) (q (w 0x189c05a84dd066a 0x1fbc08b839b0152 0x1384369806f0016 0x76401b81dd038e) (w 0xc43d883490496 0x27ac13580a70e5e 0x2e27a866909ea 0x494438882701f5))) (q (q (w 0x5fc0e8403183b2 0x265c02082de807f 0x15d446086ad04ee 0x1a52053c13b0a92) (w 0x2a62ec88b11142 0x2932055c1830cd1 0xf4421340b382b6 0x19407e8030816b)) (q (w 0x10a05bc6ad1182 0x13ba021c20d04ba 0x64c02f40b98f86 0x276c3cd86ac8177) (w 0x2fe09d851c817b 0x148a001c13b0005 0x4ec29240d98276 0x3ce09d858c81bb)))) (q (q (q (w 0x146a07ac13b102d 0x4ec22040fb8276 0x49609d89ac8203 0x21ea04dc13b0135) (w 0x4ec29c414f8276 0x5b609d845a82b7 0x11a0b7c13b07b1 0x4ec20740478276)) (q (w 0x24609d809082ff 0x1fa038c13b00e1 0x4ec082407f8276 0x4ee54e8702820b) (w 0x2420a4c14908c1 0x44c0434091886a 0x44e1e981be810f 0x60e07f819d0ccd))) (q (q (w 0x28a082c28f0209 0x3cc2eb41858016 0x24c00a815a81e7 0x61a00ac04101c6) (w 0x8d444b40938452 0x19a40a9870882b7 0x6261bf80ee830f 0x65618f83d31049)) (q (w 0x1c20cbc22b006d 0x1f9403388ad029e 0x102c34987730a5a 0x3d61eb80f480e3) (w 0xea0ceca470c99 0x29ac499403b822a 0x6b6159824a8353 0x6a62ec89350351))))))) (q (q (q (q (q (q (w 0x28a0d9c2dd12a1 0x6b405141b78496 0x241c0a68986835b 0x13d452741b98b86) (w 0x73e1768758837f 0x1d820e8ca3f0ead 0x19ac01b4187830e 0x77627b818683b7)) (q (w 0x228430e41f18d4e 0x54431085d91162 0x73e3538661039e 0x2fe05f8597068d) (w 0x1fc2102c9eb0145 0x13c30e81df0442 0x6c4164813903de 0x57405082dd022a))) (q (q (w 0x140c20b863f149a 0x13e3c3840513d6 0x1cec1e8836b0f09 0xe241fe40a1840a) (w 0x200446083c101fa 0x108c2e085b70a92 0x1cec06981cf0142 0x19840fb86cb040a)) (q (w 0xba09cc04f0a06 0x10741a786e700c2 0x19409c835f0f0e 0xe4c1d0838901fa) (w 0x1a1402080030b4a 0x27ac1e186ad003a 0x17042a488c1013e 0x20041e0850307da)))) (q (q (q (w 0x13c0e784230b6e 0x19840fb86cb01a6 0x6a017c2050e76 0x27fc19081931476) (w 0xe4c186802f006e 0x3ec00185930b4a 0xf0c020801d013e 0x200435688c10782)) (q (w 0x17042db85490aea 0x34c0e786850846 0x7dc36582050e76 0x140c4f583ed0cc2) (w 0xf2001c0a1009e 0x9cc3bb85731186 0x6c4f5823b0056 0x31c3c2828f0e4e))) (q (q (w 0x1b2c00186210e76 0xe1b5820503ee 0xda00ec21f006d 0x73401b402f80ee) (w 0x27bc09a8276809f 0x27fc01b40618326 0x27e287809480ef 0x9d421180170209)) (q (w 0x14d42ba85b701c6 0x16ac2d98801020e 0xda00bc1fd1152 0x1e6c05b40a1816e) (w 0xc401b40c780b2 0x5408f84228063 0x152429a85b701c2 0x209400b85b31002))))) (q (q (q (q (w 0x5614781fd1152 0x181200bc0b700ed 0x14fc2db82410076 0x18343128a73002e) (w 0x5e303862703ee 0xfa02cc059006d 0x14201fc1f70436 0x58c1004051843e)) (q (w 0x89c072407782ca 0x34c2ad40b78e8a 0x247c4f9872c81c3 0x39614f86ac81c7) (w 0x3ee0c580dd0b91 0x41606980a3127d 0x41e1bb84130849 0x149c08fc16f02fd))) (q (q (w 0x61a09ac1070522 0x54c479413989f6 0x27cc071878a82bb 0x10d421b88a682df) (w 0x33e0678142839b 0x58e0b180e70d11 0xf441bf813d04ad 0xa24082886a827b)) (q (w 0xd120efc7930ab6 0x29f40ef41ef8b3e 0x92c37782bb056e 0xce15a803283bf) (w 0xca102c0d30079 0x1e4c3698289020a 0x92c0ef8a7d0dde 0x1ce03980368067)))) (q (q (q (w 0xdcc1a98049017d 0x2fe068804991ca 0x1b6c50b80890d55 0x6dc49f86ed0dbe) (w 0x29f401986b700ba 0xce506803309f6 0x1fc14e405d82ba 0x1fe1e885db0bba)) (q (w 0xcc02e81390da9 0x17610c82f28067 0x172044c42d0db1 0x1b4067405d850a) (w 0x33e2fb83fe80db 0x18ba001c00314a5 0x2da082c5790126 0x2de0a382991162))) (q (q (w 0x1d6209cc12d05f5 0x1414001415d839e 0x51415c87d08007 0xb6c397414585aa) (w 0x2142d683411286 0x3f40d3893f0802 0x28c49f80d30f1a 0x156c27d85010fda)) (q (w 0x288a0dbc1f711e6 0x10040fd8a11007a 0x23042a187fb039f 0x69c051893f01a6) (w 0x14040db855b11e6 0x5a407d41b783ee 0x5a62008a1081f7 0x1f1427889bb0b31)))))) (q (q (q (q (q (w 0xd6c2cf85eb03d2 0x16bc400849708ae 0xf0c03f837f114e 0x7ec1e880b11446) (w 0x27ec3498947082a 0x554069846f02d2 0x10040fb8039030a 0x51203fc8f3034e)) (q (w 0x1fa0a2c193048a 0x6dc280850709f6 0x34c08241698006 0x5400b410583ee) (w 0x288c349822f0126 0x105450880b1087a 0x13ec2838401034e 0x24fc08181050006))) (q (q (w 0x156c0b485010146 0x38200ac1f70fda 0x5e051893f03ee 0x28c49f81a7039d) (w 0x4fc2a187fb0127 0x562808015002e 0x7ec2ad8245125d 0x5c01b81a703ee)) (q (w 0x2c628082bb057a 0x7ea00bc501002d 0x73c49f40e1828a 0x150c3fd81a7035a) (w 0x540588017027e 0xb9c0438626802b 0x8a4323830110fa 0xc27d8401034e)))) (q (q (q (w 0x540a8814702d2 0x5e058800391e6 0x55406981a701c1 0x23cc00a8039030a) (w 0x5c001803703ee 0x9d4128816c8007 0x1040c9806b04ee 0xc1258248802b)) (q (w 0x1b6c18f8892802f 0x5c12580a3127e 0x1b9436f86d90112 0x1060018401034e) (w 0x15d409f80150285 0xfbc03f406b8a92 0x229c1a282af0a16 0x115c419859f0bd6))) (q (q (w 0xf418f85af1002 0x1ba422a86d90112 0x1b6c37681a70dca 0x6140aa80d30802) (w 0x10412581f70d6e 0x10652680030dbe 0x1b403286e3014d 0x28c2a4893f0286)) (q (w 0x1adc11480930b66 0x5c36c86df03ee 0x10600180410496 0x9dc0e580010479) (w 0x147c3f485570ace 0x784141828d0a86 0x267c3fc89ff13ca 0x10401b819314aa))))) (q (q (q (q (w 0x1b8436c80170496 0x1adc0d386e50ce6 0xc20086ed03ee 0x944290400188de) (w 0x9dc13a81e1013a 0x8040ff85e30322 0x16cc29785490aea 0x64c36c8a55007a)) (q (w 0x2dc069824b006e 0x6140aa819d011a 0x1b9433986e10002 0x1b7c0fb86b7034e) (w 0x293400184010dda 0xc7c0e683548003 0xf3c1e5837f123e 0x600089288007))) (q (q (w 0x5e2d985750175 0xda020c1d9006d 0x69401b406d8342 0x21e0cd803680ff) (w 0xda044c203006d 0x75c01b408d8452 0x27611180368127 0xda053c243006d)) (q (w 0x17ec01b40b1918a 0x2ee1a68036816f 0xda070c91d006d 0x260401b410390ca) (w 0x5160cc8036820b 0xda078c0f1006d 0x219c01b4169916e 0x64612c803682db)))) (q (q (q (w 0xda0ccc745006d 0x79401b4127824e 0x3260fc80c88337 0xda076c0ed006d) (w 0x4a401b419d84de 0x68616780368253 0xda0d2c915006d 0x4bc01b41818302)) (q (w 0x69e42c8036825f 0xda011c023006d 0x4cc01b40c5818a 0x43e08780368267) (w 0xda016c02d006d 0x9c401b4025804a 0x63e0c78036835b 0xda0dbc81d006d))) (q (q (w 0x56401b405180a2 0xfe01f803682b3 0xda0d9c1b3006d 0x6140aa4037818e) (w 0x31c040809a818f 0x20043f289390842 0x13c42f585f31036 0xcc494408188aa)) (q (w 0x171c1c940018002 0x13bc0c580cd074e 0x17ac4f783c3077e 0x15cc2b685cf1186) (w 0x100400040338ae2 0x26e1e580908003 0x47a066c16f0031 0xacc0004107820e))))))))) (q (q (q (q (q (q (q (q (w 0x411f80c4823f 0x6441a5824e82ab 0x22408280870046 0xbc029895d1532) (w 0xbe00080c50082 0x82c0a580d705a1 0x11540188919022a 0x1c1c37c86ff0042)) (q (w 0x1040aa802f0e06 0xdc39e40218002 0x1b34051866306a2 0x62017c00105d6) (w 0x19642a380a3006e 0x35e00082eb0d86 0x38c05085110da5 0x20cc3f28267087e))) (q (q (w 0x15fc2c0853f0f32 0xbc401780d70af6 0x67408a820b0296 0x6416282cb059a) (w 0x31421580a303ea 0x84175804102aa 0x5540d740218002 0x55409040218042)) (q (w 0x2a3c00040218042 0x29c09b834e805f 0x28600088270596 0x206bc1b10001) (w 0x75400040e385b2 0x106020800082ab 0x20b7c1bd0001 0x45c00041198232)))) (q (q (q (w 0x45608a8000822f 0x20d8c2c30001 0xb1400041bd85ba 0x73616480008397) (w 0x20e7c2c70001 0x47c11e41d58596 0x13e027800083af 0x2049c0930001)) (q (w 0xafc00041d9846e 0x7962ea800083bf 0x20f4c3f50001 0x5cc00041f990de) (w 0x7ee46d800082e7 0x20ffc59b0001 0x2ec00040a7814e 0x80e41f80008177))) (q (q (w 0x210cc2650001 0x25ac00040e981d2 0x87e22880008437 0x2110c11f1365) (w 0x4140004045808a 0x88e33d8000820b 0x2112c11f0a75 0x20c400042279516)) (q (w 0x8ae3f580008453 0x20b8c1710001 0x2a1400040f181e2 0x8de12380008463) (w 0x208dc11b0001 0x644000416d82da 0x48e09180008323 0x211ec6030001))))) (q (q (q (q (w 0x66c0004127824e 0x9064ac80008337 0x202cc0590001 0x4a4000419d833a) (w 0x90e13180008253 0x2122c2d70001 0x60400041a5834a 0x84e10980008303)) (q (w 0x2026c04d0001 0x8c000405380a6 0x31606280008047 0x2099c1330001) (w 0xb4000410f821e 0x6b60d68000805b 0x20d1c1a30001 0x6dc0004247904e))) (q (q (w 0x1460288000836f 0x2041c0830001 0x424000415982b2 0xc601880008213) (w 0x20d9c1b30001 0xec0004037806e 0x5608f80148003 0x27aa01dc11f00d5)) (q (w 0xa24384406b8042 0x2740d3411f89ee 0xf4409e88a8834f 0x9a44bc89d9031a) (w 0x641b287811332 0x484010806b0146 0xf44040406b80d6 0x197c333815701fe)))) (q (q (q (w 0x20633186450ca6 0x6840ef81390c4d 0x6c27b80110156 0x5740a380b3014a) (w 0x1ac049804f0042 0x1ac010815d03ba 0xbc27b8a4e8023 0x57400881dd02ba)) (q (w 0x84158806b0042 0x1df40f6872c8023 0xfc440683d10cce 0x69c07540218032) (w 0x1ae020801a805f 0x3c2052c04113d5 0x77c052816f034e 0x1ae049806b0362))) (q (q (w 0x72c0ea81970339 0xba4098812a8127 0x49c08740b38d46 0x2cc07b807d0832) (w 0x3c0fc80890376 0x90c12380af025e 0x41203ec03102da 0x24c03e80af832e)) (q (w 0x14411f819b004a 0x8c2012c06b0022 0x8c52d821b03d6 0x37c04480b7010e) (w 0x24c06b81d9025e 0x1ac0088051004a 0x4405780a0804b 0x7fa03ec02500d6)))))) (q (q (q (q (q (w 0x21c0bc8055042e 0x4bc06f80891232 0x1f400d80d703b2 0x44028806b004a) (w 0x4a411f8158804b 0x1460208191046e 0x5f4016806d04f5 0x3a40e582e90432)) (q (w 0x46408b8105003a 0x1040a2812300a2 0x9400882b103ee 0x140a00ec26b0023) (w 0x312012c0110082 0x754008850303ea 0x2ea012c01d004a 0x277c48f402d80ae))) (q (q (w 0x10342db80cc80a3 0x5040d9853f0146 0x4cc4ae80651532 0x10407e8053007e) (w 0x16dc0284055805a 0xdc29f84710512 0x238405180191182 0x1d3449388f100aa)) (q (w 0x7401280fd0022 0x7ba00ec0110a06 0xf422b85af07de 0xdfc18f818101a6) (w 0x195c09d862907a2 0x146063832d03a2 0x14c056819912b9 0x104016803f02a2)))) (q (q (q (w 0x1441358503124e 0x4400e81470072 0x7600888e3004a 0x9601680a70175) (w 0x4401fc26b0241 0xc49c401d803a 0x3f403280308007 0x92028c13f0286)) (q (w 0x5a44a74025847e 0x1040468133024e 0x53c07a842280ab 0x19c45689a900e2) (w 0x160429f87e500a2 0x1c2414480590af6 0x1d4c3b9872f0f26 0x62028c6d30d26))) (q (q (w 0x1bdc14480370146 0x14427c86c10ea2 0x7402a8025124e 0x9409088e30022) (w 0x5c401140378022 0x76c08180bb00e6 0x9402a80370296 0x7600e80110082)) (q (w 0x1ae437982050dfd 0x4428140238e0e 0x218c018401d803a 0x4411f80bb005a) (w 0x74158801d035e 0x7608f88488023 0x96027802f036d 0xb608b81190b4d))))) (q (q (q (q (w 0x92017c1910035 0xbc05280d703b2 0x7cc2278088804b 0x90c123816d001e) (w 0xc60088025018a 0xc401bc09d0161 0xc64f580250022 0x22403f81a502d5)) (q (w 0x7340f981730022 0x37a027c031004a 0xbc06b804f006e 0x9600880250062) (w 0x382017c7f305dd 0x91c06f818f089e 0x4401280ed0322 0x392012c9eb014a))) (q (q (w 0xac00840318512 0x6c400d4025804a 0x5ea00dc041004a 0x6b40128119022e) (w 0xde4f5826b0022 0x6c01b80af0049 0x137c008802b04d6 0x24ec39740118022)) (q (w 0x13d417b876107a2 0xd0400585e11506 0x6c067826a8037 0x4411f8045037e) (w 0x83c0e7823d0037 0x57c00f402593d6 0x6e00d801f837a 0x19a43bf81130e5d)))) (q (q (q (w 0x6408584f5052e 0xecc18a8325078e 0x9ac0fc835f083a 0x3c160801f000e) (w 0x73c09b824102aa 0x27ac01280110036 0x1cbc533893a8037 0x268c1a084f505ee)) (q (w 0x8fc269826b019e 0xbf402281471142 0x3ac3d082ab0466 0x27ac00d801102aa) (w 0x6c11f81fa8037 0x44435c401b93d6 0x6447d89090c9e 0x961bf8370803f))) (q (q (w 0xde0f188d90441 0x1dfc39780d312ad 0x13d436981c30cd2 0x6c008800b1506) (w 0x13e27a81868083 0x6aa00dc01b0082 0x10635685450b3e 0x119c250837513ce)) (q (w 0x2a0c34a821d046a 0x8fc12284f50016 0xc42f0405193d6 0x13d40058a830e12) (w 0xc627a801113ce 0x10423385ef1059 0x2c541869501a6 0x64c4f5824509ea))))))) (q (q (q (q (q (q (w 0x14401889e70022 0x8fc27a80110326 0xbd433484f50efe 0xa5a018c01b09ea) (w 0x13d4055869502b6 0x914018804f028e 0x6e11f801b13d6 0x444f281c7048d)) (q (w 0x279c0058a8301a6 0x13d43bf819309ea 0x13d433480110036 0xbfa018c4f50da6) (w 0x6c02780e30406 0xb5200dc031028e 0x34c0378111095a 0x1b4c39789430326))) (q (q (w 0x10603083c48063 0x2a0c3bf80310cd1 0x3f400884f50016 0xdc4ce401b8036) (w 0xc610a805d01ce 0x16843f285db0005 0x5940b186768007 0x268c0428938806f)) (q (w 0x13d417b85b70e5e 0x2c00c86ad0a7e 0x6c2dc801b09a2 0x18041bb80f280a3) (w 0xc7405a838d094e 0x1cbc042876100f2 0x17843d585b70ee6 0x1ab42a1853f09ea)))) (q (q (q (w 0x110c26e801901a6 0x6c02884d1091e 0x29ea028c01b0b72 0x146008805100de) (w 0x17c1ea828f0171 0x6c02885b880ab 0x14626f801b85ea 0x1bc02385a314b1)) (q (w 0x1c240e187610e86 0x1a4c3b9878d0e5e 0x7dc00884f50efe 0x27d400580510036) (w 0x4d42e582ee80af 0x166083820d0422 0x6a02ec57b0b6e 0x7dc51e405f89aa))) (q (q (w 0x1ff401e40618036 0xe34080403d93fe 0x13bc27583850526 0x16741bb87ab0ff6) (w 0x19618f89951146 0x22c075802900e9 0x226c031819f06ea 0x11f407e81090362)) (q (w 0x9ac00380050536 0xe12003c03501b6 0x1942ce84a70ff6 0x8340038341132a) (w 0x1f72003c06f0416 0x264c02483410656 0x32c00380470b46 0xc7c0ca8297007a))))) (q (q (q (q (w 0x1dcc0058a83045e 0x13fc047877f0d26 0x1bc11f824508de 0x1e4c02d80130022) (w 0x15c00d872f0ec2 0x27ac030805100be 0x25c18f80be800f 0x27d427a80068017)) (q (w 0x10dc2498768800f 0x2a43134013886a 0x5440a68709040e 0x6e27a80070ec2) (w 0x6c175804f000d 0x51c11581b8800f 0x8b430489868037 0x68c00d821f0106))) (q (q (w 0xa60a387a1028e 0x6a003c00713e9 0x6a40a381a30f42 0xc7c0204047828e) (w 0xae003802a8083 0x1bfc06081930ff1 0x184432786b90de6 0x13e00381ae8093)) (q (w 0x14630a82870d79 0x15e30382870c95 0x16dc0f08527020d 0x64c29f869113ca) (w 0x157414582810182 0x1c2447d86ff0092 0x1be435c86f30c22 0x1ec32786770df6)))) (q (q (q (w 0x1d8c02c877e8093 0x1fe446f81930c3e 0x16dc2bd806f0f4e 0x1b4a02dc9ff0a7e) (w 0x1b14361860d00b2 0x15ec2db807700b6 0x27fc2a2853f07c6 0x17202cc06f0f4e)) (q (w 0x16e3fa82750ada 0xbc2e08513110d 0x260c392872f0076 0x16439086150d7a) (w 0x16a02cc011000e 0x192c32f86690326 0x196c30386530cb2 0x16600880590c8a))) (q (q (w 0x4414380410c3d 0x10643a87fb0fd2 0x1b0c30681130d91 0x444ff85430082) (w 0x164028805703ce 0x1240c280190af2 0x13c015801100f6 0x12600381208083)) (q (w 0x183436481950d85 0x211a028c3590d7a 0x1eac2db89f30a1a 0x14fc3bf87570efa) (w 0x15e0618a770a86 0xec28685c113e5 0x1cb4390872f00aa 0x1c02b89830e4a)))))) (q (q (q (q (q (w 0xf430d40558022 0x15430a86250c3e 0x15602081f70022 0x199c32c801703f9) (w 0x154303896d0cbe 0x14432540178022 0x15e4024892b002e 0x7dc00881850032)) (q (w 0x1dfa00bc02b0082 0xa4023405182ea 0x2b4089871e8053 0x7040858001124e) (w 0x31c00380110056 0x524014821303ee 0x20b2000c041002e 0x237c4cd875b042a))) (q (q (w 0x260a00bc6590df2 0xa650a87a700de 0x1de435687a510bd 0x106331836907b6) (w 0x1bcc00f83890311 0xa00fc01111f6 0xe3a001c5d10f32 0x1fe40c581e104fe)) (q (w 0x1ab408689e5133e 0x22d43b4804101a6 0x1c0c1b486890e52 0x10600880070cc6) (w 0x11c4144898d133d 0x5c00f82150052 0x5e00c801101a6 0x10400b80810cb1)))) (q (q (q (w 0x11bc00381850032 0x5e024802b07da 0x8542c484450031 0x1b3435e86c906b2) (w 0x1ae436180a30da2 0xac0038011002e 0xf437f40178092 0x13ba00fc6f30e0e)) (q (w 0x2f43a580290086 0xc743be828907a2 0x150c3d5806f02ce 0xf0a014c0d313fe) (w 0xc7c24587f90136 0x3bc1bb80290326 0x1fec43a80210712 0x4403789ff0a86))) (q (q (w 0x250a010c01901a6 0x17d427783c30a1e 0xbc01d83d10b66 0x11c44c187250e5a) (w 0x1c008801f0042 0x61400c80d3091e 0x5e0158049002e 0x151c46f87f90e41)) (q (w 0x6400880d3002e 0x5e0158049030a 0x19a450b809f0305 0x3fc32c866707a2) (w 0x61400c80170c9e 0x82404a40178092 0x50200fca170846 0x16dc2a4881b0016))))) (q (q (q (q (w 0x724428400b8b82 0x144c06e852702ee 0x22b44f9817f024a 0x7c14a82930016) (w 0xf406580d10da6 0x203435e86c906b2 0x1b1435c86c30da2 0x6400b864b0cde)) (q (w 0xfb42378011030a 0x1c0d780490056 0x5600a88c08017 0x1c008853f0ada) (w 0xf4400f401781a6 0x1fa42968014803f 0x1c008855f0ac6 0xdc018401581a6))) (q (q (w 0x9fc00b857b002a 0x179450a882d0026 0x1d243a6803b042a 0x4400388e306fa) (w 0x23840c2801901a6 0x11bc015892711e2 0x242009c04f0016 0xf0c22583530746)) (q (w 0x16cc2e988e50222 0xc7c3fc81d30b46 0x1d2438f803b00de 0x134c00c80d306fa) (w 0xac008848f000e 0x2c478800b0026 0x1c7a009c00b124e 0x238c4f48749007a)))) (q (q (q (w 0x23c40c2801901a6 0xac0058011002f 0x13c00589270026 0xd04215847c8017) (w 0x8044ca89ef038e 0x16bc297859f0b9e 0x18a401188fb0b66 0x2c01c8193018e)) (q (w 0xac0e880490022 0x892009c00b0df2 0xf0c1e2804b079a 0xc7c4ca85e30402) (w 0x230c27c86291336 0x15cc1f1859f0a5a 0xcb42a389970ae2 0xac0e888df0092))) (q (q (w 0x44069801302a6 0xe4003814b023a 0x4e0058187018e 0x64c10081c703a9) (w 0x6d2010c23b0022 0x27bc25f83890856 0x1fec43a84ef07e2 0x8e00380110f56)) (q (w 0x75c2f584c509dd 0x3644f7856b0f32 0xa6003801101f6 0x157c01480690041) (w 0x8ec04c80d50046 0x25b401987d904ea 0x11bc1f681150c52 0x193c32281870296)))))))) (q (q (q (q (q (w 0x1c49b865f0326 0xf4407f80110072 0x2c0638049065a 0x4c49380130cb2) (w 0x4e4bc800b809e 0x1cba00ec01d13b1 0x14400e803d003e 0x28e406989d91332)) (q (w 0x28c00c83650022 0x124015800b000e 0x2c15840138026 0x2c0f840138026) (w 0x134006400b8026 0x3600580070232 0x71407c833b08d5 0x400880c9004e))) (q (q (w 0x243a009c00b03ee 0x2411980130452 0x5840028035025a 0x5ea002c0010016) (w 0x14450800f001a 0x400381e9009a 0x58411540098016 0x1f32006c00b0002)) (q (w 0x1bc1ac8725002a 0xbec0e3820b0fba 0x4b400280e300a6 0x40b08011000e) (w 0xf2002c00b03ee 0x1a042e2800f81a6 0x1401686710446 0x7dc00c8011001a)))) (q (q (q (w 0x46408b80fd0016 0xac02481850012 0x1154001844a800b 0x199c331896d0326) (w 0x192c32c86530cbe 0x7dc015801107da 0x12423780050016 0x2c0fb81850032)) (q (w 0x1d9400789868007 0x2324022822712fe 0x1a1c0ad81e50546 0xac00880030b62) (w 0x64024800102c2 0xe00581f7030a 0x6c002c0e31149 0x400581611142))) (q (q (w 0x1240048115001b 0x32004c0030056 0x2c00180090426 0xd9400789d88007) (w 0x25e402882691332 0x6400581f70022 0x1c01580490146 0x2600581f70006)) (q (w 0x6340c9806f0049 0x9a44cc878113b2 0x2401c897900a2 0x12405180190022) (w 0x7dc00180070056 0x8e418940078016 0x124003815b03ca 0x2c00081610006))))) (q (q (w 0x1408d40038056 0x2c0b088a10456 0x5c49340018002 0xac001803f0022) (w 0x952002c00b03ee 0x1d241be89e908aa 0xdfc00581f70022 0x44037874d11c6)) (q (w 0x1438f8927018e 0x160158003007e 0x2c00282130001 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h59 h61 h72 h79 h97 h103 h112 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569988 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1155 u31 31) u55 55),(R Z2327 u125 125),Z3875⟩,⟨(R u72 Z391 72),Z1397,Z2767,(R Z4000 u112 112)⟩,⟨Z620,(R (R Z1656 u95 95) u128 128),(R u63 (R u61 Z3137 61) 63),Z4074⟩,⟨(R u82 Z907 82),Z2025,Z3618,Z4158⟩⟩,⟨⟨(R u65 Z115 65),Z1213,(R (R Z2456 u47 47) u64 64),Z3935⟩,⟨(R u1 Z426 1),Z1428,(R (R Z2910 u119 119) u128 128),Z4023⟩,⟨Z694,Z1769,Z3324,(R (R Z4105 u103 103) u112 112)⟩,⟨Z960,Z2117,Z3686,Z960⟩⟩,⟨⟨(R u1 Z205 1),Z1267,(R u98 (R u82 Z2587 82) 98),Z3958⟩,⟨Z518,Z1481,Z2966,Z4040⟩,⟨(R (R Z748 u31 31) u47 47),Z1852,Z3462,Z4122⟩,⟨(R u82 Z1009 82),(R (R Z2193 u47 47) u59 59),Z3764,(R u82 Z1009 82)⟩⟩,⟨⟨(R u72 Z288 72),(R u82 Z1319 82),Z2678,(R Z3976 u79 79)⟩,⟨Z588,Z1534,(R u127 (R u123 Z3063 123) 127),Z4057⟩,⟨(R u72 Z820 72),(R u98 Z1937 98),Z3540,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u18 Z1077 18),Z2253,Z3830,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1181 u95 95) u119 119),Z2331,Z3921⟩,⟨(R u72 Z401 72),Z1401,Z2795,Z4009⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R u61 Z3149 61),(R Z4078 u126 126)⟩,⟨(R u82 Z914 82),Z2064,Z3635,Z4162⟩⟩,⟨⟨(R u65 Z126 65),Z1217,(R Z2461 u64 64),(R Z3940 u79 79)⟩,⟨(R u65 Z447 65),Z1437,(R u61 Z2919 61),Z4027⟩,⟨Z705,(R u34 Z1802 34),Z3333,(R Z4110 u103 103)⟩,⟨Z967,(R u34 Z2132 34),Z3706,Z967⟩⟩,⟨⟨(R u1 Z212 1),Z1280,(R (R Z2616 u55 55) u59 59),(R Z3963 u79 79)⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),Z2994,Z4044⟩,⟨Z778,Z1886,Z3467,Z4127⟩,⟨Z1026,Z2223,Z3774,Z1026⟩⟩,⟨⟨Z316,(R u82 Z1332 82),Z2692,(R (R Z3980 u79 79) u126 126)⟩,⟨Z599,(R Z1552 u126 126),Z3091,Z4061⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z3559,Z4145⟩,⟨(R u18 Z1089 18),Z2269,Z3854,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1187,Z2342,Z3925⟩,⟨Z406,Z1406,(R (R Z2880 u55 55) u64 64),Z4014⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R u61 Z3185 61),Z4091⟩,⟨Z926,Z2077,Z3642,(R Z4166 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R u72 Z1224 72),(R Z2538 u97 97),Z3945⟩,⟨Z455,Z1444,(R u123 Z2941 123),Z4031⟩,⟨Z717,(R u34 Z1813 34),Z3341,Z4114⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3722,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1290 18),(R u123 Z2640 123),(R Z3967 u79 79)⟩,⟨Z530,Z1514,(R u127 (R u123 Z3049 123) 127),Z4048⟩,⟨Z784,Z1905,Z3495,Z4131⟩,⟨Z1053,Z2229,Z3791,Z1053⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z1363 u31 31) u59 59),(R u61 Z2708 61),Z3984⟩,⟨Z612,(R (R Z1630 u31 31) u64 64),(R (R Z3096 u59 59) u64 64),Z4065⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1983 u47 47) u55 55),Z3577,Z4150⟩,⟨(R u82 Z1109 82),(R u61 Z2286 61),Z3862,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1200,Z2362,Z3930⟩,⟨(R u1 Z420 1),Z1421,Z2898,Z4018⟩,⟨Z664,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3318,Z4099⟩,⟨Z948,Z2097,Z3670,Z948⟩⟩,⟨⟨(R u72 Z184 72),(R u72 Z1228 72),(R u34 (R u18 Z2561 18) 34),Z3951⟩,⟨(R Z510 u66 66),(R u61 Z1465 61),(R u123 Z2954 123),Z4035⟩,⟨Z721,(R u98 Z1837 98),Z3445,Z4118⟩,⟨(R u82 Z998 82),(R u98 Z2161 98),Z3759,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),Z2655,(R (R Z3972 u79 79) u112 112)⟩,⟨Z542,Z1527,(R u127 (R u123 Z3056 123) 127),(R Z4053 u103 103)⟩,⟨Z796,(R u34 Z1918 34),Z3524,(R Z4136 u112 112)⟩,⟨Z1064,Z2236,Z3823,Z1064⟩⟩,⟨⟨(R u72 Z382 72),Z1381,(R (R Z2748 u119 119) u125 125),Z3988⟩,⟨Z616,Z1649,(R u63 (R u61 Z3127 61) 63),(R Z4070 u112 112)⟩,⟨(R u82 Z901 82),Z2014,Z3613,Z4154⟩,⟨Z1129,Z2320,Z3866,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1177 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3881⟩,⟨(R u72 Z395 72),Z1398,Z2768,Z4006⟩,⟨Z621,(R (R Z1657 u95 95) u128 128),(R u63 (R u61 Z3138 61) 63),Z4075⟩,⟨(R u82 Z909 82),Z2028,Z3619,Z4159⟩⟩,⟨⟨(R u65 Z116 65),(R u72 Z1214 72),(R (R Z2458 u47 47) u64 64),Z3937⟩,⟨(R u65 Z440 65),Z1432,Z2912,Z4024⟩,⟨Z695,Z1781,Z3325,(R Z4107 u103 103)⟩,⟨Z961,(R u34 Z2119 34),Z3688,Z961⟩⟩,⟨⟨(R u1 Z206 1),Z1268,Z2594,(R Z3960 u126 126)⟩,⟨Z519,Z1490,Z2977,(R Z4041 u112 112)⟩,⟨(R (R Z749 u31 31) u47 47),Z1854,Z3463,(R Z4123 u126 126)⟩,⟨(R u82 Z1011 82),(R (R Z2195 u47 47) u59 59),Z3765,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),Z2680,(R Z3977 u79 79)⟩,⟨Z590,Z1538,(R u123 Z3068 123),Z4058⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3542,Z4141⟩,⟨(R u18 Z1081 18),Z2258,Z3831,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,Z2332,Z3922⟩,⟨(R u72 Z402 72),Z1402,(R Z2804 u126 126),Z4011⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),(R u61 Z3182 61),(R Z4079 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,Z3637,Z4163⟩⟩,⟨⟨(R u65 Z127 65),(R u72 Z1218 72),Z2488,Z3942⟩,⟨(R u65 Z449 65),Z1438,(R u61 Z2930 61),Z4028⟩,⟨Z713,(R u34 Z1810 34),Z3335,(R Z4111 u103 103)⟩,⟨Z969,(R u34 Z2134 34),Z3716,Z969⟩⟩,⟨⟨(R u1 Z213 1),Z1285,(R (R Z2619 u55 55) u59 59),(R Z3964 u79 79)⟩,⟨Z525,(R (R Z1499 u95 95) u125 125),(R Z3012 u126 126),Z4045⟩,⟨Z780,Z1898,Z3488,Z4128⟩,⟨Z1048,Z2224,Z3784,Z1048⟩⟩,⟨⟨Z317,Z1337,Z2694,Z3981⟩,⟨Z605,Z1606,(R (R Z3092 u59 59) u64 64),Z4062⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),Z3560,Z4146⟩,⟨(R u82 Z1103 82),(R Z2270 u112 112),Z3858,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z88,Z1189,Z2343,Z3926⟩,⟨(R u1 Z411 1),Z1407,(R (R Z2881 u55 55) u64 64),(R Z4015 u126 126)⟩,⟨Z653,(R u98 Z1735 98),(R u61 Z3187 61),Z4093⟩,⟨Z935,Z2089,Z3644,(R Z4167 u126 126)⟩⟩,⟨⟨Z139,(R u72 Z1225 72),(R u34 (R u18 Z2551 18) 34),Z3946⟩,⟨Z486,Z1447,(R u123 Z2942 123),Z4032⟩,⟨Z718,(R u98 Z1826 98),Z3434,(R Z4115 u112 112)⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),Z3724,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),Z2647,(R (R Z3969 u79 79) u103 103)⟩,⟨Z531,Z1515,(R u127 (R u123 Z3050 123) 127),(R Z4049 u126 126)⟩,⟨Z787,(R u34 Z1906 34),Z3496,(R Z4132 u126 126)⟩,⟨Z1057,Z2230,Z3792,Z1057⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z1364 u31 31) u59 59),(R u61 Z2720 61),Z3985⟩,⟨Z613,(R (R Z1631 u31 31) u64 64),(R Z3123 u128 128),(R Z4067 u103 103)⟩,⟨(R u18 Z894 18),(R (R Z1984 u47 47) u55 55),Z3578,(R Z4151 u126 126)⟩,⟨(R u82 Z1113 82),(R u61 Z2296 61),Z3863,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1210,Z2364,(R Z3931 u112 112)⟩,⟨(R u1 Z421 1),Z1423,(R (R Z2906 u119 119) u128 128),Z4019⟩,⟨(R Z666 u79 79),Z1746,Z3319,(R Z4101 u126 126)⟩,⟨Z949,Z2103,Z3680,Z949⟩⟩,⟨⟨(R u72 Z185 72),Z1235,(R u98 (R u82 Z2577 82) 98),(R Z3952 u112 112)⟩,⟨Z512,(R u61 Z1466 61),Z2958,Z4036⟩,⟨Z723,(R u98 Z1839 98),Z3449,Z4119⟩,⟨(R u82 Z999 82),Z2170,Z3760,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2656,(R Z3973 u79 79)⟩,⟨Z546,Z1528,(R u127 (R u123 Z3057 123) 127),Z4054⟩,⟨(R u72 Z814 72),(R u34 Z1922 34),Z3525,(R Z4137 u112 112)⟩,⟨Z1065,Z2240,Z3826,Z1065⟩⟩,⟨⟨(R u72 Z383 72),(R Z1388 u95 95),(R (R Z2750 u119 119) u125 125),(R Z3994 u103 103)⟩,⟨Z617,(R Z1653 u95 95),(R u63 (R u61 Z3128 61) 63),Z4071⟩,⟨(R u82 Z902 82),Z2016,Z3614,Z4155⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3868,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1179 u95 95) u119 119),Z2329,Z3918⟩,⟨(R u72 Z399 72),Z1399,Z2782,Z4007⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3139 61) 63),Z4076⟩,⟨(R u82 Z910 82),(R u72 Z2053 72),Z3620,Z4160⟩⟩,⟨⟨(R u65 Z117 65),Z1215,(R (R Z2459 u47 47) u64 64),Z3938⟩,⟨(R u65 Z443 65),Z1433,(R u61 Z2917 61),(R Z4025 u112 112)⟩,⟨Z702,(R (R Z1795 u97 97) u103 103),Z3327,(R Z4108 u103 103)⟩,⟨Z962,(R u34 Z2122 34),Z3703,Z962⟩⟩,⟨⟨(R u1 Z207 1),Z1273,Z2604,(R Z3961 u79 79)⟩,⟨Z520,(R (R Z1495 u95 95) u125 125),Z2978,Z4042⟩,⟨(R (R Z750 u31 31) u47 47),Z1867,Z3464,(R Z4124 u112 112)⟩,⟨Z1021,(R (R Z2196 u47 47) u59 59),Z3771,Z1021⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2690,(R Z3978 u79 79)⟩,⟨Z593,Z1540,Z3071,Z4059⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z3543,Z4142⟩,⟨(R u18 Z1087 18),Z2259,Z3832,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1184,Z2333,Z3923⟩,⟨(R u72 Z404 72),Z1403,(R Z2805 u126 126),Z4012⟩,⟨Z650,(R u34 Z1720 34),(R u61 Z3183 61),Z4081⟩,⟨Z917,Z2067,Z3639,(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R u72 Z1222 72),Z2513,Z3943⟩,⟨(R u65 Z450 65),Z1439,(R u61 Z2931 61),Z4029⟩,⟨Z714,(R u34 Z1811 34),Z3337,(R Z4112 u103 103)⟩,⟨Z970,(R u34 Z2135 34),Z3719,Z970⟩⟩,⟨⟨(R u65 Z221 65),Z1287,(R (R Z2620 u55 55) u59 59),(R Z3965 u79 79)⟩,⟨Z528,Z1500,(R Z3017 u126 126),Z4046⟩,⟨Z781,(R (R Z1900 u97 97) u103 103),Z3489,Z4129⟩,⟨Z1051,Z2226,Z3787,Z1051⟩⟩,⟨⟨Z318,Z1341,Z2697,Z3982⟩,⟨Z606,(R (R Z1628 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4063⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1979 u47 47) u55 55),Z3572,Z4147⟩,⟨(R u82 Z1107 82),Z2276,Z3860,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1191,Z2344,(R Z3928 u103 103)⟩,⟨(R u1 Z414 1),Z1412,(R (R Z2883 u55 55) u64 64),(R Z4016 u126 126)⟩,⟨Z654,(R u98 Z1736 98),(R Z3203 u64 64),Z4095⟩,⟨Z936,Z2091,Z3661,Z936⟩⟩,⟨⟨(R u72 Z172 72),Z1226,(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨Z497,(R u61 Z1454 61),(R u123 Z2952 123),(R Z4033 u126 126)⟩,⟨Z719,(R u98 Z1828 98),Z3439,Z4116⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3756,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),Z2652,(R Z3970 u79 79)⟩,⟨Z532,Z1516,(R u127 (R u123 Z3051 123) 127),Z4050⟩,⟨Z790,(R u34 Z1910 34),Z3506,(R Z4134 u112 112)⟩,⟨Z1058,Z2233,Z3794,Z1058⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1366 u31 31) u59 59),Z2736,Z3986⟩,⟨Z614,Z1644,(R u63 (R u61 Z3125 61) 63),Z4068⟩,⟨(R u18 Z896 18),Z2011,Z3579,(R Z4152 u126 126)⟩,⟨(R u82 Z1115 82),Z2307,Z3864,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u72 Z1211 72),(R (R Z2381 u112 112) u126 126),Z3933⟩,⟨(R u1 Z423 1),Z1425,(R (R Z2907 u119 119) u128 128),Z4020⟩,⟨Z671,Z1751,Z3321,(R Z4103 u103 103)⟩,⟨Z950,Z2109,Z3683,Z950⟩⟩,⟨⟨(R u72 Z186 72),Z1260,(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨Z513,(R u61 Z1467 61),(R Z2963 u125 125),(R Z4038 u103 103)⟩,⟨Z735,(R u98 Z1840 98),Z3452,Z4120⟩,⟨(R u82 Z1000 82),Z2174,Z3762,(R u82 Z1000 82)⟩⟩,⟨⟨(R u72 Z275 72),(R u18 Z1306 18),Z2670,(R Z3974 u79 79)⟩,⟨Z547,Z1529,(R u127 (R u123 Z3061 123) 127),Z4055⟩,⟨Z815,(R u98 Z1932 98),Z3536,(R Z4138 u112 112)⟩,⟨Z1069,Z2241,Z3828,Z1069⟩⟩,⟨⟨(R u72 Z388 72),Z1394,(R (R Z2752 u119 119) u125 125),Z3995⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),(R u63 (R u61 Z3135 61) 63),Z4072⟩,⟨(R u82 Z903 82),Z2017,Z3616,Z4156⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3872,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1180 u95 95) u119 119),Z2330,(R Z3919 u79 79)⟩,⟨(R u72 Z400 72),Z1400,Z2783,Z4008⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3140 61) 63),Z4077⟩,⟨(R u82 Z912 82),(R u72 Z2056 72),Z3632,(R Z4161 u126 126)⟩⟩,⟨⟨(R u65 Z125 65),(R u72 Z1216 72),(R (R Z2460 u47 47) u64 64),(R Z3939 u126 126)⟩,⟨(R u65 Z446 65),Z1436,(R u61 Z2918 61),Z4026⟩,⟨Z703,Z1799,Z3328,(R Z4109 u103 103)⟩,⟨Z966,(R u34 Z2125 34),Z3704,Z966⟩⟩,⟨⟨(R u1 Z211 1),Z1274,(R (R Z2615 u55 55) u59 59),(R Z3962 u79 79)⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),Z2990,Z4043⟩,⟨Z777,Z1877,Z3465,Z4126⟩,⟨Z1023,(R Z2218 u111 111),Z3773,Z1023⟩⟩,⟨⟨Z315,(R u82 Z1328 82),Z2691,(R Z3979 u79 79)⟩,⟨Z594,(R Z1551 u126 126),Z3087,Z4060⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),Z3553,Z4144⟩,⟨(R u18 Z1088 18),Z2265,Z3848,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1186,Z2341,Z3924⟩,⟨(R u72 Z405 72),Z1404,Z2859,Z4013⟩,⟨Z651,(R u34 Z1723 34),(R u61 Z3184 61),(R Z4085 u112 112)⟩,⟨Z922,Z2068,Z3641,Z4165⟩⟩,⟨⟨(R u65 Z129 65),Z1223,(R Z2537 u97 97),Z3944⟩,⟨(R u65 Z452 65),Z1440,Z2932,Z4030⟩,⟨Z716,(R u34 Z1812 34),Z3339,(R (R Z4113 u103 103) u126 126)⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3721,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1288,(R u123 Z2635 123),(R Z3966 u79 79)⟩,⟨Z529,Z1513,(R u127 (R u123 Z3045 123) 127),Z4047⟩,⟨Z783,(R (R Z1901 u97 97) u103 103),Z3493,Z4130⟩,⟨Z1052,Z2228,Z3789,Z1052⟩⟩,⟨⟨Z320,Z1344,Z2700,Z3983⟩,⟨Z607,(R (R Z1629 u31 31) u64 64),(R (R Z3094 u59 59) u64 64),(R Z4064 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1982 u47 47) u55 55),Z3575,Z4148⟩,⟨(R u82 Z1108 82),(R u61 Z2284 61),Z3861,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1197,Z2345,Z3929⟩,⟨(R u1 Z417 1),Z1413,(R (R Z2884 u55 55) u64 64),Z4017⟩,⟨Z663,(R u98 Z1739 98),Z3317,Z4097⟩,⟨Z940,Z2096,Z3665,Z940⟩⟩,⟨⟨(R u72 Z174 72),(R u72 Z1227 72),(R u34 (R u18 Z2560 18) 34),Z3950⟩,⟨Z498,(R u61 Z1457 61),(R u123 Z2953 123),Z4034⟩,⟨Z720,(R u98 Z1836 98),Z3441,Z4117⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3758,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),Z2653,(R Z3971 u79 79)⟩,⟨Z541,Z1525,(R u127 (R u123 Z3055 123) 127),Z4051⟩,⟨Z793,(R u34 Z1916 34),Z3517,(R Z4135 u112 112)⟩,⟨Z1063,Z2235,Z3799,Z1063⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z1367 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),Z3987⟩,⟨Z615,Z1646,(R u63 (R u61 Z3126 61) 63),Z4069⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,Z3602,Z4153⟩,⟨(R u82 Z1120 82),Z2309,Z3865,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,Z2453,Z3934⟩,⟨(R u1 Z424 1),Z1426,(R (R Z2909 u119 119) u128 128),(R Z4022 u103 103)⟩,⟨Z678,Z1763,Z3323,(R Z4104 u103 103)⟩,⟨Z951,(R Z2114 u97 97),Z3684,Z951⟩⟩,⟨⟨Z194,Z1262,(R u98 (R u82 Z2586 82) 98),Z3956⟩,⟨Z515,Z1478,Z2965,Z4039⟩,⟨(R (R Z747 u31 31) u47 47),Z1850,Z3460,Z4121⟩,⟨(R u82 Z1007 82),(R (R Z2191 u47 47) u59 59),Z3763,(R u82 Z1007 82)⟩⟩,⟨⟨(R u72 Z287 72),(R u82 Z1316 82),Z2673,(R Z3975 u79 79)⟩,⟨(R Z564 u79 79),Z1532,(R u127 (R u123 Z3062 123) 127),(R Z4056 u112 112)⟩,⟨(R u72 Z817 72),(R u98 Z1936 98),Z3539,(R Z4139 u112 112)⟩,⟨Z1072,Z2242,Z3829,Z1072⟩⟩,⟨⟨(R u72 Z389 72),Z1395,Z2753,Z3996⟩,⟨Z619,(R (R Z1655 u95 95) u128 128),(R u63 (R u61 Z3136 61) 63),Z4073⟩,⟨(R u82 Z906 82),Z2019,Z3617,(R Z4157 u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3874,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
