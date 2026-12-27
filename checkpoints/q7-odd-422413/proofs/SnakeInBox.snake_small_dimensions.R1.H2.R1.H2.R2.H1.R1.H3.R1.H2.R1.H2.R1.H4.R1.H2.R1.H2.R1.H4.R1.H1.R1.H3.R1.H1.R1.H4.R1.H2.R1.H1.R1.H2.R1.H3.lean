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
private def s2386351 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14027432077) (lf 14362165334) (lf 9518817198302440800262)) (node (lf 47832447049751) (lf 136904835915945) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026919682631073954) (lf 3506491) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 35737953558553) (lf 10469457948) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 11208417415) (lf 1540279456911474710) (lf 15435907174) (lf 11208417415)) (node (lf 32437673631771) (lf 876591) (lf 32437673631771) (lf 32437673631771)) (node (lf 94569476931722) (lf 3408225) (lf 94569476931722) (lf 94569476931722)) (node (lf 1414163272303001642) (lf 1875998) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 112710479093899) (lf 119311441764505) (lf 112710479093899) (lf 112710479093899)) (node (lf 1288047087694594062) (lf 1693419988130136120) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 106114751783085) (lf 3506557) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115490054304) (lf 1335420) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 1543675923) (lf 1585320401323098144) (lf 1543675923) (lf 1543675923)) (node (lf 53330676293657) (lf 3490073) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416622771) (lf 10200834072) (lf 12416622771) (lf 12416622771)) (node (lf 5436416009) (lf 12885770304) (lf 5436416009) (lf 5436416009)))) (node (node (node (lf 1204363) (lf 53331750412365) (lf 15435874400) (lf 1204363)) (node (lf 819738705199775878) (lf 9150666052578913616040) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 127005875364007) (lf 3408193) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115288719541) (lf 15369207836) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 92919001325703) (lf 972895731106496662) (lf 15436054630) (lf 92919001325703)) (node (lf 10537361555) (lf 132506990739664) (lf 10537361555) (lf 10537361555)) (node (lf 15906218155) (lf 3309933) (lf 15906218155) (lf 15906218155)) (node (lf 68723570860061) (lf 16643981342) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1171471) (lf 136903762026649) (lf 1171471) (lf 1171471)) (node (lf 35736342749213) (lf 136905573990584) (lf 35736342749213) (lf 35736342749213)) (node (lf 106114751783057) (lf 85771570872336) (lf 106114751783057) (lf 106114751783057)) (node (lf 1679561) (lf 131953073193006) (lf 1679561) (lf 1679561))) (node (node (lf 7748434236364146507923) (lf 860261) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106113677893777) (lf 3359007) (lf 106113677893777) (lf 106113677893777)) (node (lf 12416622741) (lf 10201096216) (lf 12416622741) (lf 12416622741)) (node (lf 13490512009) (lf 14362001486) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 1006706695) (lf 132505178579089) (lf 1015904) (lf 1006706695)) (node (lf 101715094462613) (lf 132507057627309) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416524455) (lf 3178821) (lf 12416524455) (lf 12416524455)) (node (lf 136902151184567) (lf 10469916700) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1138699) (lf 1777753) (lf 1015914) (lf 1138699)) (node (lf 85837127663781805736280076) (lf 64329148424243) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1433647) (lf 3424633) (lf 1433647) (lf 1433647)) (node (lf 103915929829532) (lf 639011) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 95667176464522) (lf 120960373571738) (lf 95667176464522) (lf 95667176464522)) (node (lf 53328528793625) (lf 1711436585662906428) (lf 53328528793625) (lf 53328528793625)) (node (lf 132504104607917) (lf 9664315408) (lf 132504104607917) (lf 132504104607917)) (node (lf 1876173) (lf 14362001466) (lf 1876173) (lf 1876173))) (node (node (lf 1237015) (lf 1941733) (lf 1237015) (lf 1237015)) (node (lf 1368227) (lf 3522847) (lf 1368227) (lf 1368227)) (node (lf 1396146674501828630) (lf 10201374744) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14564270217) (lf 15435874382) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 13355786375) (lf 14430134419) (lf 16108003440) (lf 13355786375)) (node (lf 7969714099905612644488) (lf 925775) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15637881001) (lf 3424599) (lf 15637881001) (lf 15637881001)) (node (lf 106115288604825) (lf 475166) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 13624270987) (lf 66526963769429) (lf 13624270987) (lf 13624270987)) (node (lf 8117414157133615939724) (lf 134705476960436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96768768688270) (lf 3187075) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115557171361) (lf 1335402) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 7674566190327676371080) (lf 68725987057693) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 53328528777241) (lf 3326211) (lf 53328528777241) (lf 53328528777241)) (node (lf 1466419) (lf 131951059927056) (lf 1466419) (lf 1466419)) (node (lf 118210990497927) (lf 868410) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 47832447000599) (lf 127008761233574) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482915) (lf 3506487) (lf 1482915) (lf 1482915)) (node (lf 101167352135846) (lf 136349643374616) (lf 101167352135846) (lf 101167352135846)) (node (lf 1679437) (lf 16643981390) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1138823) (lf 5436465223) (lf 136353804124246) (lf 1138823)) (node (lf 118207768879251) (lf 136905372803273) (lf 118207768879251) (lf 118207768879251)) (node (lf 1368103) (lf 3522875) (lf 1368103) (lf 1368103)) (node (lf 66524816023607) (lf 105563585773596) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 13355901063) (lf 1540279456911376406) (lf 131956831289446) (lf 13355901063)) (node (lf 32437673615379) (lf 843855) (lf 32437673615379) (lf 32437673615379)) (node (lf 7315267629) (lf 3490145) (lf 7315267629) (lf 7315267629)) (node (lf 1414163272303001626) (lf 15435874334) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 95118293082253) (lf 136903762043081) (lf 95118293082253) (lf 95118293082253)) (node (lf 1288047087694561294) (lf 1693419987324829752) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 132503030849709) (lf 3539325) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115489988768) (lf 11677581358) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1812111379) (lf 1585320401323032608) (lf 1812111379) (lf 1812111379)) (node (lf 53330676293649) (lf 3522841) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685058227) (lf 95667712540696) (lf 12685058227) (lf 12685058227)) (node (lf 14027399367) (lf 131954281152576) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1335435) (lf 53331750412361) (lf 868448) (lf 1335435)) (node (lf 963870385950048390) (lf 7315742763) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127005338427527) (lf 3440961) (lf 127005338427527) (lf 127005338427527)) (node (lf 136901614297269) (lf 126454307012636) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 110511187370119) (lf 118761685926038) (lf 16107044970) (lf 110511187370119)) (node (lf 10537361547) (lf 132506990739632) (lf 10537361547) (lf 10537361547)) (node (lf 12685025453) (lf 3252619) (lf 12685025453) (lf 12685025453)) (node (lf 106115557138589) (lf 1015838) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 96216999387275) (lf 136903761928345) (lf 96216999387275) (lf 96216999387275)) (node (lf 53328528793629) (lf 136904768684216) (lf 53328528793629) (lf 53328528793629)) (node (lf 132504104607919) (lf 9663922192) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745097) (lf 12214452278) (lf 1745097) (lf 1745097))) (node (node (lf 86321931657363) (lf 893029) (lf 86321931657363) (lf 86321931657363)) (node (lf 106113677861009) (lf 3408159) (lf 106113677861009) (lf 106113677861009)) (node (lf 16443187381) (lf 10201186328) (lf 16443187381) (lf 16443187381)) (node (lf 14564335817) (lf 786510) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 2617319431) (lf 132505178546321) (lf 15436914790) (lf 2617319431)) (node (lf 119307280507029) (lf 130307430383788) (lf 119307280507029) (lf 119307280507029)) (node (lf 15637749927) (lf 3293509) (lf 15637749927) (lf 15637749927)) (node (lf 106115288703129) (lf 136349911810076) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1006739467) (lf 66526963769431) (lf 16644014200) (lf 1006739467)) (node (lf 6936696433977169445004) (lf 2007157) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 3154468903) (lf 3449251) (lf 3154468903) (lf 3154468903)) (node (lf 1441187618913452064) (lf 1335374) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 95667176464518) (lf 1810525) (lf 95667176464518) (lf 95667176464518)) (node (lf 35736342749201) (lf 1711436585126035516) (lf 35736342749201) (lf 35736342749201)) (node (lf 106114751733905) (lf 9664462864) (lf 106114751733905) (lf 106114751733905)) (node (lf 125358554317000) (lf 786490) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 17044108140563) (lf 2007269) (lf 17044108140563) (lf 17044108140563)) (node (lf 1400995) (lf 3359031) (lf 1400995) (lf 1400995)) (node (lf 1396146674501730326) (lf 15369175064) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15638012041) (lf 868430) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 10134610055) (lf 6241820693) (lf 1876082) (lf 10134610055)) (node (lf 7969822190145161576596) (lf 925743) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15637749897) (lf 3539287) (lf 15637749897) (lf 15637749897)) (node (lf 136902151184553) (lf 12885426206) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 7453250302387237781643) (lf 66526963769417) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8117414157133615890572) (lf 2039929) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96768768655502) (lf 3375485) (lf 96768768655502) (lf 96768768655502)) (node (lf 106115557105825) (lf 16107462768) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 7674638256168252850316) (lf 14832803997) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 53328528777233) (lf 3449251) (lf 53328528777233) (lf 53328528777233)) (node (lf 63225878470707) (lf 136349106503696) (lf 63225878470707) (lf 63225878470707)) (node (lf 127008023044231) (lf 1015866) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 30238650327059) (lf 1908841) (lf 30238650327059) (lf 30238650327059)) (node (lf 1417385) (lf 3522871) (lf 1417385) (lf 1417385)) (node (lf 101167352037526) (lf 10201563160) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241787981) (lf 1015886) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 1204359) (lf 5436465167) (lf 14362312790) (lf 1204359)) (node (lf 118207768879239) (lf 136905372803241) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617059377319) (lf 3350935) (lf 100617059377319) (lf 100617059377319)) (node (lf 66524279136281) (lf 10469621788) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13356032135) (lf 119311441649815) (lf 15435972710) (lf 13356032135)) (node (lf 32437673615371) (lf 647215) (lf 32437673615371) (lf 32437673615371)) (node (lf 11879686315) (lf 3514795) (lf 11879686315) (lf 11879686315)) (node (lf 1548349) (lf 868382) (lf 1548349) (lf 1548349))) (node (node (lf 112710479126669) (lf 119311441666201) (lf 112710479126669) (lf 112710479126669)) (node (lf 1318945) (lf 136905574121688) (lf 1318945) (lf 1318945)) (node (lf 106114751783081) (lf 3383707) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115221553312) (lf 11677728814) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 12013723795) (lf 1585320401054597152) (lf 12013723795) (lf 12013723795)) (node (lf 88521223381137) (lf 3244315) (lf 88521223381137) (lf 88521223381137)) (node (lf 16443154611) (lf 10201022488) (lf 16443154611) (lf 16443154611)) (node (lf 14564270279) (lf 639043) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1335443) (lf 53331750412305) (lf 16107044960) (lf 1335443)) (node (lf 84628054252200188107210772) (lf 1941613) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 6715398561535624495238) (lf 3522881) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115288719529) (lf 10469851164) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 110511187435657) (lf 118761685827734) (lf 933994) (lf 110511187435657)) (node (lf 51129237069845) (lf 132506990543024) (lf 51129237069845) (lf 51129237069845)) (node (lf 12684992653) (lf 3375481) (lf 12684992653) (lf 12684992653)) (node (lf 106115557073053) (lf 1335354) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 96216999387271) (lf 1810635) (lf 96216999387271) (lf 96216999387271)) (node (lf 18144022437905) (lf 1711436585663037532) (lf 18144022437905) (lf 18144022437905)) (node (lf 132503030849681) (lf 10939924496) (lf 132503030849681) (lf 132503030849681)) (node (lf 1876169) (lf 12214681654) (lf 1876169) (lf 1876169))) (node (node (lf 99516339658901) (lf 1876195) (lf 99516339658901) (lf 99516339658901)) (node (lf 88521156264080) (lf 3440927) (lf 88521156264080) (lf 88521156264080)) (node (lf 9002857885867424759956) (lf 117657945423896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638077641) (lf 827470) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1543626759) (lf 114912656949392) (lf 868453) (lf 1543626759)) (node (lf 101715094462601) (lf 925803) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416589993) (lf 3342661) (lf 12416589993) (lf 12416589993)) (node (lf 136902151184565) (lf 10469998620) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1812062219) (lf 53332287348761) (lf 1812062219) (lf 1812062219)) (node (lf 8117288054694580748428) (lf 68727597867123) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97318524510375) (lf 3506553) (lf 97318524510375) (lf 97318524510375)) (node (lf 1441187618913386528) (lf 1335392) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 114909770817679) (lf 68725987057749) (lf 114909770817679) (lf 114909770817679)) (node (lf 53328528793617) (lf 3162371) (lf 53328528793617) (lf 53328528793617)) (node (lf 132504104607913) (lf 15369109520) (lf 132504104607913) (lf 132504104607913)) (node (lf 56630687948871) (lf 1876026) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 30238650343447) (lf 127558852821190) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466531) (lf 3408183) (lf 1466531) (lf 1466531)) (node (lf 1396146124410372118) (lf 126454038577176) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8560262142083443769480) (lf 16107044942) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11208351879) (lf 7852433429) (lf 16644874360) (lf 11208351879)) (node (lf 7969822190145161576584) (lf 876647) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1400875) (lf 3318163) (lf 1400875) (lf 1400875)) (node (lf 136902151184537) (lf 639006) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 86321394720907) (lf 66526963769369) (lf 86321394720907) (lf 86321394720907)) (node (lf 18144022454295) (lf 1693419988130267224) (lf 18144022454295) (lf 18144022454295)) (node (lf 96218677297294) (lf 3391869) (lf 96218677297294) (lf 96218677297294)) (node (lf 869298094524989600) (lf 1335410) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 7674638256168252850312) (lf 14832738461) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 53330676293661) (lf 3514795) (lf 53330676293661) (lf 53330676293661)) (node (lf 98968060313746) (lf 85772107743256) (lf 98968060313746) (lf 98968060313746)) (node (lf 117661167575174) (lf 12885540928) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 30238650327047) (lf 136905372803303) (lf 30238650327047) (lf 30238650327047)) (node (lf 1482921) (lf 3359035) (lf 1482921) (lf 1482921)) (node (lf 100617260679318) (lf 10469228572) (lf 100617260679318) (lf 100617260679318)) (node (lf 5436448781) (lf 14362083414) (lf 5436448781) (lf 5436448781))))) (node (node (node (node (lf 1335431) (lf 1712209) (lf 1876064) (lf 1335431)) (node (lf 118209782161559) (lf 9150634525732254580904) (lf 118209782161559) (lf 118209782161559)) (node (lf 127005338443943) (lf 3375425) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524816023577) (lf 10469769244) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 84122371432583) (lf 118761685926086) (lf 136354877866086) (lf 84122371432583)) (node (lf 10404224881745549475850) (lf 1974385) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12684992683) (lf 3539297) (lf 12684992683) (lf 12684992683)) (node (lf 68723839311931) (lf 16107044894) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 112711552966797) (lf 136903762043033) (lf 112711552966797) (lf 112711552966797)) (node (lf 18144022470673) (lf 136905574121656) (lf 18144022470673) (lf 18144022470673)) (node (lf 132503030849705) (lf 83572547584016) (lf 132503030849705) (lf 132503030849705)) (node (lf 11953940565911115726914) (lf 11677810734) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 14161436819) (lf 15302680738) (lf 14161436819) (lf 14161436819)) (node (lf 106113677893785) (lf 3490077) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685090997) (lf 105563317338136) (lf 12685090997) (lf 12685090997)) (node (lf 15638012103) (lf 868419) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 89070240874630) (lf 53331750363153) (lf 16643981408) (lf 89070240874630)) (node (lf 84628054252200188107210760) (lf 110016382146554406048989228) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11879653543) (lf 3547567) (lf 11879653543) (lf 11879653543)) (node (lf 106115288719513) (lf 131951865233436) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 900812294115631238) (lf 118211594469526) (lf 16643981418) (lf 900812294115631238)) (node (lf 85837127663781805736280084) (lf 132506722107568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906349229) (lf 3408249) (lf 15906349229) (lf 15906349229)) (node (lf 105565801316524) (lf 12886237248) (lf 105565801316524) (lf 105565801316524))) (node (node (lf 79174434898054) (lf 1728667) (lf 79174434898054) (lf 79174434898054)) (node (lf 35736342749209) (lf 1711436585663037500) (lf 35736342749209) (lf 35736342749209)) (node (lf 106114751766673) (lf 105562780467216) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745101) (lf 639034) (lf 1745101) (lf 1745101))) (node (node (lf 117108525703317) (lf 1908965) (lf 117108525703317) (lf 117108525703317)) (node (lf 352291) (lf 3490079) (lf 352291) (lf 352291)) (node (lf 1396146674501828646) (lf 10201333784) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 15638143177) (lf 1876046) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 4764852231) (lf 14430150867) (lf 1876074) (lf 4764852231)) (node (lf 6789122479188201341064) (lf 925799) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879653513) (lf 3359063) (lf 11879653513) (lf 11879653513)) (node (lf 136901614280857) (lf 1335326) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 11476787339) (lf 66526426882073) (lf 11476787339) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 136355885383892) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96768768688294) (lf 3539321) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115557171377) (lf 868387) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 6493974569610265067656) (lf 68725987057741) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 53330676293663) (lf 3227907) (lf 53330676293663) (lf 53330676293663)) (node (lf 132504104607889) (lf 9664544784) (lf 132504104607889) (lf 132504104607889)) (node (lf 127008023060679) (lf 15435874362) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 47830836387863) (lf 127558852821158) (lf 47830836387863) (lf 47830836387863)) (node (lf 1859747) (lf 3424567) (lf 1859747) (lf 1859747)) (node (lf 101717107859607) (lf 10201415704) (lf 101717107859607) (lf 101717107859607)) (node (lf 13758980235) (lf 933966) (lf 13758980235) (lf 13758980235)))) (node (node (node (lf 13355835527) (lf 16443416725) (lf 1876092) (lf 13355835527)) (node (lf 7969822190145161560200) (lf 876623) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96218878664843) (lf 3375457) (lf 96218878664843) (lf 96218878664843)) (node (lf 136901614182553) (lf 786462) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 95118293049483) (lf 136903762043093) (lf 95118293049483) (lf 95118293049483)) (node (lf 1288047087694594070) (lf 1693419988130267192) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1450033) (lf 3416479) (lf 1450033) (lf 1450033)) (node (lf 106115490054320) (lf 16644333688) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 7674638256168252833928) (lf 53332555800609) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 53328528744465) (lf 3547567) (lf 53328528744465) (lf 53328528744465)) (node (lf 100067571941522) (lf 10200793112) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973352521) (lf 12885688384) (lf 5973352521) (lf 5973352521))) (node (node (lf 47830836371463) (lf 132506789404873) (lf 47830836371463) (lf 47830836371463)) (node (lf 1876141) (lf 3391803) (lf 1876141) (lf 1876141)) (node (lf 1515577) (lf 10940022812) (lf 1515577) (lf 1515577)) (node (lf 15906513101) (lf 126458199326806) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 65536 in
private def p2386351 : Prog := (q (q (q (q (q (q (q (q (w 0xc32174c34505d1 0xccc198430d85be 0x74a185c30b0663 0xd1417e4435848a) (w 0xbc616f82f085fb 0x108a21bc0850459 0xd4a211c295053a 0x8b2069c0d701a6)) (q (w 0xc1a0f5c1e303d6 0x6cc0d0843985fa 0x9da21dc0d7034e 0x91c165443d8212) (w 0xcf419f8320887f 0xc8e19283228883 0xbda221c1550389 0xcfc18442db85b6))) (q (q (w 0xcfc17f42f7867a 0xc261e0800e85ff 0x3a1d7c3af001d 0xeb400743b5876a) (w 0x10d61208434875b 0xbca222c109026d 0xc2c16042f3868a 0xc1e1798306888f)) (q (w 0xc6617683330631 0xd1418b43338446 0xd160a081c2862f 0xcf2224c317063d) (w 0xb74177433d867e 0xbbe0a0810085bb 0xcfe20f83c10201 0xf061d382990739)))) (q (q (q (w 0x8aa177c14505dd 0x52c0df444b8432 0x3c407a8178889b 0x11460b18178889f) (w 0xbba229c3330185 0xbbe227810908a2 0x113e1d182a30739 0x11461ce829f0749)) (q (w 0xffe1f482a307fd 0x2d21d9c3b3001d 0x7b4143445584ba 0x10aa0f6c2ad0556) (w 0x4ea22bc29d052e 0xe2a22cc105028a 0xe2e1eb83a30142 0xf5e1378273058d))) (q (q (w 0xf2621582a10791 0xf2414d8295078d 0xf14150840a8793 0x8a610b8228878b) (w 0x7d222dc2f70365 0x9c414941198232 0xb5619c82d48527 0x4820f8c1f1005d)) (q (w 0x6c40df4339824a 0x3ec07e845d82aa 0xb7e16f830288bf 0x68a181c2fd0675) (w 0x6340df446182b6 0xb2c0b582b888c7 0x59c0e142b9858a 0xb541884465838a))))) (q (q (q (q (w 0x2ca16ac1c70002 0xae2188c03f035a 0x772233c2c504e6 0x10d421b446983ca) (w 0x11ae03b80be886f 0xaba223c4470365 0x1124132446d84fa 0x39c0e044498446)) (q (w 0x3c08f810088df 0xcca08fc10b020e 0x11c62358077046a 0xcce0408333017d) (w 0x712105c20b04c9 0xc540e3447382a6 0x11d60138096862b 0xbea17bc2f705a5))) (q (q (w 0x8c11542fb861e 0x940ee4227844e 0xb1223bc27504ee 0xc4c0e342c584fa) (w 0xc4e0d281be838f 0x4320aec0f502b9 0x9cc15b410d81e2 0x99e07b826684e7)) (q (w 0x57a090c0f30241 0x9bc144415f81ea 0xa1e13782868513 0xa3a15bc0f30671) (w 0x6dc177428f84d6 0x47e079811e85df 0x216cc2d90001 0xc94170400185ae)))) (q (q (q (w 0xb8619282e685af 0x2171c30f05c5 0xc740e340018656 0xb6618282d8838f) (w 0x3a078c0f1001d 0x3dc00740f981f2 0x3ce079800e81ef 0x3a07ac0f5001d)) (q (w 0xef400742e7872e 0xc3e1dd800e860b 0x3a18ec37f001d 0xee40074325877e) (w 0x3e1a6800e8657 0x402003c0070201 0x34080400b8016 0x4061368266801b))) (q (q (w 0x3d2133c0d108e1 0x70a19cc00b000e 0xbdc0da434d835a 0xaa4157828d027e) (w 0x5fc189413f84fa 0xa3c0e3832885ef 0xa3e13e8476838f 0x9d2117c01f045d)) (q (w 0xf1a189c1d704fe 0x6ac0054329853e 0xe5e0ab81c486ff 0xee6168844104c1) (w 0xeee13c81e704ed 0x74a1dec1db0459 0xb1a1dfc25d04b6 0x6cc168817f0566)))))) (q (q (q (q (q (w 0xc9c190830d067a 0x9f409f820704c6 0xace22082d2827f 0x9dc13a80250219) (w 0x5ec0b0815c804b 0x8fc0e9410d82fa 0x79423b41618486 0x9240e941e584ea)) (q (w 0x6740e2423f8496 0x72c14182b88487 0x92e0ce82ca8493 0x6d2141c1a70365) (w 0x1dc22441b5834e 0x116c16842b981a2 0x4fe0d3813e858f 0x30a190c2b505a1))) (q (q (w 0x4bc0e143278102 0xa040cf82ca878f 0xa0615a8446833f 0x982194c3290785) (w 0xa7c1e542b38566 0x29416c43c3879a 0x50c09c44418146 0xa2e14582ce888f)) (q (w 0x4f609d82b70279 0xd3215bc07708a5 0x41c09b4449829e 0x36e06d837c820f) (w 0x114e07d814303d9 0x5ea07ac06501e9 0xf5c20e445b8212 0x5be0ad816e87af)))) (q (q (q (w 0x79e0f781e70459 0x7be00e801f04f1 0xd3a238c27d04ed 0xd3e1ef839b01aa) (w 0xf3c1ce80a10709 0x2c003830488f3 0x50419c43058836 0x1c1d64339828a)) (q (w 0x4da1d6c3d50016 0x2c00380f301e2 0x11f61d0800a88f7 0xb9a23fc3a1000d) (w 0xeb223ec47f08fa 0x3423d43ad801a 0xe84006847c88f7 0xabc0ff82928743))) (q (q (w 0x44409b447d8556 0xac04c447f822a 0x79e0f382868903 0x8600d80210275) (w 0xa7419481090745 0x73c10a43a38542 0xdc09044838396 0x44407d847f0276)) (q (w 0xb404c4111822a 0x121613e82aa88ff 0xdba109c21303a5 0x103a11bc233046e) (w 0x8de11b8379046a 0x100c1fe823d06d9 0x5940bc4237846e 0xde01b813682cb))))) (q (q (q (q (w 0x5ec0bc806502b9 0x6b40d583a080cb 0xde01b813a82bb 0xdb60aa81510741) (w 0xe7a142c28508f9 0xd3c069834b01c6 0x38e0e6824881a7 0xa12124c2350571)) (q (w 0xc029428581f6 0x3fc229405180a2 0x1044065839480a7 0xd3e1ea83ac8573) (w 0x482117c01b045d 0xde609b80370252 0xeb60c6818908f5 0xaaa149c1c90525))) (q (q (w 0x10a21eac26f04e2 0x8520eac3fb03aa 0x7b20f5c2af03d6 0x4ea1fec109020a) (w 0x5ea201c037009e 0x100e20184538036 0xa22143c293050d 0x712144c2770776)) (q (w 0x34192429382fe 0x121e20e80070016 0xeb2231c15508c5 0xad420f43ad84da) (w 0xc1220dc41d0836 0x341928309056a 0xc1620d80070016 0x1c005800d01ed)))) (q (q (q (w 0x3407840f784da 0xc260a6813881e3 0x11f200ec01d08a5 0x4240bc4287850e) (w 0x41e0a28106864b 0xcaa0b8c15b02e1 0x105c006800b000e 0x3400380f2882f)) (q (w 0x9613e802481e7 0x4da20dc3d508f5 0xed220ec103023a 0x107e005800d000e) (w 0xd941cc807707a1 0x334068835287a3 0x114e005800e819b 0xe7a203c407083d))) (q (q (w 0x6440bc40c98192 0xa9415083f2883f 0x122e0a481c28913 0xc52246c14f0385) (w 0x82a247c25704aa 0xa7c1f4420b8476 0x9e40f781dc87d3 0xfa420041dd8776)) (q (w 0x1214094847c8777 0x6ac0c9846e87d3 0x540ef82d48803 0x7f4019821d00c2) (w 0x2fc130826305a2 0xcec05880af0182 0xbf417082dd0646 0x28412c81a30602))))))) (q (q (q (q (q (q (w 0x84410940158352 0xdc01080f48067 0x86084845b02f2 0x4da030c3fd026d) (w 0x5e2057c0370242 0x192058c16302ce 0xad41ca4121820a 0x115c21041678722)) (q (w 0xa7c1fb41798846 0xb9405341df885a 0xa7421740018002 0x994107848e814f) (w 0x4bc095848483fb 0xa7c14a83f4841f 0x7ce0f9802e8423 0x84e1b5829f06ed))) (q (q (w 0x109a079c00b01e5 0x9f416540a7814e 0x1c0068452843b 0x96c03780b48597) (w 0xb76089806485a3 0x2c003800d0639 0x1c006830e85c3 0x4b405a42e58016)) (q (w 0x32c1c1412d835e 0xaae09782aa85fb 0xd22180c0cb0701 0x70a187c0cb01aa) (w 0xae41d5433b81d6 0xd2607583968573 0x36e18780db0695 0xe061ce80d506a1)))) (q (q (q (w 0xd9a063c0c7070d 0xd7a1c1c0d701a2 0xd72070c0d701c2 0xdf21aec0d10196) (w 0x3661ae835f01b2 0xfe2172c41905c9 0xd1a1aec36b047a 0xd74106835b047a)) (q (w 0xb2a106c26104c6 0x11e4235435b86aa 0x9641c9439186d6 0x53c0ab82e4872f) (w 0xe5e1cb843287ef 0x37e06a80df06bd 0x37c1a580d1068d 0xd2e0c6844281bf))) (q (q (w 0x6f2032c0b100c9 0x2c60d680e9029e 0xdfa1afc0e90891 0x1c078437f835a) (w 0x89423440f18016 0x100416540238046 0x89606a830f06aa 0xf4165c0ab0165)) (q (w 0xb861c482e0861f 0x70a07dc0fb08b9 0xfda155c1510556 0xf540f6435582a6) (w 0x71e13581c683db 0x3ca00ac0cb0029 0x63416e40f38252 0xca20f3c1e701fa))))) (q (q (q (q (w 0x63424480fd0242 0xa26084828884d7 0xca4135810102f2 0x424032426b8912) (w 0x63c226832880cb 0xe44151838a85bb 0xffc19b82f10182 0x29c11b82c308a2)) (q (w 0x3b402a82af04f6 0xe26024814b018a 0x7f21c5c3a30749 0xdc41b083690882) (w 0x1dc03f836f068e 0x30c06082cd07a2 0xcd4178833d0646 0x1de1608337065e))) (q (q (w 0x1fe216829d0849 0x10a203bc2b500ed 0xffa060c431053a 0xe2c03f80c100ee) (w 0x1241c480e9014e 0xa3409481370272 0x6240f683d508f6 0xca4226814b02fe)) (q (w 0xb7411b8463018a 0x77203bc48904d6 0x4240a5813b0202 0x9ac24480770652) (w 0x1fe14381ec80ef 0x29e20482a307d5 0x103c21983970565 0xb3c12c81668183)))) (q (q (q (w 0xadc1ba416785a6 0x99410282030546 0xd0417883230722 0x113c1ff81670686) (w 0x59e14680c5014e 0xf6c05081d504cd 0x10141ca83ab06f6 0xa3406081670822)) (q (w 0x6ec0d280c503da 0x1dc0dc845f046e 0x100c22c40c184d6 0x6ac0d6847b020a) (w 0x6ec1ea80c101d2 0x6e4244832900ca 0x1fa060c26b00ee 0x41622f81ed025e))) (q (q (w 0xca403280c101ce 0x122403b81b90376 0x6240e0406584d6 0xa2413680f705de) (w 0xe7a03bc141028a 0x30606d8353018e 0x5e203bc07702f1 0x70c0d88127088a)) (q (w 0x11ea063c07708ca 0xb9414482970826 0x7140d6818d075a 0x31c03b84650386) (w 0x1de03284890652 0xca40a584650835 0x49c03040c78696 0x5440e18329025e)))))) (q (q (q (q (q (w 0x19403b80c701fe 0x8cc20240618912 0x6b41a240658822 0x52c082844c80ef) (w 0x1fc08980ae81ff 0x1224194407f88fa 0x41607e8120815f 0x44e0d68141037d)) (q (w 0x4860c681450041 0x3ee07e818d01f5 0xaba07ec29f07e1 0x4e407681e700aa) (w 0xde4094818f02ee 0x3ec0f6807f01fe 0x9ac03080af0296 0x5dc0f381ea81db))) (q (q (w 0x14c089829106f2 0x412029c14b00fe 0x3a4029407f831a 0x9ac057806101da) (w 0x14c1e380c680a7 0x52c098807f03da 0x13a029c26b015e 0x70c02a810103de)) (q (w 0x11ec0798127055a 0xdc09080210312 0x14c08481370276 0x9ac057814b07aa) (w 0x14e0a281c4806f 0x1861c180e10735 0x43203fc0d7074d 0x25a033c17d00ce)))) (q (q (q (w 0xeea063c06b01ca 0x3b611882330456 0xdf2079c2fd0735 0x37607980dd01ae) (w 0xe72079c0d705cd 0xeba07dc3dd01ae 0x7c404b40f381e6 0x12c184409b8136)) (q (w 0x41615a83b881ff 0x43614e82a307e5 0x3f608680fd0841 0xa12089c27d03c9) (w 0x9413e8277021e 0x84414c842a804b 0x4861bc82ac821f 0x6e00f801b0459))) (q (q (w 0x37c1b780cd073d 0x3361128406803f 0xf8206fc0fb07d5 0x3ee1d2840b01ae) (w 0x49e1ee829f07c1 0x844087c10f07e5 0x14e0cc80528253 0xe1a098c1d9086d)) (q (w 0x32606e83df0192 0x4de1f5829f0815 0x59e03580830131 0x122a025c04b01e5) (w 0x42c13c40e981d2 0xa7c217417783b6 0xa7c218417d87f2 0xc0c190418987f6))))) (q (q (q (q (w 0x52c194418d8346 0x66c0ca847a831f 0x2d601e80b4832b 0x5960c581650591) (w 0xb520c5c10104f1 0x2fa0cdc21b00c6 0x18e039808d00c6 0xf7a039c3190441)) (q (w 0x9d20d1c061019e 0x1720d8c47703c6 0x10320dcc04d004e 0xa2c0d040d781ae) (w 0xa0a0ddc2ff067a 0x11fa0dfc171060e 0x68c1cf41c181ca 0x88a0d1c06106de))) (q (q (w 0xfca03cc23500f2 0xfc20eac3f5052a 0xdc0c88021021a 0x4360ea80af0296) (w 0x3ac0a981990379 0x7340e4813083ab 0x6640c980068263 0x76e13e847c8393)) (q (w 0xca4086c2a50219 0x3d400e813c83bb 0x644084832508b6 0x760ee8179006e) (w 0xce40b280230315 0x107c0bd80af0042 0xdc0c882bb07ae 0x760bc801d0012)))) (q (q (q (w 0x5e400e810903b9 0x8e10781da803b 0xca40a5802101f9 0x7401b8191021a) (w 0x8609680b6803b 0x13a01bc0e700ed 0x322002c0050012 0x31a027c0c50172)) (q (w 0x10d40b340c78106 0x1a6041806881eb 0x43600f84010181 0x4b604e81690131) (w 0xbfc0b882f708c1 0x4f617682db05d6 0x11b20b2c18f08d9 0x66a0b3c48503fe))) (q (q (w 0x46c0f9416983c2 0x35e06b83a68237 0x3c607880f708e1 0x3de0d581ad0019) (w 0x14a0bcc27d07d1 0x10740d0417b81ce 0xbec16f818b82de 0x3841b7418f82b6)) (q (w 0x1194088847a81c3 0xa841b18149038a 0x3141b9835f06ee 0x36400f80e106ce) (w 0x4f405f40d986de 0x3860728454817f 0x8e0a580230899 0x446094827d01f9)))))))) (q (q (q (q (q (q (q (w 0x4f61e7829f07b1 0x4d6238813502f1 0xe920c8c2a10651 0x920cdc38d0196) (w 0x6ba012c1670296 0x1404441db8256 0xafc18581b2800b 0x43406941dd8306)) (q (w 0x64c0cc800a83c3 0xed406a800e83c7 0x1ce03980c2801f 0x62a061c1010361) (w 0x68409e418b82b6 0x6c60ba82f505fe 0x3c2014c029012d 0x50c10e82c502d6))) (q (q (w 0x60c0d94143828e 0xa3c08980e2828f 0x44e0a5846c81c7 0x12240be81650251) (w 0x106414c83ee82cb 0x6ce15283ee82d7 0xca20f2c14d0429 0x7941ea41b38366)) (q (w 0x9bc0e881cd0552 0x5ae0b581b304e2 0x2d20d9c0f30769 0x19421940b581ca) (w 0x3e00782e680cb 0x7361cc80d106c9 0x10d402080e708a9 0x22c04980ab02d6)))) (q (q (q (w 0x10600e80030112 0x39c045c1170389 0x740018089012a 0x45e0b5837e8127) (w 0x740af827302d9 0xbc08d81cb0496 0x2cc01f800b007a 0x39c04a8093022e)) (q (w 0x10400e80030112 0xc440f1402f82d6 0x224073802f013e 0x5ac020801d0006) (w 0x2e4126803a805f 0xfc09280b100a2 0xee07381bd0282 0x1b400581450791))) (q (q (w 0x5ac0738091037a 0x22401780910076 0xf22017c01d0006 0xc04480e700a6) (w 0x2ac0178117003a 0x39c0cc8442805f 0x10608b846e8077 0x2440f1803f0595)) (q (w 0xbc01d81170082 0x74001808901ce 0xdc23d400382d6 0xad4032402f82d6) (w 0x74a01bc2bf0586 0x5ac21a403b82d6 0x1060b5811e807f 0x2a006c16b0019))))) (q (q (q (q (w 0x5ac003400b82d6 0x1460b58160800f 0x8fa032c16b077d 0x5ac23d408982d6) (w 0xce0b580328123 0x722049c16b0329 0x5ac078409582d6 0x2c60b580f6813f)) (q (w 0x50a059c16b01e9 0xa5420640e782d6 0x5a404740f18816 0xf9207ac1fb011a) (w 0x100401740f7853e 0x2a405b402f82f6 0x3dc1f3411b80ca 0x3ae075824281ef))) (q (q (w 0x99208fc0330559 0x120c23341258466 0x6a4082414388da 0x91c225410584b2) (w 0x32c206415f8106 0xf8a0b0c38f074e 0x33c0df40d781ae 0xb62067c18100ea)) (q (w 0x3dc18a416981ee 0x5b607b81c682d7 0x520bdc0f7091d 0x3dc000401581ee) (w 0x3d607b80f48003 0xa03fc07f07c5 0x61407a40038012 0x9f407381428013)))) (q (q (q (w 0x18c008800081cf 0xdaa000c035011e 0x1142008c3f9030a 0x52c017403581a2) (w 0xd6414c8350805f 0xe02031c3c101aa 0x18c0178329054a 0x4cc194401f803e)) (q (w 0x7c06d40638342 0x12e026804a803f 0x16c0dc803d01e5 0x12c06e8061018a) (w 0x12e069803301a6 0x622026c1710279 0xbcc19682c1056a 0x1142026c185009a))) (q (q (w 0x51a026c04d00ea 0x4b202dc4610872 0x12a030c085004e 0xc041cc404b829a) (w 0x4dc01a80d881b7 0x3660cc81c4806b 0x31401a80dd82a6 0x6ac0d6833e81e7)) (q (w 0x4b619d803481ef 0xb0419781bb0655 0x5fc0ce8487060a 0x97c0e28007034a) (w 0xd3c20381df02b6 0x6b408b80b101ee 0xf0c062812d0356 0x2c60798035003a)))))) (q (q (q (q (q (w 0x2f417d829302e1 0x121c190818d0686 0xd3c0ef815b01d6 0x6ac0d6815d01ee) (w 0x741e18035034a 0xcec05880f3018a 0x21423a40b1806a 0x31c016811a817b)) (q (w 0xc3c07c40c780da 0x64c03680bd018e 0x31e14d8354817b 0xca40628035017a) (w 0x31a05ec0b10292 0x52419480bd0356 0x32c20340b18162 0x75424682e10742))) (q (q (w 0x2f60588035018a 0xb7c0b7818b00c5 0x56c190834305f6 0xae406d825903be) (w 0x5fc0ce81b70752 0x69401a801d0786 0x2c41be839f017a 0x3140a781c480c7)) (q (w 0x11cc1d040bd80c6 0x18e03180bd018a 0xe1205ec19b0815 0x2f409b80cb053e) (w 0xd22031c0b100c6 0x2f601a80630326 0x18e03180c508c9 0x2c405e829b02c1)))) (q (q (q (w 0x18e03181490652 0xa400340b1821a 0x3a014c085012a 0x30401a80830006) (w 0x3340ae400380c6 0x25606081ad0332 0x30405580a9001d 0x26c0458096817b)) (q (w 0x6b40148003012a 0x18c0608035018a 0x8a401d408b8162 0xfc04c802b0032) (w 0x2f40428029008e 0x31404580b70176 0x2c403180c1006a 0x91404284808033))) (q (q (w 0x2640f4822c8053 0x19412280290006 0x18c0608035018a 0x35420340038032) (w 0x5540a8836d06b6 0x1c005800e8033 0x31400c80d90017 0x30401a800300d6)) (q (w 0x3141a680b100c6 0x18c06080b10032 0x3e0eb803a8007 0xc0788063003d) (w 0x17410080568007 0x32409880648033 0x8ba00fc0030346 0xfc0228059049e))))) (q (q (q (q (w 0x68c01380c50192 0x76a014c00301a6 0xa407080b900da 0x31401f804500be) (w 0x34c01380c9003e 0x46200fc0030346 0x10c01d800703b2 0x6c02c4029808a)) (q (w 0x26404e806f0052 0x214013801f00c2 0x3140d180c901a6 0xc069401f8006) (w 0xa401381a28053 0x93c02740278006 0x1c0958201044e 0x64030809d022a))) (q (q (w 0x1bc00d81310076 0x68c01380850132 0xc069801f0192 0x4c401d825d018a) (w 0x314042809900de 0xc06481a3004e 0x6614a80d6800f 0xcc06f829901ad)) (q (w 0x68c06980070482 0x942003c003003e 0x6200dc2190152 0x76c0d7812f023e) (w 0x2d416880b900da 0x6cc01e80ab01f6 0x68c00380c50036 0x6e00180d30192)))) (q (q (q (w 0x9fc0eb803303e9 0xb414c80a7081a 0xc06f80d30346 0x1fc0258328803f) (w 0x34c00f8299054a 0xfc12d800301be 0x6c0d1806504ba 0x70200fc0030192)) (q (w 0x20c0358065007e 0x68c00d825d003e 0x6e00180d30192 0xb402c80330031) (w 0x7dc16880fb0076 0x68c062803d0072 0x6600180d30192 0x974032802d0165))) (q (q (w 0x2dc0b18020803f 0x1ac10c8069003e 0x1c06280190366 0xc06980c90346) (w 0x2ac05481b28033 0xc064801b0032 0x3fc1944003800e 0xddc06883a4800f)) (q (w 0x6b406e84168033 0x6e07d80c50356 0x3140de8157021d 0xcea00fc0fb0036) (w 0x7c0c98417029e 0x6407d801b03aa 0xd5c06a83a48033 0x10c200cc19b0032))))))) (q (q (q (q (q (q (w 0xe341ec815b002a 0x12240948329005e 0x741e68415076e 0x11f200dc1df074a) (w 0x4440a580e706be 0x541c6812901fa 0x10c420a83b7074a 0xf340ef83d902b6)) (q (w 0xddc11e842f003a 0x44a00ac2310036 0x10ac210827d0186 0x7e1f982990546) (w 0xaac10a80550271 0xc4c012813508fa 0x7407e811102ca 0x404087814b0576))) (q (q (w 0x1340ef401f803e 0xddc00f842f002a 0x2bc00e83cd0036 0x6e0d38280802b) (w 0x5cc13080130011 0xb8c17d831f011e 0x92418d8317014a 0x982004c0790666)) (q (w 0xc7c0468001015a 0xc6c18b82f105c6 0x1e419982b70012 0xa7c06f4001830a) (w 0x34005400981f6 0x21c03380ec8017 0x4e0d3805a801b 0x361fc800d06b9)))) (q (q (q (w 0x7e104825704c5 0x8ec134816902f5 0x29405180ef00fa 0x6fc14081dd058e) (w 0x69c15a80130876 0x8cc00683ba8027 0x48c0b6400d87f2 0xb3c00f820b04aa)) (q (w 0xcf419181b50642 0xcdc1978335061a 0xeea00fc2b5034e 0x8cc22d8377010e) (w 0xafc15e817f030e 0x10f413d829f003e 0x6ea00fc2b50202 0x5fc197832502b2))) (q (q (w 0xfcc006801b057a 0x6240d382b5003e 0x40421e810904f6 0x4a4153813d02fa) (w 0x622006c4890652 0xf0c0ad81830026 0x5f409b813d001a 0x3f40ef81270012)) (q (w 0x8b410b800e801b 0xac415e400f8456 0xabc081827b02ea 0xc7c09282070242) (w 0xbb4174833105b6 0x8cc040832700e6 0x83407a82648027 0x5c07482d70646))))) (q (q (q (q (w 0x5d400081a505f2 0x40c1b580110362 0x4e409d802f023a 0x1241f683b108f2) (w 0x541198013053e 0x2fc052815b02fa 0x122419480810296 0x4f4094801d0786)) (q (w 0x3a000c3bb026e 0xbc1944011807e 0xfec08283850912 0xf2c1fc807506d6) (w 0xbc23c4013803a 0x52c02680bf06d6 0x4a40ef8013015e 0x4e1fc801d0796))) (q (q (w 0x5ac1d9803102d1 0xef411581f90432 0x1c403d807d0022 0x2fa008c3b107da) (w 0x2bc0a5802f08f2 0xd7411d82390022 0xf2c1fc80130462 0x4a40ef8001003a)) (q (w 0x4614f80148003 0x4dc0088001079d 0x3c02a80048003 0x111c071817700a2) (w 0x4040b381790556 0x52c089819d0126 0x9f400e80af0046 0x2a000c0010252)))) (q (q (q (w 0x5140a4814103c2 0x242002c0c5038a 0x1004029800b0292 0xf12005c0c500ee) (w 0x3e00081910032 0x6b413d80370725 0x41c04882ab041e 0x11840d080a1023a)) (q (w 0x63c17a833705fe 0x11940bf81a502e2 0x3c0a580050386 0xf0c04080c502b6) (w 0x400183bb003a 0xa941e740038252 0x36c0e6800b0652 0x77c000800307a6))) (q (q (w 0xca2000c45101fa 0x10419440038216 0x2e21e8328800b 0x27a007c0e70651) (w 0x22410e819f032e 0x91c0e784668023 0x1142008c27d0022 0x2ea006c001001a)) (q (w 0x83c021821f01ca 0x44162800f08ce 0x1a008c27d048e 0x65c007831d000a) (w 0x10fc123815f0022 0x11c407180030426 0x3413e8101019e 0x11440c4812901fa)))))) (q (w 0x77c09e8001024e 0x4f409f825304b2 0x40c48127026e 0x2400680fd0252) (w 0x2a000c4890002 0x9f400083c30202 0x3f400684890252 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2386351 : (runProg 5 (evenMask 217) (s2386351,get4 s2386351 0) p2386351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h95 h97 h103 h109 h112 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2386351 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1944 98),(R Z4119 u117 117),(R (R u1 Z18 1) u2 2)⟩,⟨Z531,Z2682,Z531,Z531⟩,⟨(R u82 (R Z916 u66 66) 82),Z3595,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1400,(R Z3945 u93 93),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z2193 u47 47) u59 59),(R Z4153 u117 117),(R u65 Z128 65)⟩,⟨Z621,(R u63 (R u55 Z2821 55) 63),Z621,Z621⟩,⟨(R (R Z1074 u93 93) u117 117),Z3759,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z3974 u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z282,Z2253,Z282,Z282⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z3094 u59 59) u64 64),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1210,Z3878,Z1210,Z1210⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z4016 u126 126),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2458 u47 47) u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z796,Z3437,Z796,Z796⟩,⟨(R u82 Z1316 82),Z3920,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1812 34),(R Z4074 u117 117),(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2013,(R Z4135 u112 112),(R u65 Z28 65)⟩,⟨(R Z559 u79 79),Z2699,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z961,Z3615,Z961,Z961⟩,⟨Z1421,Z3954,Z1421,Z1421⟩⟩,⟨⟨Z175,(R Z2218 u111 111),(R Z4157 u126 126),Z175⟩,⟨(R u109 Z651 109),(R (R Z2906 u119 119) u128 128),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u82 Z1109 82),Z3816,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1510,(R Z3979 u79 79),Z1510,Z1510⟩⟩,⟨⟨Z300,Z2265,Z300,Z300⟩,⟨Z780,(R (R Z3120 u123 123) u128 128),Z780,Z780⟩,⟨Z1216,Z3896,Z1216,Z1216⟩,⟨(R u98 Z1735 98),Z4030,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z455,(R u34 (R u18 Z2557 18) 34),Z455,Z455⟩,⟨Z817,Z3460,Z817,Z817⟩,⟨(R u82 Z1328 82),Z3926,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1829 98),(R Z4103 u103 103),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2053,(R (R Z4140 u112 112) u126 126),(R u1 Z89 1)⟩,⟨Z594,Z2795,Z594,Z594⟩,⟨(R u82 Z998 82),Z3632,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1427,(R Z3958 u121 121),Z1427,Z1427⟩⟩,⟨⟨Z194,Z2223,(R (R Z4161 u117 117) u126 126),Z194⟩,⟨Z695,Z2922,Z695,Z695⟩,⟨Z1129,Z3860,Z1129,Z1129⟩,⟨(R (R Z1551 u93 93) u126 126),(R Z3993 u103 103),(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R u109 Z2324 109) u111 111),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z784,(R (R Z3200 u61 61) u64 64),Z784,Z784⟩,⟨Z1223,(R Z3906 u103 103),Z1223,Z1223⟩,⟨(R u98 Z1740 98),(R Z4054 u93 93),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z512,(R u98 (R u82 Z2586 82) 98),Z512,Z512⟩,⟨(R u82 (R u65 Z859 65) 82),Z3467,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3932,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1840 98),(R Z4108 u103 103),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z2103 109),Z4146,(R u65 Z118 65)⟩,⟨Z613,(R u63 (R u55 Z2814 55) 63),Z613,Z613⟩,⟨(R u82 Z1011 82),Z3719,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1437,(R (R Z3965 u79 79) u93 93),Z1437,Z1437⟩⟩,⟨⟨(R u65 Z233 65),Z2235,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z721,(R (R Z3016 u121 121) u126 126),Z721,Z721⟩,⟨(R (R Z1179 u95 95) u119 119),Z3866,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1644,(R Z4008 u117 117),Z1644,Z1644⟩⟩,⟨⟨Z401,Z2345,Z401,Z401⟩,⟨Z790,Z3327,Z790,Z790⟩,⟨Z1235,Z3914,Z1235,Z1235⟩,⟨Z1781,(R (R Z4060 u93 93) u117 117),Z1781,Z1781⟩⟩,⟨⟨Z522,(R (R Z2646 u119 119) u123 123),Z522,Z522⟩,⟨(R u82 Z903 82),Z3578,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3938,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1905,(R Z4112 u103 103),Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u55 Z1964 55),Z4122,(R u65 Z24 65)⟩,⟨Z542,Z2690,Z542,Z542⟩,⟨Z917,Z3596,Z917,Z917⟩,⟨Z1401,Z3946,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z2195 u47 47) u59 59),Z4154,(R u65 Z129 65)⟩,⟨Z630,(R u63 (R u55 Z2823 55) 63),Z630,Z630⟩,⟨(R u18 Z1089 18),Z3762,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3975 u79 79),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z287,Z2257,Z287,Z287⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z3096 u59 59) u64 64),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1212,Z3879,Z1212,Z1212⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4022 u103 103),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2459 u47 47) u64 64),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z797,Z3439,Z797,Z797⟩,⟨(R u82 Z1319 82),Z3922,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1826 98),Z4075,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2016,(R (R Z4136 u112 112) u117 117),(R u65 Z29 65)⟩,⟨(R Z564 u79 79),(R u55 Z2704 55),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z962,Z3616,Z962,Z962⟩,⟨Z1424,Z3955,Z1424,Z1424⟩⟩,⟨⟨Z176,(R (R Z2219 u111 111) u123 123),(R Z4158 u117 117),Z176⟩,⟨(R u109 Z653 109),(R (R Z2907 u119 119) u128 128),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u82 Z1113 82),Z3854,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1538,(R (R Z3980 u79 79) u126 126),Z1538,Z1538⟩⟩,⟨⟨Z329,Z2269,Z329,Z329⟩,⟨Z781,(R (R Z3122 u123 123) u128 128),Z781,Z781⟩,⟨Z1217,(R Z3897 u79 79),Z1217,Z1217⟩,⟨(R u98 Z1736 98),(R Z4038 u103 103),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z486,(R u34 (R u18 Z2560 18) 34),Z486,Z486⟩,⟨Z820,Z3462,Z820,Z820⟩,⟨(R u82 Z1329 82),(R Z3928 u103 103),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1836 98),(R (R Z4105 u103 103) u112 112),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2056,Z4142,(R u1 Z91 1)⟩,⟨Z595,(R (R Z2804 u117 117) u126 126),Z595,Z595⟩,⟨(R u82 Z1000 82),Z3639,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1432,Z3959,Z1432,Z1432⟩⟩,⟨⟨(R u1 Z195 1),Z2229,(R Z4167 u126 126),(R u1 Z195 1)⟩,⟨Z718,Z2965,Z718,Z718⟩,⟨(R u55 Z1142 55),Z3861,(R u55 Z1142 55),(R u55 Z1142 55)⟩,⟨(R (R Z1629 u31 31) u64 64),(R Z3994 u103 103),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2329,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z785,(R (R Z3201 u61 61) u64 64),Z785,Z785⟩,⟨Z1225,(R Z3909 u112 112),Z1225,Z1225⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z4056 u93 93) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z513,(R u98 (R u82 Z2587 82) 98),Z513,Z513⟩,⟨(R u82 (R u65 Z862 65) 82),Z3572,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3933,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1841 98),(R (R Z4109 u103 103) u117 117),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z2135 34),(R Z4148 u121 121),(R u65 Z125 65)⟩,⟨Z614,(R u63 (R u55 Z2815 55) 63),Z614,Z614⟩,⟨(R u82 Z1012 82),Z3724,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1438,(R Z3966 u79 79),Z1438,Z1438⟩⟩,⟨⟨Z244,Z2240,Z244,Z244⟩,⟨Z723,Z3071,Z723,Z723⟩,⟨(R (R Z1180 u95 95) u119 119),Z3873,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1646,Z4010,Z1646,Z1646⟩⟩,⟨⟨Z403,(R u109 Z2362 109),Z403,Z403⟩,⟨Z792,Z3333,Z792,Z792⟩,⟨Z1248,Z3916,Z1248,Z1248⟩,⟨Z1792,(R (R Z4064 u93 93) u126 126),Z1792,Z1792⟩⟩,⟨⟨Z524,Z2647,Z524,Z524⟩,⟨(R u82 Z906 82),Z3579,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3939 u126 126),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1916 34),(R (R Z4113 u103 103) u126 126),(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u55 Z1968 55),(R Z4123 u126 126),(R u65 Z25 65)⟩,⟨Z547,Z2691,Z547,Z547⟩,⟨Z948,Z3613,Z948,Z948⟩,⟨Z1404,(R Z3949 u103 103),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z130 65),Z2205,(R Z4155 u121 121),(R u65 Z130 65)⟩,⟨Z632,(R u63 (R u55 Z2826 55) 63),Z632,Z632⟩,⟨(R u82 Z1103 82),Z3763,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1500,(R (R Z3976 u79 79) u117 117),Z1500,Z1500⟩⟩,⟨⟨Z288,Z2258,Z288,Z288⟩,⟨Z777,(R (R Z3118 u123 123) u128 128),Z777,Z777⟩,⟨Z1213,Z3881,Z1213,Z1213⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z4025 u112 112),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2460 u47 47) u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z814,Z3445,Z814,Z814⟩,⟨(R u82 Z1323 82),(R Z3924 u93 93),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1827 98),(R Z4079 u103 103),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2020,(R Z4137 u112 112),(R u65 Z31 65)⟩,⟨Z588,Z2753,Z588,Z588⟩,⟨Z964,Z3619,Z964,Z964⟩,⟨Z1425,(R Z3956 u117 117),Z1425,Z1425⟩⟩,⟨⟨Z185,(R (R Z2221 u111 111) u123 123),(R (R Z4159 u117 117) u121 121),Z185⟩,⟨Z678,(R (R Z2909 u119 119) u128 128),Z678,Z678⟩,⟨(R u82 Z1119 82),Z3858,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1540,(R Z3986 u93 93),Z1540,Z1540⟩⟩,⟨⟨Z332,(R u125 (R u109 Z2310 109) 125),Z332,Z332⟩,⟨Z782,(R (R Z3198 u61 61) u64 64),Z782,Z782⟩,⟨Z1218,Z3899,Z1218,Z1218⟩,⟨(R u98 Z1737 98),(R Z4045 u117 117),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z497,(R u98 (R u82 Z2577 82) 98),Z497,Z497⟩,⟨(R (R Z825 u79 79) u112 112),Z3463,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1337,Z3929,Z1337,Z1337⟩,⟨(R u98 Z1837 98),(R Z4106 u103 103),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2059 u103 103) u112 112),(R Z4143 u117 117),(R u1 Z99 1)⟩,⟨Z599,(R u63 (R u55 Z2808 55) 63),Z599,Z599⟩,⟨(R u82 Z1007 82),Z3641,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1433,(R Z3960 u126 126),Z1433,Z1433⟩⟩,⟨⟨(R u1 Z205 1),Z2230,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z719,Z2966,Z719,Z719⟩,⟨Z1156,Z3863,Z1156,Z1156⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z4000 u112 112),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z388,Z2341,Z388,Z388⟩,⟨Z786,Z3317,Z786,Z786⟩,⟨Z1226,Z3911,Z1226,Z1226⟩,⟨Z1763,(R Z4058 u93 93),Z1763,Z1763⟩⟩,⟨⟨Z518,(R (R Z2641 u119 119) u123 123),Z518,Z518⟩,⟨(R u82 (R u65 Z864 65) 82),Z3574,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3934,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1850,(R Z4110 u103 103),Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z2137 34),Z4150,(R u65 Z126 65)⟩,⟨Z616,(R u63 (R u55 Z2817 55) 63),Z616,Z616⟩,⟨Z1023,Z3756,Z1023,Z1023⟩,⟨Z1439,(R (R Z3969 u79 79) u103 103),Z1439,Z1439⟩⟩,⟨⟨Z275,Z2242,Z275,Z275⟩,⟨Z725,(R (R Z3092 u59 59) u64 64),Z725,Z725⟩,⟨(R (R Z1181 u95 95) u119 119),Z3874,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1653 u95 95),(R Z4012 u121 121),(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨Z404,(R u109 Z2364 109),Z404,Z404⟩,⟨Z793,Z3337,Z793,Z793⟩,⟨(R (R Z1286 u93 93) u121 121),Z3918,(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩,⟨(R (R Z1794 u97 97) u103 103),(R Z4067 u103 103),(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z529,Z2678,Z529,Z529⟩,⟨(R u82 Z907 82),Z3589,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3940 u79 79),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1918 34),(R Z4115 u112 112),(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2011,(R Z4134 u112 112),(R u65 Z26 65)⟩,⟨Z548,Z2697,Z548,Z548⟩,⟨Z950,Z3614,Z950,Z950⟩,⟨Z1413,(R Z3952 u112 112),Z1413,Z1413⟩⟩,⟨⟨Z172,(R (R Z2217 u111 111) u123 123),Z4156,Z172⟩,⟨(R Z643 u45 45),Z2859,(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u82 Z1107 82),Z3764,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1504,(R Z3977 u79 79),Z1504,Z1504⟩⟩,⟨⟨Z293,Z2259,Z293,Z293⟩,⟨Z779,(R (R Z3119 u123 123) u128 128),Z779,Z779⟩,⟨Z1215,Z3895,Z1215,Z1215⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4029 u117 117),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z2539 u97 97) u117 117) u121 121),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z815,Z3456,Z815,Z815⟩,⟨(R u82 Z1325 82),Z3925,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1828 98),(R Z4093 u117 117),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2029,(R Z4139 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z590,Z2776,Z590,Z590⟩,⟨(R u82 Z997 82),Z3620,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1426,Z3957,Z1426,Z1426⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z2222 u111 111) u123 123),(R Z4160 u117 117),(R Z190 u66 66)⟩,⟨Z694,(R (R Z2910 u119 119) u128 128),Z694,Z694⟩,⟨(R u82 Z1120 82),Z3859,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1548 u93 93) u126 126),Z3988,(R (R Z1548 u93 93) u126 126),(R (R Z1548 u93 93) u126 126)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u125 (R u109 Z2321 109) 125),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z783,(R (R Z3199 u61 61) u64 64),Z783,Z783⟩,⟨Z1222,Z3903,Z1222,Z1222⟩,⟨(R u98 Z1739 98),(R (R Z4053 u93 93) u103 103),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z498,(R u98 (R u82 Z2583 82) 98),Z498,Z498⟩,⟨(R u18 (R u1 Z836 1) 18),Z3465,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z3931 u112 112),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1839 98),(R Z4107 u103 103),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 Z2091 109),(R Z4144 u117 117),(R u1 Z101 1)⟩,⟨Z612,(R u63 (R u55 Z2811 55) 63),Z612,Z612⟩,⟨(R u82 Z1008 82),Z3716,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1436,(R Z3962 u79 79),Z1436,Z1436⟩⟩,⟨⟨(R u65 Z232 65),Z2233,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z720,(R (R Z3012 u121 121) u126 126),Z720,Z720⟩,⟨(R (R Z1177 u95 95) u119 119),Z3864,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1643,(R Z4007 u117 117),Z1643,Z1643⟩⟩,⟨⟨Z400,Z2343,Z400,Z400⟩,⟨Z787,Z3321,Z787,Z787⟩,⟨Z1228,(R Z3913 u117 117),Z1228,Z1228⟩,⟨Z1780,(R Z4059 u93 93),Z1780,Z1780⟩⟩,⟨⟨Z519,(R (R Z2642 u119 119) u123 123),Z519,Z519⟩,⟨(R u82 (R u65 Z866 65) 82),Z3575,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1375,(R Z3935 u117 117),Z1375,Z1375⟩,⟨(R u109 Z1887 109),(R (R Z4111 u103 103) u121 121),(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2163 98),(R Z4152 u126 126),(R u65 Z127 65)⟩,⟨Z617,(R u63 (R u55 Z2820 55) 63),Z617,Z617⟩,⟨Z1052,Z3758,Z1052,Z1052⟩,⟨Z1440,(R (R Z3972 u79 79) u112 112),Z1440,Z1440⟩⟩,⟨⟨Z281,Z2252,Z281,Z281⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z3093 u59 59) u64 64),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1182,Z3875,Z1182,Z1182⟩,⟨(R (R Z1654 u95 95) u128 128),Z4014,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z405,Z2448,Z405,Z405⟩,⟨Z795,Z3339,Z795,Z795⟩,⟨(R (R Z1287 u93 93) u121 121),(R Z3919 u79 79),(R (R Z1287 u93 93) u121 121),(R (R Z1287 u93 93) u121 121)⟩,⟨(R u34 Z1810 34),(R Z4070 u112 112),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z530,Z2679,Z530,Z530⟩,⟨(R u82 Z912 82),Z3591,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1394,Z3942,Z1394,Z1394⟩,⟨(R u98 Z1943 98),Z4118,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2386351 ok2386351)
