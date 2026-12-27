import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 868410) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528777233) (lf 1646665) (lf 2007229)) (node (node (lf 918828891648401546) (lf 16644874360) (lf 918828891648401546) (lf 918828891648401546)) (lf 11342766217) (lf 62128917192721) (lf 3227973)) (node (lf 1220629) (lf 8855234388183685070992) (lf 136903762026649) (lf 9664225296)) (node (lf 119309428072601) (lf 9150418326558640242840) (lf 9150666052578913616040) (lf 136350046027806))) (node (node (node (lf 4765048839) (lf 13825065027) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 15638012041) (lf 3178773)) (node (lf 96217938927759) (lf 1417261) (lf 118211795902611) (lf 3490135)) (node (lf 47830836387863) (lf 16443154611) (lf 53332555702301) (lf 10201022488)) (node (lf 50031738707987) (lf 12953559213) (lf 876591) (lf 1335392))) (node (node (node (lf 110511187370119) (lf 13825359950) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 14027432139) (lf 3178789)) (node (lf 97316511015053) (lf 97318524510375) (lf 16443449557) (lf 3359079)) (node (lf 118208171548823) (lf 101167352037526) (lf 958565) (lf 95667980976156)) (node (lf 6936696433977169445004) (lf 106115489988768) (lf 132506990543024) (lf 11677679662))) (node (node (node (lf 11476770955) (lf 16107044954) (lf 11476770955) (lf 11476770955)) (lf 127005875364007) (lf 5302181903) (lf 3506487)) (node (lf 3422724115) (lf 106114751783085) (lf 972895731106496662) (lf 3424633)) (node (lf 48932092911641) (lf 136901614297269) (lf 127008761233574) (lf 10603487262)) (node (lf 87421510402190) (lf 1630279) (lf 1117027413064843444) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (lf 53330676293657) (lf 5436416009) (lf 134156258083004)) (node (node (lf 17043571204103) (lf 136354877866086) (lf 17043571204103) (lf 17043571204103)) (lf 15637815465) (lf 132505178595529) (lf 3162439)) (node (lf 99516071190675) (lf 63225610002451) (lf 1117012018828214424) (lf 9664462864)) (node (lf 7969822190145161576596) (lf 1414163272303001642) (lf 58830516477995) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 864779649611399312) (lf 58829979639883) (lf 3375385)) (node (lf 113810124955787) (lf 12684992683) (lf 1744981) (lf 3391835)) (node (lf 47830836371475) (lf 16443154581) (lf 1585320401323098192) (lf 117657945423896)) (node (lf 86871888846994) (lf 864795044384964764) (lf 13503521123394619293742) (lf 868387))) (node (node (node (lf 900812294652502150) (lf 14362124374) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 14832771277) (lf 3309861)) (node (lf 114909770817679) (lf 96768768688294) (lf 9003002018649834406036) (lf 3285391)) (node (lf 118208171532435) (lf 66524279136309) (lf 2007269) (lf 10469531676)) (node (lf 8117414155484147122316) (lf 614467) (lf 63228563054643) (lf 126455514972206))) (node (node (node (lf 13624270987) (lf 15435874400) (lf 13624270987) (lf 13624270987)) (lf 8486285992611741450374) (lf 114363102478534) (lf 3440955)) (node (lf 5570256915) (lf 97318524493969) (lf 53332287348809) (lf 3187075)) (node (lf 84628054252200188107194376) (lf 101717107875993) (lf 66527500509225) (lf 10603675678)) (node (lf 35736342749213) (lf 118211393167559) (lf 1693419988130267192) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 12885688384) (lf 1105927) (lf 1105927)) (lf 88521357631633) (lf 14564270279) (lf 3293443)) (node (node (lf 43432789794827) (lf 16107061360) (lf 43432789794827) (lf 43432789794827)) (lf 8560118009301034123400) (lf 132505178546321) (lf 3162443)) (node (lf 99516339658901) (lf 98968060313746) (lf 1558296054712647706) (lf 131951059927056)) (node (lf 1269787) (lf 1548349) (lf 15906480301) (lf 12886237248))) (node (node (node (lf 11208417415) (lf 117661569302606) (lf 11208417415) (lf 11208417415)) (lf 811043) (lf 113813212455051) (lf 3522845)) (node (lf 113811198697607) (lf 11879686285) (lf 5973385237) (lf 3318163)) (node (lf 47832447049751) (lf 1396146674501828646) (lf 1585320401054597152) (lf 126454038577176)) (node (lf 85837127663781805736280084) (lf 1441187618913386528) (lf 7583965233) (lf 16643981347))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 1026919682631073954) (lf 15906480269) (lf 3244331)) (node (lf 114910844690577) (lf 1450033) (lf 1540279456911376406) (lf 3424627)) (node (lf 118209782210711) (lf 66524279136297) (lf 6913024039) (lf 10469769244)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 2007157) (lf 136351119769646))) (node (node (node (lf 86321394720907) (lf 16643981408) (lf 86321394720907) (lf 86321394720907)) (lf 3825541159) (lf 1712209) (lf 3350935)) (node (lf 14161191059) (lf 132503030849681) (lf 66526963769417) (lf 83572547584016)) (node (lf 119307280507029) (lf 136902151184565) (lf 132506789404841) (lf 117658348077086)) (node (lf 53328528793625) (lf 118210990497927) (lf 136905641238713) (lf 548922)))) (node (node (node (node (lf 2617368583) (lf 12885770304) (lf 2617368583) (lf 2617368583)) (lf 106113677910161) (lf 15638077641) (lf 3514795)) (node (lf 113809185431691) (lf 90068884478223274941366282) (lf 63227757764691) (lf 3244369)) (node (lf 954862087250813074) (lf 4094107701) (lf 53332555817045) (lf 86871619387416)) (node (lf 32437673615379) (lf 11658630518499183001628) (lf 925775) (lf 14362001443))) (node (node (node (lf 40134926016521) (lf 15369617486) (lf 40134926016521) (lf 40134926016521)) (lf 1859747) (lf 5436448843) (lf 3473695)) (node (lf 7600842271574514024582) (lf 1433647) (lf 14832804051) (lf 3514795)) (node (lf 100615582834835) (lf 101717107859607) (lf 126459139874978) (lf 136349643374616)) (node (lf 103914386186381) (lf 106115557171361) (lf 132506789224625) (lf 105564793733166))) (node (node (node (lf 5033385995) (lf 827482) (lf 5033385995) (lf 5033385995)) (lf 100617059377319) (lf 5436465223) (lf 3309875)) (node (lf 7674638256168252850312) (lf 62126769446957) (lf 118211661586583) (lf 3309941)) (node (lf 7896026202252887867526) (lf 66524816023593) (lf 127558852821190) (lf 10469851164)) (node (lf 720663361889681550) (lf 1745101) (lf 13724918087123332661300) (lf 113261912113206))) (node (node (node (lf 95118293082253) (lf 1876074) (lf 95118293082253) (lf 95118293082253)) (lf 7046897705) (lf 62127843434513) (lf 3522881)) (node (lf 12013756563) (lf 106114751733905) (lf 119311441764505) (lf 95667175669776)) (node (lf 119307280507017) (lf 136902151184537) (lf 136905372803241) (lf 126454441230366)) (node (lf 18143888220177) (lf 127008023044231) (lf 136905573990584) (lf 786490))))) (node (node (node (node (node (lf 1138823) (lf 16107044922) (lf 1138823) (lf 1138823)) (lf 53330676293661) (lf 5436416071) (lf 1941725)) (node (node (lf 918828892453707914) (lf 15435907174) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637749927) (lf 101553901283135817486237712) (lf 3260741)) (node (lf 10182981059645284720658) (lf 8855301943827363070096) (lf 136903761928345) (lf 113259361976336)) (node (lf 119309428007049) (lf 9150449853405433495704) (lf 7181459531) (lf 11677319203))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 725166411895472272) (lf 8560262142083443769480) (lf 3277077)) (node (lf 113810124972175) (lf 4094009387) (lf 117661972979858) (lf 3539287)) (node (lf 47830433718279) (lf 12685090997) (lf 14832803997) (lf 105563317338136)) (node (lf 50031738707979) (lf 12953559197) (lf 843855) (lf 1876131))) (node (node (node (lf 92919001391241) (lf 136353267253326) (lf 92919001391241) (lf 92919001391241)) (lf 1482915) (lf 14832738507) (lf 3195173)) (node (lf 114908697059469) (lf 97318524510351) (lf 14564368533) (lf 3211625)) (node (lf 118207768879239) (lf 100617260679318) (lf 1876195) (lf 100066027552796)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 132506722107568) (lf 11677728814))) (node (node (node (lf 13624254603) (lf 933978) (lf 13624254603) (lf 13624254603)) (lf 127005338427527) (lf 12322785372643846045710) (lf 3522871)) (node (lf 5570207763) (lf 97318524526737) (lf 118761685827734) (lf 3449251)) (node (lf 84628054144109948558278664) (lf 106115288719529) (lf 1908841) (lf 10940039198)) (node (lf 1318945) (lf 56630687899719) (lf 2039929) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 113262583201856) (lf 1335435) (lf 1335435)) (lf 53330676293649) (lf 7047028745) (lf 3162371)) (node (node (lf 25840603766799) (lf 16107044970) (lf 25840603766799) (lf 25840603766799)) (lf 12416524425) (lf 114912858284177) (lf 3211591)) (node (lf 117108257235091) (lf 92487031319405306755432466) (lf 51133398278219) (lf 15369109520)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 16175177933) (lf 475171))) (node (node (node (lf 10134610055) (lf 868419) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 50033081278475) (lf 3490073)) (node (lf 113811198697611) (lf 11611234445) (lf 5973385299) (lf 3440987)) (node (lf 47832446984211) (lf 9002857885867424759956) (lf 12986944727638820388896) (lf 10201284632)) (node (lf 86871888846986) (lf 1581121) (lf 1974385) (lf 1335402))) (node (node (node (lf 1138699) (lf 15369683030) (lf 1138699) (lf 1138699)) (lf 1482925) (lf 15906513101) (lf 3326245)) (node (lf 97316510998665) (lf 96768768688270) (lf 1761367) (lf 3482023)) (node (lf 118209782145171) (lf 35737953558569) (lf 1892455) (lf 113260167282716)) (node (lf 8117414157133615890572) (lf 680003) (lf 1666395641519816754) (lf 11677810734))) (node (node (node (lf 11476885643) (lf 868448) (lf 11476885643) (lf 11476885643)) (lf 8486322021408760414342) (lf 114363102478478) (lf 3506491)) (node (lf 10134659219) (lf 132503030849705) (lf 66526963769431) (lf 3219847)) (node (lf 88520954929301) (lf 136901614297257) (lf 108807456308923179341512744) (lf 105563719991326)) (node (lf 53328528793629) (lf 127007486189767) (lf 1693419988130136120) (lf 12214747190)))) (node (node (node (node (lf 1006706695) (lf 12885729344) (lf 1006706695) (lf 1006706695)) (lf 106113677910173) (lf 15638012103) (lf 3326211)) (node (node (lf 81605370723237347941498886) (lf 136355548954736) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1400875) (lf 941365585509941392) (lf 3342667)) (node (lf 117108525703317) (lf 100067571941522) (lf 1558296054712582170) (lf 9664610320)) (node (lf 32437673631771) (lf 35738222026805) (lf 1080994217999302828) (lf 1335363))) (node (node (node (lf 13355901063) (lf 13825163342) (lf 13355901063) (lf 13355901063)) (lf 1368227) (lf 113263389532298) (lf 3359007)) (node (lf 113811198828687) (lf 15906250925) (lf 6241820693) (lf 3375457)) (node (lf 47832446984199) (lf 1396146674501828630) (lf 1859683) (lf 10201415704)) (node (lf 85837127663781805736280076) (lf 1441187618644951072) (lf 132507057856721) (lf 16644333688))) (node (node (node (lf 2885804043) (lf 14362230870) (lf 2885804043) (lf 2885804043)) (lf 1368103) (lf 8707854109071898132620) (lf 3309867)) (node (lf 6493974569610265067656) (lf 35737416622097) (lf 1540278906820018198) (lf 3506547)) (node (lf 118209782145159) (lf 66524279136281) (lf 13208337187768711561254) (lf 10469810204)) (node (lf 1288047087694561294) (lf 1679561) (lf 66528306159701) (lf 12214288438))) (node (node (node (lf 95117487743115) (lf 15435874405) (lf 95117487743115) (lf 95117487743115)) (lf 7046766631) (lf 53331750412361) (lf 3375425)) (node (lf 10403111059) (lf 106114751766673) (lf 66526963769369) (lf 85771570872336)) (node (lf 101715631349911) (lf 136901614280857) (lf 136904835915977) (lf 10603937822)) (node (lf 35736342749201) (lf 127008023109831) (lf 136904835801273) (lf 13825065018)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 88521223381137) (lf 14027399305) (lf 3547567)) (node (lf 87420906365063) (lf 96218878664843) (lf 63228026200147) (lf 3359063)) (node (lf 954862087519248530) (lf 3825639445) (lf 53332555817037) (lf 10939990040)) (node (lf 32437673615371) (lf 106115557138589) (lf 925743) (lf 14362632278))) (node (node (node (lf 9740205152083120300038) (lf 126457662455886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 368681) (lf 6241755211) (lf 3490079)) (node (lf 1187857) (lf 3288719403) (lf 16443416787) (lf 3539297)) (node (lf 118207768879251) (lf 828762948696850582) (lf 15302680738) (lf 86871887822876)) (node (lf 121506572230797) (lf 869298094524989600) (lf 132506990739664) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 1876058) (lf 5033517067) (lf 5033517067)) (lf 127005338443943) (lf 5436465167) (lf 3359031)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 118761685926086) (lf 3342709)) (node (lf 7896026205551422750854) (lf 66524816023577) (lf 127558852821158) (lf 131951865233436)) (node (lf 87971601793174) (lf 1876173) (lf 16712114389) (lf 117659958689846))) (node (node (node (lf 112710479126669) (lf 16108003440) (lf 112710479126669) (lf 112710479126669)) (lf 7046766601) (lf 53331750395921) (lf 3547567)) (node (lf 14161240211) (lf 132504104607913) (lf 136903762043081) (lf 100065222246416)) (node (lf 119309428007063) (lf 7084382990303170461848) (lf 132506789159081) (lf 10604068894)) (node (lf 35736342732825) (lf 963883583378350214) (lf 136904768684216) (lf 827450))))) (node (node (node (node (node (lf 1204359) (lf 933946) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 7047028807) (lf 1941693)) (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 12416589993) (lf 132505178595533) (lf 3293509)) (node (lf 10182981059645553156114) (lf 1466419) (lf 1117012018962530504) (lf 117657408552976)) (node (lf 6789122479188201341064) (lf 9150449853405299277976) (lf 7181459499) (lf 11678277678))) (node (node (node (lf 10134560903) (lf 737347) (lf 10134560903) (lf 10134560903)) (lf 864779649745649808) (lf 1663051) (lf 3293461)) (node (lf 113811198713999) (lf 3288702989) (lf 14228807826) (lf 3293529)) (node (lf 47832447000599) (lf 12416622741) (lf 14832738461) (lf 10201096216)) (node (lf 87421711769747) (lf 12685058205) (lf 843823) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 14362034262) (lf 110511187435657) (lf 110511187435657)) (lf 1417385) (lf 15906480331) (lf 3227941)) (node (lf 97316511015049) (lf 97318524477583) (lf 14832803989) (lf 3309929)) (node (lf 118209782161559) (lf 1515577) (lf 1908965) (lf 10469457948)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 1085497268139327664) (lf 11677769774))) (node (node (node (lf 10403045515) (lf 16643981402) (lf 10403045515) (lf 10403045515)) (lf 127005875298439) (lf 114912858300615) (lf 3359035)) (node (lf 1812127763) (lf 132503030849709) (lf 118211594469526) (lf 3506553)) (node (lf 84628054252200188107210772) (lf 106115288719513) (lf 66527500755017) (lf 95668115193886)) (node (lf 18144022470681) (lf 56630687948871) (lf 66528305946681) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 87045020344130017658339344) (lf 99135754527527676485877768) (lf 3187075)) (node (node (lf 43432789811215) (lf 933994) (lf 43432789811215) (lf 43432789811215)) (lf 15637881001) (lf 132505178595473) (lf 3342663)) (node (lf 99516339626131) (lf 100617462112403) (lf 51133398212635) (lf 126453501706256)) (node (lf 7969822190145161576584) (lf 1414163272302936090) (lf 16175177901) (lf 1335354))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 352291) (lf 58829979607051) (lf 3522841)) (node (lf 96217938911367) (lf 15906218155) (lf 6241820755) (lf 3490139)) (node (lf 30238650327047) (lf 1499191) (lf 1585320401323098144) (lf 10201333784)) (node (lf 85772310036618) (lf 11806208974138999439392) (lf 7584161873) (lf 16107462768))) (node (node (node (lf 1006739467) (lf 126458199326806) (lf 1006739467) (lf 1006739467)) (lf 1876141) (lf 14027432077) (lf 3162407)) (node (lf 114910844559501) (lf 96768768655502) (lf 1540279456911474758) (lf 3359091)) (node (lf 100615985488007) (lf 35737953558553) (lf 7047274535) (lf 117658213859356)) (node (lf 1302559) (lf 811075) (lf 1666395641519685682) (lf 131953073193006))) (node (node (node (lf 13624369291) (lf 16107044960) (lf 13624369291) (lf 13624369291)) (lf 8486322024707295297670) (lf 114363102445710) (lf 3522875)) (node (lf 10403094675) (lf 106114751783057) (lf 53332287348761) (lf 3416479)) (node (lf 84122774184073) (lf 136901614297241) (lf 136905372803303) (lf 10603749406)) (node (lf 18144022437905) (lf 113812943986823) (lf 1693419987324829752) (lf 136351656640566)))) (node (node (node (node (lf 2617319431) (lf 15369502784) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 13490512009) (lf 3350935)) (node (node (lf 87420906365067) (lf 16643981426) (lf 87420906365067) (lf 87420906365067)) (lf 58827831877675) (lf 1080978823225868432) (lf 3457359)) (node (lf 117110136316053) (lf 1482805) (lf 1558295504352788506) (lf 136349106503696)) (node (lf 50029859676187) (lf 35738222026797) (lf 925803) (lf 13825064995))) (node (node (node (lf 13356032135) (lf 13825212494) (lf 13356032135) (lf 13356032135)) (lf 1400995) (lf 13691871370) (lf 3408159)) (node (lf 6420178585566483398790) (lf 15906349229) (lf 7852433429) (lf 3440993)) (node (lf 84022336846697872777953286) (lf 1396146674501730326) (lf 63229100089443) (lf 131951596797976)) (node (lf 103914386186389) (lf 11806208974138999439392) (lf 132507057856689) (lf 100067235512366))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 56628540153895) (lf 1695823) (lf 3326251)) (node (lf 7674566190327676371080) (lf 62126769446959) (lf 119311441748119) (lf 3539315)) (node (lf 6715326495144419672198) (lf 35737953542169) (lf 128108608643239) (lf 15369207836)) (node (lf 1288046537603203086) (lf 1745097) (lf 66528306159669) (lf 105565330604086))) (node (node (node (lf 95118293049483) (lf 15436914790) (lf 95118293049483) (lf 95118293049483)) (lf 3825606697) (lf 62128917192783) (lf 3440961)) (node (lf 12013723795) (lf 132504104607917) (lf 103972048106303450790821912) (lf 86871082516496)) (node (lf 119307817394327) (lf 106115288604825) (lf 136904835915945) (lf 10603986974)) (node (lf 53328528793617) (lf 118211393151111) (lf 136905574121688) (lf 14362001466)))) (node (node (node (node (lf 2617434119) (lf 12885835840) (lf 2617434119) (lf 2617434119)) (lf 106113677893785) (lf 15638143177) (lf 3211529)) (node (lf 96216999387271) (lf 95669055742114) (lf 63228026216531) (lf 3408215)) (node (lf 1237015) (lf 12416622771) (lf 53332555816989) (lf 95667712540696)) (node (lf 50029859659787) (lf 12953559221) (lf 876647) (lf 737315))) (node (node (node (lf 84122371432583) (lf 13825294414) (lf 84122371432583) (lf 84122371432583)) (lf 10773348927599370633250) (lf 5167996941) (lf 3522847)) (node (lf 44533509398543) (lf 26941189316623) (lf 14295916693) (lf 3162467)) (node (lf 87421443301511) (lf 101167352135846) (lf 827491) (lf 10469269532)) (node (lf 103914386137229) (lf 106115490054320) (lf 132506990739632) (lf 113261375242286))) (node (node (node (lf 9597722763) (lf 15435874394) (lf 9597722763) (lf 9597722763)) (lf 127005875314855) (lf 5302214727) (lf 3408183)) (node (lf 1204243) (lf 62126769446953) (lf 972895731106496662) (lf 3252619)) (node (lf 1253401) (lf 106115288719541) (lf 1044962122311188646) (lf 10469916700)) (node (lf 87971601793166) (lf 1876181) (lf 16712114357) (lf 12214550582))) (node (node (node (lf 112711552966797) (lf 1876082) (lf 112711552966797) (lf 112711552966797)) (lf 11879653543) (lf 62128917192777) (lf 3178821)) (node (lf 14161436819) (lf 132503030800529) (lf 119311441666201) (lf 9664151568)) (node (lf 101715094446217) (lf 9150449853405433594024) (lf 8855486620552901755048) (lf 131951999451166)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 2007277) (lf 1876026))))) (node (node (node (node (node (lf 1335431) (lf 16643981370) (lf 1335431) (lf 1335431)) (lf 53328528744465) (lf 7047094345) (lf 1810621)) (node (node (lf 17043571204107) (lf 15435972710) (lf 17043571204107) (lf 17043571204107)) (lf 11879653513) (lf 114912858316945) (lf 3342661)) (node (lf 86321931657363) (lf 63225878470707) (lf 977398781112287384) (lf 9664413712)) (node (lf 7969714099905612644488) (lf 33539064487979) (lf 7181262891) (lf 12214255651))) (node (node (node (lf 11208302727) (lf 786499) (lf 11208302727) (lf 11208302727)) (lf 864779649745617040) (lf 50033081294923) (lf 3162391)) (node (lf 96217938911371) (lf 11879686315) (lf 14363025554) (lf 3359067)) (node (lf 30238650327059) (lf 16443187381) (lf 121510263619740) (lf 113259898847256)) (node (lf 87421711769739) (lf 12684992669) (lf 647215) (lf 15436374118))) (node (node (node (lf 900812294115631238) (lf 14362083414) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482921) (lf 13758980237) (lf 3260709)) (node (lf 97317584773263) (lf 96218744414351) (lf 16443416725) (lf 3162479)) (node (lf 100615985488019) (lf 35737953558581) (lf 1941733) (lf 105563585773596)) (node (lf 8117414157133615939724) (lf 581699) (lf 64329148424243) (lf 15369355310))) (node (node (node (lf 11476787339) (lf 1876064) (lf 11476787339) (lf 11476787339)) (lf 6715398561535624495238) (lf 114912858267791) (lf 3391803)) (node (lf 3422773267) (lf 106114751783081) (lf 1777753) (lf 3539321)) (node (lf 84628054252200188107210760) (lf 136902151184567) (lf 66527500754985) (lf 100066161770526)) (node (lf 18144022470673) (lf 98531217785703672605851654) (lf 1693419988130267224) (lf 12214681654)))) (node (node (node (node (lf 89070240874630) (lf 12885639232) (lf 89070240874630) (lf 89070240874630)) (lf 88521357631641) (lf 14027399367) (lf 3227907)) (node (node (lf 25840603750411) (lf 16643981418) (lf 25840603750411) (lf 25840603750411)) (lf 15637749897) (lf 132505178579089) (lf 3424585)) (node (lf 117108525670547) (lf 100067639189666) (lf 1558296054712647754) (lf 9664544784)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 132507057627309) (lf 12885426211))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 417827) (lf 99740291179273090748661770) (lf 3490077)) (node (lf 113810124955783) (lf 12685025453) (lf 7852433491) (lf 3539291)) (node (lf 47830836371463) (lf 11437233557518980268054) (lf 1585320401323032608) (lf 15369175064)) (node (lf 86871821664394) (lf 1441187618913452064) (lf 7584161841) (lf 1335410))) (node (node (node (lf 5033271307) (lf 14362165334) (lf 5033271307) (lf 5033271307)) (lf 1876149) (lf 15906611405) (lf 3309863)) (node (lf 114909770817673) (lf 96218677297294) (lf 1540279456911474710) (lf 3391859)) (node (lf 118208171532423) (lf 66524816023607) (lf 6913024071) (lf 10469720092)) (node (lf 1288047087694594070) (lf 630857) (lf 1666395090623021106) (lf 11677876270))) (node (node (node (lf 13624500363) (lf 933984) (lf 13624500363) (lf 13624500363)) (lf 3288670247) (lf 113813011087502) (lf 3244349)) (node (lf 12013707411) (lf 132504104607919) (lf 66526426882073) (lf 3383707)) (node (lf 101715094462613) (lf 106115288703129) (lf 132506789404873) (lf 113260301500446)) (node (lf 35736342749209) (lf 127008023060679) (lf 136905641238745) (lf 12885426234)))) (node (node (node (node (lf 1543626759) (lf 126456722931776) (lf 1543626759) (lf 1543626759)) (lf 106113677910169) (lf 14564335817) (lf 3449251)) (node (lf 96216999387275) (lf 58827831861259) (lf 1728595) (lf 3211601)) (node (lf 117110136348821) (lf 7852171315) (lf 1810525) (lf 85772107743256)) (node (lf 50031738724379) (lf 35738222026781) (lf 925799) (lf 13825761358))) (node (node (node (lf 13745036271623) (lf 13825253454) (lf 13745036271623) (lf 13745036271623)) (lf 1466531) (lf 1679437) (lf 3440927)) (node (lf 7600842263877932630150) (lf 8707709976289488486540) (lf 14564368595) (lf 3490145)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 10201481240)) (node (lf 121506572230805) (lf 106115557171377) (lf 132507057660081) (lf 11677417518))) (node (node (node (lf 2885902347) (lf 786522) (lf 2885902347) (lf 2885902347)) (lf 88859811084653856798556166) (lf 5436465227) (lf 3162419)) (node (lf 7674638256168252850316) (lf 35737416605713) (lf 119311441649815) (lf 3178869)) (node (lf 7895918115861830975622) (lf 66524816023605) (lf 128108608413863) (lf 126454307012636)) (node (lf 720663361889681550) (lf 1876169) (lf 13724904574675183108148) (lf 12214362166))) (node (node (node (lf 112710479093899) (lf 868453) (lf 112710479093899) (lf 112710479093899)) (lf 7046832169) (lf 53331750412305) (lf 3506497)) (node (lf 14161207443) (lf 132503030833297) (lf 136903762043093) (lf 10939924496)) (node (lf 101715094462601) (lf 136902151184553) (lf 136905372803273) (lf 15369224222)) (node (lf 53330676293663) (lf 127007486173319) (lf 136905574121656) (lf 737338)))) (node (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 14564270217) (lf 3244303)) (node (lf 113809185431687) (lf 94569476931722) (lf 63228026183699) (lf 3424599)) (node (lf 30238650343447) (lf 12685058227) (lf 53332555767837) (lf 100065759117336)) (node (lf 50031738740763) (lf 106115557073053) (lf 876623) (lf 1335386))) (node (node (node (lf 92919001325703) (lf 131955220676686) (lf 92919001325703) (lf 92919001325703)) (lf 1384611) (lf 6241787981) (lf 3244321)) (node (lf 44533509398537) (lf 3288719399) (lf 14832836821) (lf 3342691)) (node (lf 100615985504407) (lf 101167352135830) (lf 860261) (lf 10940022812)) (node (lf 121506572181645) (lf 106115490054304) (lf 1085497268139327664) (lf 117659421818926))) (node (node (node (lf 10403029131) (lf 868442) (lf 10403029131) (lf 10403029131)) (lf 100617059360903) (lf 5302214671) (lf 3424567)) (node (lf 1812111379) (lf 62126769446929) (lf 118761685926038) (lf 3375481)) (node (lf 48932092846101) (lf 101717107974297) (lf 127558852591782) (lf 136349911810076)) (node (lf 87971601760398) (lf 125358554317000) (lf 16443416757) (lf 12214599734))) (node (node (node (lf 918820095555379338) (lf 16643981413) (lf 918820095555379338) (lf 918820095555379338)) (lf 12416524455) (lf 53331750363153) (lf 3195205)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 136903762043033) (lf 105562780467216)) (node (lf 119307280490633) (lf 9150449853405433594008) (lf 9150634525732254580904) (lf 10604134430)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 2007261) (lf 15435874362))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225e2cb85991075 0x11aa44cc41707bd 0x1f2244dc46f081e 0x1f3244ec8850b36) (w 0x227644e85970b4a 0x18ca360c6ef0d81 0x227e33986338dde 0x19ca450c4f30e61)) (q (w 0x13cc39a48a38dde 0x73a452c89310da 0x121c23548a7833e 0x186c33c48a9814a) (w 0x21a2455c3b30cf3 0x19da450c8891142 0x22b631d83b30c32 0x19d4457c6e30dc1))) (q (q (w 0x22ce1d985e91163 0xf7a45ac19f0ff1 0x1b8c35a48b789fa 0x14c4370c6e11173) (w 0x7dc29848bb8bd6 0x22fe31986b2917b 0x1aca460c6ef0dbd 0x1bbc33248c38dde)) (q (w 0x1922462c6b30ccb 0xf4411e86850d62 0x2306460865a918f 0x1602464c345067d) (w 0xac23648cb8506 0x233e2208898919b 0x122c1ef48d188da 0x186c31e48d3890e)))) (q (q (q (w 0x218428e875a8c7b 0x235e09888a691ab 0xe5c3ad48d983ee 0x23761f0846c91b7) (w 0x14c246fc11d067d 0x138a470c481040e 0x167444248e38286 0x67c0e848e58b2a)) (q (w 0x11ba474c1f711cf 0x7cc38448d191a2 0xfcc38648eb83ee 0xfcc42e48ed8e0a) (w 0x1ba432b48ef908a 0x23c60a881e08caf 0x15fa479c34f0661 0x11a247ac4130aae))) (q (q (w 0x112c2de48f78862 0x105c27148f98b86 0x12141ef48fb881e 0x74a47ec40f07fa) (w 0x19ca47fc1f1023e 0x15b42de49018cca 0x233e25b88ce9207 0x15b4482c2610ab5)) (q (w 0x206c3dc87d5102e 0x13fc2fd4907903e 0xec444f81d29213 0x242e0a081de913f) (w 0x76c09f81410fb5 0x243e05981dc921b 0x29c488c79b001d 0x1ed405987d89227))))) (q (q (q (q (w 0x245e35c86b6922b 0x246e29789198cee 0x197a34ac6cb0d29 0x22fc29746178c2e) (w 0x1a9e37786a68cbf 0x186433546cb8d66 0x199e3768666923b 0x3a48ec91d0d59)) (q (w 0x246c1d8479f8f3e 0x1e463c8800e9237 0x3a48fc7a1001d 0x6940d3878d8f1a) (w 0x188c36486469243 0x11a2323c103047a 0x13e445b492387e6 0x6ac00481a8916f))) (q (q (w 0xf7c3d1800e8353 0x1e8e377865a8357 0x249e19a89258ce6 0xcd4494c6190cc1) (w 0x1b8c34f492b8c76 0x1344497c637125b 0x24ce377869a9263 0x185c31b49358dbe)) (q (w 0x18ec4948336926f 0x1e263c4800e9273 0x24ee1b2813f0309 0xe8449ec2e10781) (w 0x1f6c1a78854927f 0x9841a14941901a 0x1f6c27587ec9287 0x24cc35949458fbe)))) (q (q (q (w 0x18ee30c863a928f 0x1a6e1d888a30d35 0x1f7c408834f10e1 0x186435b852e9147) (w 0x1ade05481dc8c33 0xb2a4a4c2e104a1 0x1e6c128494b8166 0x19f41e8479b9096)) (q (w 0x253e1d083c0929b 0x25463be85990edd 0x254e2cd85a50ad5 0x185611e86150c95) (w 0x772325c0ab059d 0x4dc0ed4955814e 0x2526173894892af 0xec249dc2171275))) (q (q (w 0x8dc1a149599232 0x162c2dd495b8466 0x257e05381e092bb 0xef24b0c0b303c1) (w 0x199c32e496385de 0x259e37686a892cb 0x15b442649698d3a 0x162c2e0496b90a2)) (q (w 0x9444a4894e92db 0x1e863d088670f86 0xe844a4c2f50781 0x11a403480b4929f) (w 0x24c40e9496f88da 0x1df42ca877a92e3 0x25d6130855e92e7 0x1bc4bbc261059d)))))) (q (q (q (q (q (w 0x2ac236846b07fe 0x1de42d1876e92f3 0x1dbc2cf877a92f7 0x1ffc1cb875692fb) (w 0x1d741cb880492ff 0x1ee42d3880a9303 0x261645681d29307 0x3a3c2c785001d)) (q (w 0x6dc08d495b92b6 0x3a4c3c0ed098a 0xe9c0e447978f2e 0x128426f49898a4a) (w 0x8cc134498b89f2 0x16f420c857e84d3 0x165c445498d8b82 0x15242fb498f8b3a))) (q (q (w 0x10742e149918a8a 0x110424a4993882e 0x2656236846f082e 0x1f3644585a10f99) (w 0x265e2cd85950f95 0x13ac3e847cd8f9a 0x168443549998f7e 0x12524cec7c31337)) (q (w 0x11b24cfc3d507b2 0x91c1bf49a187ee 0x92c1c0437f8706 0xb4c1d94383848a) (w 0x1b4637186d09347 0x1bbc36649a58cd2 0x1bbe376865c8d9b 0xa3421149a78d9e)))) (q (q (q (w 0x26a6238846c8847 0xebc4d5c9010715 0x26be374860a935b 0x26c611e80010c82) (w 0x17aa4d9c5d30bd5 0x1bb436749b589e6 0x26de16885c08d9f 0x20624dcc4c30235)) (q (w 0x24ddc88f069e 0xffa305c60d0c16 0xcc236460d881e 0x230646085ec937b) (w 0x183423549bf866a 0xa9c14f460d88de 0xd341a787389383 0x1ed41a787b89387))) (q (q (w 0x271e24483de938b 0x26d230dc61b0cd9 0x4740f0466d86a6 0x8e42a18538936b) (w 0x272605781de8a73 0x228c1a982170e59 0x124a4e5c871065a 0x27362de85c10832)) (q (w 0xb3a4e7c34f0765 0xcc24e8c2530526 0xd3c3b549d392ca 0x275e26085e093ab) (w 0x137645b813b09b9 0x276615482af0595 0xe2a4edc27d0595 0x85c39449dd860e))))) (q (q (q (q (w 0x277e196894106a6 0x11b24f0c2f901a5 0x16dc2c949e38912 0x279e2b785ba93cb) (w 0x1a424f4c2d10b85 0x2cc3c246918dd2 0xd4c40f49eb815e 0x2bc01881e093db)) (q (w 0x27c61f9846e93df 0x13924f9c06b03b9 0xf7a4fac031006a 0x23ec26f89f7897e) (w 0x2cc23549f98892 0x27f61f4846893f7 0x15fa467c8cf09c5 0x27fe2dd85c10512))) (q (q (w 0x1aa2500c3f509c9 0x12e41ef46ef8dde 0x281627785ea9407 0x17d42fc828d0af9) (w 0x2826059846e940f 0xd0c19f827f04d1 0x1c6e38d800e9417 0x28361e183230781)) (q (w 0xf4400089af0cf9 0x8fe11f800e8cfb 0xf041df82850701 0x283e04a81dc935f) (w 0x284642281970e99 0x14b2509c41107f5 0x1204298495992b2 0x238e45b88e2942b)))) (q (q (q (w 0x285e2fa828d0bf1 0x73c50cc8bf0a59 0x287609081ce9437 0x18d250fc30d067d) (w 0x1bbc19946ed8dda 0x1bbe24e83070a22 0x109e213842b0cf9 0x10ae20c840f0abd)) (q (w 0x2886199893703a5 0x170a511c2fb0b79 0x251c2984a258ada 0xefa514c4d1144f) (w 0x1bb43544a2b843a 0x67c28988a70d53 0x28b62b185c28ddb 0xecc517c5ed05a2))) (q (q (w 0xa6c1284a3186b6 0x28ce131825b001e 0x264c2de858f07bd 0x28de45f8530946b) (w 0x23423b8a3983a2 0x28f60c981ce9477 0xb3a51fc3f309c9 0xb44b749db93b6)) (q (w 0x1942354a4188da 0x1b2c2964a4380da 0x19c43494a458a22 0x291e000842f0c26) (w 0x75a524c21503bd 0x1a82525c095042a 0x293619989299252 0x73c49bc9370665))))))) (q (q (q (q (q (q (w 0x29461d183be949f 0x1a7e34f88b90a59 0x73a45cca37039d 0x29560988a539262) (w 0x295e12e85710ab5 0xf0a239c4730a61 0x1a1c1e84a5985f2 0x296e01e81848d0f)) (q (w 0x1c7252ec3a31455 0x5dc0694a5f828a 0x196e461865a94c3 0x14ba461c08503a5) (w 0x16cc2fa4a6388e2 0x4941048a2894cb 0x1a8635c86a094cf 0x137a331c67b0cc5))) (q (q (w 0x11a2534c4db0066 0xef2535c46b005e 0x28c3b24a6d85f6 0x29ac1ff4a6f8df2) (w 0x22fc0e84a7188d2 0xc413448bf8a5e 0x14ba539c33d067e 0x4c40e74a758d96)) (q (w 0x1a1435886d894ef 0xcfa2ebc3d10bae 0x9fc2fd4a7981ee 0x156a53dc5750ab6) (w 0x29fe2ba8a7d84ba 0xfea340c68107a1 0x2a062ac855b006a 0x1582541c3f70ac1)))) (q (q (q (w 0x17d2465c5591196 0xa0c2be4a858ada 0x2a260cf8512950f 0x136c27281450a11) (w 0x1a1634283d09517 0x29be0fb820b14dd 0xcca356c6b90d59 0xd6c52f4a8d8262)) (q (w 0xef252fc7b9138a 0x11c42984a8f8722 0x2a4e1f984da9523 0x74254ac56d0b75) (w 0x8dc1884a97811a 0x99e11982668623 0x1782136c23304d9 0x8e429d45e18a92))) (q (q (w 0xa7611a829c8a77 0x9aa14fc235053d 0x8dc189426b8466 0x23d62a288f48627) (w 0x164a187c237061d 0x15142be45938a8e 0x16062a285808afb 0x27aa2bfc5450afd)) (q (w 0x15244eb49eb8152 0x270611a89c093af 0x15aa14cc22d0531 0xf24217456b8a7e) (w 0x17662a085d8885f 0x95a185c22f0615 0xf1c1f342578456 0x14de118853687cf))))) (q (q (q (q (w 0x262a4a9c53f12a5 0x1f44c4498b8276 0x27962a389e49313 0x28ca4efc9df10a9) (w 0xf245234a33846a 0x109e1e48426948f 0x2533c4ed14cd 0x184c00046118c22)) (q (w 0x630780008c27 0x8f2307c6410479 0x191411e46418c86 0x8f6324823c8c87) (w 0xf42322c67f07a1 0x1a3c20643d18d06 0x16a636385a8881b 0x18aa206c6e30819))) (q (q (w 0x1ae4317462b8d72 0x18b633d862c8c5f 0x1af2318c67b0c61 0x1ba434446498dd2) (w 0x189e37486268cf7 0x16a2326c6e90c99 0x1bac32045a98dd2 0x191637586448c83)) (q (w 0x190a000c6dd0001 0x1b7434046438dba 0xf4636483d08cff 0x1a92312c6b10c49) (w 0x1ac430846818d62 0x1a0e35886848c23 0x184a32ac6710ca9 0x8cc00746138ce2)))) (q (q (q (w 0x90e121800e8467 0x3a11cc239001d 0x8dc0074235846a 0x906120800e846f) (w 0x3a338c793001d 0x1e9c00746858ec6 0x1a3e3d7800e8d13 0x3a352c7ad001d)) (q (w 0x1ecc00746b18e7e 0x1af63d5800e8d73 0x942007c6f7001d 0x2c1284007800e) (w 0x3600682508017 0x94629e83cd0a6d 0x23d229bc5430a75 0x112c4f2453b8506))) (q (q (w 0x1b2600189788d8f 0x11a236ec1f51475 0x199c1c546e387c2 0x2c00382368dd3) (w 0x1bde1cb83ae8dd7 0x196239fc44f0b81 0x24d426746598c22 0x1ba431a47638bd6)) (q (w 0x1e4e0ca8a768dd3 0x1d923d3c58b13fd 0x1a421a47ab83a2 0x1ebe23684690f5b) (w 0x69c0ee805d0385 0x23d61cf83c08f67 0x1ef24bcc0f70945 0x279621284291246)))))) (q (q (q (q (q (w 0x22c61d988b10bd9 0x17042dd82d10ac6 0x3400387849477 0xbd454dc00b1533) (w 0xefc1e0837506de 0x140d64a9d8f8e 0x2a860c88514953f 0x2a3a551c3051191)) (q (w 0x54c3c24a8f868a 0x4943b14aa58296 0xdc41bb8a9a8ec7 0xffc2364aa78f8e) (w 0x29c421a80690006 0x2aae1838a4e9553 0x8ca556c125099d 0xc1446f4aaf805a))) (q (q (w 0x1d8e1a9876291bf 0x190632086c30ad5 0x77a558c0690f09 0x21446e4ab38136) (w 0x2ad6023818a91bb 0x18cc45786731461 0xe6c54c4ab78c6e 0xf0c1df82f9055e)) (q (w 0xabc1804a998f8e 0x1aaa55cc3c3077e 0xd945154abb8da2 0x71c0768118957b) (w 0xbc2724abf8396 0x2a6e3e38a9a9583 0x15aa561c20312b1 0x50426f427984f2)))) (q (q (q (w 0x148c29283de958b 0x2b26147818c958f 0x1ee41ad8209075d 0x182438e83910746) (w 0xf02565c4c109f2 0x3dc2524acd8746 0x1562567c4e309b6 0x2b4e1f78ad18ade)) (q (w 0x99a56ac59f0f95 0xbfc1e04ad7828a 0x1d0456dc3a315b3 0x81c0fe87b90df2) (w 0x156256ec1e30412 0xdbc54d4adf8a6e 0x104c20785ba95c3 0x170420c85bc95c7))) (q (q (w 0xf161d183c495cb 0x1d92573c21f05fe 0x28ac109871d0242 0x11142194ae9877e) (w 0x179c13c85ea8867 0x2ba213cc6450d86 0xe6c00546c38746 0xebc48c852c95d3)) (q (w 0xa46021829095d7 0x156a576c64f04ad 0x2b0a577c5610826 0x11c42dd4ac3872e) (w 0x2bce1fc84e295e3 0x1e1257ac65f039d 0xcfa57bc1430276 0x15643e44af981f2))))) (q (q (q (q (w 0xf961f284cc95f7 0x2bf61ea840f159d 0xfbe1ea83ef159d 0xa6257fc2ff0785) (w 0x2bca328c6430ca2 0xd9c1de4b01829e 0x156401a82669607 0xc741884b058ab6)) (q (w 0x994583c3430682 0x15dc1ef4b09829a 0x13ec27b83de9617 0x2c3e2b98558961b) (w 0x2c462ac84111501 0x2c4e281850107bd 0x226258ac3790785 0x17ea44cc4bf0892))) (q (q (w 0xd842fb4b1786f2 0xdac2fd4b198bba 0xe941d38a9a9637 0x2c7e0cf8764963b) (w 0xf92590cb1d0c11 0x29ec58243e5893a 0x2c9608f81ce9647 0x772371c4250dc5)) (q (w 0x1d04593c0a30422 0x6440cf81970eca 0x1334371850e9653 0x1f22371c9330d4e) (w 0x1f2c2ce87cd0ada 0x2cb61f985589657 0x2cbe234841114e1 0x1f324aec95d0f99)))) (q (q (q (w 0x2c34595895d090a 0x257656a87bd0f8e 0x16ec38e858b1625 0x1acc29687cd15ba) (w 0x2cac27387c70dc6 0x14dc2ce8afa9663 0x24cc26683e10f96 0x2cc423885290d66)) (q (w 0x25743df849d1656 0x1f3c3e18ad50f7a 0x27ac3d5495d89ce 0x25743e047ab810a) (w 0x1a341e783e692bb 0x1640728613148e 0x13342878511003e 0x14dc2b04059899e))) (q (q (w 0x1a3613788c6879f 0x128428889eb163d 0x233427148c7892e 0x176c50348cd87ea) (w 0x2cb43e44afb87aa 0x1f2c29b8b2b0b3a 0x2cc625d83de963f 0x2cce04f80990f09)) (q (w 0x2c7e56a8b1f0f79 0x13b4104869f0999 0xdb41b3871d0f72 0x1f242ac8b2307c2) (w 0x14dc595859d0bf6 0x2c7c3df849d0f96 0x25764ae87cf0f86 0x2c8a556c4ed1559)))))))) (q (q (q (q (q (q (q (w 0x1f0258fc5fb06da 0x2ac4236495d92ba 0x2ac61f98923119a 0x133c266801f07cd) (w 0x2ac407b84e29647 0x162558ca9307e6 0xfa45674059893a 0x19c2354b3587aa)) (q (w 0x138c57b871c966f 0xeca57bc4e709e6 0x17b22d7c5ed0b5e 0x1aac45788c99192) (w 0x2a2c24b80fd0a1e 0x1e1413383d9154a 0x1074034802d086a 0x248c23689e509ce))) (q (q (w 0x1f2c4ae87d11562 0xfcc2b082830ac6 0x2b543de8537165a 0x88c1e149e58f82) (w 0x22dc5658a5f02a2 0x1f1c5498a3f1132 0x231c52fc3450f86 0x99c56a87bd0f6e)) (q (w 0x297c13348c7805a 0x10d42878003092e 0x17b4463846f084a 0x1ad433c86a7115e) (w 0x1f0c29486bb0d66 0x158414185630fa2 0x16e42d984710f82 0x232c24283df091a)))) (q (q (q (w 0x279420c895d07e6 0x2b543de8537165a 0xc56b48c78f8e 0x13cc57b84e30e3a) (w 0xa0c46389e589ce 0x1f0c1f98b2d0ac2 0x1ef429b895d0fa2 0xe8c3a048c795aa)) (q (w 0x1c743db8a9d032e 0x1a744b3851115ba 0xf8453784cd0f72 0x78c24e846908d6) (w 0x174c21b864494bf 0x1a434585e7086a 0x156423683e70ac6 0x133c1f08403003e))) (q (q (w 0x143c355892d099a 0x1b8c36f854b084a 0x14b42948a5f093a 0x1eec3e286e30d66) (w 0x1f3424e8ad50f7a 0x232413343e78f82 0xa0c2b1802d060a 0x15842ac846f0b9e)) (q (w 0xf8408e84250b06 0x22bc26684cf0a1e 0x1ad449986a70d9a 0xf9c23885290d66) (w 0x1ef43e587c1093a 0x1f3c29b87bf15aa 0x1f443e188c71332 0x1b8429643e792ba))))) (q (q (q (q (w 0x174e2ce87c8886f 0xf9e1f3868b8f96 0x1852370c3d50a4d 0xcca16cc2d905ba) (w 0x4c40e946e38b8e 0x231e01682668f93 0xefa464c21f077d 0x110c4fb495d86ce)) (q (w 0x2a96473876494bf 0x27f24e3c485138d 0x1eb423649fd8912 0x14123d6c3f31246) (w 0x772565c3d307b2 0x1eba56bc46f00da 0x84c1e04af787d2 0x2cee2b88a229673))) (q (q (w 0x1ee43a083a31539 0x1c740f1820b0402 0x1a9c02c4a9d95ba 0x16629686b31266) (w 0x173a56ec2f315c1 0x18f44614ae1860a 0x2cf62b68b2c9187 0x2cb42b0857113c9)) (q (w 0xf844d449e587e6 0x2cf44f287d09353 0x179c203827893cb 0x9e635986df0a62) (w 0x2a9259fc2651505 0x1292552c0a3010a 0x2d0e51f8b41896e 0x11b403487850056)))) (q (q (q (w 0x2ac61f989231562 0xfcc27180f71525 0x99c0788a8a968b 0x111c01683d90392) (w 0x248c23687ad1562 0x14dc2ac85610506 0x13045494a8b87e6 0x16cc1ef86090976)) (q (w 0xa0c58e8a8b090a 0x15842ac8b3d15a6 0x145c3e387cd0a6e 0xf9c3e0851d0e82) (w 0x2b543de83f30f86 0x3cc51f4a8b8f7e 0x110421a4b3d81f6 0x1eac237806d168f))) (q (q (w 0x11c429886bb0c7a 0x2a2c0c88b3d1562 0x1ef43df87c307e6 0x17e23d5c68b15aa) (w 0xc41338a8b8672 0x138c25d88cb0506 0x15842ac89e5159e 0x1f1c1f98a9307de)) (q (w 0x1f2c29b85d309ce 0x2b543de87bf0f56 0x107446547ab8f86 0x19ec59149e58ab2) (w 0x1a843694ab1929a 0x2a6c58c82669693 0x170c2dd827d0566 0x24b435a853108e2)))))) (q (q (q (q (q (w 0x156c1f083f7099a 0x2c825a5c56d0ab2 0x179c2b8858b0ba2 0xf8420285590f5e) (w 0x24cc45784cd1562 0x1eec3e286b30d6a 0x7225a6c7bd0a96 0x9e419486a71542)) (q (w 0x2c7430485d10bc2 0xf642c58425088e 0x15643d784690ae2 0x14dc3e087bb0f8a) (w 0x2a863e885ab0a96 0x14542128aa508d5 0x15c458e4aa59652 0x722594c5bb0c12))) (q (q (w 0x2a40d28081021e 0x214473876513d6 0x48c01b816293d7 0x184c08081130e3a) (w 0x145402581c90342 0x109421a806d00c6 0x18141ef89eb08d6 0x1a1c594858d0b16)) (q (w 0x174455286f908fe 0x18f4316896704f2 0x1334351869d1266 0x14c455083e107d6) (w 0x1f143e387b7169a 0x1d0428b87830f76 0x2d2c3e885ab0a3a 0x146c28c854b0f9a)))) (q (q (q (w 0x1f0424e853707ce 0x1ef43e187ab0f9e 0x16cc590403795aa 0x27142b0855904ba) (w 0x179c1a285d10d86 0x2ac41f084050bda 0x24cc45784cf099a 0x11c429886b30d6a)) (q (w 0x1f442a587bb0f8a 0x1f3401b87bd1696 0x146428d851715aa 0x1f0c1f3851d0e82) (w 0x1f043e787ab093a 0xde3e585d30a6e 0x14dc58f856d0f99 0x2664276871d0d16))) (q (q (w 0x1eac265803709ce 0xfac58740378f86 0x58e13e82668247 0x133a13cc44b07bd) (w 0x2b7438e43eb893a 0x2a640f883c1050a 0x28c3dc87650746 0x10160f18a6f0132)) (q (w 0x35c06a82871639 0x174e5218071038e 0x72a345c49d0999 0x2c7454d86090652) (w 0x111c2e082f705fa 0x11ac2e984350b16 0x1f3424681e3080a 0x145c3e0851d0e82))))) (q (q (q (q (w 0xdc56a87bd07ce 0x1f3454e86f90f86 0x76a01bc7c3006e 0xe6c0e043e7828e) (w 0xf4c20887ae880b 0x174e2f78608888f 0x17da361c5dd0bf1 0xbec5538a9b0bba)) (q (w 0x1b2c29546f985ea 0x1eae08f8a208f07 0x1ede1ef844f0b75 0x15823e0c1250ddd) (w 0x15b42ac47c59482 0x1f2e2f785ba8f8f 0x14423e8c0a303bd 0x3dc1194999832e))) (q (q (w 0x7743b349c58062 0x29be0f181e913d7 0x8a254cc3f509c5 0x167c3ec4a9d81a2) (w 0x191a552c7e71543 0x57c258831b01c6 0x6c42888275054a 0x1a9c1d783b10366)) (q (w 0x1aec35986790c62 0x6943c4415f872e 0x18c61ad87ec8963 0xb32323c06b0469) (w 0xa4c1654aa785da 0x138c25b88d09563 0x12c256aca0107ea 0xd6c1da44b1834e)))) (q (q (q (w 0x13cc1ad8aea876b 0x2b0e28e8ac295bb 0xd561c98355075d 0x1f8c006800b0f11) (w 0x167456f87e495d7 0x2b7e208841d0fce 0x2c3e3f485950fcd 0x58e01682c502c5)) (q (w 0x1eba58ec59d0fcd 0x15840b185c1088a 0x167c3ec846d08d2 0x16743f285950fd2) (w 0xb2258fc5370fce 0x14745224b2185de 0x2bae0038aea9653 0x1b725a5c09d0599))) (q (q (w 0xe4430446dd833e 0x14c435d86790762 0x2d362db87d50416 0x11bc165806f0869) (w 0x239c2ac80850b72 0x16843da87d30a6e 0x18f4242859d0fca 0x1bec0fa85310d76)) (q (w 0x1fa43ef84e7091a 0x1f9c2cf87d90b2a 0xe3a5a7cb1f08e2 0x16e41664b518b0e) (w 0xb2a2aac55516a7 0xe441da4b5585ca 0x1aec0e487ed0cf2 0x1c7c1148b0d0faa))))))) (q (q (q (q (q (q (w 0x56416882ef0a62 0x78416581e302ea 0x1b4037806303ba 0x282421a80030012) (w 0x139c5a78767122a 0x16843da889908e2 0xf7c26187df091a 0x1f642ca87e9090a)) (q (w 0x2b7c58f87e70b3e 0x2ac23743b58fc6 0xed61da87dc963f 0xb2c16882ef1699) (w 0x7d44f54b4d88e2 0x24cc359853103c6 0x2d3403587eb0d16 0xf8427383f30fb6))) (q (q (w 0x11c43ee80ab076a 0x123437d87df1132 0x2b7c24283df0982 0x9ac16749eb8fc6) (w 0x2c743f24b4d93b6 0x11ac58789eb163b 0xe5c34d49eb8156 0x1fac3a1868b14de)) (q (w 0x16ec30281c90fa6 0xb4417785570faa 0xfcc3ed82cb059e 0x16542ce87e90fca) (w 0xf7c3f384bf0986 0x1b403780630fba 0x2ac4f584650862 0xf8456f84e70fc6)))) (q (q (q (w 0x16843f34465876a 0x22f2232c4650f6a 0x2704167469b928e 0x58c2ad48bd859a) (w 0x113c54a850493d7 0x1f8c25f889907be 0xfcc2ca87e915be 0xed43f3859d0fca)) (q (w 0x1f941f98aca8a0b 0x29be1da87e70b3a 0x2d3e2c6829f0591 0x2d5e499868b0fd5) (w 0x2d3e2e18557169d 0x1ed423283b105a2 0x1f942ca87e90b42 0x2d661da87e70b3a))) (q (q (w 0x26da5abcb570ce5 0x139c5ab83b116b2 0x1f6c2ca87e907c2 0x1f9c2ce87e507e6) (w 0xa7a4dbc7dd076a 0x155c1648b57855a 0x2d6617785c30b82 0x16843da8465169d)) (q (w 0x16743f285950fd2 0x27aa5a7c3b50fce 0x2d3c2da846b0a6e 0x1fa42ce87e5086a) (w 0x27ae23287e70b2a 0x14144db83910c12 0x1f8c56f83df0982 0x16743f28b590faa))))) (q (q (q (q (w 0x16843da85950fd2 0x14161da84650fce 0x1f5428281f70fbd 0x10d44fd876716b2) (w 0x1ed423283b514de 0x1f942ca87e90b42 0x2b32232c7e70b3a 0x8043ea874305de)) (q (w 0x1acc29881e30416 0x1bec3f5868b1266 0x139c238848d0fbe 0x1fa42d087b507c2) (w 0x1f941f987db0b2a 0x1f741da87e70b3a 0x2a542c589ea876b 0xed4232859d0fca))) (q (q (w 0xed63f385950fd2 0xb32232c12112e1 0xed4552450585e2 0x1ed612d855a876b) (w 0x25e24b8c0b308d9 0x1b2c2874979896e 0x13324dbc52d0d97 0x7824f5c51512d2)) (q (w 0x2baa537c0a700da 0xdd41e14acd8fc6 0x23d617988f495bf 0x2b32575c39b077d) (w 0x72a5a7c39f0736 0x9aa5acc1c701da 0x8641e14b5b8506 0x2d7e12d82c896bb)))) (q (q (q (w 0x2d861b783751599 0x1cea5b1c19503a1 0x27142714b658402 0x94c4df4b6789b6) (w 0x2da62ac85610ac6 0x2dae12282e51319 0x138a493c9270765 0x53c48f4b6d9682)) (q (w 0x2dc607a823696df 0xa7a5b9c0311179 0x22f45a6826b048a 0x11b25bacb4d00d6) (w 0x2dde5048b47968e 0x2de6167806b1179 0x2824467c8cf08d9 0xff2500c3f51402))) (q (q (w 0x139426f8b7b8822 0x2dfe130834096fb 0x2e0611a8233059d 0x2806059814f1401) (w 0x28225c1c2ef0451 0x9fc037826b07e6 0x2e1605982cd0596 0x11ac1f9806f1699)) (q (w 0xd344934b8788da 0x2b5e0548ad6924f 0x15642b0828304cd 0x2e2e2b389b09713) (w 0xec25c6c2090e55 0xe2a5c7c39703fe 0x5240ed49d393a6 0x1ca40a4871a9723)))))) (q (q (q (q (q (w 0x2e561f985609727 0xcfa5cbc3f31711 0x9a4123827f0622 0xc1c2e64b99960e) (w 0x2e6e4c888808b9b 0xcc25cec4490929 0x2cb443a4b9f860e 0x28fa5d0c5430a8a)) (q (w 0x233e1f989f1119e 0x2e8e1e6853d1361 0x138a2afc3f30abd 0x2dea5d2c41d0826) (w 0x2dee27284df005e 0x2e9e5cc802d160d 0x2ea6016802f0ac1 0x2bda5d5c50909bd))) (q (q (w 0xf3a47dc3d311f6 0x51c4884af787e6 0x240ac4bad829a 0x5345b84baf8006) (w 0x278a5d8c341067a 0x15b42ad43ed87da 0x28b62388a2c93c7 0xffa5d9c4430869)) (q (w 0xadc0054bb58826 0x2ee620883fe976f 0x133a5ddc5770b75 0x7d437f4bbd8262) (w 0x2ab25dfc8110ed6 0xa142fb4bc1949a 0x36c4758bbe9787 0x4c45104bc583c6)))) (q (q (q (w 0x1c4c176881c978f 0x2c003868e9793 0xb840034bcb90fa 0xb843754bcd85ce) (w 0x1c3c64bcf85ce 0x77a5e8c7fd0016 0xb225e9c13d015a 0x2c00382350466)) (q (w 0xb240328aae97ab 0x12745224aaf8596 0x2f560068bd497af 0x1a125ecc4b90949) (w 0x343bb80070016 0x343c84bdb8eee 0x2f7640a80070016 0x90a5efc0ad0f21))) (q (q (w 0x2f7a5f0c0a7015a 0x10dc2f54bdf814e 0x2f8e57783fa886f 0xb2230cc6190dc9) (w 0x2aca5f2c28504fe 0x2f8c1e74be7842a 0x106020818697c7 0x2daa5f4c0f90685)) (q (w 0x2b40f04beb8b1a 0x11dc240883e97db 0x2f443fe800c97df 0x1d040fe871c97a3) (w 0x2fc625b85088e83 0x2c225f9cba50afd 0x97c5834b09800a 0x2fde29b855a97eb))))) (q (q (q (q (w 0x2fe63fc851d0e89 0x3a5c8c1a51721 0x2fee05680a1014e 0x1a5f6c14f17d9) (w 0x256a5fec37106ee 0x2ffe0a880950136 0x782600c02f03c1 0x3002601cb71016e)) (q (w 0x12945d54c01829e 0x149a5d5c3d307b2 0x1a7c1f54c05897e 0x36422680828d3f) (w 0x26e40c24c0781a6 0xfe09e803f031a 0x5524dcc2870309 0xb32604c4df14d2))) (q (q (w 0x30365d48c0b84c6 0x303e04e80970d09 0x304601580310599 0x304e17582e517b5) (w 0x167401b82610ef1 0x10745434c158b42 0x17e2543c5f70bf2 0xf642494c178bb6)) (q (w 0x26404f86849833 0xb34033829e9837 0x9fc1228be5183b 0xbf45ed4be5850a) (w 0x1140c34c1f85ee 0x156c2ce87789843 0x17ec3bd853704fe 0x16743bd4c238af2)))) (q (q (q (w 0x17745428c258ef2 0x3092611cc2317b6 0x180c2dd4c278ada 0x308c3bb88991853) (w 0x17f45e14c2b984e 0x1dea5e1c5bb0b86 0x30be3b28c2d8b42 0x16843b24c319826)) (q (w 0x176c3bd85f717ca 0x30c42de858b07be 0x2f6c5e184170eee 0x17da3b2cc271846) (w 0x2f0e2ee86090646 0x127409283071781 0x1dfc3b98767068a 0x17743b48b190bee))) (q (q (w 0x2c4c3b887190eea 0x1d945e1858b161a 0x1ddc6118c271856 0x2f0624682228ecb) (w 0xf7a611c4290a25 0xb444554c278922 0x2ac0588b709157 0x30ae166833d0682)) (q (w 0x17cc146841d0b01 0x30ce2ba855a9863 0x6ba3b1c4ef0ec5 0x2942354c3580da) (w 0xffc22187ae986f 0xe9c3044c3994e2 0xd9c19e4c3b958e 0xc01a8b66987b))))))))) (q (q (q (q (q (q (q (q (w 0x310620c8580987f 0x310e27584ef0e59 0x310c39c84ed10e1 0x211c27987289887) (w 0x311e1b183c2988b 0x2fa60a38be907cd 0x10642be85b90595 0x310c62288549893)) (q (w 0x3116190833c9887 0x312e43584ed0e65 0x313639b84ed10dd 0x313e17083a10779) (w 0xc42628c0670591 0x314e1a0833d01ea 0x2f6a62ac0a70465 0x2e1a62bc39f0736))) (q (q (w 0x31441664b878156 0x3166228808098a3 0x316e17d82f517b5 0x12741f58b490b9d) (w 0xa2414182cc9693 0x2ed4624846c98bb 0xf4c21a889a98bf 0x318e0f28b2498c3)) (q (w 0x11a32ac6550d25 0x82c3ba4693882a 0x2b32475c8eb0dea 0x246a632c2fb05ea) (w 0x1e2248dc3970406 0x1b1a3c4c137027a 0x13544bc46c78566 0x2f6607d8bd892f3)))) (q (q (q (w 0x2eb2599c0a51665 0xd945b04bad82a2 0x23ae4758bbe96c3 0x1e225dfc0a31835) (w 0x343754789827e 0x306e2448bba8dd7 0x2faa5f3c13d17cd 0x105c57e4beb849a)) (q (w 0x111e20b844695fb 0x2bea5d1c2311745 0xc5c24afb87ba 0x2e1e0018b86970b) (w 0x2a1a5e2c1cd1789 0x93461d4a879322 0xfe123803e9877 0x2cd251ac24d1469))) (q (q (w 0x9345b544fb89f6 0xfe002803e96d7 0x1be256ec20915b9 0x2cc5bb46f985de) (w 0x317e4ed8c5e96ef 0x164a0afc19702bd 0x187c0494c67855a 0x1b421a40018002)) (q (w 0x187e0158ac08127 0x77a560c39d077d 0x18042fb4c698062 0x14740cb8bd698d7) (w 0x2a7e0018a9e98db 0x155c5ad4c6f83c2 0x245c2964c71806a 0xd741ce83bc98e7))))) (q (q (q (q (w 0x31de0378b5698eb 0x2d5e1648c5116ad 0x2f5263cc35d0779 0x287a63dc36306ba) (w 0x14dc5774c7d828e 0x2a6a63fc3cf07f6 0x314a640c36306ba 0x141344c838506)) (q (w 0x151c2de4c858622 0x18142de4c878a8a 0xff61fe84e29913 0x322e13082591319) (w 0xb22646c02b0681 0x6941f34c1d983a 0x32461308a86991f 0x1832649cc6107fd))) (q (q (w 0x32441a04c9580de 0xf8421289ea992f 0x7f43a34c9988d6 0x32760358aae9937) (w 0x160264fc92d0d15 0x322c0c55b15de 0x2be41f34c7d98fa 0x69c0ee4ca1828e)) (q (w 0x32961d0879a9947 0x76a653c0a508d9 0x84c5284ca9827e 0x32ae13e8c5294a3) (w 0xfb2575c21315d5 0x97c11943ed815e 0x5345c04cad9762 0x11e441a4caf828e)))) (q (q (q (w 0x2ac34244798e12 0xc3419e4cb18162 0x2fde1308bf69967 0x2c65ac00d1701) (w 0x2f3617082e7179a 0x1c005800d0d71 0x51c57c46b99102 0x2cc6568caf12c2)) (q (w 0x215c1f588469103 0x141a656c86f15f3 0x16e44fd4cb7933e 0x77a65cc55b17c6) (w 0x12ec26f4cbb8452 0x1e36628878c997b 0x32fe166853b08d9 0x8e2660c58d0b79))) (q (q (w 0x150c003800b001a 0x331600682329987 0x331e25e84bb0655 0xb2a664c4810a5d) (w 0xcc1a04ccb85e2 0x139420889f6999b 0xb46464ccf89be 0x33460a28718991b)) (q (w 0xcf2669c14b067d 0xb9c5af4cd584c2 0x13bc09289be99af 0x5445bf49bf86a6) (w 0x22f40378cb899b3 0x2f8c0598977059a 0x32e629b8b0904c2 0x2e4a66dc3070665)))))) (q (q (q (q (q (w 0x32fa5c9c4cb029e 0x3438d4cbf8166 0x1cbc003872f0016 0x2c00386bc99bb) (w 0x8d266fc879001a 0x1e5a670c00d000e 0x20e4006800b000e 0x338e2d086bc9073)) (q (w 0x168444147858f0a 0x339e01b8ce58b4a 0x239c674c1930e9d 0x16743ff4ceb83a2) (w 0x15b46734ced9002 0x2c12677c9630bee 0x168454d4cf18ada 0x33bc2ee8cdf05ea))) (q (q (w 0xef417a8a6d12c6 0x16845908a9a94db 0x1c119823519be 0x178c5cd800d0016) (w 0x2c86536839d0742 0x2c84536857918d5 0x2c860cf8ce894db 0x1c2b6859d0d11)) (q (w 0x337c2a3800b001a 0x29b41bb83710b1a 0x2a6c37c82c898d7 0x2c00382350466) (w 0xdc42a3858d001a 0x16846358a6d06ee 0xddc1b8858d19be 0x169434446f994da)))) (q (q (q (w 0x33a62d2887498d7 0xddc1b88c6b000e 0x33a40054cef94da 0x29b41b8837719de) (w 0x33bc674800c99df 0x33c4536837706e2 0xddc66183670572 0x2f52674ca6d06e2)) (q (w 0x33a454d82ef190e 0x33a6536837706e2 0x32424980b30445 0x141358c3b059a) (w 0x9041358c5099df 0x29a43e0884c99e7 0x149c0cb84b919e6 0x21743f285170eae))) (q (q (w 0x149e44387311876 0x65c3508aad0ea1 0x127466d86ef0cc2 0xa4c16446ef824a) (w 0x16744274aad84a6 0x13b448b852a99eb 0x1bbc66d88570cc2 0x1442377ccf5024a)) (q (w 0x12740cb84ed0f06 0x1f743a187db0fbe 0x2aec2e746ef8dde 0xc1c29a81970a22) (w 0x1ccc38b8729093a 0x14d6377872b0e3e 0x29a429a859d1119 0x33cc61d83df0972))))) (q (q (q (q (w 0x11c4572824d0a4e 0x149e2e084490a2e 0x13b41f589470a55 0x280c534452b824a) (w 0x14d4135878c8a6b 0x1f4c3fb852b0fea 0x149c40287f90e42 0x11241e081e319de)) (q (w 0x11c430480370a2e 0x17042f8856d0be6 0xd9c1a285bd15ca 0x934536837706f2) (w 0x1be467483a105ea 0x4c408f87288a4f 0x16f42b68ce48a57 0x149c37c8ce905ea))) (q (q (w 0x14d62d08cde8a4f 0xbbc17a83271536 0x1bbe51185bd0c12 0xdc29b8b0519c9) (w 0x1be41ae85348df3 0x14743cf46f9806e 0x3400386b1123e 0x168442f47838016)) (q (w 0x34003891e8f1b 0x7f43784a038016 0x17c0404a9b8402 0x1be255dc1cb038a) (w 0x3392674c28505de 0xdc37c827f0ab6 0x67c59246f98a6e 0xf8434587da964b)))) (q (q (q (w 0x1f643f28559165a 0x1f9c3ee859f0b3a 0x24cc35d8663173e 0x1fd2677c5310d66) (w 0x4943f987ff165a 0x198c19a859f0b3a 0x1c843e985310d76 0x78c1a28cef1002)) (q (w 0x221c596885299df 0x167c2ce81251082 0x1fac4468737066a 0x14c435d866319de) (w 0x33be0f183450a6e 0x16743938b2d0e61 0x14dc27987330b3e 0x210c59688a099e7))) (q (q (w 0x223c621859f0b3a 0x14dc6778c4319e6 0x167c41a4cef84a6 0x30fc1358cf3965a) (w 0xb2a61fc4e71886 0x33de001802d053e 0x33cc1f0868b108d 0x30fc67b826b0ab2)) (q (w 0x1f7c5cf86610d42 0x1fe4435886f10ae 0x2f54129836f19de 0x1be463d8be516ae) (w 0x1be62a383450a6e 0x30fe0cb819f0e75 0x1fd263dc1950e89 0x33be39087690242))))))) (q (q (q (q (q (q (w 0x14ac38f81210fb5 0xf0423886f88a57 0x1bbc2c68ce90b86 0xedc64446ef8a4e) (w 0x7b40f887088df3 0x33ce17a853499d3 0x280a67cc00b001d 0x33cc6404a0390ce)) (q (w 0xbd41778a2306ba 0x1be437786030b7a 0x3400386889903 0x339a679c8750016) (w 0x16f41778c81160a 0x1be437786031446 0x32241de46ef8a6e 0x345e546f98dde))) (q (q (w 0x2f2e177899c9447 0x2cb441e4c818df2 0x12742d38ce5109e 0x85c39984f3148a) (w 0x80428e8197077e 0x1c3c4478759073a 0x149c2d08cdf111a 0xbd417f82fb0a6e)) (q (w 0x1be41778c81006e 0x2002644c6ef14a2 0xdc6448cfb8b42 0xdc3c686f905de) (w 0x18da644c6f905de 0x213c0e884eb193e 0x67c04581f507c2 0x1c3c3bd8559165a)))) (q (q (q (w 0x169c2d08ce5107a 0x16844464c9f85fe 0x33fe2d0888e99fb 0x33ec29b8cfd193e) (w 0x320401b8c890f1a 0x1e3629386f905de 0x318a640c1310669 0x8641e04c898326)) (q (w 0x33ee1428a02993f 0x16fa16ac2d50761 0x7bc1d745bf891a 0x15c14c4d01869a) (w 0x21b2681c3890716 0x341e4358d058b2a 0x17d22e6c49d0b99 0x2eda684c5490a8a))) (q (q (w 0x20f25dbc06700ba 0xf02685c5a70b42 0x2846654d0d85da 0x344617983c09a1f) (w 0x2aaa0b4c10502d1 0x2142689c7db0a56 0x345e4278d158b2a 0x145c0e34d198b1a)) (q (w 0x347628e88449a37 0x347e0cf808b03a1 0x34860ee81a71221 0x2a0a239c4f108e5) (w 0x8ec12b4a8384c6 0xc1c5cf801d1a06 0x8ee33287a319b6 0x255a681c01d04ad))))) (q (q (q (q (w 0xa4c1c74957834a 0x268604f89a09a47 0x2112692c0a103b9 0x193412b4d27833e) (w 0x34ae00e860f1a53 0xb32696c0ab0595 0x283a697c0b104be 0x15b42fb4d31834e)) (q (w 0x30ce12d8c329a67 0x34d617582e50f35 0x184432786530475 0x7dc423405780ae) (w 0x4740c889608477 0x1e8c3328cdb0716 0x7402b4d37860e 0x2e7c1c5838901ca))) (q (q (w 0x19cc3d1866519b6 0x244200ec307075e 0x6940eb405780d6 0x304402b40e5826e) (w 0x7202bc0f30596 0x2ac200ec59f0b46 0x7441c68ab1810a 0xe7c1ba879a9a73)) (q (w 0x28aa69dc3c10786 0x34ec69ec39b06de 0x186c69c4d3b843a 0xb843cd4d3f8c7a) (w 0x34ee69d8d3d05ce 0x7ac0f8874d0e52 0x350e2ce896a9a83 0x34e26a2c12d0c15)))) (q (q (q (w 0x213269cc6330cca 0x213c5ab859d04b6 0x35260168b5a9a8f 0x33d612d8cf51099) (w 0x26626a5c04501b1 0x349c1c54d4d8a3a 0x20341d886730cca 0xb443ed8853060e)) (q (w 0x12bc2ec4d4f8ee2 0x173c36b88f3095f 0x161430582530b96 0x4b42da855b00a6) (w 0x2144426838f024e 0x16740cf88a711ce 0x213c29b88450b2a 0xc1c3cc88230c12))) (q (q (w 0x18cc1c9839110a6 0x176636686650f46 0x336c2a682731a55 0x21544a085e911e6) (w 0x214c18387991092 0x20341c983950fb6 0x34ae2ca884e8daf 0x1544426855b12d6)) (q (w 0x7424b5c53304a6 0x2e8c0cd838f00a6 0xd2c5d1c127025a 0x1b5c4b58b9f066e) (w 0x22bc2ec85d10b96 0x18cc3d186650d9a 0x214c18386730cea 0x20341c983950fb6)))))) (q (q (q (q (q (w 0x213c2da8d148bb3 0xcda68ac6090bee 0x1b342e5896b1746 0xc1c31987a30cca) (w 0x139c50a496b90a6 0xba442885fb0e0a 0x2e8e42382eb0512 0x1e6a6a8c2e51a2d)) (q (w 0x25ac3598d511746 0xd2c68a85d10bba 0x17641d983451282 0xe4416882b90fb6) (w 0x17664068393072a 0x1dc24b5c59f109d 0x34e22eccd4f0bb2 0x16546a14ba39a4e))) (q (q (w 0x213268ac5f7109e 0x213c4818d398b3a 0x34ac4288d4f8bfa 0xd144a08d151aa3) (w 0x19cc6a9c3af1a2b 0x2e8e40687f51746 0x1e6c1a281110655 0x2d5c1298cf5173e)) (q (w 0x35563fa86091a32 0x35542e88d510dad 0x19cc33a87a3115e 0x1fd43ed88530572) (w 0x2ac41c746d78722 0x18ec333819f11ce 0x3554330865d108a 0x170a558c7f5060e)))) (q (q (q (w 0x20c4426856f0912 0x177c2cf859d07be 0x351c2c5879b109e 0x354668c8d171096) (w 0x245c341851b0a5d 0xb6c37284f1047a 0x1c1425485e91176 0x271c2b183b3108e)) (q (w 0x21544a08471091a 0x21446a785c10b7a 0x21142cf85951062 0x2ac42e88d51109e) (w 0x212c42488230dae 0xe443ed88530f32 0x20345d18393072a 0x1dc43fa85d90fea))) (q (q (w 0x203416883b08daf 0x2ac62c6879a9283 0x199433989411aa5 0x1f6c42983070716) (w 0x20343a683970326 0x1b5e3b886d70fea 0x1dc43fa85d91745 0x182410d8c588bb3)) (q (w 0x92c19081c50392 0xc3c00480f901de 0xe441cb874d0626 0x20343fa86d70bb2) (w 0x1fd4183885281df 0x1ba4644430f8fb6 0x229c42245d98326 0x336c330863b0daf))))) (q (q (q (q (w 0x1ca4295834d10a6 0x20343ed87f501de 0x10e433e40ef8ee2 0x4b402a86e98956) (w 0x1444296852f024e 0x245c45388e71512 0xe2c335863b0d5a 0x21142008847033e)) (q (w 0x212c4248823158e 0x250628b87710f32 0x182a4d5c1931355 0x744093812d009a) (w 0xa943078193147a 0x19ac317863b0366 0xebc1a583470716 0x1e6442488230762))) (q (q (w 0x64c28b880d0fb6 0x1f6c4a0874d1356 0x14c374404d8ee2 0x14b42978127025a) (w 0x7441c78a890a22 0x19943538917039e 0x67c33986770c66 0xe3c48e8a88854b)) (q (w 0x4b4305805300aa 0x67c0e781d1024e 0x14b424d84f4868f 0x18cc4b386b30a22) (w 0x1a0442983470c6a 0xd3c1a5860f047a 0x1f6c3cc88491046 0x20340cf840102ba)))) (q (q (q (w 0x86c2488d4a89eb 0xb6c16e870510a2 0x7441a380850c1e 0x67c3cc88491046) (w 0x10a4241434785a2 0xb6434b829905b6 0x1a1c3228653047a 0x16c25584390d06)) (q (w 0x2a24288852d0a5e 0x199c4b386b3071e 0xecc1a386350c66 0x211c0cf82a509ea) (w 0x1d3456388450802 0x1341ca83970726 0x1e6442588491046 0x1dc440682b90fb6))) (q (q (w 0x12ac346404d8a2e 0x1444197852d072a 0x34041aa83b30872 0x2bd44b386170d66) (w 0x18d431b8633054a 0x211c0cf88a70dda 0x208c56388450802 0x145c3cc884b1092)) (q (w 0xe5c2ec42a5869a 0x1ca429582a50e9a 0x1fd418780ef009a 0x8ec3b8880d0fb6) (w 0x20c2026c80d0ee2 0xebc00e86731a6e 0x345415c87991046 0x77409b8912803b)))))))) (q (q (q (q (q (q (q (w 0x82c42340ef83b6 0x1ca410488468477 0x3945e98d20854b 0x1c1405082a505b3) (w 0x244211dc1e30476 0xb6407780a7034a 0xa96026820f17a6 0x258416781911a45)) (q (w 0x94c4b588310166 0xc1c66d8b9f023a 0x19cc3d1866510a6 0x1ca41a682d10766) (w 0xc3e2388a3085b3 0x1b7c470853110a2 0x19843d189170ce6 0x2cc1668253173e))) (q (q (w 0x2154621896b1062 0xcbe4238729069a 0xa7a1a3c96b1061 0x2ebc13589031a32) (w 0xb7c0f089ef10a2 0x19cc1c783b30322 0x2e7c32e87a30cce 0xb34149825319ea)) (q (w 0xc1c1a380b30596 0x214c1088705065e 0xa9416c8729069a 0x1fd43ed880d009a) (w 0x77c02b81dc865f 0x15c059834680af 0xa943fa82d9065e 0x8ec3ed804d101a)))) (q (q (q (w 0xe2a02bc04d101a 0x8ee42983071422 0x19cc33283970fb6 0xb4410a8705171e) (w 0x1fd4026874d101a 0x277442942a580ae 0x1f6c5e980ef0322 0x19cc33282a5009a)) (q (w 0x15c3a683970762 0x3be168880d0fea 0x3bc152c203108d 0x3be02b874d101a) (w 0xeb433986650475 0x1ca40fd87db069a 0x15c3a6839701de 0x3be40682d10fea))) (q (q (w 0x1d341cb801d0099 0x1f6c077880d00ae 0x203415287f510a6 0x277200ec0570e9a) (w 0x345a026c6730cca 0x2e74235405785de 0x109441880b31136 0x211450885130b32)) (q (w 0x80429786b30d4e 0x1c1424085170e9a 0x72077c84710a2 0x349c689405780ae) (w 0x34ec1de834510a6 0x211c6a087f50746 0x344c42942a5803a 0xe741de834506de))))) (q (q (q (q (w 0x1aec53185c085b3 0x64c28e8d3f1a8e 0x21142ca88510fea 0xe441d0879b109e) (w 0xa943a6819305b2 0x7402b88471a82 0x2f94558432f8fea 0x11c430c85e8868f)) (q (w 0x158c30485c10ba2 0x165442886f90b1a 0x2f94422879b0a3a 0xcbc1de8345109e) (w 0xa943a6819305b2 0x15c00e87f51a82 0x2e7a152c855108e 0xb6612985631182))) (q (q (w 0x21445ab86f910a6 0xc9c6958c430c12 0x28341de821713be 0xcbe42a87f5073a) (w 0x31ca1aac21715bd 0x8ec422866b0a3a 0xd543948c4303fa 0xe841d1879b0e9a)) (q (w 0xcbc42387f50722 0x7402b82a50ee2 0x2f941c0423b8fb6 0x8ec1e083bd042e) (w 0x1f6c1528771065e 0x181c11dc057003a 0x1aec31e86d6854b 0x145c2958c430a5a)))) (q (q (q (w 0x2d44544432f908e 0x213c30d86a7060e 0x14bc35d86b310a6 0x16342e08471108a) (w 0x1e6c0c98d170a2e 0x34ec1b783750e9a 0x350415283bd065e 0x15c00e87db0fea)) (q (w 0x3ba152c8470476 0x22bc2f685630dde 0x277c621852d0d6a 0x327c0f18213042e) (w 0x1dc430383c1077a 0x1f6c3fa8847054a 0x145c02b8855003a 0x149c68b40578476))) (q (q (w 0xf7a00ec01d00ae 0x15e2e08993089e 0x942077c1271a89 0x1684427423b8c92) (w 0xcbe2ed89c6854b 0xeb62e584af0b9d 0x1924200c6db04a2 0x1efa214c60f0c2a)) (q (w 0x329200ec01d054a 0x10ac4f3444f873a 0x100635f84008857 0x15a255c52b0ee1) (w 0xdac3cd4057897e 0x163c58544af86c2 0x309a27ac5c10b86 0x176627a858f891e)))))) (q (q (q (q (q (w 0xcf46288c1116e1 0xb3230cc26116fe 0x163417285c108ce 0x1b9c46188bc8ca7) (w 0x4740ab85ed0012 0xc741af83431886 0x158c1fb86530f36 0x213413089050ac2)) (q (w 0x2f942cf859d1062 0x741a2884f0a6e 0xe2a329c77110aa 0x18cc33288a711be) (w 0x1a060cf83b10ce6 0x16e41fb86c916e1 0x14dc57789050ac2 0x9845bf8619067a))) (q (q (w 0x167c2ce8831109a 0x214400e8653109e 0x167465c884c8ca7 0x2144329884f003a) (w 0x245c68e852e8ca7 0x1d341cb83af0cee 0x2b942f884711876 0x34d41a385bd0b82)) (q (w 0x1fd41a28361095e 0x350c58c4347803a 0x213c00e88511a6a 0x12bc30c8d38895f) (w 0x21441a3801d109e 0x34ac40688470ca6 0x10742fc43478f7e 0x12be58c85dd0afa)))) (q (q (q (w 0x62a329c28d14f9 0x12442e1468d823a 0x131c2f046978ade 0xa941a346bf8396) (w 0x2f9c0328910868f 0xcb4647890d03be 0x1d343948705027e 0x80c104820b0ee2)) (q (w 0x741a381e303ee 0xcf21a3c80d108e 0x314a36bc31f0646 0x113c68846e984b2) (w 0xd1c1ae83630f36 0xbe422746ed803a 0xd1c37683bf0786 0x23944c78882889f))) (q (q (w 0x22342cf88408ddb 0x196632c830a8ddf 0x1be61e383cb09a5 0xaf43ccc2cd006d) (w 0xaf6168808504a6 0x39e11780e70cb1 0xeca32cc0b11815 0x24dc53b47bf85b6)) (q (w 0x1840e447db8262 0x2126045889e9063 0xad615a82af1205 0x2182169c2d31091) (w 0x165441f48498b2a 0x1084023484b8b3e 0x1c0c23a87108843 0x65450d447597de))))) (q (q (q (q (w 0x270c318871e90ab 0x270c4f687228c63 0x14ac09287189183 0x167c39948c38996) (w 0x2c67048df8e4e 0x17741b985f8921b 0x1e4c28e8a189227 0x25062c685c08f27)) (q (w 0x1624b5c27d1609 0x1d6441587a90a3a 0xf8434549ab911a 0x215628e88549387) (w 0x20fa4efc87d1445 0x1bea4f6c5a70b36 0x10ca4f7c715069e 0x8cc19e443380de))) (q (q (w 0x148428f86869423 0xe3415d83b08a3f 0x18d431986670ce6 0x20cc0cb874a8577) (w 0x286612e8c528a43 0x286e2a0853f0bcd 0x1f72511c56d0bf5 0x1d72531c8450262)) (q (w 0x1e40e34a7d8a3a 0x2c2e02180d29563 0x223c42f84eb1355 0x1c0068cf89357) (w 0xc00281ae971f 0x2e8e1c882b6973b 0x70a5f7c19f0fa5 0xe9c5584c0b80f6)))) (q (q (q (w 0x114c5ac8c349563 0x284611b8a1088a7 0x146c33f86990905 0x134429684ad0806) (w 0x1acc50d86f9099e 0x18dc31988af125a 0x67c27588a71172 0x2bc62b18af0984f)) (q (w 0x1bca229c453038d 0x1a1262cc2030416 0x13ac2f64c738272 0x13140c34c89869e) (w 0xd3c4214ca5897e 0x343584ce18fb2 0x292a67ac00b000e 0x343524a4b834e))) (q (q (w 0x1d2a67cc00b000e 0x12742e74d018406 0x68c3084d13860e 0x7ac3a341a18342) (w 0x345628e87468347 0x345e0ce842d0a29 0x1d12153c2a71219 0xf944414d1983d6)) (q (w 0x149c4474d1d907a 0x2252693c88b1a47 0x197c5b14d2b8a4e 0x7d4379465f8a3a) (w 0x8841e04b6383d6 0x91c12583009a6b 0x2bfe1108afe9a6f 0x2d965b18b650de9))))))) (q (q (q (q (q (q (w 0x1d4269cc1eb1479 0x7ac3c941e783ce 0x34ee4d5884e8f27 0x206a69fc2f50779) (w 0x1c8a6a0c7350412 0x1c626a1c1f703e2 0x2f726a2c1f70412 0x7ac38b4d47874a)) (q (w 0x7f439d4d4b83e2 0x88a6a5cd4b0e32 0x353e1df83bd05fe 0x210a67cc87b19f1) (w 0x201a6a8c72709e6 0x201a6a9c865033e 0x13cc3784d5589e6 0x14bc6a884770e2a))) (q (q (w 0xd843614d578a5a 0x356e1798c9e9ab3 0x1ca639482070e09 0x1bca6aec70b171d) (w 0x2a6e54d8717040e 0x357e66e81fd19e9 0x1bf26adc3a11ab5 0x1c826b0c1d30116)) (q (w 0x28743784d559aaa 0x358268fc19f1a3e 0x33be2658d1f19de 0x347e17982ff19f1) (w 0x1c6269dc5a11a75 0x1bc26b0c1f5040e 0x35866b086f503e2 0x358e39381fd0e95)))) (q (q (q (w 0x359639a81fd0eb5 0x357c66e81fd0ea9 0x359e36b8c529abf 0x7040e384c50231) (w 0x35ae5cd86ea9ad3 0x35b610f82f30775 0x1f126b7c39b13bd 0x1c3c045846507c2)) (q (w 0x87c56c47c58572 0x23261d188c89ae3 0xae41b38a6d0f99 0x1234677870694db) (w 0x21404583e108da 0x18f449981d309a2 0x229a677c6bb0d66 0x21046b9c3eb125e))) (q (q (w 0x7c42d387f31066 0x309a6bac12109da 0x223c40087c50176 0x11c429b8ce510be) (w 0x16ac67785310b42 0x48427681f102ba 0x29b46ba87cd08aa 0xe7c6b647c58572)) (q (w 0x309e22285c094db 0xbfc677c7ad1246 0x87c47a4d6d891a 0x1c1c0cf86fc91eb) (w 0x35d60e981cf0116 0x271a574c39f15d1 0x2e8452084e3096e 0x29062a58a3f07e6))))) (q (q (q (q (w 0x232a6bbc5570b85 0xfcc5d089e507de 0x9944ad48cb8a96 0x91c50c49e5960e) (w 0x2b3a6bcc3631433 0x35ee1f98a930976 0x34fa6bec3f309c5 0x17442f34d3f8742)) (q (w 0x1acc29685170c12 0x35d431b8633115e 0x353c1de88c90b6a 0x33126a7c78d0ac6) (w 0x314c662c00b000e 0x34fc67f8d4f073a 0x1e342a28d790a4e 0x342c5ca82a49a9f))) (q (q (w 0x14dc08e8d4f0672 0x35fe56386089a9f 0x29065ca8d6d1481 0xae46a78d0b054a) (w 0x16d43c642a58a6e 0xe7463c83210c12 0x1f141528ce49a9f 0x33fa152c15d03e2)) (q (w 0xa9427987c58a4e 0x13942088508854b 0xfcc4684d6d89be 0xae415287cc9b03) (w 0x360e15c87cc854b 0x361613e86011605 0x17825fccbf90fed 0x1dca65ec9d7197a)))) (q (q (q (w 0x362639d8d878a3a 0x284a152c2a51859 0x2e3a509c03309ae 0x7d45b1870b1a7a) (w 0xc061598300971f 0x362e10e8ae90775 0x36363a281950fed 0x314a50fc139143d)) (q (w 0x1cca539ca73190a 0xa961528c858b42 0x33d26c7c3a3157a 0x1d3a6c8c39d05f2) (w 0x360a51eca3d114e 0x51452047c58f8a 0x168468589ab109e 0xa946c782b90b4e))) (q (q (w 0x14dc2a587c50bc6 0x1f1667282b90f9a 0xf0c3aa83a11b21 0x78c0f58b63077e) (w 0xa941b28d8f0f8a 0x88452c42a5985a 0x26ae3aa8cf48f8b 0x2142520c4bd0315)) (q (w 0x213a52cc73509da 0x69c35b4b639896 0x1c5c276874c8d6f 0x28441328bb09897) (w 0x2ffc0a881de9763 0x33d605488ce97ff 0x19405b8b3d12b5 0x141348be89b1f)))))) (q (q (q (q (q (w 0x35c20d804884d3 0xe7c4a4404981a6 0x9a45d381de8837 0x169c69d426982a2) (w 0x34ee05481e09293 0x32c2049c4430125 0x5045c94cb18166 0x230e19688c29727)) (q (w 0x39268fc2f91a3d 0x84469840e5841e 0x2636643898c9a63 0x13d2169c1f305a5) (w 0x9342ec44f5849a 0x364610b890a8bb3 0x176202bcc8700ad 0x7ac42a45d985ee))) (q (q (w 0x197e0f5865e90ab 0x2ec260cc3d51831 0xbc5b64bb18016 0xab44864d938c3e) (w 0x2ca60cb8b289b2b 0x84c0f185a51291 0x1afc3044949854a 0x1bf410387208d7f)) (q (w 0xe7417d85349b2f 0x36661df8d3f0786 0x14d26cdc5630f19 0x36641b1835d129e) (w 0x2ec24a4c9491b06 0x149c3e64bb198fa 0x252615c89491b33 0x31e61ce8d3718f1)))) (q (q (q (w 0x2b02623c2f9188d 0x2f646674d3786ba 0x3f451f8c029b3b 0x300e188800901f2) (w 0x2dee5bd8c6f16f9 0x2fcc12383631905 0x186c1c54bf38f1a 0x2fcc6c14c6f8d5e)) (q (w 0x2fce4a482a502a2 0x14ec5d58c0509c5 0xd0463e8bb11a9e 0x84c0a8833f1a7e) (w 0x1e342a28d79042e 0x138c5f884e49757 0xd7460183430a76 0x1e345848ba51756))) (q (q (w 0x54415c8d8317e6 0xa9410b82191292 0x2a1c6c28a7286bb 0xcfc18880051806) (w 0x31e40a883670682 0xae41ae82190a4e 0x32821aec2a51292 0x77c1348ba706c6)) (q (w 0xf74006426982a2 0x356c62383651ada 0x27946c78ca101f6 0x19469b82691612) (w 0x9a60a881db03be 0x1946508c8d12b5 0x27960a881db03be 0xd744f2836704d1))))) (q (q (q (q (w 0x9a615c82a51292 0x166c43642a59336 0x2526698891e86bb 0xeea4f2c14d1391) (w 0x1be44114a878736 0x1d5c0cb885c974b 0x2eae1308580974f 0x1fd63fa84eb0ff1)) (q (w 0x225c44285a3107d 0x2ec660a877a912f 0x2fce446859d110d 0x300e43485a31069) (w 0x2d9438481e70ee9 0x24f61cf893c83cf 0x30163ab859d0eb1 0x305642e859d10bd))) (q (q (w 0x1d42623c08b0e1d 0x91c3744c7983ca 0x31f62cf883a8dd3 0xda1b1c3630dd1) (w 0x165c43442a5854a 0x13ac5014c8390da 0x21b235cc79b0d72 0x3236449885109d6)) (q (w 0xf0a650c7f5100d 0x14744324d3785ce 0x30fc59087729a9f 0x31d41b18bd49b0b) (w 0xa941778beb190e 0xe846884d8f8dda 0x14dc1b18baa9a23 0x35b21b1cd8f0f9a)))) (q (q (q (w 0x52c1a180fd1832 0xd94064846707f6 0x253c4a0802f0482 0x158462882cd18a6) (w 0xbbc1308c7517aa 0x14dc2a2856f054a 0x363c1b1878d1af2 0xfee0fa8a1486c7)) (q (w 0x314250ac2f90775 0xaac0244d6d84b2 0x1daa6c7c2cb0557 0x1bfa6cfcd431a8a) (w 0x82c5fd4da1840e 0x82438d4bfb97be 0x1fbc10487209b47 0x369e10883e69b4b))) (q (q (w 0x36a60528c9308d9 0x78c09f8bfb03bd 0x36b60a2895a9b57 0x2c1a524c0a11491) (w 0x1a7a6d7c34301fa 0x4fc6394db18a3a 0x36ce5638ab098e7 0x283c6dacda10e45)) (q (w 0x7126dbc1e31952 0x1145638ab11a8e 0x612558c8150086 0x76a6a3c1070436) (w 0x36e638d868518e6 0x139c27584df068d 0x4fc0fe87229b77 0x78c0d381df0e8e)))))))))) (q (q (q (q (w 0x68c3b54dbd80ca 0x69c09f87168347 0x3cc639871a9b7f 0x37061f5880e98e7) (w 0x1c6a6e1c0430015 0x1acc5484dad9b5a 0x14541f086a708da 0x18342128dc593d6)) (q (w 0x19e445785ae9b8f 0x22c22d7c6bb0d6a 0x16bc29885b10b5a 0x90c0ae83848b5b) (w 0x16be6d68a11047e 0x1cea458cd15101d 0x68e0d1820303ee 0x345640581f70edd))) (q (q (w 0x36b640a8db317b9 0x36ce40b81f70ef1 0x36ea6dcc2091b71 0x2cc5bd4dc99b5e) (w 0x16bc0ef80fb191e 0x1a125bdc347175a 0x368a5d6c79103ee 0x2e2a6d1c7911b56)) (q (w 0x144c2f6801700aa 0x1a9c45788e9114e 0x1ad41ca83930c7a 0x14b456e86bb0d66) (w 0x154a56ec35b033e 0xf841c785150b92 0x11ac2368293084a 0xb4415e84710596)))) (w 0x1b0448b83b30a62 0x1b9433c861b0d4e 0x2142f686e70dbe 0x57b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,14362787926),(27,1425454),(31,55616823422433217888854151),(32,65289410570967669760229511),(36,435805674616520401644369838214),(38,11843327642267988451354),(43,1085489020795486384),(44,1282437145588709876344517400990511179273355296),(73,14832722075),(114,716158662683549838),(115,282270278373146871828672757766),(119,117570471175457090184601610),(145,1121523315976560841),(175,58654213782778251633642296189116481565),(177,100067437764751),(180,381162111102365694651421762979758390525960),(208,122407096840672632358789126),(209,864778000343506977),(212,10604478619),(213,7822338331537795268742),(243,86871888756769),(281,91819019944070),(282,94018043199622),(283,98416089710726),(284,124804368777350),(285,213862125977699),(286,14905419600110310195234),(287,92918531571846),(288,95117554827398),(289,99515601338502),(296,194620672491619),(299,10847144907794660253702),(307,819750800968704134),(308,106115153797167),(309,1035927981128999046),(310,1035927981531652230),(316,1067478470241165512),(328,70124486732194071539032209),(332,10994736874783114616842),(334,11678351531),(335,11544125578),(338,12953510062),(339,1026919682966642856),(341,3570132469184064351383507946291334),(346,1121528813870096557),(349,86742825904327641916506138),(350,1269037269437549390360631635562667066968262316680731115535),(361,2398346971400487747601),(362,11806425149670160719904),(364,576930535424586147048366473271),(384,8855504605810728960144),(389,11289920815357093109778),(391,7626978365440415862988649202450457),(392,12081062034),(393,12215279762),(407,9187582063122516156623),(419,14362869846),(426,869291496448450713),(430,16106913839),(433,16644579511),(447,1116998273120780440),(449,1116994424628682904),(470,112443752355270242096021554),(474,14564114486),(482,869295894964732061),(487,15503769766),(488,14794739153262386675778),(498,103367400792108542938767439),(499,824246703410593939),(501,12618090910408166268950),(502,1085481323139948679),(503,127008090284233),(509,12987016787981636984849),(510,69521204589668203077222534),(512,1010270902122921207444747485234),(514,58337349238422802915295372),(518,127243279833567804797796360),(525,1085473624679514269),(528,1049431081818857606),(529,65289669010057027776749704),(531,2028466290842674116885172300431366),(532,503637843795665278203456558679590902759458),(533,1085497268072161446),(535,12175328513094859710474),(537,130305953980587),(539,36574286124867380446691360),(547,14564319433),(551,117658482778198),(553,4787193422950786419168146399404172),(562,26599578080260235488075790),(569,12987052816778052313120),(570,1080977169931051089),(572,927820695659610193),(597,7896026205551489368087),(599,75264487744095128357609640),(600,6715331001493094449206),(622,68916704763853643288092819),(634,9187564032779745624237),(637,136903627759817),(642,1085463728604979342),(655,123314123386407213708361757),(656,927827290380263451),(659,16712081601),(661,963870386016215063),(666,98967590600751),(667,227),(668,1884387),(669,136355079839911),(682,72846377854976078946623630),(687,1044962121573064870),(693,13282160193960348811304),(702,1080992019110232232),(703,1117020816129196200),(704,9150666051479267508390),(711,1085492868750647441),(713,131957301805228),(724,14352071350785258668078),(726,36574175444400737622622240),(727,74961333780850447507079302),(735,8892393620597305114769),(742,111829918476942290041921591),(745,9187541526327286505660),(747,289712427268365160154757873716),(748,1121528812594897041),(752,136355885252788),(773,14351864145614343323654),(774,8486466158039661658246),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,3449143),(780,1040432681274704047),(781,3547451),(783,118211594018951),(786,3318037),(787,3186967),(789,3514649),(790,3547417),(791,3514653),(792,1116992773347090489),(793,3383583),(797,3514655),(798,3547423),(800,2271889873848535090615370251567138),(801,14647165183078376472610),(802,14499591248083033849922),(803,94018647244934),(804,3187043),(805,932341341542989963),(806,3186983),(808,2150183021712667094620374800023562),(809,1040455771153162409),(810,2711851),(811,3186995),(812,1040445325188653191),(813,2892087),(815,3579078221848289452046),(817,3547447),(818,3383611),(819,3416379),(822,13872496542762679066649),(824,80273610948675),(828,3547457),(829,3187015),(830,2028448957264014187361744988487686),(831,14647165200672710262850),(832,3732416480631746550397719739105311),(833,14942313105852063088706),(834,711649014735487006),(835,15052993570294320398402),(836,1035908187906162790),(837,12618090910408166268998),(838,7969822186296535220247),(839,80273610948722),(840,3187019),(841,896308694488260742),(842,3481935),(843,1085494517279621265),(845,12654903332112488210463),(847,284755528881373903497283764246),(848,3514711),(850,1080944184179867760),(851,3383643),(852,2842911),(854,3514715),(856,702641815480746012),(859,932333094467510411),(860,9150548929847785488473),(862,80273610948714),(863,614089594226320047600206848140),(865,136903694680245),(867,15906513073),(868,64685206127272410331078795),(869,1589821252104241226),(870,3383667),(871,3416435),(872,3449203),(875,103916131229862),(878,29319808829436374502596625),(880,121509726724252),(881,93696068076206599713513494),(884,101167352111273),(885,1026919683100868776),(886,1966310),(887,1687666),(891,11806208973589243494429),(892,188022327369750),(909,684627416971264024),(916,7895891089862395871265),(927,1085489020191482032),(928,6420169582762187407393),(945,4464634531228745654297),(946,1121528809910419486),(961,8412526040113757782109),(962,95667310641286),(964,716156463526002742),(966,16175136961),(968,864771402066083904),(969,29319808829440772280672285),(971,927821796849270862),(972,96768164479022),(973,963869287847886934),(975,80273610948698),(976,7121253952754528550958),(977,3383607),(979,74962293182703809416765640),(981,16926990841650492131713038),(982,1040449725382910156),(983,114363102494918),(985,8117288055794293702795),(986,1044962122311000233),(987,72846340947973834312122568),(991,11806208971938969419793),(992,2332704912893443004169322554933273),(994,869295894494912657),(995,1121528813870399686),(996,10551929453568162258958),(997,9187582063123053093072),(998,1966254),(1000,932333094467453073),(1005,26296202859679909463449626),(1018,117655865073722),(1048,66497856824778177679360139),(1052,927840490828922958),(1060,16107003994),(1061,16107815019),(1066,3579078226246335963158),(1088,7637780809464249835658),(1099,16108011726),(1100,125359158403281),(1101,113813011112078),(1102,16108011694),(1103,19647258394216945615552526),(1104,1117019161626460249),(1105,1116998272918749241),(1106,1117024659184681049),(1107,10551947470165694996502),(1108,932357836364963985),(1109,1950155949793017888),(1110,1292568830941724704),(1111,3449209),(1112,864776896872423488),(1113,36574286156377732283760672),(1114,52782665293851),(1115,1026940026482163865),(1116,29319698112917294823981078),(1117,36574286124865180886564896),(1118,96218408665226),(1119,29319845686869884500393998),(1120,1116998270905163831),(1121,711652309847171095),(1122,2892091),(1123,819750800968704143),(1124,106115221397649),(1125,9150666051479267893455),(1126,972895730972352647),(1127,8523422700980246069390),(1128,8412692695292820635790),(1129,1026937277300465809),(1130,1080949679992873053),(1131,86441553801713007995387935),(1132,708131022280062442320593084447),(1133,8855139778499468304443),(1134,114363101405199),(1135,13825671192),(1136,12987016787981636935697),(1137,8412683683694915035271),(1138,16108011627),(1139,10551947470165694996494),(1140,86441775180659589822799886),(1141,105563720646689),(1142,7637848342013284106256),(1143,932354531118497878),(1144,968374535870169230),(1145,11437526296992653131814),(1146,106114483200145),(1147,936862535705477259),(1148,132506722082992),(1149,118211393167510),(1150,72846267160992591470190726),(1151,10551974489564368805902),(1152,2629947),(1153,1121528814205984944),(1154,1044962122311065775),(1155,559606930624056423382736355374),(1156,1121523864993988761),(1157,968361891486441614),(1158,1026919682631098536),(1159,932341340871843994),(1160,963850593868234838),(1161,136903694655641),(1162,6715330993791345016878),(1163,3514721),(1164,2892097),(1165,29319845686888028321480733),(1166,2842939),(1167,80273610948704),(1168,716158662817660986),(1169,1040449725382910154),(1170,2629943),(1171,19647073926779507122053142),(1172,2810167),(1173,1292563883072208918),(1174,3449175),(1175,2810143),(1176,1292581477405999126),(1177,3383639),(1178,3088727),(1179,1292563883072307222),(1180,1292563332980850710),(1181,7121267458605139001480),(1182,869290946961080477),(1183,106114617548960),(1184,132505111232685),(1185,1040432131183337622),(1186,1117010367546597430),(1187,2892119),(1188,5866771760855215292512),(1189,932341891634380959),(1190,14315123807345938333762),(1191,132504104575136),(1192,131955221053470),(1193,1621353595046060072),(1194,788217906391629963),(1195,720663362091032723),(1196,29319845722916825407553568),(1197,824241204979908742),(1198,1121502422705299616),(1199,788217356300238987),(1200,932341340804694166),(1201,1085473625686343855),(1202,2580791),(1203,3416411),(1204,2842967),(1205,70126220951324129169359015),(1206,132505111470256),(1207,62871780463815627174445190),(1208,936862535235526815),(1209,16107421726),(1210,1044962120432017583),(1211,1040432130981970062),(1212,14564352151),(1213,126457662914590),(1214,13825720350),(1215,1035913683047817277),(1216,85769557909565),(1217,113262583988288),(1218,19647110820264355939139598),(1219,121508115734677),(1220,923333041904107668),(1221,118211795427475),(1222,9150670557827942449320),(1223,1966183),(1224,16711983288),(1225,132505715417264),(1226,8855414550312466382990),(1227,1425521),(1228,12765561280206010277917),(1229,786479),(1230,1425504),(1231,131955691233424),(1232,1040445877024596103),(1233,11806208971939372072977),(1234,3039547),(1235,3039543),(1236,113808983597127),(1237,810742502202245148),(1238,19647258443769736931311642),(1239,74960522106096258303393944),(1240,2028404384168011861222355525255174),(1241,13872496542212319518776),(1242,87421510336535),(1243,29319845736440270149992480),(1244,55617118610871343442477204),(1245,1116998267818156087),(1246,936862532081139847),(1247,4464580488031405129753),(1248,11879669898),(1249,12618469225971206258775),(1250,116009685147786),(1251,1085492868750647503),(1252,932333094467453063),(1253,9150310227517561577527),(1254,8892393606303452627088),(1255,11806461178466844147744),(1256,96216797241383),(1257,18136064262251954405949466),(1258,7084261359569871495198),(1259,136355885293748),(1260,103915594293390),(1261,96218677321870),(1262,11585073225236054728730),(1263,98967590600818),(1264,58336906516558436010918024),(1265,1121528813870399654),(1266,932345738918355079),(1267,1085497268072218825),(1268,132506722107441),(1269,27506309415048039130251290),(1270,16107814959),(1271,9150404794861318774800),(1272,1040449725315760270),(1273,770203507882049675),(1274,118211594215559),(1275,1026942225639637192),(1276,8412710711340798976150),(1277,936862535503962271),(1278,1085485721589465289),(1279,74962293209726508034818248),(1280,8412683685342639022215),(1281,98967590600800),(1282,13872496542762007986201),(1283,75264635363109006095352008),(1284,932356186829086879),(1285,8486326530506415587462),(1286,106115020226720),(1287,720663361889640587),(1288,828762946549137542),(1289,119310837670039),(1290,7121289990348245041297),(1291,136905573990569),(1292,127005942538409),(1293,206716307021912),(1294,10551929440923711389721),(1295,828762948898070675),(1296,16926990841650492131688462),(1297,1121528813870317752),(1298,1121528813870252208),(1299,1544788004408262688),(1300,29319698144468883111936022),(1301,869298094524833945),(1302,132502963167313),(1303,113647919311233919278841905),(1304,7626978365443625745080110658355225),(1305,69823878608786598065922194),(1306,8892375597952793968813),(1307,1292586425275514912),(1308,29319698112917294823981070),(1309,596758433233301074223644999712),(1310,10552240204141474078742),(1311,1040449725517127830),(1312,65289853522526062416937096),(1313,114363102093451),(1314,29319845736440270149648410),(1315,262466865186225991416331452422),(1316,788217356233130129),(1317,5866771764703841624203),(1318,1544765462205054998),(1319,16926990841650492131721238),(1320,106115221414045),(1321,26599578080260235488083990),(1322,26599578080272879938953242),(1323,1085494518957400233),(1324,8855401009271242760281),(1325,55616491349509745386070151),(1326,106115221397657),(1327,1026942225639629000),(1328,458091013175300982749267083404),(1329,963870381855465495),(1330,9187577559523492823249),(1331,29319661219450040407744537),(1332,118761685926023),(1333,114363102478471),(1334,869295894763380881),(1335,914326942295179403),(1336,8486466158589753508040),(1337,8486331036855224877224),(1338,1562802403186180128),(1339,10551929453568162258970),(1340,950360688727310483),(1341,1121523315976634537),(1342,702624220542902363),(1343,1121523315976364201),(1344,8560329705974331457736),(1345,1040455772629491847),(1346,1121530463808970968),(1347,7121271974300937879709),(1348,12765561280205473407007),(1349,9187577545775973195927),(1350,11437373169657520209951),(1351,106114683740217),(1352,1585381974309797920),(1353,1040450275608510671),(1354,1121528814205984976),(1355,10551893412126692425745),(1356,972895730904776839),(1357,702645114417979425),(1358,7711603811256632574104),(1359,10470252679),(1360,113261912350774),(1361,100615380738099),(1362,13825916982),(1363,869290946491195534),(1364,8486466158589753524424),(1365,284744042757759830836367278102),(1366,96768767647783),(1367,792729753094414482),(1368,3894618832169712749266854195830848),(1369,720663361621205127),(1370,4381495706021261461097490666356870),(1371,710650428004830577800832614425),(1372,72542670448848202592682128),(1373,544755279439118145865691332752),(1374,869298094457725081),(1375,544757697290793403921059741836),(1376,106115221594272),(1377,29319808829428677921341469),(1378,972895731106177177),(1379,125359158263965),(1380,70427898814747242860322966),(1381,136354006221005),(1382,819754099772031030),(1383,118761685942470),(1384,1085494518957547718),(1385,1085494518957662409),(1386,8412683685340961161351),(1387,932353985255563403),(1388,1085473625686147217),(1389,1085473623807074449),(1390,741804924664903434641039105032363283916028151027669868562),(1391,869291496448458905),(1392,1666430276136091730),(1393,132506990485703),(1394,132506990485680),(1395,1085473625417687185),(1396,8412584596254762442891),(1397,869295895300268189),(1398,14905428604010761609222),(1399,127008761258150),(1400,132506989699153),(1401,1040450275608019079),(1402,29319845686869884500394006),(1403,127008023109798),(1404,12618536779965952360470),(1405,1121528264047395029),(1406,14430118089),(1407,1085473625417654417),(1408,1040450275608092807),(1409,1121502422705299632),(1410,8560329705972183711912),(1411,100616455241874),(1412,127005875232903),(1413,53198971783200660266270860),(1414,1121521666105204940),(1415,16107618358),(1416,8560329705974532849870),(1417,1121521666105114777),(1418,1121502421899804825),(1419,1121523865061171353),(1420,136904768413877),(1421,1121523865061089449),(1422,15436529718),(1423,932356186829086859),(1424,85765866643483),(1425,846849518089030855946956030024),(1426,86441553675610017862246425),(1427,932332544577454225),(1428,29319808829438023770046493),(1429,136904835448878),(1430,1044962122311327951),(1431,8486479672687237652682),(1432,1103507267192979656),(1433,932325396946477102),(1434,118761685901513),(1435,936862535503929483),(1436,869298093987979421),(1437,1085497268072095913),(1438,1040449725315375251),(1439,1040455772629557383),(1440,14564352146),(1441,8523373161384344993938),(1442,1040450275608486035),(1443,932356736584630410),(1444,34760233285634986286137366),(1445,792729752825897095),(1446,8486322025257252274310),(1447,7121294492848293650486),(1448,11585037204685372932122),(1449,8892380097151891718286),(1450,1085463729074946190),(1451,130303940485286),(1452,8117414157133615882380),(1453,1049465169229701254),(1454,869295894964723857),(1455,1040428282691272873),(1456,869296444452053046),(1457,117657945587801),(1458,711654512695975969),(1459,972895730300936330),(1460,571996609764109550677930729494),(1461,9150670557827942441133),(1462,968389931650171026),(1463,7932816107058786025568),(1464,98416425255046),(1465,788212957448323207),(1466,8486322025256245641350),(1467,932353986262196362),(1468,96218408771726),(1469,337598327185125554938921048004958067146838),(1470,8486470663288824971398),(1471,1040432681274695830),(1472,788210208669253766),(1473,72844311567401956903420048),(1474,532376785629993634439898587275),(1475,7933036814229268979851),(1476,8523413684433464967302),(1478,684600475714592801),(1479,477896845173195353846318374943),(1480,968361891486474387),(1481,968361341193633816),(1482,1040455773166624934),(1483,69823804979453883109982342),(1484,8486326528305781686406),(1485,15369437304),(1486,10604470407),(1487,11437499272096421175334),(1488,125908511481958),(1489,8707655931444491026493),(1490,188030850195478),(1491,1035913683047768091),(1492,127008760782983),(1493,74962256293718160435437736),(1494,58034269170230913495998497),(1495,963870386017198219),(1496,100616522416158),(1497,14832722058),(1498,1049465171377447046),(1499,584376614251204040031361687691),(1500,1035947225669755014),(1501,1121528814205796553),(1502,12617969311018801094687),(1503,932325396946477086),(1504,72845492303137862524829848),(1505,1121526065158389941),(1506,62871226962395530910769183),(1507,26296202859679909463449614),(1508,797233348962942992),(1509,132504104607840),(1510,8412584591307564245134),(1511,68915892971992665942253714),(1512,98967590600762),(1513,788217906391621767),(1514,8412526042313250930856),(1515,284755528881373903497283764250),(1516,14832787611),(1517,810742502202261534),(1518,864790096045736000),(1519,7084337941660231131200),(1520,815247750492995727),(1521,8523413693231168536710),(1522,12416573609),(1523,87421443252359),(1524,824250002012627091),(1525,1117025214175502509),(1526,968370137823658119),(1527,819705163584626715),(1528,1117012018761105560),(1529,1884274),(1530,824254949143756935),(1531,127558852468911),(1532,10469744698),(1533,58034896418080613427060769),(1534,9187505475537685807239),(1535,7932924198398517723281),(1536,968383331963191431),(1537,15436726368),(1538,15436316700),(1539,435806883542358030672054009992),(1540,65289927304997658451706002),(1541,66498483964537087903039633),(1542,1040455770549117063),(1543,6457072074813548388382),(1544,96768768532615),(1545,8892141388779454971934),(1546,1884250),(1547,136903694917816),(1548,117112015798416),(1549,1121528814205788361),(1550,96768768704678),(1551,8892141388778314014750),(1552,65289410570967669760229521),(1553,12765628834750780792858),(1554,15436333086),(1555,1085481873164558512),(1556,132506722214096),(1557,7637780809464317075622),(1558,10603585566),(1559,11678236702),(1560,131957033476281),(1561,1121523315976298665),(1562,111611034689682),(1563,936862535503962257),(1564,69521389052606440527167622),(1565,1099008064873668765),(1566,1121502422369714342),(1567,711654509138894875),(1568,1117024664621293736),(1569,136353804386393),(1570,1103483076057931942),(1571,648576623611994127),(1572,70428415436174596618125454),(1573,7895909108658951888924),(1574,83570534850647),(1575,106115221545133),(1576,96768768655499),(1577,101167352152230),(1578,6457112614357087412358),(1579,7121294485151041167390),(1580,702640713217089569),(1581,8892199937224012447774),(1582,128104850071694),(1583,576949579437753854169768378502),(1584,113812943519882),(1585,10551785325185745502233),(1586,8892199938323725557814),(1587,131957301805227),(1588,752189109372567687),(1589,1035908187906162735),(1590,284755528844466903999347687453),(1591,1562782060006227994),(1592,128106460790951),(1593,55314075418151553731903512),(1594,106115154485424),(1595,15906463915),(1596,702614320642777113),(1597,702611573541429275),(1598,126457662496870),(1599,1040449175492542598),(1600,11437373169657520111647),(1601,16108011616),(1602,10200932376),(1603,16175112368),(1604,113643491624268673533354039),(1605,614091105974070521880817033383),(1606,1117024663345430617),(1607,824246703410618515),(1608,75264635363083714307678375),(1609,69521130766659259036942470),(1610,69521130766643865874161798),(1611,75264635363083714307678358),(1612,4219253764885110406635521900691482),(1613,7084252339176946802713),(1614,792729752087707787),(1615,869298093987979409),(1616,136353803870266),(1617,720663362090942603),(1618,8154420235271450837128),(1619,936862535235526801),(1620,824246703410593945),(1621,828762948831158441),(1622,1540348726748053526),(1623,6752296548333794738314),(1624,932341339932188702),(1625,828762948898177171),(1626,564555066033151200969620537478),(1627,72543556027690973073178768),(1628,8892371092701952991391),(1629,58034306108762754844328078),(1630,1117027412192166038),(1631,74961997935707891241967775),(1632,132506721845421),(1633,124806650757288),(1634,1026919682631073959),(1635,7859263338288086687922),(1636,12987016787981905428497),(1637,1085463728873414798),(1638,896317493198766215),(1639,8412710711340798935190),(1640,7932924197298468274200),(1641,968375087236792467),(1642,1040432681274720431),(1643,1040437628540108969),(1644,8523364137141049614495),(1645,11437499272096421175318),(1646,810742502202212376),(1647,98967590600810),(1648,9150512902143969075257),(1649,80273610948655),(1650,1884207),(1651,1884334),(1652,79167052046361),(1653,10552240204141474078734),(1654,1884218),(1655,8892371093253386789040),(1656,75264524642109965081100456),(1657,1035926881885814886),(1658,69823878766430176404488331),(1659,792729753228730503),(1660,1080962878159519856),(1661,833264898989719648),(1662,933935),(1663,16643981359),(1664,7600761173241754034209),(1665,10847144907794660253719),(1666,16107004000),(1667,1966176),(1668,16711983320),(1669,1687599),(1670,869298093920878737),(1671,1085463728873529489),(1672,106114483224721),(1673,111829881506892948957519927),(1674,7600923336364719194145),(1675,12765628834200420605963),(1676,702614872076328991),(1677,6936696433977169379421),(1678,846820507706404479814253346903),(1679,869293696008462448),(1680,529886699713699103678827380822),(1681,132504104140906),(1682,788217906391629969),(1683,106110926061674),(1684,14352026281799475060742),(1685,132504104140914),(1686,932341891634380939),(1687,932345739992227975),(1688,87421711687819),(1689,1121530463808970936),(1690,869298093987930257),(1691,869295894897696928),(1692,10551974491763392094230),(1693,932332544376094859),(1694,106115020071065),(1695,132504104665261),(1696,8855301930079440609313),(1697,864774697848676383),(1698,711652310518341665),(1699,55616380669045303061651592),(1700,1049465169229701263),(1701,711654513232846881),(1702,12765583798204147130397),(1703,1116958684795871261),(1704,9150512885652569923662),(1705,136347495161883),(1706,1116976276981882938),(1707,871584748658467005220858331168),(1708,136903694672053),(1709,106114483216529),(1710,810742502202146832),(1711,54408008319310178454085665),(1712,711652313672720417),(1713,7600761203479598972961),(1714,8855139800492855271457),(1715,103916198355110),(1716,465519862336850895076083253388),(1717,6789212565475876470904),(1718,824255500577480843),(1719,7121294487350735511666),(1720,1085473625686122641),(1721,284753715345052498618726211606),(1722,10552186154348875866134),(1723,8892371089404491858087),(1724,127006546518185),(1725,1103508916796055759),(1726,1040450275608486038),(1727,9003074082840069505181),(1728,69823878775441777262977166),(1729,1966127),(1730,86871888060443),(1731,711622073679855645),(1732,711654509541826590),(1733,564558995374124356240726499467),(1734,85765799534619),(1735,3570137421548684402711922130141318),(1736,968380033428299918),(1737,968356393055805575),(1738,1067478468093370536),(1739,684626314707550241),(1740,16711688366),(1741,16174817385),(1742,8412710711340395880598),(1743,864778000075071521),(1744,7084198295981418356761),(1745,3894675782851870500935372248981537),(1746,864774697848881185),(1747,6752224489640446550161),(1748,569517103277402185117482434694),(1750,4056957344113280380144353170038848),(1751,116010759012502),(1752,284755528844466903997535723542),(1753,8486367051903113371681),(1754,7084234350619175419937),(1755,475424289308591641050827194401),(1756,30409335970446197844160376722505867294),(1757,7748497284557959864409),(1758,475424289308596144650454564897),(1759,55314223010125689078906904),(1760,103370241644737440403423254),(1761,68915413320603656676008073),(1762,34396654733286290679365029563996569626),(1763,2564877013933760809496999335916085808271196186),(1764,58035191597513187718340697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aec2ea862d02d1 0xec24185311176 0x18743118613010e 0x19141e886870d32) (w 0xaf42b385650cfe 0x67c47488a7002e 0x2b7428c851b06b6 0x22dc59a83de802f)) (q (w 0x29c478403b9316 0xaf60a3896082d3 0xff2241c20f1951 0xff625283d5096e) (w 0x184c11782310b9d 0x4bc09483e30d0e 0x8be24e83eb0d16 0x2c7c41e859d1075))) (q (q (w 0x143c1f0842508ba 0x1acc49986a70d16 0x2062118c49d0a5a 0x2cda1f1c8170b3a) (w 0x25c665455380de 0x159e2ce8cde8acb 0x1726344859d0d79 0x8be1f2822f0edd)) (q (w 0x1cca1fec3fd16f9 0x1cc230ec77b0906 0x18742ce87790906 0x229c29884711462) (w 0x19e431e86b30dbe 0x13ac1f586a31266 0x2ac5238dc48c3b 0x20f40978129033e)))) (q (q (q (w 0x16742d187a90ef6 0x2ac6e346458096 0x1de42cf819f1076 0x4744af86451106) (w 0x147428d8c050c3a 0xf8c5f98231093a 0x8c61a384eb19da 0xc3a1acc3590f7d)) (q (w 0x18cc45c88af0ce6 0xc3e453819f0c6e 0x1cc230ec77b0e66 0x18742ce8779061e) (w 0xc3e1f1811d028a 0xe9408b85230391 0xf7c561800b180a 0x18c21882d105ca))) (q (q (w 0x2ac2a9846b0596 0x2b7445b87328c3b 0x291424b849f09be 0x21e443b87a9033e) (w 0x1b1c165449f9056 0xe940e4860900c2 0x145c28e8c05022e 0x2c2ef849f0c8b)) (q (w 0x187424289c717d6 0x23ec055859d10f2 0x25fc11381c48cff 0xe3445b84c30722) (w 0x125c2c384df199e 0x21d40cf8a451512 0x2fac00585df0c8a 0x1aec359861b0d4e))))) (q (q (q (q (w 0x123424289c70a62 0x21d4441861d08e2 0x23ec12c8bb10cfe 0xc3c1fe8b070156) (w 0x1bb411881690012 0xd8c1f18ced19ce 0xd7c005461d97e6 0xb2c02382e50316)) (q (w 0xd7c55a46458aca 0xa6c2a9890d091a 0x129425e82590c8a 0x2ac47d8dbb160e) (w 0x1ccc41e81450cff 0x242ce85a310f2 0x20ea34cc4f309ce 0x22842cf81450cfe))) (q (q (w 0x139c34c88751106 0x241b182310c3a 0xf7a118c6ed19ce 0x1674399461d8f4e) (w 0xbac6b6467f9142 0x8bc68b876e8d83 0x8be24e83e51a3a 0xaf409a8a311015)) (q (w 0xf9606e832d039a 0xf4c1ed844513fd 0x8ba3d3c7af08d2 0x7c50d85a307ca) (w 0x4d2117c3eb0d16 0x205c3058a311a2e 0x1e9c68e822f0f4a 0x7c201894d0c4e)))) (q (q (q (w 0x12741f5868b07c2 0x37450d8471065a 0x24b433986b30a62 0x18cc4b386cf115e) (w 0x21447386350c6e 0x29146e385190a36 0xaf43bd801f833e 0x16742d1882b107a)) (q (w 0x33b427586ed19ce 0xd1c24e82310b92 0x7c3bc413586c6 0x220c2cf883b057a) (w 0x172424e81351052 0x339c1188ced17e6 0xd8c1a384eb0dda 0xf64242861c803f))) (q (q (w 0x276c18686ea826b 0x43c55b846701fe 0x1284602801709ca 0xec1ef851d0e66) (w 0x23ec3bd8135093e 0x21e4415883d057a 0x16742d187a910ee 0x2fac0a580dd0b56)) (q (w 0x1ba200bc36307c6 0x3fc1868cf317ca 0xf7c25084df0986 0x167c41d88fb026a) (w 0x2fcc00b88751106 0x1bb45f5829f19da 0x339c11885af0296 0x33ca00bc01f06c6)))))) (q (q (q (q (q (w 0x19fc1af80dd8ace 0x36bc669825917d6 0x5c2798dbb01fa 0xd8c00f85af0296) (w 0x5e3768ce70462 0x182200fc35b1409 0x3fe1888321063e 0xda00bc0171829)) (q (w 0x86c0c4410f8b4a 0x3f607e8a78845f 0x11a2118cc7d1105 0x16bc488431f938e) (w 0xcee1a2833a87cb 0xdc56182d1155d 0x30546728ced180a 0xd8c0d6806b07c6))) (q (q (w 0x69c2e441ad802e 0x20f20d6c017035a 0x8c6118859d0b46 0xc4407f824f1b39) (w 0x19e41d98345067e 0x1b1c18785310d76 0x290c3068471090a 0xdc55782d10462)) (q (w 0x30546728ced07c6 0x30d40d7806500d6 0x1bb400b8363035a 0x12f43228228835b) (w 0x226c2b281df07ba 0x1ac0d384a504b2 0xff45cc806d00ca 0x5441f28dbb160e)))) (q (q (q (w 0xc3e275834709ce 0x21d467981110c89 0x5145f586c10d32 0x8c433f80371136) (w 0x6bc032806b19ca 0xd1c18781a9186a 0x6b427384eb09e6 0x6b600b86ed06c6)) (q (w 0x60414f8ccb0451 0x2dec26f8beb0166 0x132c6698b7d1416 0x3ec07980f90012) (w 0x31b4602430f834a 0xd1c60a8bf319da 0x36ec37681a5061e 0x5c0d680f301f6))) (q (q (w 0x168c405430f86c6 0xcec1d94311902e 0x1a8c16882c50cf2 0xf845da84cd0b86) (w 0x239c612433b8f4e 0x11c429886bb0c7a 0x12746e380850676 0x33b41f18231006e)) (q (w 0xd1c60a8ce517e6 0xc3c07d8dbb0322 0x6b407c80f306c6 0x2aea19dc6ed002e) (w 0x1814178803b044e 0x170c2a3858b0c06 0x22ac35d403b9476 0x11c423385310596))))) (q (q (q (q (w 0xa7c1a2853b0076 0xdc5f58cd30686 0x13945be8ce507c6 0x36ec18781a90676) (w 0x3e407980ed01f6 0x1bb41b181ad0012 0x1943064017802e 0x824378403b80da)) (q (w 0x4fc50781ad8416 0xc42187c1e31b6e 0x1e4219dc97b03ee 0xf9c0ed830f1b72) (w 0x36b2187c1e3039a 0x61c1af836909fa 0x41c0a28ab11a8e 0xf9e2d28db287cb))) (q (q (w 0x5c1b18037061e 0x80c1048dbe893f 0x78c0328dbd03be 0x31cc3e887968943) (w 0x82c10485a3001e 0x7340f187910d12 0x28c3a545678942 0x82c3ab86f30b46)) (q (w 0x169440b45af8406 0x6940ef85af0c3b 0x5c0f1856701e6 0x127e24f803706c6) (w 0xd8c24f83e7006d 0x123411843e7802e 0x78c038809701ae 0xd8c47582f10346)))) (q (q (q (w 0xcec2468da8893f 0x2eb447581e307ca 0x127c18781a31b3e 0x1bb400b83e7061e) (w 0x7dc61243e586c6 0xd8c00b830f07ca 0x1d1c10086fe861f 0x77c05083e598b2)) (q (w 0x12846d180f3034a 0x32745d6449f83c6 0x60c05280d88943 0x137c5be898b11fa) (w 0x60e1788cd309ca 0x3642b3c04507fd 0xcec052848d08da 0x23ac1788d9f03c6))) (q (q (w 0x14ec2a385be8677 0x13945be81830686 0x3cc07d833b05e2 0x23ac17884a101f2) (w 0xd8c187849f1b3e 0x1bb41f3801703c6 0x1ddc0fb8814802f 0xc3e246846c8307)) (q (w 0xcee444859d111d 0x2a8c1c543e7802e 0x127e33b866b075e 0x97c058c0b11179) (w 0x12860028d9284bf 0x11b22d7c0b31701 0x4fc1c245bf80d2 0x8cc11b8a110686))))))) (q (q (q (q (q (q (w 0x16ea11bc243047e 0x2e52313c5450a8e 0xfcc5a28b670472 0x194e3298a188c8b) (w 0x277233fc11f0e75 0xe444ee4699934a 0x12ae46184aa8d83 0x110c3d646f3866a)) (q (w 0x53c55944439246 0x20ee00184348f7f 0x2e7a455c13d1391 0x10d423748c384a6) (w 0x1c840fd874491fb 0x276e46087d4934b 0x281642585991115 0x138a505cb570b81))) (q (q (w 0x1442507c02f0056 0x229c3548a19833e 0x1cb4674877494f3 0x345441a4aa39ac2) (w 0x21ac0fb88189563 0x2b760fb880e9567 0x20d4405820b0e05 0x1c1c105880e966b)) (q (w 0x2d16105870e966f 0x1dea56ecadd0ee5 0x7943b54ab39566 0x1c5a0f2c7470e46) (w 0x2e344074b7b83de 0x2064104873296fb 0x2bae1b88aea9717 0x21aa5c6c35316d1)))) (q (q (q (w 0x8143844b45968a 0x20620d6c1ad0e5a 0x20ca5ccc80b0b3e 0x215a5d8c85f0b3e) (w 0x112439f4add95ba 0x2ed62d188168e7f 0x2d3e5a78d710df5 0x2c6a61aca0d1405)) (q (w 0x281441e4b1b8af2 0x34c435e484b9096 0x281e6848a0698b3 0x31ce0fb8a751511) (w 0x2ffa5bdc1e916f5 0xdd469b4bff991e 0x238e1f888e29953 0x1dd25c5cb8b10d5))) (q (q (w 0x68c408875103d2 0x20d42cf886a8347 0x24ae49581ce83d3 0x61a665c2f10d2d) (w 0x1b82674c1070276 0xd5c30746e187a6 0x6b46da881086af 0x78c6868aa29a2b)) (q (w 0x347661f838a9a2f 0x202a69bc21f1a19 0x236c40d4d019a02 0x35b631883b291b7) (w 0x1cea6c9cad91545 0x7945bd871903f6 0x2d2e1318b4a83cb 0x2dee1fc82630ac1))))) (q (q (q (q (w 0x2a5a6cec21d0701 0x5bc0e04a9783e6 0x340668088349b47 0x36a63ad820310d9) (w 0x36ae43881f70f01 0x36b63ef81f70ecd 0x210c6dac59f111d 0x117c22b88be9b6f)) (q (w 0x74422d852e917f 0x1abc353863d0d66 0x26b245fc8bf0a26 0x2dfc1a18345060a) (w 0x12ac3b3434384c2 0xd466644ab8a56 0x7b60f68464935b 0x30e453880031765))) (q (q (w 0x2ece49784d294e3 0x21343bc8bc70fc9 0xb6016826a9873 0x1f943ff83071871) (w 0x18d44b385109873 0xb246a482ca999b 0x73c4538c7a9a93 0x36e604681d298f7)) (q (w 0x12826dec08b03a5 0x283c32244a18056 0x2ae40628b149b7f 0x50410b8d91031a) (w 0x70a062c37909fe 0x176c5424ab980e2 0xdee193837a962b 0x240a6e2c9190a61)))) (q (q (q (w 0x186401b4dc78b16 0xb541d7834505a2 0x31142fc42d58762 0x2d2c63f4c4586c2) (w 0x2642364c7f85c6 0x334e1868cd29b97 0x218a54cc1531531 0x15dc5984dcd914e)) (q (w 0x3722598c5fb0bf2 0xd960a2834106ca 0x218a2e9c8990ba5 0x147448d4dc9833e) (w 0xfde1fb83ce9237 0x1ba26e7c19710c5 0x1bc4f84dd1850a 0xc00481569ba7))) (q (q (w 0x12b4074867c9bab 0x12cc06f867c81d3 0x12b62bb85c281bf 0x9742b883690521) (w 0x2a541598a2484bb 0x12ce6e289a28523 0x1a3a33ec5371195 0x2f9c6e2c1db034a)) (q (w 0x2543474a4b9496 0x292c389409b8136 0x1cdc101875d0416 0x78c0fb877f0412) (w 0x4f4698868e9497 0x1d743898a4b026e 0x80c105877f0e6e 0x2102525c1f70412)))))) (q (q (q (q (q (w 0x2a46ebc7cf0b4e 0x37660f18ca3014e 0x376e09e81370d1d 0x221c0e580cd1341) (w 0xf044d78597064a 0x21f45288d5b17fa 0x16644208ad91122 0x277a066cad91122)) (q (w 0xe7c1cd81b913c2 0x26862cd87ce910f 0x22440dd80d305da 0x944438ad9019a) (w 0x26c34781dd029a 0x1c4c525881d03c6 0x37646ed8737040e 0x7040608c9e819b))) (q (q (w 0x3ac07981dd0746 0x1cdc1038713019a 0x20740f18dd91bb6 0x298457f40cd9496) (w 0xb2c4d040eb85fe 0xe741b783be829b 0xbcc17c89df0377 0x17c0758891029a)) (q (w 0x376c04a81dd00d6 0x7f410087370e26 0x20740f180cd0eba 0x5dc1e140cd9496) (w 0x1c4c40e8bc901a6 0x29b417c89de81d7 0x5b40b7811101a6 0xbfc2cd8890829b)))) (q (q (q (w 0x5dc6c5416f903a 0x1f3c0b780d30086 0x21f4038806501d6 0x3ae3898737103a) (w 0x63c0b7c36f13bd 0x72c44c82f305f2 0x21f40a680d501a6 0x277c1b788c882ef)) (q (w 0x26863ae807905f2 0xeec0b7c37502dd 0x221c0bb80791342 0x3ac347802b004a) (w 0x1c4c39b881d01e6 0x5bc1e240eb8eba 0x5bc464875c82ef 0x2c2a443c75d00f2))) (q (q (w 0xe7c1cd89df05f2 0x1d74443814d0382 0x70c44c818e829b 0x277c0888404910f) (w 0x3060bb80c105f2 0x1e41cf8da314d9 0x1d74075814d0182 0x7d40f587370e26)) (q (w 0x78c066877f03e2 0x2102060ca4b103a 0xf7c448848b0b32 0x5f406d84490b1e) (w 0x29b40e381c1098a 0x21f41798079073e 0x277c17c83c4819b 0x3ae066816f0222))))) (q (q (q (q (w 0x6140e080431add 0x3ae066816f01d6 0x4440de8a1513bd 0x2a1c4ef414d82de) (w 0x5340c280430196 0x1d74066816f01d6 0x1dfc0fa81eb0e26 0x292c40e81e303b6)) (q (w 0x5bc46440cd8182 0x7ac389875d11ea 0x3ae525881d03ea 0x1a3c05680af1bad) (w 0x5360ef8065034a 0x5bc57f85991121 0x1c4c05188411ab6 0x77c0a6875d0402))) (q (q (w 0x78c06680eb0efe 0x3360608a4b103a 0x76c0d2809b03bd 0x7f43bf87130eba) (w 0x33439b81f1040e 0x2d5204dc1e30182 0x26c43740c1814e 0x3360048c9c8137)) (q (w 0x76a075c35f13bd 0x2d1c237414d842e 0x5f6130856082ef 0x1e420dec0d10929) (w 0x7521cfc14f0292 0x64c3ed44059766 0x24a42684449860e 0x2106350868a8e27)))) (q (q (q (w 0x1732464c49d0a29 0x1d943c046998d32 0x278635485149343 0x285600580071969) (w 0x3252525c553053d 0xa7414f80030156 0x1634154860894c3 0x162c2bb8aa894db)) (q (w 0x2a1e2e08a250b86 0x16d42f88a710c11 0x29c654385770ada 0x2cba543c92f099d) (w 0x1ebc5868bb91076 0x18242f788f89077 0x1c8c09287d49553 0x276e31889da9617))) (q (q (w 0x17d2597c30713a5 0x14dc53d4b478bfe 0x30ec2ed85d89767 0x278447345d98b1a) (w 0x29943044bc9833e 0xb9468587bc97fb 0x2ecc41c858d1206 0x6aa3deca850bba)) (q (w 0x2c003858b0246 0xa4454a8cc3001a 0x15242ee87bd138e 0x6ae5428b151766) (w 0x1ef62dd85fd0be9 0x3400580070b91 0x15e4313858d152b 0x189c54a4b158f7a)))))))) (q (q (q (q (q (q (q (w 0x339a54ac7bd0af2 0x2c542e08a9505ca 0x2c5624e8510952b 0x9ac2da8a0b19cd) (w 0x17742fc83610af2 0x22f264ac7bd152a 0x18cc6758b87010a 0xf8c59583b30ce6)) (q (w 0x1d940f28ce519da 0x2e1c05988bc83cb 0xb4456381e519ce 0x9ac64a85c10c12) (w 0x92c2bc8a71119a 0xc8c1b083451226 0x15dc54a85dd0bf2 0x7960d586270f7a))) (q (q (w 0x1ef6434859d10d5 0x29c633b89170a5e 0x29c454ac3af07c5 0x79424688eb08e2) (w 0x37264ac3910356 0x305c4e34c9d874e 0xd1464e83a9049a 0xea60d581e5192a)) (q (w 0x20443fc86f70ea1 0xf8c1cb8c04982f 0x29c41a28ced152a 0x9344e385db0bf2) (w 0x37424688eb08e2 0x2b1c2ed8bfc94e3 0x342454ac489138e 0x6ac0f283a914e2)))) (q (q (q (w 0x271c2ed8a168753 0xea60f283a90492 0x17e2538cc7b0fed 0x29c263dc5dd0646) (w 0x1aec31e8a3d947a 0x12aa538c4710a5e 0x1ef24fcc11d13f2 0xdcc1b089f914e2)) (q (w 0x2a545fe85f90972 0x17743b289c718f6 0x23ac1d4824b049e 0xea60f281ab091a) (w 0x339a197c549065d 0xaa415785f51a92 0xc8c50b8c9d0f06 0x145c1978bfd0bf2))) (q (q (w 0x305c1d788b08a93 0x2cac04289d88f07 0x27e63198ceb19ca 0x27e439d8d870ee9) (w 0xe9c5fc87830ce6 0x152458d85f501ba 0xd141c8848d11d6 0xcbc5fe85f90646)) (q (w 0x6ac1d48d090a2e 0xc0bb40dd83ca 0xb345ad8c710753 0x2cc19785f50b72) (w 0x32ea2a4cce5006e 0xb345ea83391876 0xc47e47838166 0x12343c18ce691fb))))) (q (q (q (q (w 0x299458d8d090912 0xdb41b085f50b72 0x37419785490bf2 0x8c40f2c1ab03ca) (w 0x103c2ac41ab8356 0x338440545499502 0x13bc09084ce8f07 0x10bc32a829893f3)) (q (w 0x1454151805b0876 0x1ab41c7838b1432 0x173c36a86d30c36 0x12342e04299833e) (w 0x27401e80d88547 0x10ee0f1844e813b 0x1dc40f180e51a41 0x1c14100874d03ea))) (q (q (w 0x39621d88470e52 0x244403284830039 0x7d43b8895701ca 0x1ca438282010e9a) (w 0x3960f1843b108e 0x7449d81b51579 0x4f40a681df0046 0x20343a6877101ca)) (q (w 0x82c100872903ea 0x10ec38281e3108e 0x39601581868047 0x46a0dac5710b85) (w 0xdec2fd411b898a 0xb4164437b8bea 0x1474289402d8596 0x170c233855c8877)))) (q (q (q (w 0x9dc320444f859a 0x2ddc29d82cc84ef 0x158c459453b8166 0x19062e085bb05a2) (w 0x11b20b1c16308d9 0xdbc4b146558146 0x336c2f285cc8e0b 0x1abc3318131177a)) (q (w 0x127435586d1125a 0x19cc36f8a308bcb 0x14c44a383ea8e53 0x65c21d477189da) (w 0x211e25881da8877 0xebc16b82db06ad 0x11fc4a642d78762 0x2ea44bb435788f6))) (q (q (w 0x52c0a986a488f7 0x134453187729167 0xd3c3f749118d16 0x26c3e4493b900e) (w 0x200a50bc7eb0efe 0x2042518c861033e 0x1bc1654a659a86 0x2e1c59689f10b72)) (q (w 0x2632538c0a702a2 0x228a4c6c2450b1a 0x336a540c345077a 0x2af62688a959252) (w 0x2cc521806b1891 0x23c45308c5e9487 0xd8444080031486 0x290e12582470166)))))) (q (q (q (q (q (w 0xc2a98b5b16a5 0x25c2530c29f0166 0x29841678c4918e2 0x91c059856d1486) (w 0x4943b84a438496 0x1fdc3fc8721100a 0x1ac5d7896094c3 0x118623084d09637)) (q (w 0x8f2595c8cf10a5 0x2c4c5114b538726 0xd341a78737112a 0x2caa5fec87d068a) (w 0x2cae43e811d0262 0x9d41988387075d 0x174041426f84de 0xe1e2ca888c84eb))) (q (q (w 0x1eaa610c21b1841 0x27da624c34d03de 0x107e0c28189083e 0x36a4fbc1f31b79) (w 0x226402b4c7b8442 0x1bae17286ea80af 0x1cb43ba81ef14c9 0x37044064c959b3e)) (q (w 0x32d652c886c993b 0x21b265dc18310cd 0xffa23ac47508f2 0x1cc02443ff89ae) (w 0x1d043e144798006 0x1f0e34f88608e83 0x280a684c367189d 0xbb41e14d21873a)))) (q (q (q (w 0x13044c985069a87 0x1342260cd331446 0x35be2768507824a 0x2cc48780f303bd) (w 0xee001803a9b0f 0x86417680cd121d 0x367e26b8bb89b17 0x9641908c4f1ad5)) (q (w 0x178c1a0833f192e 0xd8a64bc36306ce 0x177441c4d099a12 0xd8c1b382591922) (w 0xf3c2be4d099a12 0xc8450985f7083a 0x26441738bcf188a 0xd8c61e80f506ce))) (q (q (w 0x2f3c6b383bc979f 0x325c1b183671a12 0x2f5412c8c1c979f 0x359c3008c9084b3) (w 0x18061b18367077a 0xfcc11a8cb70aa5 0x5d416789950066 0xcc0598156996f)) (q (w 0x15f42b08b95196e 0x311458c8175083a 0x359c62980f512ba 0x14dc1b18367187a) (w 0xb142ee8bcc81eb 0xd9c4c880f51922 0x180417382ed06c6 0x11b207acc97179e))))) (q (q (q (q (w 0xd720abc46f0882 0x1f420bac03704d2 0x3d40ba42698432 0x5d60cb886481eb) (w 0x3d607a852706c5 0x170a220c4eb0a59 0x2c340f245798af2 0x151c6ca41e588aa)) (q (w 0xbe41ba83ba8afb 0x257622a8a048c03 0x18024c8c5270355 0xd7c50f46018442) (w 0x287e0d28da6940b 0x30212ec2fd04b9 0x83c4ab40c18536 0x238e1e988e2979f))) (q (q (w 0x11e202bcc8700ad 0x189c4ff4479848a 0x8b611686508c4f 0x2aa213bc53f04ed) (w 0xf2c07446518b16 0x2446265891081d3 0x367a4ffc2451b1d 0x178c00b4aa98066)) (q (w 0x238e1eb88e2802f 0x27fa257c361095d 0xdbc00349ff85c6 0x252c01b4c3d86ea) (w 0x27564ea87669923 0xfcc0018d8116cd 0x2ea65cb8b951752 0x9e644d827908d5)))) (q (q (q (w 0x1caa44dc1970ea1 0x27641e04c978242 0x1746b44cb785c2 0x143c0c88d1a9a13) (w 0x313c5394d1b8a2a 0xd8c1b38caa94e7 0x331419e4cab848e 0xd9c2f18b9b1ad6)) (q (w 0x284c1e74d6986c6 0x115412386c3095e 0xd8c1b3834101ea 0x12bc5398d689ad7) (w 0x12be1b183671956 0xe846b48d79112d 0x11541b18c751606 0x35ac6b440f581ea))) (q (q (w 0xd8c1b38c4f04c2 0xa9407a84af1956 0xa962d3803681eb 0x3d61b1852701e9) (w 0x1cb21b1cda50ff1 0x7421b3cd4b18f2 0x72a257c5110d52 0x6a60d781a900be)) (q (w 0x1382354c21d1279 0x13861fc85610062 0xa263da828916bd 0x1dbc419819f0fe5) (w 0x33ac6c681d094e7 0x2d7e03281ae9607 0x313e0f181c70345 0x1e0263acdab103d))))))) (q (q (q (q (q (q (w 0x24ec3e949d593aa 0x206c1a788929277 0x103c2494c798fd2 0x16f42e1858b0b1e) (w 0x32ae09d8d46881f 0x22f2674c8b719d1 0x2d7c0e44ceb84c6 0x6a40e24d4780ba)) (q (w 0x1bae17586ea8353 0x35a65518d3d03cd 0x35ae19b892909a5 0x173c6bcc3051285) (w 0x205a29cc5330a72 0x1eda6c0c81b0b2e 0x723dbc4bf1132 0x1c221a3c34701ea))) (q (q (w 0xf943a8881103fe 0xf96175857883ff 0x15e638c835b0f01 0x27f2668c15119a1) (w 0x16fe1f489c70b7e 0xd44099812b1361 0x4ce6a587748257 0x27723e5c7cb0c11)) (q (w 0x12743b1491d923a 0x200c2ca88008ec7 0x1f9c4e7888e9363 0xd3c32049cf9032) (w 0x63419281869b1b 0x36562cf87589b1f 0x1fdc0ca8c3f0e89 0x24bc4fc41959642)))) (q (q (q (w 0x9d613a80d8925f 0x1d2a4fccccd039d 0xe5c4054b219b2a 0x2a3c4ee4c3f8e96) (w 0x185c31a866719b6 0xe8c4d74a8f8c6e 0xd3440749af81ea 0x167c66f4ccd8e56)) (q (w 0x2fbe5f787dc9b3f 0x203c432801f0e55 0x167c387401f908a 0x14542c48d12908b) (w 0x199c4b386cf071e 0x65451e849d0c6a 0xc1c3ac873b0e9e 0x16141d645898e8a))) (q (q (w 0x1b6c3378399069e 0xa5413886150c86 0xe3c66d83370632 0x199c36786171a3a) (w 0x1d4c51e86350c6e 0x1cec0ca874f0e7a 0x1d143ae83070eb2 0x11b40348644852b)) (q (w 0x266218cc8cd1246 0x1b6e24e83eb12d2 0x1c5239ec20310e1 0x133a3a9c8710416) (w 0x233649987a30dc6 0x12b61ef89c70959 0x1c5c39682030e45 0x28f60fd875092d3))))) (q (q (q (q (w 0x34763ef87db0ee9 0xb3c5a680350751 0x102406f43a98166 0x2f4c09b86469b47) (w 0x191e5248d251a1e 0x278c481827d19e1 0x76c0d2879084fb 0xa3e14784209b4b)) (q (w 0x108624e85e51431 0x206250ccc8b0599 0x9941fb4c8b8b2a 0xfde2d0881884cb) (w 0x97a6d3c4eb0999 0x145fa425f8006 0x26f601589bc97eb 0x9946d5c25f19cd))) (q (q (w 0xebc1688ba284cb 0x271c3d34ba38766 0x156c14685809b7b 0xa0400b826a9b83) (w 0x2540ec4281804e 0x29c462041d9834e 0x2cb45cb8b8718ba 0x5040a64c5d829e)) (q (w 0x2e4c103800e9baf 0x278a5c9c149029e 0x58a661ccc51986 0xfcc5968b950b72) (w 0x231c0188ad482c7 0xf7a56acb95172e 0x8440ec4dd982ae 0xfcc5d08dd89bbb)))) (q (q (q (w 0x377e6a687589bb3 0x2f8c0028033160d 0x2f8a1e7c537079e 0x2a7a6f0c2611612) (w 0x53c0ef81e10426 0x378e1098b90953f 0x352615482b51a91 0x5da6f2c2531729)) (q (w 0xb1e5ca83f3058e 0x33458d8c5d1a75 0x2cc4a5853b0aaa 0x1841654555997e) (w 0x240668d470392 0x5d60ba875e9637 0x47c6318353126d 0x318e19281c0926f))) (q (q (w 0x2a7a3e7ccfd0f9d 0x2fc0b340af815e 0xd6c27984b2817f 0x376c6e244b38412) (w 0x34ee27985ac99fb 0x33f46a3c1a712a9 0x33f63e7820f17a6 0x2e0e16685051705)) (q (w 0x113a6e2c3b11039 0x113e2b8825b05d6 0x26f42ae85b91121 0x14dc3778bf30b2a) (w 0x30440188033111a 0xd4c19a4c118f9e 0x113c17289de9bb7 0x223437785951122)))))) (q (q (q (q (q (w 0x11b26f3c7cf0a6e 0xbbc6e24d779aee 0x13bc2834dc585a2 0x37a61b9832a8a0f) (w 0x21405981d10efd 0x371c44a4deb8f9e 0x18643f58bfd069e 0x37ac59581ce9b8f)) (q (w 0xd146e38bf29657 0x233a6e3c7cf075e 0x13cc42987370282 0x35dc238853109d6) (w 0x37ac59582cd0efe 0x1f3c43e86ef17e6 0x3d43f589170c76 0x207429388951aef))) (q (q (w 0x37143e74dc79b8e 0x37146e3886e9b8b 0xe3433586650ce6 0x25c4595877e9b8b) (w 0x2fcc13085570fd6 0x1f3c2e18a0b0dde 0x214c6e986449b8f 0x22545f984eb0cb2)) (q (w 0x11546f589910596 0x1bbc6e9c4e70f9e 0x21bc6e384710a62 0x214a6f6c63b122e) (w 0x233c39b8def824a 0x1dfc19a811d19fa 0x9843f58b2b17fa 0x37ac24282cd04a6)))) (q (q (q (w 0x21f46e386ef17e6 0x33f458d4df18f9e 0x1cdc42981130c8a 0x264444a84f309d6) (w 0x21bc563853109ce 0x167c24489c70cb2 0x11c444686ef17e6 0x1eba58dc7cf10fa)) (q (w 0x1bbc5f9858b0aae 0x2c6c2e085c31416 0x19846f886330d66 0xe443e789811bda) (w 0x1eb430b86f29bdb 0x94c31b816f197e 0x25043778bf30b16 0x17042e18a0b1b8e))) (q (q (w 0xd1407a87eb0a4e 0x14ba0b7c7cf12c6 0x21bc2388b1b14fa 0xcd45968dee8de7) (w 0x85c12985630e6e 0x374c3bf82cd0bda 0x1fac1e08b2b1bd6 0x14dc4b1834501ea)) (q (w 0x35dc33086e517e6 0x149c44a86ef10de 0x1bcc4314a7d8f9e 0x5bc53e86330d66) (w 0x5be1c88ded103a 0x271c56385df0c11 0x21f42db86ef0912 0x1f3c17582e513be))))) (q (q (q (q (w 0x22546c687ea8b6f 0xc9c2ee832119aa 0x1f3c3048bf30ba2 0x2b1c4f38bf28643) (w 0xbbc40e887d0642 0x1f3c17582e513be 0xf846b787368bbf 0x1dfc4b88cfd10de)) (q (w 0x19cc31989331656 0x1fac4298bfd0766 0x14dc5f98905165a 0x1bbc2ef85b50b16) (w 0xbbc40e89810b6e 0x37141c8816f05a2 0xe1c448416f8f9e 0xdb419f438782de))) (q (q (w 0x2dfc1b480ea8bbf 0x48409887370fd6 0x288a075c7cf023a 0x3134275889506e6) (w 0xc744a1436989ce 0x11bc03781768de7 0x252c0428a1693bf 0x32a24f3c7cf0596)) (q (w 0x31c42364a7d843a 0x111445b4b2b859a 0x31c45ad84690c8a 0xda4561886297fb) (w 0xbbc0b1881d10a6 0x2cc6f3889112ee 0x22343778bf30b2a 0x313616887cf0a6e)))) (q (q (q (w 0x58c40e8def124d 0x25dc17782530fd6 0x16540598891059e 0x14dc44686ef17e6) (w 0x1cdc168809b0f9e 0x31343ae8cfd197f 0xe1e04d83870526 0x1d7467e8cb9175d)) (q (w 0x6444b08a71032e 0x14dc3e78805070e 0x22342ca88910dde 0x3044347886317e6) (w 0xe1c0c886ef12c2 0x32fa431c7cf100a 0x218c00481371382 0x6443e786ef12c2))) (q (q (w 0x5ba1c3c805070e 0x252c149809b1b9e 0x170a431c75d0f9e 0xe4458d89c19656) (w 0x1e8c48b8673075e 0x20741a683350cc2 0x64448789b50426 0x1fac402816f10c6)) (q (w 0x2fcc2ca82611122 0xa4c1668253111a 0x26c3e7894b0166 0x218e3778737070e) (w 0x252c448829302dd 0x1f3c44686ef0b2a 0x373c40283870136 0x218c67e875d100a))))))))) (q (q (q (q (q (q (q (q (w 0x20146e4816e870f 0x22441c3877f0136 0x5be149888d0b2a 0xd341a98d2b1039) (w 0x23fc31b8617066a 0x1d761c3877f023e 0x28942b684670ab1 0x28de2758a3690c7)) (q (w 0x271c4c5885313ce 0x2c6e04d887d08e2 0xd141de86050b81 0x1dfc6448c81103a) (w 0x2cae30b88af070e 0x2cac4298bfd0b81 0x1964129887d0c6e 0x158c3e782610fd6))) (q (q (w 0x285c677885290fb 0x225458d838710fa 0x1d7439b853710c6 0xb2c04282530fd6) (w 0x98432c8d2d0d1e 0x22445f987cf0592 0x1a3e377888d0b2a 0x279c27581311261)) (q (w 0x2cb42ac885307c2 0x1fac1c3877f0d1e 0x218c44a82c904c2 0x165444887cf0596) (w 0x14dc3778bf3111a 0x26a4298416f82de 0x18cc49686b309a2 0x26c6e6868f8c6e)))) (q (q (q (w 0x22441b488050dde 0x92c075888d0b2a 0xe1c3bf816f1bce 0x16d42ae473797e6) (w 0x16dc1f085170642 0x24b435984d10a5a 0x18dc31983911302 0x21416281d3113e)) (q (w 0x26c1b480eb0e6e 0x14dc16883870efe 0x20745f98de70496 0x22342ca889105de) (w 0x58a04dc16f0f9e 0x26c42983f302fa 0x1bbc5f985951122 0x1f3c0b78537111a))) (q (q (w 0x119c2e0409b90de 0x18641308dc102fa 0x3d43dc85371732 0x178c2ca890681d7) (w 0x152c19680eb02df 0x2d5c07a85371032 0x3d43dc82610586 0x152c196816e81d7)) (q (w 0xb0e07a85371032 0x23ac0cf84eb14a5 0x2034407876b1022 0x16e45cc8b9513f6) (w 0xb0c40f858105e2 0x240378b07023a 0x194c07582cd117a 0xf8448282610fde))))) (q (q (q (q (w 0x3d43dc853702fa 0xb0e2cf880a81d7 0x3ac4bb88190156 0x7b2190c0f50f72) (w 0x2034391876b09de 0x90c0a58139028e 0xb9437f8bdd0642 0xf8440f858105e2)) (q (w 0xa2413082c902fa 0x25dc042853708f6 0x5bc07a87b901d6 0x14dc40c854b065a) (w 0x165440d413981ea 0x2dfc4a1831d0dd6 0x205407582c90272 0x3d440c87b904c2))) (q (q (w 0x4e668481dc81d7 0xc620a5c3d50b7d 0x304604416f87e6 0xc9c19c8b051986) (w 0x288c54289e314f6 0x1cca0f6c4df0ada 0x2ab41c443198b2a 0xc1c331861b173e)) (q (w 0xc86642871c863b 0x77c0798b730e35 0xc846a38d250142 0xe1e1d281c086d3) (w 0x11ee0d381a50469 0x13be28c851b1299 0x34c43df8b910e35 0xeac1b489688abb)))) (q (q (q (w 0x78c0d6872d1a8a 0xf7c1f4865486d3 0x166c38e43e991a6 0x16de56c8d0d0e6a) (w 0x321438e82ed155d 0x1c6c04a81dd00d6 0x169c39345bf8f7e 0x77c05080a30e3a)) (q (w 0x78c6a585bf0292 0x16fe39683690e46 0x1bae37d808d0fb1 0x1bbe38a808d1085) (w 0x1c563b78a391069 0x1c7639a81250fd1 0x1cde39681251959 0x21b438e88d50f85))) (q (q (w 0x1dbe3d186288ebb 0x1e323bfc58b0c11 0x36744a747b98a8a 0x3d412582451a7e) (w 0x2a3c0e747c38a4e 0x104c24487a68f9f 0x25ac2ad44898afe 0x1c5c33f82948aff)) (q (w 0x11b42dc8c408cff 0x184c20047a78ab2 0x11843e44401824e 0x1aec359863d1266) (w 0x24f41b344618262 0x1fae0e681e314ca 0x201609283691615 0x1c6a406c3690e45)))))) (q (q (q (q (q (w 0x2e3c5ed481d840e 0x204004811890a7 0x46655f844d1576 0x218e15882af157d) (w 0xc8c0e5844d1575 0x7bc378486f864a 0x7cc38c46f18dea 0x2aea0f9c6f1040a)) (q (w 0x25941c742058226 0x1bd64f786fe8de3 0x368243ec8db1005 0x6940ff488d8412) (w 0x78c0ef81db0146 0x225605988ce9123 0x21c244fc2131a8d 0x331c66248db9a9e))) (q (q (w 0x14c21eec4a507ba 0x15b41184907922e 0xb8c00549319096 0x2f7c675496585d2) (w 0x69c4af49698f22 0x26066ca8c3e92d7 0x26a618389d3072e 0x7245c687c70ebd)) (q (w 0x18442580570a6e 0x135c0b281011702 0xb2c0f08bed09ce 0x1f1c1bf83dc93a7) (w 0x45c4c043dd89b6 0xdfc2fe83df0656 0x31c40f685bd11f2 0x321c51983dd09b2)))) (q (q (q (w 0x212c18983ef0a6e 0xe444e98b810536 0x19cc16583af0dee 0x19843d182d10c56) (w 0x7844da8335124e 0x94c5f6834d02ba 0x7b65f68c5504b6 0xdfe5f6895f0465)) (q (w 0x27c42d7806f1295 0xb440f683dd8166 0x94c1bf811d124e 0x167c40041ed97da) (w 0x2e7c26dc7f306ff 0x1f1e1d986730f46 0x50426d81ed11bd 0x1f1c16880cd12be))) (q (q (w 0x7b6129832d0012 0x5040c889a91349 0x78c0ef81dd1a8e 0x7b612980a703da) (w 0x29c456b8afd0379 0x33d44b8815707ba 0xc2a58ba107e6 0x336a3e3c0a70012)) (q (w 0x136c47cc6730f46 0x257c0f1811d0766 0xb3c168806b12aa 0x29c3e381ed18a2) (w 0xc6618c873483db 0x50426b89db1446 0x36da4c0c345065a 0x212c2b282291212))))) (q (q (q (q (w 0x7840ef896b00d6 0xd141a7834d1302 0x29c0f68559165a 0x166439342298756) (w 0x5245bd871b0f8e 0x8a42b687350282 0x2dec1a689db0e36 0x5441d581410292)) (q (w 0x1e5c2cf86bc8453 0x8a40f685af0acb 0x7b61d5814916f6 0x45c194877f07bd) (w 0x1ac4184229958e 0x1c6e4f88aa08653 0xb343ec86c7170d 0x91c38d826b0b3e))) (q (q (w 0x132238dc7e70006 0x2438d84a7076a 0xf3e13083ce8993 0x1c6e42b84eb10c9) (w 0x257c0b481ed0fcd 0x4b420041698a6e 0x28cc19b88f3062a 0x2a5c387850504a6)) (q (w 0x19a431d86170da2 0xc1c425838f0cd6 0x8c42a582930a8e 0x2441e87a91056) (w 0xab414e80670096 0x31145d544019002 0x2c1c26b857d0b6a 0x24140be8653059a)))) (q (q (q (w 0x19c004853704c2 0x1f9a2bec2ad053a 0x1dec0cf857d0802 0xa74035823102d2) (w 0x10020b4c801055a 0xf3c3f38801033e 0xab414e823102d2 0x5ac0b9832a8803)) (q (w 0x1dec4aa895f175e 0x2f8c1898a330802 0x14dc2a38169079e 0x1ac00480030462) (w 0xab414e85fd0c0a 0x5ae462852e82d3 0x65c28e8477071e 0x8643ac886b108a))) (q (q (w 0x217c4aa889f03c6 0x31441a288c28803 0x19a417789630c2e 0x1dec0cf838f1096) (w 0x20643f383070802 0x200415c816901d6 0xab41498605053a 0x1ac42f883d0462)) (q (w 0x43608681c882d3 0x5a61568169053d 0x1482200c59f0fe5 0x1974333838f0b3e) (w 0xca42648307173e 0x15bc1a2832507be 0xa4c2a3878d12c6 0x19c0b482310866))))))) (q (q (q (q (q (q (w 0x180c30282ad053a 0x1004161858b0bfa 0x5a42a382531466 0xae411880eb0012) (w 0x156a161c2ad053a 0x722219cb570b6a 0x14844d4456f822e 0xeac2cf87d919c2)) (q (w 0x2b4c4df83468afb 0x72408882290e4e 0x167c2be87d91086 0x1ac0b482c30802) (w 0x94c301860500c2 0x14dc2198a3304c2 0x8c4156829d0a8e 0x2c342a442298012))) (q (q (w 0x8a42b68a25150a 0x151c2c584330582 0xab414e82310a6e 0x212a114c84b0bfa) (w 0x15f45cc42c38f1a 0x162c42544018802 0x10042fa8b11161a 0x180c0b483250652)) (q (w 0x151c51982530bfa 0x24142ad82c30012 0xa7430285370462 0xca61148563055a) (w 0x100408b840f1095 0xb0c19485f70656 0xc4c12982c11466 0x158c48285590ab6)))) (q (q (q (w 0xa7430285fd0452 0x8c429b82ad0a8e 0xda08bc00902d2 0x45c14f41698b42) (w 0x298a08bc09b055a 0x2192114c11d1286 0x45430b8de911e6 0x299c1c4872b0cd2)) (q (w 0x203c3ee8397060e 0x4563fb874f10ae 0x1474594815f0a5d 0x1ec4438881f0ebe) (w 0x1a2a0afc80710fe 0x14742758441128e 0x65c1cb8b2e8583 0x1fe454088110fbe))) (q (q (w 0x24a434542c38582 0x1d1c18384eb11e6 0xb0c3a287430ea2 0x2e7a161c49d02be) (w 0x13243518a610cc6 0x130c58983450d16 0xb0c4c88d3309ce 0xc4c2b781ff022a)) (q (w 0x27c41308a33068e 0x181404d84550526 0x242c585fd0c06 0x151c13c806100d6) (w 0x11bc1f0848d08e2 0x16cc3c68c7700ce 0x154c3638c5104a6 0xab414e829f022e))))) (q (q (q (q (w 0x14740b5838c822b 0x30146768197072e 0x5ae1f181ff0f7a 0x13cc161c76f02c9) (w 0x1f9c4358733066a 0xb0c19a4313911e 0x16743f287311142 0x137c4ed811d0626)) (q (w 0x130c25e811303c6 0x7240e382590202 0x167447741018ade 0x794080816b10be) (w 0x94c08a860d0996 0x16cc363878d18a2 0x11bc13c8471091a 0x1ac03080670aa6))) (q (q (w 0xa7c14e8c770006 0x151c30286030b16 0x40608b82ad0526 0x404633844b1495) (w 0x2b32080c2ad022e 0x2f441a2836d173e 0x26c53d85f91226 0xcdc1a2868c822b)) (q (w 0x22a41838b9f008e 0x281408488c7128a 0xf4c35c85810486 0x212442f410989ce) (w 0xefc5b08d16822f 0x7540f188eb0262 0x4220b5c19f11ce 0x426273809b022a)))) (q (q (q (w 0x3374621836116fd 0x24b434581090956 0x18dc08e81210c2e 0x12740cf816b080a) (w 0x22a41448973022e 0xd1c3e689b10166 0x181408086ed1246 0x164404d85370bfa)) (q (w 0xf6413c808514d6 0x111423483e10a8e 0xed42fc41098896 0x1014295813106f2) (w 0xd1c0cf80f5093a 0x248c4b985810606 0x2cc45482890592 0x1f3437689b1022e))) (q (q (w 0x11a41f080850a6e 0x112c13c810904a6 0x151c1ec84450b22 0x42604d85fd0202) (w 0x4565ac81af038d 0x12520b5c93903a9 0x4c41a3892311f6 0x2c3c183816b023a)) (q (w 0x2140528973033e 0xb2c4a5826104a6 0x1f3437689b10592 0x164c21a82b3022e) (w 0x42604d81010212 0x18220b5c2211a85 0x30ac36486c71132 0x26b45098b710f9a)))))) (q (q (q (q (q (w 0x2bbc1a0833d1ace 0x36120eac5370ac2 0x226452f851113f6 0x25ca12cc517158e) (w 0xa4c0cf82cf0166 0x1f3408b838913ba 0x26c404d83071096 0x404325810884f3)) (q (w 0x96413c83910c12 0x1f344d8884b076a 0x186c4b381d5022e 0xf8434586a30d3a) (w 0x156c2b08aef0bde 0xd1c24e84e70a6e 0x178c5cd809b022e 0x156c37641098dda))) (q (q (w 0x42629b81091862 0x247a0eac20906d1 0x1efc4a442598f7e 0x200c2cc87f284f3) (w 0x1bb45ca884a8513 0x1dea084c5370212 0x1f3214ec75903d6 0x356c5b0816b15fe)) (q (w 0x80438f87670df6 0x5ae3a181fd03d6 0x2d8463286a90f99 0x2d3c58742ad9a7a) (w 0xa14156871f040e 0x78c1d183bf0782 0x1e24423416b82d6 0x1bec3a18d3117ce)))) (q (q (q (w 0x82c0ea82031b5a 0x5ae0f1816b0faa 0xab650e849d125d 0xb320bfc17f01a9) (w 0xb0e12d82e90142 0x2c820b5c16b0fbd 0x268a189cbb10a3a 0xbdc2e24329868a)) (q (w 0x17bc4c8432b8922 0xcf611885bd08aa 0x17a21a0c2030ff1 0x269c66d43698ba2) (w 0xa8c5d884db0b9a 0x474012804705ee 0xdf400e8189031e 0x96122832d0496))) (q (q (w 0x1a8436f83eb003d 0x201466d86610f46 0x78c01283631886 0x342a00fc32d003a) (w 0x18240e08093063e 0xabc15881ff006e 0x2b9457182f705ca 0x78c4a7858d049a)) (q (w 0xf542f0809387aa 0x253c2c6824b003e 0x10ac672401f83c6 0x18240db81dd118e) (w 0xabc0ff88eb006e 0x178457282f705ca 0x914125832d07aa 0xc7e0f1894f0b1a))))) (q (q (q (q (w 0x7fc24782f70b81 0x92c2f083df1876 0x78c4a7858d049a 0x207c39e875e87a7) (w 0xdc1518d0a8803 0x103e0ff81a31a1e 0x18245368c3b055e 0xc7c1e984c5098e)) (q (w 0x78c4a7858d003e 0xc7e6858036803f 0xbdc1518a6d1a1e 0x284155444b8b1a) (w 0x2dac3238d0f1696 0xbdc1518d0b006e 0x91461d81ff0346 0x17440f1894f0b1a))) (q (q (w 0x36f463e42ab803e 0x231c2d2842b1106 0xdc30481b703ba 0xb9415781ff11d6) (w 0x2b94571809305ee 0x7c2e882ab07aa 0xcb42c6824d048a 0x182200fc1e3129e)) (q (w 0xe9c20e84171852 0x92c4eb858d1876 0x6de20e8c288127 0x12fc56582ab87be) (w 0x68a20bc24d1132 0x78c4a781ff0896 0x7c4eb8093082e 0x1d4c40f401f8496)))) (q (q (q (w 0x7e00f809a882f 0xa8c68782a51a01 0xe9c2c6840e883b 0x103e1d082a9055e) (w 0x148c5638ae3159d 0xac40ff80930d7e 0x78c126824b05ee 0x2edc23c444b8b1a)) (q (w 0x92c56281490482 0x6a223cc24d048a 0x11e40d1807916b2 0x32f46bd84e11832) (w 0x18244eb84c70976 0x137a248c1e30496 0x7fc0d184e108f2 0x124429180570972))) (q (q (w 0x2b944c6853707a6 0x78c2c6844b1282 0x7c207894f07a7 0x76420b401f83c6) (w 0x1b6a207c1e30802 0x1fbc106809b1162 0x5744a780bb1bba 0x76a05dc1e3039a)) (q (w 0x2ec0ff420d834e 0x4ac31f820d101e 0x204c404878f0c86 0xd3c1a8834909d6) (w 0xa84120804b081e 0x228c1e9801d1182 0xcb40f1894f003e 0x191c15287828097)))))))) (q (q (q (q (q (q (w 0x23042c682f70546 0xcb40f1894f003e 0x262420f81c48177 0x2ec0ff8107034a) (w 0x7c4608345049a 0x26a05dc1e3129e 0x163430485d10d32 0x2b1c1f689828257)) (q (w 0x19bc0d083990256 0x1e3c49d8643047a 0xd441a488131012 0x105c59b82010416) (w 0xa8412686f503fe 0x4445183d3003a 0x78c4a788c117a6 0x12c5f3801f065a))) (q (q (w 0x78c4a788c10176 0x27cc15b4011803e 0x163417b809500e6 0x2b1c215861c8097) (w 0x82c0d38075038e 0x99c02586f503fe 0x4dc12080c1006e 0x9341228011027a)) (q (w 0x7c45188c10b1a 0x4619681e3129e 0xbdc15181f71731 0x228c2c688eb13aa) (w 0xcb40f1894f003e 0x191c4c140118022 0x7fc0d1834f0546 0xe9c0f1858d0802)))) (q (q (q (w 0x7c1d088c1055e 0x336c04d40118022 0x1fbc1a08744803f 0x163420e81fe8097) (w 0xaa415783a70a4e 0x149c1d381a30022 0x240c11840738022 0x149c0ff82f70546)) (q (w 0xcaa03ac58d0022 0x2ee2c685d90aee 0x904095cbd3006d 0x2d640e381a70b42) (w 0x1f425689cc827b 0x176c5a2813d0562 0x78c2c6824d0c12 0x68629380bb11d6))) (q (q (w 0xa920e3c9030679 0x26442fa81c705ca 0x14945638b130aee 0x82440681a18342) (w 0x1d4039858d049a 0x260a11ec0110a4e 0x306c2fa81c705ca 0x14945638b130aee)) (q (w 0x8f4446880d049a 0x163429380750176 0xac448141c78022 0x71c40c83e3027a) (w 0x163411e888d101a 0x1cc03a80bb11d6 0x4f60f180110a4e 0x4f440881a10359))))) (q (q (q (q (w 0x149c12680750176 0x1ce008858d00e6 0x28d44e382e5063d 0x176c12685ef0f96) (w 0x33c203ac58d0c12 0x2ee122890305ca 0x1d44c884550462 0xe9c2c6832d0a6e)) (q (w 0x264422a823080eb 0x4f42ff8a84827b 0x306c118413d80ea 0x4f444c8291158e) (w 0x1d62c6824d00ea 0x2b8c56840938126 0x4f41268ac6827b 0x25f20d0c58d0a6e))) (q (q (w 0x342c453803703da 0xd3c66d86610c76 0x47454985371732 0x2a4c5d88a9309b6) (w 0x328445d41c789be 0x24ec32084710ff2 0x2bc42f3423d8fde 0x1b4c48b84eb0a62)) (q (w 0x92133c6cd0dbe 0x1dd4451872d041e 0x18f446b8267065a 0x1d8c11e85cd0daa) (w 0x24c3e18073065a 0x131c2e88537027a 0x182403a824b0bc2 0x132c2c683a70342)))) (q (q (q (w 0x215c27588ba804b 0x203c1a7864108e2 0x17443e18073004a 0x16341d381a10c12) (w 0x940e3801c804b 0x24c3e18073065a 0x1d412585e10976 0x16341d381a10c12)) (q (w 0x71e5498db6804b 0x1e0411ec0c10a75 0x18f417288d70b7a 0x173436a8db702d2) (w 0x201c44781c7003a 0x178425d802510ca 0xcb40d086090ba2 0xe9c2c680730496))) (q (q (w 0x339a012c09300ea 0x26c03a802517d6 0xf7c39f8608804b 0x2b94126824b0bc2) (w 0x11243af40758b1a 0x1dca049c781100e 0x34743ed84eb17ae 0x68619683071b0a)) (q (w 0x1fe43fa87930ed1 0xcb400e87450fee 0x34743ed8d88838f 0x71c1838d850342) (w 0x24e196801d0126 0x137c30484b900e9 0x85c0b98093197a 0x34fc1a283810302)))))) (q (q (q (q (q (w 0xe8417a894f0136 0x914125832d0a4e 0x1d601280730b1a 0x1bda0b9ca4109bd) (w 0xa543d18b990ce6 0x68604d83070666 0x4742c788b702e5 0x33c24784db0342)) (q (w 0x89417b82a30b82 0x94039858d049a 0xa3c0b940cf80ea 0xdf4067417395e6) (w 0x1d4122832d0496 0x3c4147818a819f 0x2b145808173094a 0x17b46db41738282))) (q (q (w 0x2e8c4c1418b8dce 0x136c0c58679063a 0x29b422684850722 0x139c02b88b70c12) (w 0x17042de856302e6 0x1cc2c6824d131a 0x1d4122832d06fa 0x50404d824b197a)) (q (w 0x189c2218d0a82e7 0x2ad20d0c6e11132 0x12940788bd91802 0x68456284e30972) (w 0xabc01b86090dc2 0x50465e817305ca 0x163412680cf042a 0xcb4125837d004a)))) (q (q (q (w 0x2ca2067c075048a 0x1d64400849d09d6 0x26740b4885f111e 0x1da2078c32d003a) (w 0x62a0b9cc81173e 0x94c2758b9f0cc6 0x2f8c6db84db03d2 0x158c04980c10a76)) (q (w 0xb945b58c0d0b7a 0x14dc01280730b1a 0xcb4067801d0136 0x9403980cf01e2) (w 0x161468940cf8136 0xe3c1cb880f1032 0x18d433386cf13ba 0xc1c0988a770b12))) (q (q (w 0x167c3c140f19b0a 0xa8c11e82248343 0xb942de859f0f06 0x33c4dd85a1006e) (w 0x1d4012858d065a 0x8962aa8bc0819f 0x30fc290804d0ded 0x136c5cc823d8e96)) (q (w 0x2dac2e085bd044a 0x16342cf816905ca 0x276c04d802500e6 0x89603a832d019e) (w 0x65c37b83970099 0x217c3ac88191002 0x33c4ed822504cf 0x1d40128073065a))))) (q (q (w 0x243c29040cf8136 0x167c0b481911b0a 0x2cc61f422593ba 0xa560ee859f02d2) (w 0x252c16482531351 0xe3c01b829305ca 0x19fc14a81910b42 0x1d41338225072e)) (w 0x26c1838073004a 0x44b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1117025210349314081),(11,1035928528602734689),(14,14362787926),(15,1396148323836420118),(17,14362001441),(18,132502762266679),(22,8486322025807343861928),(27,1425454),(29,1035945575932190859),(31,55616823422433217888854151),(32,65289410570967669760229511),(36,435805674616520401644369838214),(37,105563585724449),(38,11843327642267988451354),(43,132505983983792),(44,1282437145588709876344517400990511179273355296),(57,132502761431073),(58,132504104575031),(73,614082942846771751070577647648),(77,114),(78,62870636662092568835793031),(87,968387732291444871),(88,932341341274325127),(93,75264524664630714949877933),(95,5679292590952196048860084468629521),(96,1085463729074856075),(98,616566683046265496742223143065),(102,96768768565387),(103,1117025210350182455),(110,75264524574545525981036622),(111,16617236399593237087901235419493253126),(114,65287897906425678936473735),(115,282270278373146871828672757766),(116,2028471242300489109506482273075206),(117,127005874454574),(119,117570471175457090184601610),(120,3894613880105885009517838246084639),(122,1581239),(126,116010826260627),(127,129757137494162),(128,1941675),(132,136905305563302),(134,66497856869814173953056908),(135,1425511),(138,66497856775239131735359626),(139,1966170),(140,36558070272436923235397987096841093264),(141,995394484165582994),(145,1121523315976560841),(149,720663361822449710),(153,711654513232322590),(154,74962293182703809349656776),(156,3813538712263556332951467646402699),(158,1085497268072366281),(165,8892357582454437519499),(166,869282149592932502),(171,113813212414094),(175,614076293680814751536298721312),(177,72846304045475188767637681),(180,1425515),(181,12214255649),(183,1040450275608494287),(185,93697580709222842920001574),(186,1116978477548396571),(187,113812742193290),(190,1040455772025577647),(191,537328847096122236276697055372),(193,1031429878388105249),(197,15939103885649318182968),(202,86871887831067),(208,9150512907648506880057),(209,105563720744993),(212,66497856775239131735425170),(213,1121528812863488078),(214,83572547919905),(218,1085494517749383337),(219,1085489020795486409),(221,106115020095641),(222,8855378519866314465441),(227,7895918118058840244279),(234,83569393803297),(236,5903674262249538723979),(242,75264524628593120563003584),(243,86871888756769),(244,1687648),(246,4685796232327512740683547532599351),(249,711652313672458273),(255,105563586428961),(258,4462657536922256616090412386558096),(262,720663362091008139),(274,6369273354937505407431118592344119),(276,69823362090945329506803735),(278,262473513392659557448776220682),(279,65288783368158364753363089),(280,1884366),(281,91819019944070),(282,94018043199622),(283,74960485190077466081837190),(284,124804368777350),(285,213862125977699),(286,34231515500377536600331837945586049056),(287,92918531571846),(288,95117554827398),(289,99515601338502),(296,194620672491619),(299,10847144907794660253702),(300,64985666478542520029626464),(302,8892371075658583056529),(303,113811735830663),(306,13893034119),(307,58034195243625432788426784),(308,932351236409311377),(309,1035927981128999046),(310,1035927981531652230),(311,6491138615640113003696900110884896),(314,4219246330294658346999938901188744),(315,277330306866150144393750085666),(316,64985666478548567410745440),(318,75264524664630714949877934),(320,1035919732711039073),(324,16107814970),(327,128102769434758),(328,1121528813870252205),(332,19109802617489906538005272892369387551),(334,711654510145839137),(335,11544125578),(337,1085497266461343889),(338,1425487),(339,1026919682966642856),(341,72846193342493848220860620),(342,299616249482075199291347124249),(346,1121528813870096557),(349,86742825904327641916506138),(350,7637776301465502171283),(352,299616249703454172813558284317),(353,1040427732532715665),(355,69823804979453882640195722),(361,2398346971400487747601),(362,96722588789153246367678496),(363,7870367244415686452791706793541649),(364,576930535424586147048366473271),(384,8855504605810728960144),(389,11289920815357093109778),(391,1085481322938507406),(392,126457663193152),(393,113260167438429),(396,16107372568),(399,1687726),(400,11678187544),(404,11806749408842458857489),(407,1121531013564604623),(413,16644882552),(417,4685689757393953241241532473016346),(419,1753174),(426,869291496448450713),(427,117269494288329120636485649),(428,11806461178465904492561),(430,16106913839),(433,105563317288993),(434,64986515060298954740342873),(435,711654513232322591),(436,1693488158186733624),(445,75264192533143952200892568),(447,647226),(449,1116994424628682904),(451,6678442016945235722380),(463,7932964730244871307328),(468,8486434619096563007647),(470,112443752355270242096021554),(474,14564114486),(482,869295894964732061),(487,1040449175492681903),(488,14794739153262386675778),(494,571993285550394749589646360710),(497,15436611648),(498,1121528812326477993),(499,1117019163707097185),(500,68916704772862492212977809),(501,12618090910408166268950),(503,127008090284233),(507,12885426223),(509,12987016787981636984849),(510,8486470661086043586694),(511,8486479664990051819654),(514,26297162157915291007500302),(518,127243279833567804797796360),(525,1085473624679514269),(527,564567458592767445992035500180),(528,299616249518986732075724759071),(529,65289669010057027776749704),(531,2028466290842674116885172300431366),(532,503637843795665278203456558679590902759458),(535,12175328513094859710474),(537,8892398123648451731622),(539,36574286124867380446691360),(541,12765583798203610259485),(544,12987052816778924843040),(545,1040453024387563727),(547,14564319433),(551,8892371099300633370793),(553,4787193422950786419168146399404172),(560,106690950599804599530684447),(562,26599578080260235488075790),(569,12987052816778052313120),(570,131955220938833),(573,770202957992124550),(577,824246153520562329),(580,9150670556178675261608),(591,1059731987518848873676346228762),(592,14429577351),(597,963870386419859479),(599,27808651527870649867649038),(600,6715331001493094449206),(601,36573585072016539659739153),(608,75264524642103368145567896),(621,1687610),(622,68916704763853643288092819),(631,117269494288334069109948482),(634,9187564032779745624237),(637,136903627759817),(642,1085463728604979342),(643,12618117929805699014681),(655,123314123386407213708361757),(656,927827290380263451),(659,16712081601),(666,98967590600751),(667,227),(668,111834013960417611940257874),(669,74961997931187249117126794),(681,114363102224523),(682,41210956506996753523431941510786179224),(686,64985666478548567813398552),(687,1044962121573064870),(690,113259496685702),(691,69521130730605173451858054),(693,13282160193960348811304),(700,9150296712868308394014),(703,8560329705972183736494),(711,1085492868750647441),(713,131957301805228),(724,14352071350785258668078),(726,36574175444400737622622240),(727,7637740263871517638790),(731,7121289977152964534296),(735,7932802596809591758872),(740,126453636219014),(745,75264340183677529101050044),(747,289712427268365160154757873716),(751,1121496924475826326),(752,136355885252788),(754,859166961513258265664530341919),(768,869298093518168209),(773,14351864145614343323654),(774,8486466158039661658246),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,3449143),(780,1040432681274704047),(781,3547451),(783,118211594018951),(786,3318037),(789,3514649),(790,3547417),(791,3514653),(792,1116992773347090489),(793,3383583),(797,3514655),(798,3547423),(802,8523368657784717525126),(803,8892118861434395500689),(804,3187043),(806,3186983),(808,75264524592565422921318576),(809,127008761110697),(810,936862535235395729),(811,3186995),(812,1040445325188653191),(813,2892087),(815,3579078221848289452046),(817,3547447),(818,3383611),(819,3416379),(822,13872496542762679066649),(824,80273610948675),(828,3547457),(829,3187015),(830,1117024664487125199),(831,5829873772400663068700),(832,3732416480631746550397719739105311),(833,14942313105852063088706),(834,711649014735487006),(835,15052993570294320398402),(836,1035908187906162790),(837,12618090910408166268998),(839,710640149700285549333606301718),(840,3187019),(841,896308694488260742),(842,3481935),(843,1085494517279621265),(845,12654903332112488210463),(847,284755528881373903497283764246),(848,3514711),(850,1080944184179867760),(851,3383643),(852,869290946961055897),(854,3514715),(856,702641815480746012),(859,932333094467510411),(862,80273610948714),(864,11585406521845049909274),(865,136903694680245),(868,64685206127272410331078795),(869,1589821252104241226),(870,3383667),(871,3416435),(872,3449203),(875,103916131229862),(877,284754017687192385712879280150),(878,29319808829436374502596625),(881,93696068076206599713513494),(884,101167352111273),(885,7600878292668978028559),(886,1966310),(887,9150512881256066441231),(888,1400651923061030938),(889,8523229028602338467990),(890,9150449851753615007760),(891,11806208973589243494429),(892,188022327369750),(898,8892199941622327533721),(905,1400667868462891030),(906,510079052002438738937011978254),(909,136345482371159),(910,8855256894083166822423),(916,1020135437826175646525613670425),(923,103371053468114267950211127),(927,132505983885488),(928,783712107270357025),(942,4868228962204416073311884812148768),(946,1121528809910419486),(952,284755528844462396549617623062),(961,9150512907648506642489),(962,95667310641286),(966,16175136961),(968,864771402066083904),(969,29319808829440772280672285),(971,927821796849270862),(972,96768164479022),(973,963869287847886934),(975,80273610948698),(976,7121253952754528550958),(977,3383607),(979,614088083290492036487918715022),(981,16926990841650492131713038),(982,1040449725382910156),(983,114363102494918),(985,8117288055794293702795),(986,1044962122311000233),(987,8892375604000712237256),(988,16175112385),(990,1884256),(991,968361891486376071),(992,2332704912893443004169322554933273),(994,869295894494912657),(996,10551929453568162258958),(998,1966254),(999,3914940843157395123115444261830678),(1000,932333094467453073),(1005,26296202859679909463449626),(1013,6457139632101057110047),(1026,58035154640940006470066199),(1030,105563317084184),(1038,45944568216195854193926161),(1052,927840490828922958),(1053,75264118800224598531629260),(1056,15827824379233628250182),(1058,9664323600),(1061,1966286),(1065,3914950763908924189811467533164577),(1066,3579078226246335963158),(1073,544757696995631995089851752600),(1079,544756790485752738703819907216),(1086,1080969474155085885),(1088,7637780809464249835658),(1091,37887237359087562859652910133361606792),(1094,864770299802165273),(1096,7637816825065451446305),(1098,69823878766430177478303894),(1099,16108011726),(1100,125359158403281),(1101,702614324535320603),(1102,16108011694),(1105,1116998272918749241),(1106,1117024659184681049),(1107,10551947470165694996502),(1108,932357836364963985),(1109,932333094467477639),(1110,1292568830941724704),(1111,3449209),(1113,8855405529915917942896),(1114,52782665293851),(1115,1026940026482163865),(1116,29319698112917294823981078),(1117,36574286124865180886564896),(1118,96218408665226),(1119,29319845736435318991872026),(1124,12765664862997775466522),(1125,9150666051479267893455),(1126,1022573837773095336522956595222),(1127,8523422700980246069390),(1128,8412692695292820635790),(1129,1026937277300465809),(1130,1080949679992873053),(1132,708131022280062442320593084447),(1133,136347495669789),(1134,114363101405199),(1135,13825671192),(1136,12987016787981636935697),(1137,118210990121095),(1138,16108011627),(1139,10551947470165694996494),(1140,86441775180659589822799886),(1141,105563720646689),(1142,7637848342013284106256),(1144,968374535870169230),(1145,11437526296992653131814),(1146,106114483200145),(1147,936862535705477259),(1148,11843327641718031310870),(1149,118211393167510),(1150,932357286340444295),(1151,10551974489564368805902),(1152,2629947),(1153,1121528814205984944),(1154,1044962122311065775),(1155,1932097572362125344),(1157,968361891486441614),(1158,1026919682631098536),(1159,932341340871843994),(1160,103369872903525593663594566),(1162,6715330993791345016878),(1163,3514721),(1164,2892097),(1165,29319808793399880902377501),(1166,12802558334100885135386),(1167,80273610948704),(1168,716158662817660986),(1169,1040449725382910154),(1170,2629943),(1171,19647073926779507122053142),(1172,2810167),(1173,16926990787607296603275286),(1174,3449175),(1176,16712016078),(1177,3383639),(1178,3088727),(1179,36572035410387666330664985),(1181,1116998272918437945),(1182,869290946961080477),(1183,106114617548960),(1185,1040432131183337622),(1186,1117010367546597430),(1189,932341891634380959),(1190,14315123807345938333762),(1191,132504104575136),(1192,131955221053470),(1193,1621353595046060072),(1194,788217906391629963),(1195,720663362091032723),(1196,29319845722916825407553568),(1197,824241204979908742),(1198,1966159),(1199,788217356300238987),(1200,932341340804694166),(1201,1085473625686343855),(1202,8412526042863006523531),(1203,3416411),(1204,69822550420686495070371904),(1205,788217356501565579),(1206,132505111470256),(1207,62871780463815627174445190),(1208,936862535235526815),(1209,16107421726),(1210,1044962120432017583),(1211,1040432130981970062),(1212,14564352151),(1213,126457662914590),(1214,13825720350),(1215,1035913683047817277),(1218,19647110820264355939139598),(1219,121508115734677),(1221,118211795427475),(1222,1117025214175510701),(1223,1966183),(1224,136905372663886),(1225,132505715417264),(1226,8855414550312466382990),(1227,1425521),(1228,12765561280206010277917),(1229,786479),(1230,1425504),(1231,131955691233424),(1232,1085462078800461854),(1235,3039543),(1237,810742502202245148),(1239,9150454354254805311640),(1240,1966138),(1241,13872496542212319518776),(1242,87421510336535),(1243,29319845736440270149992480),(1244,55617118610871343442477204),(1245,1116998267818156087),(1246,114363102060679),(1247,4464580488031405129753),(1248,72845455409661261185933454),(1249,12618469225971206258775),(1250,116009685147786),(1251,1085492868750647503),(1252,932333094467453063),(1253,9150310227517561577527),(1255,96723216019022085041291296),(1256,96216797241383),(1258,9150449851754554531870),(1260,103915594293390),(1261,1116998272919207993),(1262,11585073225236054728730),(1263,113812742430862),(1264,1292583126337929242),(1265,1121528813870399654),(1266,932345738918355079),(1268,132506722107441),(1269,27506309415048039130251290),(1270,16107814959),(1272,1040449725315760270),(1274,118211594215559),(1275,10551830369978246414353),(1276,27808651527870649867649046),(1278,1085485721589465289),(1279,52896887902249042893193350),(1280,8412683685342639022215),(1281,98967590600800),(1282,100617461899411),(1283,9187577558973267247304),(1284,932356186829086879),(1285,1085481871218172070),(1286,106115020226720),(1287,118761685377159),(1288,828762946549137542),(1290,8412526041763293757582),(1292,614091105974070521880817033358),(1293,206716307021912),(1295,824246153520504977),(1296,16926990841650492131688462),(1297,1121528813870317752),(1299,1544788004408262688),(1300,29319698144468883111936022),(1301,869298094524833945),(1302,132502963167313),(1303,113647919311233919278841905),(1304,131948911779867),(1307,10588976087196347531296),(1308,29319698112917294823981070),(1309,596758433233301074223644999712),(1310,702614322790277145),(1311,1040449725517127830),(1313,75264524651106718908276895),(1314,29319845736440270149648410),(1315,262466865186225991416331452422),(1316,788217356233130129),(1318,1544765462205054998),(1319,16926990841650492131721238),(1320,106115221414045),(1322,26599578080272879938953242),(1323,1085494518957400233),(1324,8855401009271242760281),(1325,55616491349509745386070151),(1326,106115221397657),(1331,29319661219450040407744537),(1332,118761685926023),(1335,914326942295179403),(1337,113260301500443),(1338,1562802403186180128),(1339,10551929453568162258970),(1340,27808651527885493341773846),(1342,869290946692620441),(1343,1121523315976364201),(1345,1040455772629491847),(1346,1121530463808970968),(1347,1292581477406097430),(1348,12765561280205473407007),(1349,9187577545775973195927),(1350,11437373169657520209951),(1352,1585381974309797920),(1353,1040450275608510671),(1354,12654984380961251581974),(1356,972895730905047175),(1357,702645114417979425),(1358,7711603811256632574104),(1359,968380033428209799),(1361,86871620321313),(1362,13825916982),(1363,869290946491195534),(1364,126458401448087),(1365,284744042757759830836367278102),(1366,96768767647783),(1368,927847086958428193),(1369,105563720335393),(1371,710650428004830577800832614425),(1372,66496823744058005491163275),(1374,284752808613717738307371589654),(1376,106115221594272),(1377,29319808829428677921341469),(1379,125359158263965),(1380,70427898814747242860322966),(1382,819754099772031030),(1383,118761685942470),(1385,1085494518957662409),(1386,571997215260460429914624344232),(1387,932353985255563403),(1388,1085473625686147217),(1389,1085473623807074449),(1390,105563720204321),(1391,869291496448458905),(1392,1666430276136091730),(1393,132506990485703),(1394,132506990485680),(1395,1085473625417687185),(1396,8412584596254762442891),(1397,1121502422235340957),(1398,14905428604010761609222),(1399,127008761258150),(1402,29319845686869884500394006),(1403,127008023109798),(1404,12618536779965952360470),(1405,1121528264047395029),(1409,1288115257482665998),(1411,100616455241874),(1412,127005875232903),(1413,7084369463005371957271),(1414,1121521666105204940),(1415,16107618358),(1417,1121521666105114777),(1418,12765664863547799822362),(1419,1121523865061171353),(1420,136904768413877),(1422,15436529718),(1423,932356186829086859),(1425,846849518089030855946956030024),(1426,86441553675610017862246425),(1427,932332544577454225),(1428,29319808829438023770046493),(1430,1044962122311327951),(1431,34758831188952601950732314),(1432,75264524628593670587252920),(1433,932325396946477102),(1434,927847086018904097),(1436,869298093987979421),(1437,1085497268072095913),(1438,1040449725315375251),(1439,1040455772629557383),(1440,14564352146),(1441,8523373161384344993938),(1442,79171951271969),(1443,136904768725208),(1444,34760233285634986286137366),(1446,8486322025257252274310),(1448,11585037204685372932122),(1449,1000285777286429109445917474850),(1450,1085463729074946190),(1451,130303940485286),(1452,8117414157133615882380),(1453,1049465169229701254),(1454,869295894964723857),(1455,86871821664399),(1457,117657945587801),(1458,711654512695975969),(1459,972895730300936330),(1460,571996609764109550677930729494),(1462,968389931650171026),(1463,7932816107058786025568),(1466,8486322025256245641350),(1467,932353986262196362),(1468,96218408771726),(1469,1040455773166362759),(1470,864774697849143329),(1471,1040432681274695830),(1472,788210208669253766),(1473,72844237739893265418879118),(1474,532376785629993634439898587275),(1475,7933036814229268979851),(1476,8523413684433464967302),(1477,105563317682209),(1479,477896845173195353846318374943),(1480,968361891486474387),(1481,64985629549024475609833505),(1482,1040455773166624934),(1483,69823804979453883109982342),(1484,13825998912),(1486,10604470407),(1487,11437499272096421175334),(1488,125908511481958),(1490,188030850195478),(1491,1035913683047768091),(1492,571997215260460432665081200814),(1493,74962256293718160435437736),(1494,58034269170230913495998497),(1495,963870386017198219),(1496,1687642),(1497,136904701575337),(1498,126456722743360),(1500,1035947225669755014),(1501,1121528814205796553),(1502,12617969311018801094687),(1503,932325396946477086),(1505,1121526065158389941),(1506,62871226962395530910769183),(1507,26296202859679909463449614),(1508,27506087995559712257204238),(1509,132504104607840),(1510,8412584591307564245134),(1511,87421711753363),(1513,788217906391621767),(1514,8412526042313250930856),(1516,14832787611),(1517,810742502202261534),(1518,864790096045736000),(1520,815247750492995727),(1522,12416573609),(1523,87421443252359),(1524,824250002012627091),(1527,100059182260251),(1528,1117012018761105560),(1530,100617059221639),(1531,127558852468911),(1532,10469744698),(1533,58034896418080613427060769),(1535,7932924198398517813393),(1537,15436726368),(1538,15436316700),(1539,435806883542358030672054009992),(1541,66498483964537087903039633),(1542,1040455770549117063),(1543,6457072074813548388382),(1545,8892141388779454971934),(1546,1884250),(1547,11806780984070918045728),(1550,96768768704678),(1551,8892141388778314014750),(1552,65289410557456870878118033),(1553,12765628834750780792858),(1554,15436333086),(1555,1085481873164558512),(1558,10603585566),(1559,11678236702),(1561,1121523315976298665),(1562,7121235940555579719776),(1563,936862535503962257),(1564,4665484102188652821828480287375374),(1565,1099008064873668765),(1566,8412584594056007590023),(1567,7600923335263932358715),(1569,136353804386393),(1571,648576623611994127),(1572,2398324455051618361358),(1573,7895909108658951888924),(1575,66498004475292510776819745),(1576,96768768655499),(1577,101167352152230),(1579,7121294485151041167390),(1580,5866771760855215292522),(1581,8892199937224012447774),(1582,41210753665564720753453910325527167115),(1583,576949579437753854169768378502),(1584,113812943519882),(1585,56826339632434347766923404),(1588,752189109372567687),(1589,1035908187906162735),(1590,284755528844466903999347687453),(1591,1562782060006227994),(1593,240188176272882659873069162527),(1594,1116998271308333089),(1596,9150666030035837517881),(1597,62871263855890825760309384),(1599,69823362217046124644319377),(1601,16108011616),(1602,10200932376),(1603,16175112368),(1604,113643491624268673533354039),(1605,12885827648),(1606,1117024663345430617),(1607,824246703410618515),(1608,932341891298746414),(1609,69521130766659259036942470),(1610,105563720712225),(1611,684596627222290455),(1612,4219253764885110406635521900691482),(1613,7084252339176946802713),(1614,103371053648268698405306390),(1615,869298093987979409),(1616,136353803870266),(1617,720663362090942603),(1618,8154420235271450837128),(1619,936862535235526801),(1620,869290946692645017),(1621,64986551913254707258335368),(1623,6752296548333794738314),(1624,932341339932188702),(1625,828762948898177171),(1626,1080981568514555993),(1627,869290946961080462),(1629,125906967576609),(1630,1117027412192166038),(1632,132506721845421),(1633,75264524642111064458494120),(1634,1026919682631073959),(1636,12987016787981905428497),(1637,1085494517279613073),(1638,864774697379110967),(1639,8412710711340798935190),(1640,968374535332282392),(1641,968375087236817043),(1642,1040432681274720431),(1643,1040437628540108969),(1644,8523364137141049614495),(1645,11437499272096421175318),(1647,98967590600810),(1649,80273610948655),(1650,1884207),(1651,1884334),(1652,564565645203929936007949082760),(1654,1884218),(1655,8892371093253386789040),(1656,75264524642109965081100456),(1657,1035926881885814886),(1659,792729753228730503),(1660,1080962878159519856),(1661,833264898989719648),(1663,16643981359),(1664,927847086824210465),(1665,10847144907794660253719),(1666,16107004000),(1667,1966176),(1669,1687599),(1670,869298093920878737),(1672,106114483224721),(1673,111829881506892948957519927),(1674,105563317993505),(1675,7121289985399704453153),(1676,702614872076328991),(1677,856711332602670283501880361034),(1678,450657930411919904025178538010),(1679,869293696008462448),(1680,869298643475431520),(1681,132504104140906),(1682,788217906391629969),(1683,106110926061674),(1684,14352026281799475060742),(1686,932341891634380939),(1687,932345739992227975),(1688,87421711687819),(1689,1121530463808970936),(1690,869298093987930257),(1691,869298093920854161),(1692,10551974491763392094230),(1693,36574175444388092634726425),(1694,106115020071065),(1696,8855301930079440609313),(1699,788217906391654539),(1700,616566985941785177053134708909),(1701,711654513232846881),(1702,12765583798204147130397),(1704,9150512885652569923662),(1705,136347495161883),(1706,1116976276981882938),(1707,871584748658467005220858331168),(1708,136903694672053),(1709,106114483216529),(1710,810742502202146832),(1711,54408008319310178454085665),(1712,711652313672720417),(1713,7600761203479598972961),(1714,8855139800492855271457),(1716,869294244489199649),(1717,26297162157928486757777430),(1718,96723215973969593341706272),(1719,12618009843414642122777),(1720,1085473625686122641),(1721,284753715345052498618726211606),(1722,10552186154348875866134),(1724,1040432130981806131),(1726,1040450275608486038),(1727,9003074082840069505181),(1728,131956831944768),(1729,1966127),(1730,86871888060443),(1731,932341340871843987),(1733,7637821337461775802507),(1735,7969808679346279465096),(1736,968380033428299918),(1737,72844901921758561143291937),(1739,684626314707550241),(1740,16711688366),(1741,16174817385),(1743,98967590600783),(1745,136128400686889749762659555718424179056646),(1746,475417337985142373782020735040),(1747,12618117935304398225478),(1748,1080949679992610849),(1749,126457730228359),(1751,116010759012502),(1752,284755528844466903997535723542),(1753,8486367051903113371681),(1754,16643981391),(1755,16644685944),(1756,10551893412126692392977),(1757,7748497284557959864409),(1758,74962293182703809685217478),(1759,8523368657784717566090),(1761,68915413320603656676008073),(1765,936862535235281035),(1768,100617193644201),(1770,963857191877664907),(1771,968380033428308121),(1772,69823399137573463825432678),(1773,11437526291493953937430),(1775,104577839258251313914986555),(1776,69823804974949733793915039),(1777,968380033428332691),(1778,1040455773166624807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc61f85550ab5 0x5a4602825305a2 0xebc6b686f70b3e 0x199430b8673173e) (w 0x33c29b82250cd2 0x26c19689db04ce 0x896039802500ea 0x3042de853b1731)) (q (w 0x16843b5803705ca 0x1d1c3918197126e 0xc1c112880f103e 0xcb44ed82670b1a) (w 0x1cc01280750136 0x22bc2b185ec8183 0x14b417286b50b7a 0x2fe43fc8d5502d2))) (q (q (w 0x276c13380c1100e 0x94039858d065a 0x1822060c09b00ea 0x17444c5818f0236) (w 0x17a41c8801d09ce 0x11c1d78c890bda 0x1ad46068679115e 0x158c29781690d76)) (q (w 0x16f41518471138e 0x16344c68ae50b82 0x92c1be853700e6 0x24ec3f78807048a) (w 0x945fc832d00ea 0x93406780c10ff2 0x46e1728168808f 0x11e08d804709b5)))) (q (q (q (w 0x2e640d0859f0479 0x1d40128073065a 0x2e220d0c0470136 0x77448788ab08ce) (w 0x2752112c1911b0a 0xb1c00e809301e2 0xcb429d807f056e 0xa6c696407f8a6e)) (q (w 0x2e7c58189d48127 0x19a4129863b0c2e 0x277416480850cd6 0x1fc1c882a913b2) (w 0x168401b80930a76 0x6841518485044a 0x46c4c685c10b7a 0x1cc2c6832d008e))) (q (q (w 0x26c29b8075004a 0x99a023c0c1019e 0x9403980471376 0x1942023c09b00ea) (w 0xb458980570552 0x168c01b899105ca 0x220c1a6873319ca 0x934122881904ce)) (q (w 0x2ec03a802500e6 0x163404d8537008e 0x174c4c84025865a 0x11c1268d490b3e) (w 0x16f42e08025065a 0x46c01281690b1a 0x226c42b4025804a 0x10bc2c183ac808f))))) (q (q (q (q (w 0x188431286910db2 0x126c1a7834d0206 0x10f4027831b01c6 0x6c44cc85130dee) (w 0x1ab436886730366 0x19ac33486650c5e 0xc1c0cb83970716 0xccc6818330809f)) (q (w 0x361c6a3868880af 0x21a41018db30eae 0x25b203fc81703c6 0x26442808b13138e) (w 0xd3c1a688890e62 0x22ac398409390ea 0x1fc4348db30412 0x257a03fc3ab03c6))) (q (q (w 0x22044ef80cd07fe 0x264c69780b31296 0x162c24285c08177 0x11c409087708183) (w 0x26c42e883b068e 0x1de40608875161a 0x6ac43480bb8176 0x1fc1d5835b1112)) (q (w 0x24e04987e5068a 0xd842f98cc119e5 0x2c4c39880bb06d6 0x2ee43a80c110d2) (w 0x2af2067c77110b9 0x290c3ff8c3911ba 0x11c41f285c319e6 0x1f940128125019e)))) (q (q (q (w 0x21a4049809b0176 0x2c4c5868731109a 0x5a403f88750182 0x167c4c884e70462) (w 0x2dd44da40939106 0x743bc8a010166 0xcb443a8125023e 0x220c0b48231003e)) (q (w 0x1a0442e40bb8ffe 0x18243bc80cf8722 0x2c641b085b51486 0x145c3ff80bb0fca) (w 0x19dc3d189170a5a 0x264427383b30ce6 0xb44118807f0b3e 0xb941758cf30bba))) (q (q (w 0x5a429388170126 0x33c30440bb9106 0x21a44bf8958819f 0x1ffc0678517158e) (w 0x16d42bb8a430ef2 0xd141a687e51632 0x167c4c884e710ea 0x1774168823100fe)) (q (w 0x24c17282eb19e6 0x5a43768527102e 0x2ec434407f9106 0x35fa03fc6ed00fe) (w 0x21745618757074a 0x2c4c434858b0ffe 0x177403f87310a06 0xb4417582e519e6)))))) (q (q (q (q (q (w 0x264440b84e70126 0x167c37688750a4e 0x23aa03fc88302d2 0xe7456c40939ad2) (w 0x2eec6de82308177 0x2b1c2c7813d15c6 0x148c29b8603049e 0x78c3038ad90346)) (q (w 0x1e406d40cf8126 0x15ec2e140e385ee 0x33c071800d05fa 0x3254563858f008a) (w 0x148c0f188eb1976 0xdbc1ba800c81e3 0x3cc3dc8103883e 0x2a8c04081070382))) (q (q (w 0xe8c0b5801115b6 0x149407880f50a4e 0x1d52078c00903c6 0x46e433877703d6) (w 0x163c1ef804518f5 0x108404d412185fe 0x4ec3a68745027b 0x40a0d0c5270ebe)) (q (w 0x4843a781a10216 0x68600485170106 0x71a0d5c2ff0e7d 0x40c09d8023027a) (w 0x7ac085885710e2 0x145c1b381a10242 0x79c0d580830236 0x149c008800903c6)))) (q (q (q (w 0x3c40d180f502d6 0x13ac36d809a827b 0x47409d8023038e 0x48408581030ee6) (w 0x26843ba873b1a96 0x46c0d58083027a 0x3d4293816b0022 0x2407881a303ce)) (q (w 0x63a078c51703c6 0x2a081cc3d007a 0x370a085c36f06ea 0x42c1dd818f073a) (w 0x12fc26281030d0a 0x48402282748207 0x352c081858f07be 0xbfc08d80f10eea))) (q (q (w 0x440f181e70356 0x68c07a816b0a4e 0x4f608583c28207 0x63e48f81eb0d61) (w 0x484652802b180d 0x4f4041818f007a 0x5ac008810306ce 0x3d429382ff0356)) (q (w 0x78c0d181e70236 0x7d4007408381e2 0xbec1dd4103923e 0x4440818c3d000e) (w 0x6bc56c80810382 0xe8c29280f103c6 0x5ac29380110106 0x42c1df411b81ea))))) (q (q (q (q (w 0x20c1d181e30236 0x3d40b585270022 0x20c1d18d928237 0x46e08d812183c6) (w 0x2eb404f8bb51561 0x1a5c5e280d900e2 0x11404180f103c6 0x27e0fb88eb192a)) (q (w 0x27c17e80cf17b9 0x325402280e303ee 0x27e0f1808311d6 0x38c17e80cf1405) (w 0x38e0f18083008a 0x1c40c3802b123d 0x38c5e280d9037e 0x27c64a804503c6))) (q (q (w 0x3c41ef88eb0b1e 0x46c04185230a4a 0x23ac1ef858f036e 0x20c29285230236) (w 0x163c29282aa813f 0x38e04188eb0a46 0x2efc60780e50171 0x36c06c81bf00e2)) (q (w 0x2e40678c1e8173 0x32542c7804501c6 0xf7c07881e311d6 0x20c2918525013e) (w 0x33e69e8c5a8173 0x4f41dd8c3d0d09 0x4840b58011019e 0x2e407a85270746)))) (q (q (q (w 0x20c07881e3013e 0x219c3c681828023 0x21e2008c0110a8a 0x3212041c0370b42) (w 0x345a04fc5351a7a 0x27c01b8d0d171e 0xe8c1e083bf050a 0x1c3a04fc1f103c6)) (q (w 0x27c47a893f02d2 0x444b981e303ea 0x2e66548bda813f 0x21b41d18d17132d) (w 0x33e0e68011192a 0x33a071c1cd06cd 0x1cb2067c0e303e2 0x38c64a80cf013e))) (q (q (w 0xbbc19040cf839a 0x20341d183c10632 0x81c38740e583c6 0x2b641778169133a) (w 0xe8c0f180111672 0xd14526401181ca 0x32d4528830707d6 0x3c63be880310c2)) (q (w 0x2be41f588e10e0d 0x1fe208dc6a1122e 0xdc450141219b2e 0x198408d84ed1886) (w 0xa141a2812119b6 0x24f468683c1077e 0x78c078859b006e 0x3d40b581250746))))))) (q (q (q (q (q (q (w 0x39400880f18046 0x15cc2ad4011819e 0xf7c2998551102e 0x58412988151692) (w 0xcdc1a68ccd13b6 0x46e183832d19b6 0x48664e820915f1 0x117443481231069)) (q (w 0x134c28785330a9e 0x215c1ef849d1a26 0x4842768c4310ce 0x197435086ad0d9e) (w 0xcb4402811b0cc2 0x15cc4ba411b8046 0x4f66858c03006e 0x219c09e88d30ca9))) (q (q (w 0x4f42098b46827b 0x219c40883df035a 0x5ac27384ed1886 0x149401180e50236) (w 0x4464a85170a46 0x21b46658036827b 0x20d460185990b4e 0x6b42888191164e)) (q (w 0x215c40883df093a 0x1a744b38c9510ce 0x115c593880a8307 0x1274288850f0322) (w 0x8244468b7d0a52 0x24cc4b386b30306 0x39409e81210d3a 0x145c29185250046)))) (q (q (q (w 0x1e42090c011192a 0x2e64132889103b2 0x32540f18209111a 0x20d42cf8b8a827b) (w 0x4f440881ad0fa2 0x46c0b58121023a 0x149407281e306c6 0x4464a85170a46)) (q (w 0x34c43df87908023 0x2034408888d1722 0x39600881e3192a 0x2b6401b859b0d49) (w 0xe8c6868d310f7e 0x2e4c48f411b9bc6 0x78c54f81df0243 0x333c30f8120827b))) (q (q (w 0x378c2528525027a 0x78c008811b0a46 0x1cbc103870a8243 0x318c09c418390ce) (w 0x4840d38ca300ba 0x378c528811b0306 0x46e1d1801103c6 0x33c08d809f0ee9)) (q (w 0x4866a382a48237 0x9620c1c14916dd 0x8240f181211722 0x82443383e9106a) (w 0x325440680e5035a 0x148c29280110236 0x3961048a3c8023 0x20340728c9b1021))))) (q (q (q (q (w 0x1b6a08dc01101cb 0x65c09287c102c2 0x35942cd87408243 0x78c1ce80bb1a1a) (w 0x2842d387408177 0x52413481df1ac6 0xa2c5ae416183c6 0x357c17c818f81a6)) (q (w 0x2540ee805f0176 0x78c3df81610d62 0x2d720b0c1fd1ab6 0x357c66d82f9068a) (w 0xfac35180bb0cc6 0x8c62581250e8a 0x5ac0fe874f02c2 0x440998d5b01ea))) (q (q (w 0x215a05dc11b019e 0x145c01187f90242 0x1d4408d80f502d6 0x7a2090c0110176) (w 0x1d020b0c18304d2 0xbb416541a19336 0x2540ee806b0342 0x78c05d812102c2)) (q (w 0x46c06780110266 0x16dc30d86c08177 0x12744cc81970d5e 0x16fc01187210e56) (w 0x145c0f180bb0e2e 0x46c00880f502d6 0x1cb40fc87508177 0x4405d8a9b0e12)))) (q (q (q (w 0x2ee02387f88023 0xe3c689858510d5 0x1abc355861b0da2 0x2ec42b849d1332) (w 0x145c01187f9060e 0x2ee3a880f502d6 0xdd41b7899b0f41 0x280c4c389b8819f)) (q (w 0xefc1e183a1073a 0x2ec0a0814d019e 0x26aa05dc01103c6 0xefa067cd5d0402) (w 0x46e0ff81e30c0e 0x33c03a893f0f99 0x2ec08d837506de 0x7fc0f380f502d6))) (q (q (w 0x74a05dc01103c6 0x2fec48f411b950e 0x1d72056c0a7015a 0x49455e412194b2) (w 0x2e7c4d38d12829b 0x247c105879082c3 0x2ca43ad41ab801e 0x4441c341af9006)) (q (w 0x186030829b0016 0x6c60f484eb1b6d 0x1fa443e891d1a99 0x330a0d9c8030eb6) (w 0xb945118a85064e 0x14b439b41b785d6 0x20e20dfc6a1122e 0x71e42582eb1b3e)))))) (q (q (q (q (q (w 0x21ea0ecc34f075d 0x24641d942258b2a 0x96612f8016847b 0x2414679859d10f1) (w 0x9242a1824f0106 0x1d5213ac545049a 0x1ddc0ef820f1236 0x12746b5811d0262)) (q (w 0xf84533872f10b6 0x15643cd8253058a 0x167443a8ba10ab6 0xc1c178849310f2) (w 0xf5c2a187fd0106 0x93c1248bdd07b6 0x16ec2388867049a 0x321c16885470a8a))) (q (q (w 0x20e04d82750fc6 0x9261a784eb0b59 0x21e20a9c15317e9 0x20e041887b0b2a) (w 0x151443c878d0449 0x2eb448f40838106 0x9364758099044b 0x93e07b8cb1185d)) (q (w 0x17b213ac0f7094d 0x2bda145c4cf126a 0x34ea14aca071516 0x1df414a87810af2) (w 0x32543ba8cd10ed6 0xf5425d814501ea 0x14ba150c27509aa 0x70c39d851d0d96)))) (q (q (q (w 0x1094031806d08e2 0x93c113846f08da 0x2a6434284d9092e 0x32543ba80f709aa) (w 0x12e425e814501ea 0x372a127c2750ee6 0x1a1426c824f091a 0x3dc13a84d51532)) (q (w 0x93e07b84a50542 0x264599864518d5 0x135454c80f708de 0xa8e26a8ace8543) (w 0x217c3ac865f1339 0x89c0e182ab82d2 0x514234847101ea 0x12f425c806500ba))) (q (q (w 0x93c58f82a10546 0xb444c242a3810a 0xac650882c9068a 0x8d43c880b503e6) (w 0x47404282a3138a 0x135454c80f501ee 0x11bc12782a1028a 0xa860cf89e083e7)) (q (w 0xa8e38386fd1aea 0x22c4078bc90fdd 0x23ac21284970dfe 0xade0f9824f01ea) (w 0x217c1138d1b0555 0x18d41c8896702d2 0x11c44fb808b05a6 0x18c15b82a30572))))) (q (q (q (q (w 0x109424b8ce50c8a 0x7cc23680f511d6 0x93c26a8a99028a 0xa84453408b823a) (w 0xa861f387bc844f 0x25dc19c86ed1662 0xdc5c0806f059e 0x2a640f981570116)) (q (w 0x22e04180f709aa 0x8d43c882b10169 0x22c0428069138a 0x3d407b811d11d6) (w 0x7cc26a8a99049e 0x22e6728b3280d3 0x123401b859b1165 0x135454c846d1702))) (q (q (w 0x3dc322808b01ee 0x22e03484d51532 0xdc57d83e706b9 0xb3c469848d15ee) (w 0xce426a8a9908da 0x20c04580690132 0x22e0f9808b00de 0x135437682951195)) (q (w 0x123424585370976 0x1a404c846d11a6 0x2a640458a110106 0x1a613a80f709aa) (w 0x22e031806d0385 0x2d642b82270ff1 0x20043ac83970575 0x311a0f9c1691032)))) (q (q (q (w 0x2ae211ac03702d2 0x7dc40d424f8436 0x9d626c8274852b 0xcc47e406980d2) (w 0xf64034815b0056 0x133a019c0f70946 0xf6421a42a38d36 0x65457a42ab8946)) (q (w 0x40c34240b5816a 0x1da40f887208207 0xade4ef82ce8563 0x277c4b981631a59) (w 0x2d9c0188b971962 0x3dc6128537172a 0xcc26c84d500d2 0x1f7411387d2858f))) (q (q (w 0x2ac4ef8d2c85a7 0xbde29b8b9702c6 0x9b405589df1699 0x45a17bcb6705ee) (w 0x2d605a8bf9044e 0x34b2136cb9704d9 0x9b405a81a305da 0x1094037806d049e)) (q (w 0xbdc4cf809908de 0xc40aa87af08e2 0x1a424b811d16ce 0xf6429b80f7058e) (w 0x136456784b9097a 0xada034c03309aa 0x2e5426c8ce70156 0x26629b803300d2)))))))) (q (q (q (q (q (q (q (w 0x10d42e4802b08dd 0x2b3c1ec80f70132 0x1a45ca84d509b2 0x129a015c5370066) (w 0xce01580f702a2 0x10641ee81bd12a9 0xaaa034cb2d172e 0x26601980f7175e)) (q (w 0x26426a84d9159d 0x31742b68068816b 0xcc07b816f165a 0xac05484d5029e) (w 0x1a45a68ce680d3 0x14dc054806d00de 0xcc05a83d9086a 0xce04c802b029e))) (q (q (w 0xac0198141094d 0x83c6a3403381ee 0x2a46df8c6a80d3 0xdc253814f08de) (w 0xcc4bc82751412 0x182015c02b01ee 0x2a4c5a6806b1952 0xac10e800301ea)) (q (w 0x2342019c0830156 0x18604184d709f2 0x55467380ab0066 0xc0ad802b1526) (w 0x221c47b403381ea 0x1de0418077043a 0x22dc03b806500c1 0x135c0b8817b02f2)))) (q (q (q (w 0xc0aa815b0066 0x2ba2019c08301ea 0xda03bca2b0106 0xcc425409993da) (w 0xdd417d83c48067 0x106c08540b5843a 0x87401980b500ee 0x20c07a800302aa)) (q (w 0x20c3548bd48067 0x2d60a1824080ef 0xf7a07bc3d90949 0x20c45b41558106) (w 0x5c604184dc82b7 0x320bcc08311a1 0x20c005400d8106 0x1e04180068017))) (q (q (w 0x22620bdc0831619 0x20c58941bd8106 0x93e0418a008483 0x233a136c083158d) (w 0x20c4e342758106 0xb1e0418bd48557 0x333a17bc0831799 0x20c48642fd8106)) (q (w 0x4d604181348637 0x20ea18ec0831429 0x20c15343218106 0xcae04188d2854f) (w 0x2ea219cc0831989 0x20c0f2433d8106 0xd060418c3c83cb 0x2b521a4c0830f6d))))) (q (q (q (q (w 0x20c66143518106 0xd9e0418a1886b7 0x22520a5c0830295 0x20c4b2437d8106) (w 0xe2e0418ce8870f 0x6da085c0830215 0x4440e040838106 0x7060928dda836f)) (q (w 0x28341e18be5058d 0xeb6109841b0733 0x267415c8a0d0f41 0x3d403a87de87a7) (w 0x257c5c2815880eb 0xa7c67b8009019a 0xf56059894b059a 0xf4c10b807503d2))) (q (q (w 0x2f2c4ce80f517ca 0x26744a581e887a7 0x11c1c643d79796 0x272c19a865d0cce) (w 0x19c4da82530a4e 0xa4c14f80cd18a2 0xeb407a87df07ae 0xe443fc899d0786)) (q (w 0xe845e583d3077a 0x19e5e583d3077a 0x280a1c6c86b1a0a 0x28341e18be5127e) (w 0x2d5a1e9cd0705de 0xe745018b3b04b6 0xbbc4b187bd00ea 0x24ac0cf885680eb)))) (q (q (q (w 0x1cb408f8c1d04a6 0x1fe45f28a030e0a 0xbbc0f1838d0eea 0xf4c03a83b9068a) (w 0x341c07a87df004a 0x5946d1816680eb 0x34f405c438d887e 0x133205cc21d0d52)) (q (w 0x209c10084eb144e 0x11c4246882f0e02 0x2cc3a489c10a4e 0xbbc1e583c7075a) (w 0x21423889c08773 0x4c419687c91452 0xf6649e839887af 0x8741eb84ed0e49))) (q (q (w 0x34e43a483d903c6 0x1a8c31e82ef078e 0x1d43f881310df2 0xee619683b90eda) (w 0x248c2e0844502b5 0xac6be416f82de 0x89c412402b9526 0xf2c1e4811d07af)) (q (w 0x2f2441243db8eda 0xf6c13a83df810a 0xf6e1e583c90eda 0xf761be814907b9) (w 0x1fc41dc882307b6 0x1d221edc2ef0cb2 0x78c1e983d903d6 0x208c1ee876d07b6)))))) (q (q (q (q (q (w 0xee617786590772 0xee41e9c59f1041 0xe5c3a443b982d2 0x77c0c8820f13ba) (w 0x1db439280b312c2 0x1be408e8131024a 0x1b54369861b0d42 0xf2c1e683070b9e)) (q (w 0xee440487f10136 0xf7a1edc3d302d2 0x56c413815703ee 0xac1f983cb0792) (w 0xf2408f83d687bf 0xf7c39281ef0796 0xf4c3f883db1046 0x249a0f7c3b91012))) (q (q (w 0x6b42af872504a6 0xbc42dc811d0282 0xf741be897105a2 0xfcc0f7876d049e) (w 0x20240b483db1046 0x1da0d6c3d30772 0x20aa03bca7d1a7a 0xecc40441ad835a)) (q (w 0x158c2e182d105de 0x1b7c29885ed08e2 0x1a8c49986790d66 0xf2c1e384eb099a) (w 0x93e2b1836883df 0x20a41b4c59d1055 0x369a0d6c1ad0773 0x20aa1e4c3cb078e)))) (q (q (q (w 0x6b60d6882d0b2a 0x2db21e9c2eb0599 0x2c1c33889f5006a 0x1f5c0a881a7034a) (w 0x5a44154035835a 0x20aa1edc0b307af 0xf7e41083dd8b3e 0x1f5c01a88f107b6)) (q (w 0x34c43384035835a 0x82c1328c8f0e02 0x209c07a880903c6 0x19c21f2c1ad0fae) (w 0x1f5c64786b713ca 0xca43dd43e7835a 0x6940a38961067e 0x6b43eb80f51012))) (q (q (w 0x51e1f382110e02 0x16740b489771051 0x19c405485531056 0xc142388265028e) (w 0x1b3c35985cf0a62 0x1a8c34e89330cf2 0x83c39284ed099a 0xf7441083e507ce)) (q (w 0x1f5c1e583cd078e 0x209c01a8823035a 0xf6c13a40358136 0x255454e8552828f) (w 0x32bc09f8c5100d6 0x2cc4a1826112ee 0xd41ee882107ae 0x20a40d687d701ea))))) (q (q (q (q (w 0x166c416403586d2 0xdb45bf8a230f76 0x139c276882f0e4a 0x2e9426683c9023a) (w 0x1f5c1e583c71046 0x5440a34265835a 0x9941ef81ad0fae 0x173c36986a10772)) (q (w 0xf2c1e68035060a 0xf5a01ac8270136 0x2b8466a41478572 0x7bc34e83450d9e) (w 0x2e54417882304ca 0x167c41688210ada 0xf3429b89050b2a 0x1db40fb809b0796))) (q (q (w 0x209c07a8809006a 0xee40a387bb04c2 0x261201ac1ad0fae 0xd44154147810a) (w 0x6b612d83d2806b 0x7420f7c35f0635 0x175413b4265915a 0x2ffa182c5ed0bd6)) (q (w 0x8f4664431b8422 0x14642eb423d8416 0x1bda194c0350a36 0x235443641fb83f6) (w 0xd7e1b586e8867f 0x14c21b4c4eb0a61 0x32cc629436b89da 0xac27f88ca86db)))) (q (q (q (w 0xf1e2ed81548773 0x1bda1e4c2ed1035 0x258442543cb91f2 0x127a1e6c1370f9a) (w 0x80c6dd852d122e 0x206c3ad880311aa 0x21b444980f510fa 0x3e40c881370bbe)) (q (w 0x3e61e681a501f6 0xcfe1e681a5067d 0x80440d82690e21 0xf4e436875b1b52) (w 0xf5e6c880b31139 0x200c430804f0135 0xf5c40d87e90eb6 0x6941e98455067e))) (q (q (w 0x21441e68b3d026e 0x12740d9404f81f2 0x13c0c888610136 0xf3407c886d034a) (w 0x85c6c387cc809f 0x3502027c84b009e 0x3c639a81cd01e2 0x378207cc2111a49)) (q (w 0x47438e86cd0a72 0x11d41b587710d66 0x27b444b803701f2 0x6ce428849d0e6a) (w 0x19e431680bf0765 0x1dc440d86a3069a 0x4743f4821307d6 0x21844b082bd121e))))))) (q (q (q (q (q (q (w 0x1f340d2804f0e6a 0x6cc4288a590e22 0x13c04d81a501e2 0x3c40d98b2710c2) (w 0x694430809b009e 0x35940d740bf90da 0x1274027886d196a 0x2fc430809b10a2)) (q (w 0x2fe05987cc809f 0x52405f82750dd9 0x2e42027c84b009e 0xd340fd40bf83c6) (w 0x200c5188aaa81e3 0x14b418b83288293 0x100c45786b30bd6 0x22e43ed86370c66))) (q (q (w 0x6ce0988a7714aa 0x184a0fdc0350c21 0xd41e842bd806a 0xcfe01a86828653) (w 0x1a1a1e6c0351299 0xd430543d1806a 0x16601a805887a7 0x147a077c03501dd)) (q (w 0xd407343d7806a 0x37e01a80de81cf 0x21abc03506ad 0xd42774001806a) (w 0xd601a838c87b7 0xca0cac1cd0329 0x38c09940338012 0x4ce29381e481c7)))) (q (q (q (w 0x218a0f2c24b10dd 0x33dc60e438d8496 0xf7e07a8dba87bb 0x4e211bc0f5046d) (w 0x132c0df41398012 0xf965a1802a837f 0xc0e07a8dd10605 0xf9e4b98131161d)) (q (w 0xf321f4c5950eb1 0x26cc18483ed87a6 0x1b8c2f543098666 0x29428243ff869e) (w 0xbc4505440184c2 0xe54116440f84c2 0x199c4ee838f0726 0x104e18381d10c6a))) (q (q (w 0x522026c04d0761 0x2d421d8c34d023e 0x105e31a82270cce 0x740988a77093a) (w 0xcb444585370772 0x9d41a34419860e 0x14c116441d823a 0x1bb41dc884a80a7)) (q (w 0xd1c1d887350a6e 0x200c1838a310fb6 0xec604380ee845b 0x1024009851b01bd) (w 0x59c0b2852d0a62 0x144330862b122e 0x7c43d58333149e 0x67401a40df823e))))) (q (q (q (q (w 0x23fc29685310026 0x18ec48b8167039e 0x4e08f81f10c56 0x67428d85c71489) (w 0x195c1e983290616 0x12d408286210c46 0x594205801501c2 0xd618b81f102ce)) (q (w 0x146c203830901cd 0x14b4298819d0032 0x18cc35d81cf11fe 0xc5c01a86290c5a) (w 0x198433685ed066a 0x47c06f80130dca 0x1cc201ac4f303e2 0x46206fc70d040e))) (q (q (w 0xe04293899f071a 0xa141d180f503ca 0x384008809a81c3 0x78c1d18a510782) (w 0x38668a8d611536 0xb1a073c81d001d 0xf4c3074105941a 0x28405987028233)) (q (w 0x1adc63485ae82cb 0x6760b287031b0e 0xbbc20d8a0d1ab9 0x166406f871104b6) (w 0x345454d819d0b46 0x37e103815d03c6 0x11545cc839b1a19 0x11541048b98833b)))) (q (q (q (w 0x96c573888483cb 0x106c4ae430984fe 0x6740f28309058e 0x168c06f820903c6) (w 0xbc41e4419d8b32 0x7940ce875883cb 0x8240fe859f0b32 0xc42d7419d81be)) (q (w 0x361c6c5830984d2 0x5740f187471ac6 0xc22185c20903fa 0x35c2184cd870d6e) (w 0x225c06981d70372 0x28413180270062 0x772013c30905da 0xbb4165802708f6))) (q (q (w 0x25a41f140278142 0x9c4058d870d6e 0x78c06f819d0616 0x16545c540278412) (w 0x28416682ed03ca 0x1c0c5bc890e81bf 0x37c10381e302ca 0x21140ae8209004e)) (q (w 0x81c0ae802701be 0xe8c6b840278412 0xb34052895101bf 0x96c62b416585da) (w 0x6764a8897b1ae2 0x98c12d89ff0209 0xbb40ce80a502ba 0x2a8c0718165184a)))))) (q (q (q (q (q (w 0x5740f18027192a 0x37c3e6402783e2 0x9c0b481fd0eb2 0x9c0b4815d1716) (w 0x81c01381690e1e 0x1ccc5e786bc804f 0x5a40f186b7004e 0x272407089bc81bf)) (q (w 0x37e0f180df1156 0x77c2d780310161 0x37c058c0b31b0e 0x1da06fc1e30d6e) (w 0x386425807785de 0x34f441c82fb06a9 0xdc2d389ed0836 0x78c06f88df01c2))) (q (q (w 0xbec56f40df804e 0x106c69e885301c3 0x1df20aecaa303c6 0x35720b2c71103ea) (w 0x7d469e893d1952 0x166c01b8aa303c6 0x2e406f815d02ca 0x5740b2859b006e)) (q (w 0x33a06fc0df1546 0x2a6c070836f129e 0x33a0aec1e301be 0xf0c1df82f5073a) (w 0x2a6c0f180e102ba 0x165438740cf81be 0x1d6a0aec0cf0e22 0x574100816587d2)))) (q (q (q (w 0x16ba067c0df019e 0x37e35b88ab1b0e 0x78c06f88451669 0x22420aec1ff11d6) (w 0x1adc455800f026e 0x1c0c0ff88eb03c6 0x20340ae80370b4e 0x3692007c0cf004e)) (q (w 0x37c0b4415d97a6 0x3c1058b991032 0x33c40688eb03fe 0x2e02007c02703c6) (w 0x1e5c2d380370142 0x6e614a877c833b 0x75e3f781f70ed1 0x796419859910c1))) (q (q (w 0x73a0f8c11f149d 0xd4c0f841cf8c66 0x81e3798b7e83e3 0x82647989d1071d) (w 0x21437786eb060e 0x18cc3d1866503a2 0x98c33983b284c7 0x992131c80b0f06)) (q (w 0xa9c1a28977010a 0x9846e882d118a6 0x7c618381f0852b 0xc264ee890103b1) (w 0xf6a185c39d0e09 0x2ab41c7431781de 0xca6330866b11e6 0x94c14986f1173d))))) (q (q (q (q (w 0x74404282cd0596 0x1e0c40583290c76 0xcce3ec83071086 0x15424d84f107d9) (w 0x3534296852f0872 0x1ab448b81d11512 0xcc21c0c51d0c76 0xef4164834504a6)) (q (w 0x27741c783910526 0xe3618386610cd6 0xe6e407819f0fdd 0x23aa1e4c4fd04d9) (w 0x2e2171c2e305c2 0xbb41718b65171e 0x2e60f18ca90782 0xb8e0a1803d1b1d))) (q (q (w 0x164a1f4cd190ed1 0x182422880811ae2 0xc9419387b30396 0x29441d189af0706) (w 0x4607a81e30022 0x78c0ef8ca31725 0x1941d18138864b 0x39e57584a101ce)) (q (w 0xe8c01381e30b6d 0x2a6a193cd4b1546 0x39c00843838b7e 0x78c2ae83251722) (w 0x26c19380270706 0x39e5c882788023 0x60c02e8c630271 0xe8c52881db03ba)))) (q (q (q (w 0x247c250813c80bb 0x78c0738b91034e 0x440f1805d0022 0xbb400881a080bb) (w 0x1c240f182470092 0x44396875103f2 0x327c67d83be8273 0x17c3df81391ab6)) (q (w 0x1c240f1809503ba 0x1cb402e875103f2 0xbcc69041398022 0x63c024413d85f2) (w 0x77402f8139027a 0x7e438487bf012a 0x44396805d0ea2 0x2844ce404983c6))) (q (q (w 0x1c24024818303be 0x78c02e875103f2 0x1d2024c0110e5a 0x23d461a405d8022) (w 0x26ba04ac01103c6 0x78c1e2824706ee 0xd7401b4095812a 0x4402e809505fe)) (q (w 0x124551804901c6 0x50c019823e8023 0xe8c69a80108093 0x2560a18a5a80bb) (w 0x32c0ad852516b1 0x44409d8cab0312 0x6241e481ca8197 0x32c121803300e2))))))))) (q (q (q (q (q (q (q (q (w 0x2561b78111012a 0x4404a859b1a3d 0x174176803703c6 0x7ac501405d8746) (w 0x344404ac9ab17b6 0x440f1805d0c02 0xdd43e240cb8742 0x17400880cb012a)) (q (w 0xdbc0f18ac080bb 0xaa02ec01100ba 0x42030c27500c2 0x25602e81e71a7a) (w 0x4409d80330205 0xeea065c05d03ce 0x38e1ba8185050e 0x1f41c5869302e1))) (q (q (w 0x40c07d80e3001a 0x72c02f8b9d0196 0x79c00881e3038a 0x79c1d1809500ba) (w 0x50c020405f80ba 0x1054271404189fa 0x79c008826d09fa 0x1f6065805f00ba)) (q (w 0x32c03e83c9030d 0x1740f3801103c6 0x104136407d80be 0x440f1805f00fa) (w 0x280a020c05d03ce 0xbd462d8d5d03ea 0x2c081405f85f6 0xeec1ba807d800e)))) (q (q (q (w 0x5ac0f183a300e6 0x25402f81e701ea 0x79c0088041020e 0x124564405f80ba) (w 0x12627f8b1706f2 0x6342718029051d 0xa401980b48053 0xde458b804900fa)) (q (w 0x41c04a81e309fe 0x1740f380110082 0xce02f8d068053 0xc0404f85e10c11) (w 0x78c1df83c106ea 0x17c0208113012a 0xe8c01980b90052 0xa6008805d03ce))) (q (q (w 0x3d411c8b9718d5 0xdd44dc4033806e 0x106076800d06aa 0x242c03288ab0065) (w 0x294401f40339bae 0xcc05b8341000e 0x242c03281410082 0xc0430440339bae)) (q (w 0x253c06283c1197a 0x50401982450742 0x2ec29282fc8067 0x5046eb803317b2) (w 0x78c00880290376 0x2cc2b240338136 0xcc49f8bd30082 0x375c48580650282))))) (q (q (q (q (w 0x78c00880290376 0xdc0208ce28067 0xcc52487bf1ab6 0x242c03281410376) (w 0x440148dd703c6 0x36422680d28023 0x78c25081de8053 0x22f401b4033829e)) (q (w 0x1c1f88422807f 0x10603d807902aa 0x78c01e8a0f01a9 0x3254019801111d6) (w 0x3252024c0330022 0x10202ec0330022 0xb8c0c681870226 0x1740a188eb007a))) (q (q (w 0xcc00881e30092 0x10601980110346 0x1fe2024cdb310d1 0x3dc30f405d83ae) (w 0x78c01e80d5000a 0x23ac0d1815b00f6 0x325401980410022 0x23aa020c0330022)) (q (w 0x325202fc0330022 0xcc008805f007a 0xb3c14282a6807b 0x3dc0aa405f859a) (w 0x44c00288e314d2 0xf40f18143030e 0x4401981a3192a 0x1c174810e80cb)))) (q (q (q (w 0x32540f181850222 0x1ce02488eb0346 0x1cc1918285000d 0xbc1fc8029055e) (w 0x56c0a1803d03c6 0xcc4758c9500ca 0x50c27240078022 0x2d040088033192a)) (q (w 0x4540328005000e 0x1940de815b089a 0xcc0208c950346 0x1600881e30006) (w 0x34040a08a490549 0x4407281ff0146 0x3940a081e303be 0x139c01540078022))) (q (q (w 0x1c0f180e68053 0x2e440568784805f 0x1400881e303be 0x7541cf4033800e) (w 0xbc01980110282 0xcc2017c0071a62 0x2fc0d54033868a 0x78c1068011000a)) (q (w 0xbc0088d150282 0xe940054007800e 0x167c558402f874e 0x4455980070022) (w 0x6e2020c007007b 0x4401580490b2e 0x1942cb886c80cb 0x12340ad802b0092)))))) (q (q (q (q (q (w 0x4464a88eb090e 0xba020c041000e 0x2d7c032c0d50086 0x302a039c1c30396) (w 0x262c26f815501f6 0x2aca03cc13b020e 0x4404ac0490b3a 0x13f4610409f800e)) (q (w 0x70c59e803c8147 0x28c0aa826d00f6 0x262c09d800703c6 0x444758107013e) (w 0x1c00881a3000e 0x68c1f7826c807b 0x28e003809f0022 0x1ca05ac2f1006d))) (q (q (w 0x894038804103c6 0x23ac0d18005007a 0x1ce0518011000e 0x5b406d83870549) (w 0xac558804103c6 0xf41128071013e 0x1cc08888eb000a 0x27e00380110346)) (q (w 0x10c06d82850319 0x1040f1809f005e 0x1401e822500e2 0x1c00881a311d6) (w 0x5541598452805f 0x35c02180450016 0xbc6278b5f01aa 0x28c03981110226)))) (q (q (q (w 0x68c475822500e2 0x1c002801103c6 0x5fa005c03d0082 0x78c62781cb16be) (w 0x10413688eb0346 0xf4112807109fa 0x2c47581a3000a 0x2ac2005c011000e)) (q (w 0x8941268097054a 0x1c4758005007a 0x1c400580650022 0xf40d188eb044a) (w 0x1c002801103c6 0x440038c950082 0x2e5c6358036800b 0x6743df82390b5e))) (q (q (w 0x8443df8b911a62 0x4dc62c40078636 0x69435e400b83b6 0x1d645f3800b034e) (w 0x2acc5c58b450406 0xe8c005c1e31032 0xbb417f87cc8023 0xf62cc883c805f)) (q (w 0x440f1802f0775 0xbcc69a402f8016 0x1804017836f19be 0x1cca008c00b0022) (w 0x460078011004e 0x344408587c519bd 0x1c3c0fe87330376 0x1d640f1800b0402))))) (q (q (q (q (w 0x292418f40278022 0x9c35e813704d2 0x1c3c0fe873317ce 0x1d6414e800b0402) (w 0x2b0466f40118022 0x22ac65b86bd0216 0x166441e8d871962 0x85c654888b039a)) (q (w 0xbe0128cde804f 0x38407a87e70376 0x9c3e64041842e 0x149c37640278082) (w 0x13fc58b89310056 0x49c1c0885e8083 0x64c1c687cf025a 0x1dc3ac88010087))) (q (q (w 0x1bb4022c03705de 0x4443b87a919ca 0x9c3bd80f50fce 0x212a032c041111e) (w 0x1940158d0b008a 0x1f9c00888770f52 0x223c013877b01ea 0x10c3ac40458082)) (q (w 0x21dc3d482ef00ee 0x1dec07a87e70022 0x10e020888f004e 0x10c01b833d1a15) (w 0x11427c853701ea 0x222c1dc803c8087 0x10c400403d8a6e 0xf604d8065007a)))) (q (q (q (w 0x14741a28a5d0eb1 0xc1c0cf8a790fb6 0x217c04d849d1002 0xf442781310022) (w 0x9c3bd80f50fce 0x100c00d80e8804f 0x4c455e8bbd0a62 0x1a843ed8bc700a2)) (q (w 0xc1c5468661122e 0x10e17786ec807b 0x1192022c8ff0ef5 0x11841b5845908b6) (w 0x14b432d81c080a3 0xeb460e831304a6 0x1dec22a82ef004a 0x213c2cc888b00a2))) (q (q (w 0x3d43f380270e66 0x1462cc8d270022 0x2ddc5048baf14dd 0x2d2411d83da80cb) (w 0x1dc4183869f08fa 0x222c4c788010136 0x217c00888771a46 0x9c399884f024a)) (q (w 0x34a2039c0f50fce 0x5413d83db0a9a 0x70422085ed0812 0x198c35986df02ce) (w 0x28a435189330c5a 0x561a981250a0e 0x198466d819f0365 0x1dec3c98013006a))))))) (q (q (q (q (q (q (w 0xd4c00a83e100ca 0x4443b87a900e6 0x213c092885f0572 0x3d43f380270e66) (w 0x1222009c051107a 0x170c4b1854b051a 0x222c2d482ef0a4e 0x34dc387848106ae)) (q (w 0xae443b85190746 0x56238883d10be 0x1f9c04280b30089 0x116013873301ea) (w 0x10d40218c270dd9 0x114236846b07e6 0x5429686bb0c7a 0x3d40088471170e))) (q (q (w 0x258a00ac83d0026 0xfcc135827f0746 0xb3416589df07ea 0x22a028c0f505de) (w 0x12fc2618177043e 0xfcc4f88179132a 0x11402886ed0056 0x5429886bb0c7a)) (q (w 0x5641e80130022 0x10c028c38d0135 0x65c21d842513e2 0x18f435380451002) (w 0x14b435d86b3122e 0x20f400a87590a3a 0x217c07a87e70022 0x245c02840138026)))) (q (q (q (w 0x1d6418981970a5a 0xbbc42f80f50fce 0x166444584551002 0x1c3a00ac0110026) (w 0xf643bd821f0dba 0xbbc4008015075a 0x217c00985991116 0x13cc691884a8027)) (q (w 0x5600980270e66 0x348c00a802b0dd9 0x4c2738b6309e6 0x3664009c0270e66) (w 0xd4c3d1801e802b 0x9c3998015111e 0x254a00fc0f50fce 0x146413d833f0d8a))) (q (q (w 0x14b42f6840b087e 0x1acc36f81670a62 0x21dc42f801f0c52 0xd4c00980370022) (w 0x223c27980f50fce 0x20040138733002a 0x1af40578d0a803f 0x378c10981db034e)) (q (w 0x49408f884f0ef6 0x1f9c3ac801f023a 0x1ccc07a8013006e 0x23ec5f8401f804e) (w 0x33946858d7d147e 0x47400a8013006e 0x9c3998125109e 0x217a021c0f50fce))))) (q (q (q (q (w 0x379442740458a3a 0x1acc33188cd066a 0x10dc6728d0b0d76 0xd4c00980370a5a) (w 0x54447804309e6 0x3d43f380270e66 0x11404d85370022 0x28bc4e74013803e)) (q (w 0x4c00886730dbe 0x15342b5401f8bc6 0x1b144008b9f04e6 0x14c4203843f067e) (w 0x22bc48b85ed1366 0x19cc33a86770f46 0x206400885ad10ee 0x2d5c01b40278026))) (q (q (w 0xb4412982bf0087 0x245c548801e808b 0x7e00886610f46 0xafc028cc1d006d) (w 0x7c1688b9f04a6 0x206400885ad1116 0x2004125832d0026 0x178c1968027139e)) (q (w 0x222a032c0130022 0x206400885ad005e 0x142017c0650026 0x170c0da828319ca) (w 0x178c19689cf05a2 0x19612280130022 0x18240228b9f1001 0x19423888bb0ba2)))) (q (q (q (w 0x222c28b801f005e 0x178c19689cf0b5a 0x4401381d90722 0xcda00fc0131032) (w 0xb9401b4027860e 0x1162388a3a805f 0x14fc169878b0069 0xab4145850d033e)) (q (w 0x19624e869f1b62 0x6fc1b5843f0079 0x1fdc66d8661122e 0x1943ce88590fba) (w 0x19654a83ea807b 0x1ce49984710e51 0xffc267408b9452 0x25e4578617125a))) (q (q (w 0x27e3b38d730fa5 0xda00ac01510d5 0x7ec32740a396aa 0x22d442b40af84ae) (w 0x2e62ca888e816f 0x2eaa05dcc8d09d6 0xf6c4fc40bf8ca6 0x4c424e819f10fe)) (q (w 0x251438d84eb09d2 0x92443040c5868e 0x9e09880268197 0xb1a069c1311ae5) (w 0x1f206aca0d1a22 0xbb406a407d801a 0xaa416340d59952 0x19cc08e81ce81af)))))) (q (q (q (q (q (w 0x21b41cb82d50686 0x17c5bf40db8ea2 0x11dc51b8db881c3 0x39e165803681c7) (w 0x382074ca1b10fd 0xc22070c261040e 0x5146bc40ed872e 0xd1c28587330b9e)) (q (w 0x234071846309e6 0x169c01b84770dba 0x18e434a86350d9e 0x11cc1e6864904a2) (w 0x146445386330d66 0x67c45f851b10ee 0x452046c59f0a96 0xb246288c1d0552))) (q (q (w 0xbc428280c30192 0xf7a061c261081e 0x1b74046811d1b5e 0x145c18980c30e1e) (w 0x36dc2b088bf07c2 0x11540e6853703d2 0xdc400819f04c2 0x2f22046c59f0b4e)) (q (w 0x137c07784970122 0x139c278842707b6 0x474093812d068e 0x146452787db003e) (w 0x2a9445f8307069e 0x11540f487a910ee 0x36d45cc819f0b3e 0x236046837f08aa)))) (q (q (q (w 0x18641648c7f03dd 0x246178826104ba 0x145422f845d0809 0x2440b581310bca) (w 0x17463a849d033e 0x1401188eb192a 0xdc22a81cd011a 0x32cc07f408d8b4e)) (q (w 0x2461308cd518a6 0x2b72046c08d0135 0x2345d840c3839a 0x31c08a408d88aa) (w 0x110c3d38dcb00f6 0x12341f987ad19de 0xa6014834680f7 0x31e42183651aa1))) (q (q (w 0x1c9c14a8145040d 0x239c2388ab70b82 0x3263f981cd0e2a 0x16e44538ab70e4d) (w 0x3841b3811d028a 0x1fcc06380c9010a 0xf3c13088351086 0xdc13089050866)) (q (w 0x29cc40585371a16 0x17b2063c08d039a 0x9b436f8091068a 0xb0434587451266) (w 0x10cc2b183471942 0x24145ca8aef07c2 0x1fe40b4826102fa 0x24629b88071002))))) (q (q (q (q (w 0x11c41c8807b12dd 0x7344738a390576 0xac27383f3033e 0xc3c11a407b806e) (w 0x1ec0f940c9810a 0x5a440c80c911ce 0xfcc0be8037133a 0x1ee0cf8b3f14ae)) (q (w 0xd9c45e85b90aa5 0xa52071c26112ee 0x10142e0811d040e 0x10cc071808508ce) (w 0x5f448280eb07c2 0x3de29b82b904c2 0x11c449689c308d1 0x2f2451c8637084a))) (q (q (w 0x3ee24e819f11ce 0x32452383e113d5 0x4bc28d80fb011e 0x13ac6b98a450252) (w 0x26740b4888f0f52 0xd1c24e80f7006e 0x14dc048819f00f6 0x46203dc0c7011a)) (q (w 0x19cc1c7829704de 0x18dc31986670c2e 0x49c47382650c6a 0x98a047ca4f025a) (w 0xdc19982d105e2 0x7343f98a731a16 0x56c3904091811a 0x2da4677811f090a)))) (q (q (q (w 0xac1f9816309ce 0xeca063c7d3100e 0x19d4238856313d2 0x328404b82a30516) (w 0xd1c09888070ff2 0x24ec0638347093a 0x1ec04887ef0fa6 0x47c39c40c78a6e)) (q (w 0x139c43888b902b6 0x1c8c48383288193 0x7c4273815b0e5a 0x11c424283510192) (w 0xed46778571060e 0x14dc0158163165a 0xc1c09884168193 0x207c3f6888f11b2))) (q (q (w 0x3de24e819f10e2 0x13ac183834f1a39 0x326423640ff928a 0xd641ca8b528207) (w 0x19e41e981fb05ae 0xda437d86bb010e 0x2140818471091a 0x1e1c094812f01f6)) (q (w 0x34c6b987df0fc2 0x12740cf81cd01fe 0x42e27580d2820f 0x3dc08387d51022) (w 0x31c0cf80c9068e 0x107203dc07b0122 0x1ec04d4091810a 0xb440a388bc80f7)))))))) (q (q (q (q (q (w 0x5a2063ca0b0d92 0xfcc29b885f02fa 0xc3411480c68193 0xb941b6800d068a) (w 0x119c0558a0b0f3e 0x24142198aef01c6 0x97c29b8a5702fa 0x217a006c0c904c2)) (q (w 0x20cc407800d02d2 0xb62006c08d00f6 0xac5ca8b2d09ce 0xda42038304818f) (w 0x1e7442b871b1912 0xecc1ca8865069e 0x245c33986df03b2 0xd1c54686610f46))) (q (q (w 0x16ac2a58537018e 0x21941a7808d1066 0x343ee8307101e 0x3604d807b0fee) (w 0x267203dc1cd1561 0x23ac046807b0802 0x32600681f7039a 0xdc40885a10015)) (q (w 0x73447580c90802 0x2e006808d00f6 0x23244ce8425186d 0x17463a80b70bca) (w 0x734475848d0186 0x2c0b5808d00f6 0x340fb80050046 0x2141f08404816f)))) (q (q (q (w 0x2324212846b08d2 0xe6c3f7881f0bca 0x1234061849d016e 0x734475808d00f6) (w 0x8c005816b0262 0x2e04d800d000a 0x264006c537017d 0x20d42cc886c80f7)) (q (w 0x1ee005807a811b 0x1e425284bd0351 0x1e610d84df07de 0x2c3f48c790459) (w 0xc5a05bc5990133 0xb7c132823d010e 0xfbc13680790e06 0xd1c27384f1023a))) (q (q (w 0x293c3938391187e 0x7c418482490b5a 0x210c3ec8783060e 0x2dc41f88370f2a) (w 0x1ec144819f039a 0x794005808d0016 0xac65040798016 0x2e4449407b89ce)) (q (w 0x3600687cc811b 0x139c275802b068d 0x36005800c816f 0x16b43fc40998132) (w 0x30e03d88071276 0x18f447383b1114d 0xc1c30784290daa 0x293c04882648193))))) (q (q (q (q (w 0xe4c064834b0fb6 0x152c16f804d072a 0x312048c307033e 0x127406982990476) (w 0x1fb41838871068e 0x2e605c8098818b 0x146c3538a471191 0x1acc04480870252)) (q (w 0xda407d8d7300b2 0x12040158347128a 0x228c37a8787076a 0x67c22a854b069e) (w 0xa42d640898186 0x1bec38482490053 0x4c41fd87de8193 0x47413a834701fe))) (q (q (w 0x2143198917114e 0xecc13286730cee 0x73404480c905be 0x8ba044c0c3033e) (w 0x47419587430226 0x12746b981031652 0xed40308347128a 0xd141a786311146)) (q (w 0x47455540c9833e 0x38e0158275076a 0x3fc06985ad0fbd 0x29406480e3068e) (w 0x30c0cf80b90112 0x2642cd8595006e 0x2260068079039a 0x1f74124834f0051)))) (q (q (w 0x224432886110ae 0x3600680790016 0x21b40e685951565 0x36006800b03ee) (w 0x2c014cc8b1035 0x6da005c09b001a 0x1ac0388dd50dae 0x22f44bb80e1070e)) (w 0x360528261059a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193132550029904561722414415878),(2,1761313),(3,118208171581585),(5,136354945564703),(6,4685766519349013472295415683719313),(7,9664471073),(8,7114334241),(9,12952879201),(10,16711688298),(11,1035928528602734689),(14,14362787926),(15,299616250035522591037837475895),(17,14362001441),(18,16174653495),(19,93695994163116321102151711),(20,16107700288),(21,127008090284239),(22,8486322025807343861928),(23,132503030833198),(25,1396217593001820198),(26,164713282907300581937537245383196120678425),(27,1425454),(29,1035945575932190859),(30,2029574724852280790003775813722138303889874966),(31,91268995694638),(32,136903627645081),(33,130303940411438),(34,596758430023418982762189094944),(35,85768349900827),(36,1035933478015516705),(37,105563585724449),(38,284745856294081232413839851546),(39,131952066846832),(40,96768567328814),(41,262473513392659557448776220687),(43,767611684168065468537604784168),(44,156547503123621811077211596800599508926496),(46,105563719942177),(47,833264898855452814),(48,1040449725315358862),(50,284753715345052498620337020950),(51,132504104460384),(52,788217356501590155),(57,849299709194911077128078622745),(58,12953444448),(59,1085473624813707417),(61,1117019715073155130),(62,6641602578040927420449),(63,16711991398),(65,9187564043225642967215),(69,466907452863312341471472753933402264248342),(70,16644964472),(71,655982928687447190461191453792585667787646144423154368526),(72,1416180786512156910193927097453091557675881954018253332497),(73,99516406693921),(74,126456723390497),(75,1042382087327481035551121268758),(77,114),(78,62870636662092568835793031),(79,3691789771676993215031871357059094),(81,1085462629361762350),(86,7084337941660231131169),(87,252553672137058329290067755014),(88,932341340871843978),(90,132503030603822),(91,1040445321497026649),(93,9150666042124760981591),(95,9150666051479267631279),(96,132505044361392),(98,22655661806110741879952812907624489775460778246175),(99,4685796232328693161147684136353847),(101,594247792442099596583349182496),(102,96768768565387),(103,106112536551457),(105,284753715345052498620269723679),(106,869290946088607889),(107,6973680004563905896616),(109,326709457414593498004324323841028324057114),(110,75264524574545525981036622),(111,7637740264422146023577),(114,105563586494497),(115,96768432914478),(116,206724829847640),(117,127005874454574),(118,299616248522718419313334919194),(119,14351814606019314769930),(120,11806208973589176360985),(122,1581239),(124,788217356501598353),(125,34396107108226992084263570341009547278),(126,116010826260627),(128,1941675),(129,515045623493168444301780860954),(130,7121235942205115662496),(132,136905305563302),(133,2454456317570696583682623694700575),(134,66497856869814173953056908),(139,1966170),(141,26599578134303431016497166),(144,39881180759859985659756501065293029408),(145,1121523315976560841),(149,720663361822449710),(153,1121528812796502220),(154,9150670554527864299720),(164,594245979606619356869142241302),(165,1085485721589457035),(166,284752808613717738307371589657),(169,118209782341767),(170,14228750536),(171,113813212414094),(174,3894655971277770160843957770207296),(175,614076293680814751536298721312),(176,284755831075917288663650066470),(177,72846304045475188767637681),(178,16107405340),(180,1425515),(181,12214255649),(183,72846303995931744575815833),(185,93697580709222842920001574),(186,1116978477548396571),(187,113812742193290),(189,136903762043084),(190,1040455772025577647),(197,15939103885649318182968),(202,10469236763),(209,105563720744993),(214,1085494515534733454),(215,594258371096455074197872984096),(216,136353266999383),(221,106115020095641),(227,927840491164524716),(244,1687648),(246,4685796232327512740683547532599351),(248,299616248301339463385859964953),(255,105563586428961),(258,4462657536922256616090412386558096),(259,1040432131384664214),(260,52178486814857015110190098567072727066),(275,27506087995559712257204246),(280,1884366),(281,91819019944070),(283,9150409306712719835270),(287,92918531571846),(288,136903761952921),(289,99515601338502),(292,36574175444400187866800160),(295,1693488165703065656),(300,8486434619646318420065),(303,113811735830663),(306,19647110820264355939172366),(307,58034195243625432788426784),(310,14832697501),(315,277330306866150144393750085666),(318,75264524664630714949877934),(320,1035919732711039073),(328,1121528813870252205),(330,4685689758906107135338505235062810),(335,11544125578),(336,136354878382214),(341,132505379938511),(344,711652310518284321),(346,1121528813870096557),(347,932353986262253710),(350,1841990940500246534),(352,299616249703454172813558284317),(353,1040427732532715665),(355,810744701695393960),(379,869293696008708238),(385,8855261411430918094992),(388,299616248522722925113529073690),(389,1085473625216508057),(392,126457663193152),(393,113260167438429),(396,16107372568),(398,810744151738220686),(399,1687726),(400,9187514495932623872204),(404,8681307118151712408278467210526746),(407,1121531013564604623),(412,98967590600871),(413,16644882552),(415,1824012830304206920),(419,1753174),(420,1085495068377948360),(427,14315123814493300858897),(428,11806461178465904492561),(429,9187564043223227007144),(431,136901480013993),(433,105563317288993),(436,12987052816778589241376),(438,101167352037523),(445,75264192533143952200892568),(446,8523364149784896331926),(454,1059735010793124028277760385050),(460,869291496851210400),(468,8486434619096563007647),(474,14564114486),(476,8855477611153751400601),(483,136905641001160),(485,284745856257174233466464870422),(486,1747451636638908488),(488,1837523629186318408),(490,512563095798712182991073042584),(491,15052993577442286829597),(493,14315123814493904920648),(494,96768768704647),(497,15436611648),(498,1040449725315334290),(499,1080963976730959895),(500,711654509541539873),(501,12618090910408166268950),(507,12885426223),(509,12987016787981636984849),(510,8486470661086043586694),(518,127243279833567804797796360),(521,10505725093935134790254977878926677041500148318218),(524,2676403879127587608488645583975778824306810906),(532,503637843795665278203456558679590902759458),(537,8892398123648451731622),(547,14564319433),(551,8892371099300633370793),(577,824246153520562329),(597,963870386419859479),(599,27808651527870649867649038),(600,6715331001493094449206),(601,36573585072016539659739153),(608,75264524642103368145567896),(621,1687610),(634,9187564032779745624237),(637,136903627759817),(642,1085463728604979342),(656,927827290380263451),(659,16712081601),(667,227),(681,114363102224523),(691,69521130730605173451858054),(703,8560329705972183736494),(754,859166961513258265664530341919),(774,8486466158039661658246),(775,14315123789751604543522),(778,15089887040847405711394),(779,3449143),(793,3383583),(797,3514655),(803,8892118861434395500689),(806,3186983),(817,3547447),(818,3383611),(819,3416379),(828,3547457),(829,3187015),(830,1117024664487125199),(834,711649014735487006),(839,710640149700285549333606301718),(848,3514711),(850,1080944184179867760),(859,932333094467510411),(865,136903694680245),(868,64685206127272410331078795),(870,3383667),(871,3416435),(886,1966310),(905,1400667868462891030),(909,136345482371159),(916,1020135437826175646525613670425),(942,4868228962204416073311884812148768),(946,1121528809910419486),(966,16175136961),(968,864771402066083904),(972,96768164479022),(977,3383607),(983,114363102494918),(986,1044962122311000233),(990,1884256),(996,10551929453568162258958),(998,1966254),(999,3914940843157395123115444261830678),(1000,932333094467453073),(1013,6457139632101057110047),(1056,15827824379233628250182),(1061,1966286),(1066,3579078226246335963158),(1086,1080969474155085885),(1106,1117024659184681049),(1108,932357836364963985),(1111,3449209),(1125,9150666051479267893455),(1133,136347495669789),(1138,16108011627),(1139,10551947470165694996494),(1140,86441775180659589822799886),(1141,105563720646689),(1142,7637848342013284106256),(1145,11437526296992653131814),(1153,1121528814205984944),(1154,1044962122311065775),(1157,968361891486441614),(1159,932341340871843994),(1160,103369872903525593663594566),(1162,6715330993791345016878),(1163,3514721),(1166,12802558334100885135386),(1168,716158662817660986),(1170,2629943),(1171,19647073926779507122053142),(1172,2810167),(1174,3449175),(1177,3383639),(1182,869290946961080477),(1183,106114617548960),(1186,1117010367546597430),(1189,932341891634380959),(1191,132504104575136),(1194,788217906391629963),(1195,720663362091032723),(1197,824241204979908742),(1200,932341340804694166),(1201,1085473625686343855),(1205,788217356501565579),(1209,16107421726),(1211,1040432130981970062),(1214,13825720350),(1224,136905372663886),(1225,132505715417264),(1229,786479),(1230,1425504),(1232,1085462078800461854),(1240,1966138),(1241,13872496542212319518776),(1243,29319845736440270149992480),(1245,1116998267818156087),(1247,4464580488031405129753),(1248,72845455409661261185933454),(1258,9150449851754554531870),(1261,1116998272919207993),(1263,113812742430862),(1265,1121528813870399654),(1266,932345738918355079),(1272,1040449725315760270),(1278,1085485721589465289),(1281,98967590600800),(1282,100617461899411),(1285,1085481871218172070),(1286,106115020226720),(1288,828762946549137542),(1295,824246153520504977),(1296,16926990841650492131688462),(1297,1121528813870317752),(1302,132502963167313),(1304,131948911779867),(1309,596758433233301074223644999712),(1311,1040449725517127830),(1313,75264524651106718908276895),(1314,29319845736440270149648410),(1319,16926990841650492131721238),(1323,1085494518957400233),(1338,1562802403186180128),(1339,10551929453568162258970),(1343,1121523315976364201),(1345,1040455772629491847),(1346,1121530463808970968),(1350,11437373169657520209951),(1362,13825916982),(1363,869290946491195534),(1364,126458401448087),(1382,819754099772031030),(1385,1085494518957662409),(1387,932353985255563403),(1398,14905428604010761609222),(1399,127008761258150),(1411,100616455241874),(1412,127005875232903),(1413,7084369463005371957271),(1415,16107618358),(1418,12765664863547799822362),(1420,136904768413877),(1422,15436529718),(1425,846849518089030855946956030024),(1426,86441553675610017862246425),(1428,29319808829438023770046493),(1430,1044962122311327951),(1431,34758831188952601950732314),(1444,34760233285634986286137366),(1451,130303940485286),(1453,1049465169229701254),(1457,117657945587801),(1467,932353986262196362),(1468,96218408771726),(1469,1040455773166362759),(1473,72844237739893265418879118),(1480,968361891486474387),(1482,1040455773166624934),(1484,13825998912),(1487,11437499272096421175334),(1491,1035913683047768091),(1495,963870386017198219),(1496,1687642),(1497,136904701575337),(1500,1035947225669755014),(1505,1121526065158389941),(1517,810742502202261534),(1520,815247750492995727),(1522,12416573609),(1524,824250002012627091),(1527,100059182260251),(1531,127558852468911),(1532,10469744698),(1537,15436726368),(1538,15436316700),(1545,8892141388779454971934),(1546,1884250),(1547,11806780984070918045728),(1550,96768768704678),(1553,12765628834750780792858),(1554,15436333086),(1558,10603585566),(1561,1121523315976298665),(1565,1099008064873668765),(1567,7600923335263932358715),(1569,136353804386393),(1572,2398324455051618361358),(1576,96768768655499),(1577,101167352152230),(1583,576949579437753854169768378502),(1584,113812943519882),(1590,284755528844466903999347687453),(1591,1562782060006227994),(1593,240188176272882659873069162527),(1601,16108011616),(1606,1117024663345430617),(1607,824246703410618515),(1608,932341891298746414),(1609,69521130766659259036942470),(1610,105563720712225),(1611,684596627222290455),(1614,103371053648268698405306390),(1619,936862535235526801),(1620,869290946692645017),(1626,1080981568514555993),(1627,869290946961080462),(1641,968375087236817043),(1643,1040437628540108969),(1644,8523364137141049614495),(1645,11437499272096421175318),(1647,98967590600810),(1650,1884207),(1654,1884218),(1655,8892371093253386789040),(1656,75264524642109965081100456),(1660,1080962878159519856),(1663,16643981359),(1667,1966176),(1669,1687599),(1674,105563317993505),(1675,7121289985399704453153),(1688,87421711687819),(1689,1121530463808970936),(1694,106115020071065),(1702,12765583798204147130397),(1704,9150512885652569923662),(1705,136347495161883),(1707,871584748658467005220858331168),(1708,136903694672053),(1717,26297162157928486757777430),(1718,96723215973969593341706272),(1719,12618009843414642122777),(1728,131956831944768),(1729,1966127),(1741,16174817385),(1749,126457730228359),(1751,116010759012502),(1755,16644685944),(1772,69823399137573463825432678),(1775,104577839258251313914986555),(1776,69823804974949733793915039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394391 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xda038c4f107ad 0x5f401b4079817e 0x26626c8dae8113 0xac1da834f018d) (w 0x2fe1b68a108173 0x377c43540c384c2 0x2c11840c990be 0x38e0058cec81c3)) (q (w 0x5a07bc00b0675 0x38400580f71b56 0x3fe32683cc802f 0x2c3de80171639) (w 0x18ec1688328802f 0xd3c04288e704ca 0xb6c1324107833e 0xf440778615010e))) (q (q (w 0x146c00f84f107b6 0x11c42468c730e1e 0x554254810708d6 0xd3c52789fd026a) (w 0xc241ca8393060e 0x43e0cf87a910ee 0x23cc1c7825500a5 0x722029c7a30cca)) (q (w 0x554031806d0226 0x18e09a826d086a 0x18e031814b18c1 0xc1c399810f020e) (w 0x67c184839103e2 0x15a42068674821f 0x183c278803906b2 0x23b404380ef07b6)))) (q (q (q (w 0x11c424683e118e6 0x18c042846b08de 0x21cc3d2808f010a 0x42c087859d0e62) (w 0x293c0f88ce5006e 0xe4c1c88307069e 0xc241cb8c05072a 0xe3a01ccc15033e)) (q (w 0xb6c333841300b6 0xc1c47382650c6a 0xd64307405b833e 0x14c02a867301de) (w 0x11ac246870f00b6 0x21dc3d48883020e 0xe4c01b834f060e 0x10940cf8309072a))) (q (q (w 0x4339835880a7 0x3bc04786650c1e 0x10b443987a5071e 0xe4029859d0b0e) (w 0xe4c1ca812d024e 0x42c1848a4f068e 0xd3c60a8ce5033e 0x38422a800b01ee)) (q (w 0x1ef40718017060e 0x199410440178016 0xadc01b40398f46 0x2c00b86ec80a7) (w 0x15612c8036802f 0x5e00b800b07c5 0x26a02dc42508dd 0x97c01b4017802e))))) (q (q (q (q (w 0x2742b38ca680c7 0xbc424680a501b2 0x16946418c03006e 0x7340248c9511d6) (w 0x7dc00281e30016 0xa044084049802e 0x294178850501b2 0x1694475848d006e)) (q (w 0x207c40b8d810622 0x2c00b81e30092 0x98402f4017839a 0x17c461d40499ab2) (w 0x36c14a8c5316ae 0x280c3fc857304c2 0xb741d9405f8aea 0xd84669408f8696))) (q (q (w 0x240c2c68acc813b 0x288c041837b06e6 0x20e2b683b51766 0x2be138822b015d) (w 0x35206cc075006d 0x2bc19b40d58442 0x2be1838cdb0332 0x152c01584f71bb1)) (q (w 0x10fc19f8aec81b7 0x14b424c84030042 0x46c07484d10a62 0x38603a899c8043) (w 0x82071c01310d5 0x24b4359802704e2 0x18dc31988af0c2e 0xc1c09887c91442)))) (q (q (q (w 0x198448b83fa8043 0x6640cd80af0002 0x6c38983368003 0x3d458740198032) (w 0x218408588928037 0x1a3c0008a76804f 0x34c04280190f3a 0xc1c09884550042)) (q (w 0x1c6c27580c48003 0x9c2ca859b0002 0x115407a83470036 0x26c4d8854b0cfa) (w 0x253c1d182048003 0x8741558485091a 0x21428b87430206 0x3ec2558a451652))) (q (q (w 0x1f745f7809f093a 0x73407a87d3128a 0xd4c01e4019868e 0x67c27580770e56) (w 0xbbc3e78d53032a 0x4a010c13101ea 0x64010802782d2 0x2702010c3470002)) (q (w 0x11c4400816905de 0x24cc04286b30a62 0x1ec24e83eb0236 0x6409880210fee) (w 0x6600080f5068e 0xe7433180330779 0x9429883390d76 0xa0c677825308e2)))))) (q (q (q (q (q (w 0x14dc5968163172a 0x3d401583b509ce 0xaac0b785088043 0xac4c98a3f096e) (w 0x418380208067 0x3d400c802b076a 0x1c841a980348043 0x47442a874500ee)) (q (w 0x1fdc01382ef0066 0x843fd878b100e 0x6401584e7076a 0x604d800101ea) (w 0x3d45524019863e 0x9e000884a8043 0xa0c19c830b0e4d 0x943c68c1d03e2))) (q (q (w 0x36dc009819f0b3e 0x401082ef1762 0x426d8019004e 0x422000c0e10136) (w 0x33e419b86c304a6 0x18dc1a282e10c2e 0x47c59281490f9e 0x165418384190e6a)) (q (w 0x26c4587819f1866 0x1f3408b8537002a 0x149c425800101ea 0x1f2000c09b0002) (w 0xb9c17682e10126 0x2d22009c1e30786 0x2ec2f285150b06 0x2340cf849d0022)))) (q (q (q (w 0x8c098811700ea 0x3d40b58307000a 0x1f417682c6802b 0x78c49e8d3d1952) (w 0xac406a80ce8033 0x40e680150ff2 0xedc16340158f9a 0xddc1b88d170fd6)) (q (w 0xeac00a801306f2 0x563e68001039a 0x860b480111339 0x9416340278002) (w 0x199c1c4829319ae 0xd141c88cdb0cba 0xbbc00983c1141a 0x78c0e68307004e))) (q (q (w 0x8c07a816b0262 0x5600a8001000a 0xfa415880190041 0x40e680150ff2) (w 0x46008886a8003 0x1bb4000c0010135 0x40cf8c14802b 0x14c4038852e8033)) (q (w 0x11c415e8889180a 0x2704043804100ee 0x21cc3d2870d0e62 0x744042859d0462) (w 0x47c31d8917068e 0xe340988127025a 0xbbc07180190f9e 0x2c7400080f5002a))))) (q (q (q (q (w 0x6604d800101ea 0x9e24680a51381 0x3d417780190462 0x38c0b480150002) (w 0xb200cc0010f7a 0xf045068be501ae 0x73407a82ef0026 0x5401081e30002)) (q (w 0x467640138032 0x1ac05840018026 0x38a009c90f0752 0x66058801582d2) (w 0x28345f2802517b5 0x25cc0b482ef0786 0x562016c00101c6 0x77c17b89f10376))) (q (q (w 0x29c066806d0026 0x5a4001800912aa 0xb407a80e30032 0x32dc0d681048007) (w 0x2c72004c0b305de 0x5200cc00301ea 0x43b380190012 0xe001801b01ea)) (q (w 0x212a004c0a1154d 0xbbc1cc40158006 0x6200dc0370033 0x540718169004a) (w 0x40338774802b 0xc00a8aa48033 0x13ec06d400381ea 0xb60008972802b)))) (q (q (q (w 0xd1a01aca830d49 0xf645288cb0eba 0xf400a8121068d 0x1f3447285950166) (w 0x85c07180f50a6e 0x384001802d0426 0x2e0a00ac09b1096 0xf601b802d8166)) (q (w 0x252a020c0011849 0x2e9c597406785de 0xd4c12989630722 0x1cc4177802d07aa) (w 0x16740b4833b19da 0x84c10b80e301ea 0x149c01280030082 0xb6118809b002a))) (q (q (w 0x31c1a38d9b137d 0x307404d82530a6e 0xd4c0b4897d05de 0x38c001821d0e32) (w 0x44d08769005a 0x88a035c015004a 0x9c12d83390616 0x5a44be82ef183a)) (q (w 0xc00080f500d6 0x54012802d01c6 0x62c516853080d7 0x2e7c3308663122e) (w 0xd141ea84db1aa2 0x96c19c839d12c6 0x5a41778c1d04a6 0x1ac10b809b0b3e))))))) (q (q (q (q (q (q (w 0xb4071800301ea 0x6400a8527004a 0xbb401b4015802a 0xb617580368033) (w 0xda035c2ef006d 0x28401b406d84c2 0x1d6162803680e3 0xda03bc0ab006d)) (q (w 0x96c01b407d8166 0x24e14d8036810f 0xda04fc6c9006d 0x2ddc01b40a19152) (w 0x29e6098036814b 0xda055c2c7006d 0x258401b40af98a2 0x2ee5f080368167))) (q (q (w 0xda062c977006d 0x241401b40cd98be 0x35666c8036819f 0x33c206bc3dd006d) (w 0x255401b40e18572 0x3be49f803681d3 0xda07bca0b006d 0x2dec01b40fb9866)) (q (w 0x41618e80368207 0xda083c90f006d 0x1ed401b410b9486 0x44665b8036821f) (w 0xda089c2b904f9 0x378401b4115889e 0x46e32380368233 0xda090c2b90afd)))) (q (q (q (w 0x1a401b41279382 0x4a61be803680d3 0xda096ca83006d 0xb0c01b412f83da) (w 0x4d60e380368263 0xda09cc433006d 0x2b401b413b92d6 0x4f65bc8036815b)) (q (w 0xda07cc0f9006d 0x57401b41418606 0x51614a80368287 0xda0a3c207006d) (w 0x2fdc01b40df81be 0x8615c80208293 0xda013c027006d 0x12401b414b86be))) (q (q (w 0x19e03380368093 0xda004c009006d 0x2c401b40c38186 0xd601a80368163) (w 0xda009c013006d 0x20c01b414f82a6 0x3600680368107 0xda01cc039006d)) (q (w 0x14011403780be 0x10400982308047 0x168407a801503c6 0x44419c401381c6) (w 0x640388009141a 0x6c4b940098262 0x5400081e301de 0x78c004800e8033))))) (q (q (q (q (w 0x5400980d90032 0x15cc1e385f88013 0x540108008801f 0x16f42ab89de8013) (w 0xf4033806b0202 0x2c3c58e85a1122a 0xc10b821308aa 0x3d400480010ece)) (q (w 0x29d4611401381c6 0x11dc3ee81970a3a 0x1bec07180130fb2 0xc10982190e86) (w 0x1f4c0b587670fbe 0x600080f50012 0x45c1f0849d1ad5 0x37a001c11d04a6))) (q (q (w 0x6440594009841e 0x4e66d8039023a 0x56275804506d1 0x1e4200cc95703fd) (w 0x6e0958143026e 0xe62a0853d0b95 0x4ac37e892101f1 0x1fbc1b1804b0416)) (q (w 0xf60f180010ff2 0x9a020c3e100b5 0x85408d4027816a 0xebc4928a8c808b) (w 0x16e06588648097 0x215a02fcbaf0275 0x16c4026405b80b6 0x1d7c0ba815f072e)))) (q (q (q (w 0x127400080b7191a 0x136196801d00b6 0x6bc59482490ebd 0x7402d849d009a) (w 0x11c076404d865a 0x11e02688710ea2 0x6e034820f0035 0x10a2026c9290669)) (q (w 0x3c2fd405b811e 0xf402e400f8482 0x3c43ac403d8002 0x4014405d8e66) (w 0x19e21280a08053 0x1ae2ca824910d5 0x11c02fc00900bd 0x26c4035804f006a))) (q (q (w 0x40058973011a 0x212c29b88cb003a 0x2e014832d0dda 0x1f44b98c490631) (w 0x48c1dc80db010a 0x16a023c5371096 0xe4c1ca86cf0ce6 0x2a34025865d0f46)) (q (w 0x19c387404b860e 0x45c24e8091044e 0xf9c4b985e31096 0xc1c0058047003a) (w 0xcb437680291362 0x16e2ca87a910ee 0x16c1a6800f0e65 0x21dc3d4804b068a)))))) (q (q (q (q (q (w 0x742f1854b0b2a 0x26c4183800b008e 0x25cc19686ed0052 0x34c20c8cb48097) (w 0x25cc02581171462 0x2c023801d1096 0x1bb401489b1060e 0x65c48e404b865a)) (q (w 0x594064839700b7 0xd34092806480cf 0x19c004873316c6 0xcb400e849d1096) (w 0x21f402d8d4c80cf 0x17c4d8800102ca 0x1654436804f006a 0x12c08b849d00ce))) (q (q (w 0x11c00e884b0a6e 0xa44d883070016 0x3452005c32d0dda 0x1c40f180ad0032) (w 0x25cc0fb8d068033 0x4f40018ad6806b 0x1f408380b103be 0x212c4d88307006a)) (q (w 0xa400581e30046 0x41fb40039b06 0xe001809a8017 0xa603e813d0165) (w 0x1843a38c6d0039 0x19200dc07d0036 0x276c063801d1616 0x2e6405b880f0036)))) (q (q (q (w 0x207c3f7832d07c6 0x14dc00080170ed6 0xcdc4948c9c8037 0x13ac08e813d04a6) (w 0x8c00c81df03ba 0xc1c00d81e3000a 0x5c3b5881f0fde 0x168404d80011022)) (q (w 0x26da00dc0011032 0x2fe424e82c10082 0x1843a2801d0fee 0xf43fc832d0012) (w 0x4bc094402380fa 0x39c1688926806b 0x10601f829f04a6 0x104296805f17f1))) (q (q (w 0x7409280970d6a 0x1f40118721006a 0xf467684db00f6 0xc012832d0ff2) (w 0x1da440385370036 0x9da011c001002e 0xecc2f68403072a 0x1b7c48885310712)) (q (w 0x1a8448b86670ce6 0x198432e87a30b0a 0x2f6c0b98161062a 0x16ac028811504a6) (w 0x27541838003004a 0x2dc3bd859d0ec2 0x6c29b80b9003a 0x1dcc19680230f02))))) (q (q (q (q (w 0x400b897d184a 0x11c42c587ae807b 0x2444298801507c2 0x19cc33b8933122e) (w 0x23ac01e82d10766 0x2e405b801d004e 0x27543c0897d184a 0x400b832d0eea)) (q (w 0x8c29b80030036 0x2d6c08085bc802b 0xcb4648805101ae 0x4a01ec003004a) (w 0x1f41a783070f46 0xecc168803c8027 0x8c41a780130ce6 0x54011801b0676))) (q (q (w 0x17c1b48c16807b 0x3244093829f08e2 0x19cc35983b305a2 0x2e403e8013003a) (w 0xc012832d0002 0x2aa009c34f0a6e 0x242c05d823f026a 0x11e1078b9100d2)) (q (w 0x167c61f85210611 0x4081804704ce 0xd3c29b8003004a 0x62c5168368808f) (w 0x2e7c3308663122e 0xc012805104a6 0x12e00d834f0046 0x101c21f80ff00ad)))) (q (q (q (w 0x26cc296836904e6 0x245c0c588f30072 0x19e43d186cd115e 0xecc33986750cee) (w 0xc1c0d8804b05a2 0x4c0f4834f0a96 0x6c0118015007a 0x162c22685c08073)) (q (w 0x90c0d2810d0102 0x1e09d800704da 0x1c02e859f187d 0x1e8c33983af0722) (w 0x94c0438b9f0156 0x40c012800100a2 0x14dc097800315a6 0xe941278608800f))) (q (q (w 0x145c18981390ab6 0x245c4798d5704a6 0x19d433b87a3115e 0x2d409a8d6d0ce6) (w 0x74023800705a2 0xd3c00981e90072 0x6c0018025065a 0x5401183070a6e)) (q (w 0x31bc58a4007807a 0x236c4328175072e 0x1d7a009c0090ebe 0x4941e5804100be) (w 0x7400989db0e72 0x1c6db807d006a 0x941968001007a 0xc1c29b801b0006)))))))) (q (q (q (q (q (q (w 0x7fa003c0150046 0x8cc0ac8069008a 0x774079813d0062 0x78c002801903be) (w 0xcb40008015000e 0x217a003c09b0006 0x7c05c801d00b2 0x26c3d4832d0a6e)) (q (w 0x223c05b888f1376 0x16944cd85a71002 0x467285a11a16 0x1c01080070036) (w 0x3c0bd84c0800f 0x4842c58bb304fe 0x15b42ad811301c2 0x2e7c1a28d32801f))) (q (q (w 0x156c1ad82530bba 0x15b4012853701f6 0x7427f87328027 0xcb466d8a8d023e) (w 0x23a460a4015860e 0x19cc29883b3017a 0x19843d1863b122e 0x33b400083e3002a)) (q (w 0x339411880270e1e 0x26c2d1899109ce 0xc003807f0b3a 0x4740144015865a) (w 0x6e5cf8cdb04a6 0xecc23882d1024d 0x1e8c48b86730a62 0x1d9403e801b0cc2)))) (q (q (q (w 0x41f18025002a 0x139c1188ced19ca 0x1fc04d85a31322 0x561968003000e) (w 0x337c069810b0ec9 0x121401685bb10be 0x90400e858b0182 0x541a6873309fe)) (q (w 0x16744c884e70136 0x1ef467682310b46 0x41f18ce500fe 0x1c0018025065a) (w 0x4940268d6e802b 0x1caa00dc7f90e42 0x4c0a686611082 0x162c0bd801d0036))) (q (q (w 0xd141b983491786 0x2a1469984e70822 0x94c1f0835b0bba 0x156c0078559021e) (w 0x15b4012832d0a6e 0x26c001c003000e 0x167403f400f802a 0xc00780070022)) (q (w 0xbc27a40038136 0x1e0402a8774800f 0x400b80030ece 0x14dc03c8b0e801f) (w 0x2c3a008c6ed0006 0x30ec0b240138006 0x51428e80ab0086 0x3ac0cf84af006e))))) (q (q (q (q (w 0x1b462985f10296 0x2144d889730292 0x12746ac8c530092 0x2e5408b8109068e) (w 0x1b400885370246 0x502008c6ed0026 0x24c083855301a2 0x31409e8799007e)) (q (w 0x4403e801300da 0x3a2008c09b0dda 0x140f180b10076 0x23ac00681a28027) (w 0xc0b5800503c6 0x4f4083400d8002 0x1bb4036800d0032 0x400881e302d6))) (q (q (w 0x324c0bb40118006 0x74c4738c96802b 0x6e1da89908033 0x134a00ec0031639) (w 0x2cc1f0811d0116 0x17c258871f014a 0x127459487430012 0xd1c3ef89450fba)) (q (w 0x4b43f683b50056 0x1f4c00d80170ece 0x422a80110faa 0x26c29b801d0006) (w 0x33458c83388013 0x2ee403780530146 0x44031860d002a 0x10c404e895a802b)))) (q (q (q (w 0x1c2358aa9020a 0x4cc27b848502ae 0x1e0318011002a 0x18cc35985310f79) (w 0x5400c8c24802b 0xc84120834708e2 0x21467684e70266 0x4400080dd000e)) (q (w 0x24007814b08aa 0x1d42f980be802b 0x162c06084850b76 0x18c0038077002a) (w 0x406e80090296 0x5622a800f0022 0x6600480630541 0x640a580071321))) (q (q (w 0x4422a801500fa 0x281462140078012 0x3dc09c80a71476 0x1b45ca80eb0022) (w 0x119c00080170f02 0xd1400380090112 0x18c01f80c30d0a 0x1c004806d0a6e)) (q (w 0x27a00ac001002e 0x5200cc0af0b72 0x2bbc00c803f00fa 0x4429b80cf172a) (w 0x56004800700da 0x5400dc53713c5 0x24003806d0022 0x1c009800e800f)))))) (q (q (q (q (w 0x64058800c8013 0x1b429b80cf15de 0x140f180110012 0x16001800702d6) (w 0x1c00080130129 0x24036801a8013 0x1c0b58011000a 0x1e67280058006)) (q (w 0x400b8c2d0009 0x19ec4998b228013 0x1f9c2d08004801b 0x360c002400f8006) (w 0x2e00580048023 0x3f42dc83451475 0x13941f280330b6a 0x4e1f98151165a))) (q (q (w 0x1ccc259807307d5 0x784107870f023a 0x2a435b8d31034e 0x11fc0068728802b) (w 0x1ccc259847106ae 0x69450f84830e1e 0x14643ac8015046e 0xd1c02c849d0a3a)) (q (w 0x152c00284550026 0x2dc0048b090a6e 0x1c007800b0022 0x168442f87a910ee) (w 0x266c0028cff000a 0x1f42002c09b000a 0x78c0ff80e5027e 0x323c35b82368017)))) (q (q (q (w 0x5ac0f189e50016 0xc0008009000a 0xad41978608800b 0xd2419c858d0522) (w 0x15b44f18a7f1632 0x26442238537000e 0x14007801108aa 0xff2003c84b000b)) (q (w 0x53c0a88b0700da 0x144be4009800a 0x8c2005c001002e 0x524041400d800a) (w 0x1c2b680030002 0x3e00680051a16 0x6041c2400b8016 0x140018aa48023))) (q (w 0x51c0088be88007 0x2406a809909be 0x295c2b0811902a2 0x4001806d0a6e) (w 0x1c006800b000a 0x40028d0a8003 0x1e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h95 h97 h112 h125 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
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
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4060 u93 93) u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z792,Z1799,(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R Z296 u66 66),Z4150,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z999 82),Z2031,Z3635⟩,⟨Z459,Z1231,Z2265,Z3904⟩,⟨Z610,Z1444,Z2699,Z3979⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4079,(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,(R u98 Z1841 98),Z3412⟩,⟨Z334,Z1076,Z2094,Z3722⟩,⟨Z519,(R u82 Z1323 82),Z2344,(R Z3924 u93 93)⟩,⟨Z637,(R u126 Z1541 126),(R u63 (R u55 Z2821 55) 63),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z176,(R Z4111 u121 121),Z176,Z176⟩,(R u82 Z902 82),(R u98 Z1932 98),Z3488⟩,⟨Z382,Z1156,(R u98 Z2157 98),Z3784⟩,⟨Z545,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3943⟩,⟨Z718,(R (R Z1656 u95 95) u128 128),(R (R Z2909 u119 119) u128 128),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4129 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,Z961,(R u55 Z1977 55),Z3578⟩,⟨(R u1 Z414 1),Z1210,(R Z2220 u123 123),Z3860⟩,⟨Z584,Z1424,(R (R Z2646 u119 119) u123 123),Z3961⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,(R Z3015 u121 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4065,(R u65 Z28 65),(R u65 Z28 65)⟩,Z796,(R u34 Z1812 34),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z305,Z4156,Z305,Z305⟩,(R u82 Z1009 82),Z2043,Z3642⟩,⟨Z488,Z1251,(R Z2275 u112 112),(R Z3909 u112 112)⟩,⟨Z614,(R (R Z1469 u31 31) u61 61),Z2719,Z3984⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z829 u112 112),Z1866,Z3432⟩,⟨Z341,(R u82 Z1107 82),Z2117,Z3735⟩,⟨Z525,(R u82 Z1334 82),(R (R Z2456 u47 47) u64 64),Z3929⟩,⟨(R (R Z667 u93 93) u109 109),(R Z1547 u93 93),(R u55 Z2829 55),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4116,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),(R u98 Z1942 98),Z3495⟩,⟨Z388,(R (R Z1177 u95 95) u119 119),Z2166,Z3823⟩,⟨Z551,Z1398,(R u98 (R u82 Z2587 82) 98),Z3947⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),Z2932,Z4028⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4135 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z966,(R (R Z2005 u111 111) u119 119),Z3593⟩,⟨(R u1 Z424 1),Z1214,Z2228,Z3866⟩,⟨Z591,Z1428,Z2667,(R Z3965 u93 93)⟩,⟨Z780,Z1777,(R (R Z3093 u59 59) u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4070 u112 112),Z88,Z88⟩,Z805,(R u98 Z1827 98),Z3325⟩,⟨⟨Z315,(R Z4162 u121 121),Z315,Z315⟩,Z1021,Z2056,Z3661⟩,⟨Z497,(R (R Z1286 u93 93) u121 121),(R (R Z2299 u47 47) u61 61),Z3914⟩,⟨Z618,Z1500,(R u126 Z2799 126),Z3988⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4103,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z840 1) 18),Z1882,Z3458⟩,⟨Z345,(R u82 Z1114 82),(R u34 Z2132 34),Z3756⟩,⟨Z531,(R (R Z1363 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3934⟩,⟨Z694,(R (R Z1630 u31 31) u64 64),(R u55 Z2869 55),Z4013⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3521⟩,⟨Z399,Z1182,(R (R Z2195 u47 47) u59 59),Z3837⟩,⟨Z557,Z1403,(R u55 Z2607 55),(R Z3952 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2965,Z4032⟩⟩,⟨⟨⟨Z275,(R Z4139 u112 112),Z275,Z275⟩,(R u18 Z972 18),Z2011,Z3613⟩,⟨(R u65 Z441 65),Z1218,Z2240,Z3895⟩,⟨Z595,Z1433,Z2680,Z3970⟩,⟨Z784,Z1781,Z3112,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4074 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z811,(R u98 Z1837 98),Z3337⟩,⟨Z330,Z1046,Z2067,Z3691⟩,⟨(R Z509 u66 66),(R u18 Z1299 18),Z2330,Z3919⟩,⟨Z630,(R Z1526 u62 62),(R u63 (R u55 Z2814 55) 63),Z3995⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z3464⟩,⟨Z352,Z1129,(R u98 Z2148 98),Z3763⟩,⟨Z541,Z1375,(R (R Z2538 u97 97) u121 121),Z3938⟩,⟨Z705,Z1644,Z2904,Z4019⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4125 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z948,(R u55 Z1964 55),Z3560⟩,⟨Z404,Z1197,Z2211,Z3848⟩,⟨Z562,Z1412,(R (R Z2641 u119 119) u123 123),(R Z3956 u117 117)⟩,⟨(R Z772 u111 111),(R u98 Z1739 98),(R Z2991 u62 62),Z4038⟩⟩,⟨⟨⟨Z287,(R Z4144 u117 117),Z287,Z287⟩,(R u18 Z985 18),Z2021,Z3619⟩,⟨(R u65 Z449 65),Z1225,Z2253,Z3900⟩,⟨Z600,Z1439,Z2691,Z3975⟩,⟨Z788,Z1792,(R (R Z3120 u123 123) u128 128),(R (R Z4056 u93 93) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4061 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,Z793,(R u34 Z1800 34),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R Z298 u66 66),(R Z4153 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1000 82),Z2034,Z3637⟩,⟨(R Z483 u2 2),Z1234,Z2269,Z3906⟩,⟨Z611,Z1445,(R u55 Z2712 55),Z3981⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4081,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z825 u112 112),Z1850,Z3417⟩,⟨Z335,(R u18 Z1081 18),(R (R Z2112 u97 97) u109 109),Z3724⟩,⟨Z521,(R u82 Z1325 82),(R u126 Z2374 126),Z3925⟩,⟨Z638,(R u126 Z1542 126),(R u63 (R u55 Z2823 55) 63),Z4004⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,(R u82 Z903 82),(R u98 Z1936 98),Z3489⟩,⟨Z383,Z1158,(R u98 Z2158 98),Z3794⟩,⟨Z547,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3944⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R (R Z2910 u119 119) u128 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4130 u109 109) u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,Z962,(R Z1980 u47 47),Z3579⟩,⟨(R u1 Z415 1),Z1211,(R (R Z2221 u111 111) u123 123),Z3861⟩,⟨Z587,Z1425,Z2647,Z3962⟩,⟨Z777,Z1754,Z3071,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4067,(R u65 Z29 65),(R u65 Z29 65)⟩,Z797,(R u34 Z1815 34),Z3317⟩,⟨⟨Z308,(R Z4158 u117 117),Z308,Z308⟩,(R u82 Z1010 82),Z2044,Z3644⟩,⟨Z489,Z1260,Z2281,Z3911⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),(R u126 Z2793 126),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4093 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z833 1) 18),Z1867,Z3437⟩,⟨Z342,(R u82 Z1108 82),(R u34 Z2119 34),Z3737⟩,⟨Z528,Z1337,(R Z2457 u47 47),(R Z3930 u109 109)⟩,⟨(R (R Z668 u93 93) u109 109),Z1606,Z2859,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z194,Z4117,Z194,Z194⟩,(R u82 Z910 82),(R u98 Z1943 98),Z3496⟩,⟨Z391,(R (R Z1179 u95 95) u119 119),Z2170,Z3830⟩,⟨Z554,Z1399,Z2594,Z3949⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4136 u112 112) u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z967,(R (R Z2008 u111 111) u119 119),Z3595⟩,⟨(R u65 Z434 65),Z1215,Z2229,Z3868⟩,⟨Z592,Z1429,Z2670,Z3966⟩,⟨Z781,Z1778,(R (R Z3094 u59 59) u64 64),(R Z4047 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4071,(R u1 Z89 1),(R u1 Z89 1)⟩,Z806,(R u98 Z1828 98),Z3327⟩,⟨⟨Z323,Z4163,Z323,Z323⟩,Z1023,(R Z2059 u112 112),Z3670⟩,⟨Z498,(R (R Z1287 u93 93) u121 121),(R (R Z2300 u47 47) u61 61),(R Z3915 u121 121)⟩,⟨Z621,Z1501,(R Z2802 u117 117),Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1901 u97 97) u117 117),Z3460⟩,⟨Z346,(R u82 Z1115 82),(R u34 Z2135 34),Z3758⟩,⟨Z532,(R (R Z1364 u31 31) u59 59),Z2488,(R Z3935 u117 117)⟩,⟨Z695,(R (R Z1631 u31 31) u64 64),Z2897,Z4014⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4121 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z917,Z1955,Z3524⟩,⟨Z400,Z1190,(R (R Z2196 u47 47) u59 59),Z3840⟩,⟨Z558,Z1404,(R Z2618 u59 59),Z3953⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),Z2968,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z276,Z4141,Z276,Z276⟩,(R u18 Z974 18),Z2016,Z3614⟩,⟨(R u65 Z443 65),Z1222,Z2242,Z3896⟩,⟨Z597,Z1436,Z2681,(R Z3971 u109 109)⟩,⟨Z785,Z1789,Z3117,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,Z814,(R u98 Z1838 98),Z3339⟩,⟨Z331,Z1052,Z2070,Z3716⟩,⟨(R Z510 u66 66),(R u18 Z1302 18),Z2331,Z3921⟩,⟨Z632,Z1538,(R u63 (R u55 Z2815 55) 63),Z3996⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4108,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z890 18),(R u34 Z1910 34),Z3465⟩,⟨Z353,(R u55 Z1133 55),(R u98 Z2151 98),Z3764⟩,⟨Z542,(R Z1388 u95 95),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3940⟩,⟨Z706,(R Z1653 u95 95),(R (R Z2906 u119 119) u128 128),Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4126 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z950,(R u55 Z1968 55),Z3572⟩,⟨Z405,Z1199,(R (R Z2217 u111 111) u123 123),Z3849⟩,⟨Z564,Z1413,(R (R Z2642 u119 119) u123 123),Z3957⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),(R u126 Z3003 126),Z4039⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,(R u18 Z986 18),Z2026,Z3620⟩,⟨(R u65 Z450 65),Z1226,Z2257,Z3901⟩,⟨Z601,Z1441,Z2692,(R Z3976 u117 117)⟩,⟨Z789,(R Z1794 u97 97),(R (R Z3122 u123 123) u128 128),(R Z4057 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4062 u93 93) u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,(R u34 Z1802 34),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z300,Z4154,Z300,Z300⟩,(R u82 Z1007 82),Z2040,Z3639⟩,⟨(R Z484 u2 2),Z1235,(R Z2270 u112 112),Z3907⟩,⟨Z612,Z1446,(R u55 Z2713 55),Z3982⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4083 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z827 u112 112),Z1852,Z3418⟩,⟨Z336,(R u18 Z1088 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3730⟩,⟨Z522,(R u82 Z1328 82),(R u126 Z2375 126),Z3926⟩,⟨Z645,(R u126 Z1545 126),(R u63 (R u55 Z2824 55) 63),Z4005⟩⟩,⟨⟨⟨Z185,(R Z4114 u109 109),Z185,Z185⟩,(R u82 Z906 82),(R u98 Z1937 98),Z3491⟩,⟨Z385,Z1161,(R u98 Z2161 98),Z3799⟩,⟨Z548,Z1394,(R u98 (R u82 Z2583 82) 98),(R Z3945 u93 93)⟩,⟨Z720,(R Z1658 u128 128),(R Z2911 u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4131 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,Z963,Z1985,Z3589⟩,⟨(R u1 Z417 1),Z1212,(R (R Z2222 u111 111) u123 123),Z3863⟩,⟨Z588,Z1426,Z2655,Z3963⟩,⟨Z778,Z1763,Z3087,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1824,Z3318⟩,⟨⟨Z309,(R (R Z4159 u117 117) u121 121),Z309,Z309⟩,(R u82 Z1011 82),Z2047,Z3651⟩,⟨Z491,Z1264,Z2285,Z3912⟩,⟨Z616,(R (R Z1471 u31 31) u61 61),(R u126 Z2794 126),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z836 1) 18),Z1872,Z3439⟩,⟨Z343,(R u82 Z1109 82),(R u34 Z2122 34),Z3739⟩,⟨Z529,Z1341,(R (R Z2458 u47 47) u64 64),(R Z3931 u112 112)⟩,⟨(R (R Z669 u93 93) u109 109),(R Z1627 u31 31),(R u55 Z2865 55),Z4010⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z912 82),(R u98 Z1944 98),Z3498⟩,⟨Z395,(R (R Z1180 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3833⟩,⟨Z555,Z1400,(R u55 Z2601 55),Z3950⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z4030⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4137 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z969,(R (R Z2009 u111 111) u119 119),Z3596⟩,⟨(R u65 Z437 65),Z1216,Z2230,Z3875⟩,⟨Z593,Z1430,Z2678,Z3967⟩,⟨Z782,Z1779,(R (R Z3096 u59 59) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,(R u98 Z1829 98),Z3328⟩,⟨⟨Z328,(R Z4165 u121 121),Z328,Z328⟩,Z1032,(R Z2063 u112 112),Z3684⟩,⟨Z501,Z1288,(R (R Z2302 u47 47) u61 61),Z3916⟩,⟨Z622,Z1502,(R u63 (R u55 Z2808 55) 63),Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4105 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3462⟩,⟨Z347,(R u82 Z1120 82),(R u34 Z2137 34),Z3760⟩,⟨Z533,(R (R Z1366 u31 31) u59 59),Z2499,Z3936⟩,⟨Z703,(R Z1632 u64 64),Z2898,Z4017⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z926,Z1958,Z3525⟩,⟨Z401,Z1191,Z2200,Z3841⟩,⟨Z559,Z1406,Z2624,Z3954⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1736 98),Z2969,Z4035⟩⟩,⟨⟨⟨Z281,Z4142,Z281,Z281⟩,(R u18 Z981 18),Z2019,Z3616⟩,⟨(R u65 Z446 65),Z1223,Z2247,Z3897⟩,⟨Z598,Z1437,Z2682,(R Z3972 u112 112)⟩,⟨Z786,Z1790,(R (R Z3118 u123 123) u128 128),(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4076 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,Z815,(R u98 Z1839 98),Z3352⟩,⟨Z332,(R (R Z1071 u93 93) u117 117),Z2076,Z3718⟩,⟨Z512,(R u82 Z1316 82),Z2333,Z3922⟩,⟨Z633,(R u126 Z1539 126),(R u63 (R u55 Z2817 55) 63),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z172,(R Z4109 u117 117),Z172,Z172⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1912 34),Z3467⟩,⟨Z363,Z1135,(R u98 Z2152 98),Z3765⟩,⟨Z543,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3941⟩,⟨Z714,(R (R Z1654 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z4022⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4127 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,Z952,(R u55 Z1970 55),Z3574⟩,⟨Z406,Z1200,(R Z2218 u111 111),Z3854⟩,⟨Z565,Z1421,(R Z2643 u119 119),(R Z3958 u121 121)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1742 98),(R u126 Z3004 126),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z293,(R Z4148 u121 121),Z293,Z293⟩,(R u82 Z997 82),Z2028,Z3632⟩,⟨(R u65 Z452 65),Z1227,Z2258,(R Z3902 u93 93)⟩,⟨Z605,Z1442,Z2696,Z3977⟩,⟨Z790,(R Z1795 u97 97),(R u126 (R u125 Z3208 125) 126),(R Z4058 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4063 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z795,(R u34 Z1811 34),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z302,(R Z4155 u121 121),Z302,Z302⟩,(R u82 Z1008 82),Z2041,Z3641⟩,⟨Z486,Z1248,(R Z2271 u112 112),(R Z3908 u109 109)⟩,⟨Z613,Z1452,(R u55 Z2716 55),Z3983⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4085 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z828 u112 112),Z1854,Z3422⟩,⟨Z340,(R u82 Z1103 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3733⟩,⟨Z524,(R u82 Z1329 82),(R (R Z2377 u109 109) u112 112),Z3928⟩,⟨Z646,(R u126 Z1546 126),(R u63 (R u55 Z2826 55) 63),Z4006⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4115 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z907 82),(R u98 Z1938 98),Z3493⟩,⟨Z387,Z1167,(R u98 Z2163 98),Z3818⟩,⟨Z550,Z1395,(R u98 (R u82 Z2586 82) 98),Z3946⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),Z2922,Z4027⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z964,Z1991,Z3591⟩,⟨(R u1 Z423 1),Z1213,Z2223,Z3864⟩,⟨Z590,Z1427,Z2656,Z3964⟩,⟨Z779,Z1769,(R (R Z3092 u59 59) u64 64),(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4069 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z804,(R u98 Z1826 98),Z3321⟩,⟨⟨Z314,(R Z4160 u117 117),Z314,Z314⟩,(R u82 Z1012 82),Z2053,Z3654⟩,⟨Z492,(R (R Z1283 u93 93) u121 121),(R (R Z2297 u47 47) u61 61),(R Z3913 u117 117)⟩,⟨Z617,(R (R Z1473 u31 31) u61 61),Z2795,Z3987⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z838 1) 18),Z1875,Z3456⟩,⟨Z344,(R u82 Z1113 82),(R u34 Z2125 34),Z3741⟩,⟨Z530,(R Z1362 u31 31),(R (R Z2459 u47 47) u64 64),Z3933⟩,⟨(R (R Z670 u93 93) u109 109),(R (R Z1629 u31 31) u64 64),(R u55 Z2866 55),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4119 u117 117),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z914 82),(R u98 Z1948 98),Z3505⟩,⟨Z397,(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3835⟩,⟨Z556,Z1401,(R u55 Z2606 55),(R Z3951 u109 109)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1719 34),(R (R Z2938 u59 59) u61 61),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4138 u112 112) u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z3601⟩,⟨(R u65 Z440 65),Z1217,Z2233,Z3881⟩,⟨Z594,Z1432,Z2679,Z3969⟩,⟨Z783,Z1780,Z3111,(R Z4050 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,Z809,(R u98 Z1836 98),Z3333⟩,⟨Z329,Z1043,Z2064,Z3690⟩,⟨Z504,(R u18 Z1297 18),Z2329,Z3918⟩,⟨Z628,Z1503,(R u63 (R u55 Z2811 55) 63),Z3994⟩⟩,⟨⟨⟨Z146,Z4106,Z146,Z146⟩,(R u82 (R u65 Z864 65) 82),Z1905,Z3463⟩,⟨Z349,Z1126,(R u98 Z2145 98),Z3762⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),Z2511,(R Z3937 u121 121)⟩,⟨Z704,Z1643,Z2901,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4124 u109 109) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z940,(R u55 Z1961 55),Z3553⟩,⟨Z403,Z1196,Z2205,Z3842⟩,⟨Z560,Z1407,Z2630,Z3955⟩,⟨(R Z771 u95 95),(R u98 Z1737 98),(R Z2990 u62 62),Z4036⟩⟩,⟨⟨⟨Z282,(R Z4143 u117 117),Z282,Z282⟩,(R u18 Z983 18),Z2020,Z3618⟩,⟨(R u65 Z447 65),Z1224,Z2252,Z3899⟩,⟨Z599,Z1438,Z2690,Z3974⟩,⟨Z787,Z1791,(R (R Z3119 u123 123) u128 128),(R (R Z4055 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,(R u98 Z1840 98),Z3385⟩,⟨Z333,(R (R Z1074 u93 93) u117 117),Z2083,Z3719⟩,⟨Z518,(R u82 Z1319 82),Z2342,Z3923⟩,⟨Z634,Z1540,(R u63 (R u55 Z2820 55) 63),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z175,Z4110,Z175,Z175⟩,(R u82 Z901 82),(R u34 Z1916 34),Z3471⟩,⟨Z372,(R u55 Z1136 55),(R u98 Z2154 98),Z3774⟩,⟨Z544,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3942⟩,⟨Z715,(R (R Z1655 u95 95) u128 128),(R Z2908 u119 119),Z4023⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4128 u109 109) u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z960,(R u55 Z1974 55),Z3575⟩,⟨(R u1 Z411 1),Z1202,(R (R Z2219 u111 111) u123 123),Z3858⟩,⟨Z581,Z1423,(R (R Z2645 u119 119) u123 123),Z3959⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z3010 126),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4149,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z998 82),Z2029,Z3633⟩,⟨Z455,Z1228,Z2259,Z3903⟩,⟨Z606,Z1443,Z2697,(R Z3978 u121 121)⟩,⟨Z791,(R Z1796 u97 97),(R u126 (R u125 Z3209 125) 126),(R Z4059 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
