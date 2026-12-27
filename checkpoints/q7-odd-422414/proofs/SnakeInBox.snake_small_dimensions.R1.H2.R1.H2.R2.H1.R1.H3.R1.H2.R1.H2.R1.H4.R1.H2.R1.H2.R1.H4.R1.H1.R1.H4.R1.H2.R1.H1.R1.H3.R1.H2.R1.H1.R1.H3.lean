import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 119861129461846) (lf 548875) (lf 548875)) (lf 92484965266054652776169490) (lf 1761367) (lf 3506487)) (node (lf 11745222791) (lf 1116994424494424216) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 7969822190145161576584) (lf 56629748359175) (lf 58830516477995) (lf 119856968712216)) (node (lf 1417385) (lf 1695823) (lf 1121530463204868280) (lf 15436464230))) (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 3825639445) (lf 118761685926038) (lf 3227973)) (node (lf 5570256915) (lf 1548349) (lf 53332555800609) (lf 3342709)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 893009) (lf 117658213859356)) (node (lf 127005875364007) (lf 53331750412361) (lf 1711436585663037532) (lf 133053121708086))) (node (node (node (lf 2885804043) (lf 16912449637) (lf 2885804043) (lf 2885804043)) (lf 31339772698647) (lf 103972048137830297449857048) (lf 3342675)) (node (lf 954862087519273109) (lf 516151) (lf 1876069) (lf 3473791)) (node (lf 10805797007) (lf 14564270217) (lf 68727597867123) (lf 1335363)) (node (lf 102816082665643) (lf 63227757748243) (lf 3449251) (lf 13825065027))) (node (node (lf 95118293049483) (lf 3825655833) (lf 12765570287405265141786) (lf 3318163)) (node (lf 14429642899) (lf 1859779) (lf 127558852821190) (lf 1876112)) (node (lf 10805780625) (lf 120410416439435) (lf 9298276040562678857908) (lf 16241279011)) (node (lf 1062952877763674252) (lf 5973385299) (lf 3195173) (lf 16241279043)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 133602945179827) (lf 52232775720983) (lf 3391803)) (node (lf 7600842263877932630150) (lf 11584834534455804051498) (lf 139103053717661) (lf 3285391)) (node (lf 50031738724379) (lf 56630687883271) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 1876141) (lf 12322848423588720623630) (lf 2072795) (lf 16912859260))) (node (node (node (lf 10134610055) (lf 15704342624) (lf 10134610055) (lf 10134610055)) (lf 12685058227) (lf 1777753) (lf 3162439)) (node (lf 12013707411) (lf 68723570860085) (lf 12986944728738600452128) (lf 3424633)) (node (lf 14698111115) (lf 5973286983) (lf 64329148555347) (lf 126454307012636)) (node (lf 8486285992611741450374) (lf 6510223433) (lf 1139544861982818492) (lf 13087752250))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 11437260579666835849238) (lf 119311441666201) (lf 3473751)) (node (lf 47832447000599) (lf 4094107681) (lf 958565) (lf 10470162460)) (node (lf 87971266216078) (lf 58829979623499) (lf 68727597867093) (lf 14362001443)) (node (lf 102816082649227) (lf 120410953392339) (lf 3383707) (lf 14630469699))) (node (node (lf 148435076464646) (lf 8120639541) (lf 990912328639266970) (lf 3490145)) (node (lf 14429905047) (lf 1679555) (lf 1908841) (lf 16644178040)) (node (lf 319523) (lf 8634058124478159274122) (lf 66527500640313) (lf 16912449571)) (node (lf 96218677297294) (lf 7852466261) (lf 3326245) (lf 16912449603)))) (node (node (node (node (lf 1597579) (lf 138552827412566) (lf 1597579) (lf 1597579)) (lf 133602945163411) (lf 12617996333166656897094) (lf 3375425)) (node (lf 936828446616682632) (lf 103916399648923) (lf 1135028616360984732) (lf 3457393)) (node (lf 10404368996933625331722) (lf 118211393167559) (lf 8389501035) (lf 138548666662936)) (node (lf 56628540137479) (lf 114363102478534) (lf 1990843) (lf 113261912113206))) (node (node (node (lf 13355901063) (lf 15435874405) (lf 13355901063) (lf 13355901063)) (lf 12416622741) (lf 53332287348761) (lf 3342667)) (node (lf 14161207443) (lf 68723570810909) (lf 63229100089443) (lf 3375485)) (node (lf 33537319477275) (lf 7047159881) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 15637749927) (lf 114912656949392) (lf 3187075) (lf 12483035194))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 100617327796375) (lf 977398781112287384) (lf 3211609)) (node (lf 100615582834835) (lf 1597507) (lf 2007269) (lf 12214992950)) (node (lf 10335993998) (lf 58829979607051) (lf 112434676557187076642734132) (lf 786467)) (node (lf 8633913991695816810658) (lf 120410953375891) (lf 3522841) (lf 827459))) (node (node (lf 9731956871) (lf 136901614297269) (lf 68725987057755) (lf 3342691)) (node (lf 48929945346069) (lf 1876169) (lf 8121032777) (lf 10939990040)) (node (lf 1368227) (lf 7315497035) (lf 1693419987324829752) (lf 1425475)) (node (lf 1466419) (lf 14832804051) (lf 3162411) (lf 13825212494)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 3825639475) (lf 119311441748119) (lf 3522881)) (node (lf 1812127763) (lf 12550824107) (lf 6376087639) (lf 3424627)) (node (lf 14698127515) (lf 118211393151111) (lf 13429788191944845590604) (lf 102265050841116)) (node (lf 127005338443943) (lf 113813011087502) (lf 1135040162709586106) (lf 12214640694))) (node (node (node (lf 900812294115631238) (lf 16241279077) (lf 900812294115631238) (lf 900812294115631238)) (lf 9002857885867424759956) (lf 66526963769417) (lf 3457359)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 133606435250403) (lf 3359103)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 16309313715) (lf 12215148598)) (node (lf 1400875) (lf 63228026200147) (lf 3293443) (lf 128655343566906))) (node (node (lf 13624369291) (lf 101167352037526) (lf 50033349713947) (lf 3473755)) (node (lf 14429659287) (lf 811075) (lf 1612345848116297766) (lf 13825605710)) (node (lf 6509830173) (lf 120410416455883) (lf 139104933028021) (lf 15435874339)) (node (lf 12684992683) (lf 8929188018558074372242) (lf 3326235) (lf 15435874371))) (node (node (lf 113811198713999) (lf 136901614280857) (lf 53332555767837) (lf 3457383)) (node (lf 119309428072601) (lf 1630279) (lf 1049465172316979368) (lf 10201096216)) (node (lf 160535408967714) (lf 14027432139) (lf 136904835801273) (lf 14631157850)) (node (lf 32439284424723) (lf 16443449557) (lf 3359031) (lf 128656685744206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362083414) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 92487031301390908245950482) (lf 52232775721043) (lf 3522871)) (node (lf 13892706439) (lf 1531963) (lf 121510733455517) (lf 3457387)) (node (lf 1269787) (lf 56630687948871) (lf 1630362445917470794) (lf 10201333784)) (node (lf 1482921) (lf 44535523139655) (lf 136904768684216) (lf 15704899690))) (node (node (node (lf 4764917767) (lf 827488) (lf 4764917767) (lf 4764917767)) (lf 7852204085) (lf 972895731106496662) (lf 3260741)) (node (lf 5570453523) (lf 4094124085) (lf 53332287299617) (lf 3252619)) (node (lf 12550627475) (lf 8486466154191170060422) (lf 860241) (lf 119857237147676)) (node (lf 127005338427527) (lf 5436465225) (lf 1711436585663037500) (lf 136351656640566))) (node (node (node (lf 5033287691) (lf 16913309820) (lf 5033287691) (lf 5033287691)) (lf 30239992635415) (lf 136903762043093) (lf 3359063)) (node (lf 1237015) (lf 4228341815) (lf 827491) (lf 3506559)) (node (lf 10805764239) (lf 15638012041) (lf 66528306159701) (lf 1597603)) (node (lf 96218878664843) (lf 63228026183699) (lf 3482023) (lf 13826023502))) (node (node (lf 95118293082253) (lf 8120639543) (lf 14832853195) (lf 3375457)) (node (lf 118209782145171) (lf 630857) (lf 127558852821158) (lf 15436218470)) (node (lf 88521223381137) (lf 129206509461643) (lf 2039929) (lf 16241680498)) (node (lf 96218744414351) (lf 6241820755) (lf 3227941) (lf 16241942642)))) (node (node (node (node (lf 1597575) (lf 128657222615126) (lf 1597575) (lf 1597575)) (lf 102816485367955) (lf 48934106488855) (lf 3440955)) (node (lf 88520417992845) (lf 11584834534455804051482) (lf 139103053652125) (lf 3375473)) (node (lf 50031738707987) (lf 98530627489893313900199942) (lf 15772442795) (lf 128653061865496)) (node (lf 1876149) (lf 12322848423588720590862) (lf 2072763) (lf 102266795671606))) (node (node (node (lf 11208351879) (lf 16241279072) (lf 11208351879) (lf 11208351879)) (lf 12148170901) (lf 53332287348821) (lf 3211591)) (node (lf 14161191059) (lf 68723570860061) (lf 12986944728738332016672) (lf 3449251)) (node (lf 14698373275) (lf 7047028807) (lf 64329148555315) (lf 128653330300956)) (node (lf 8486322021408760414342) (lf 114912858316945) (lf 778303) (lf 113262180548666))) (node (node (node (lf 9597722763) (lf 138553901154406) (lf 9597722763) (lf 9597722763)) (lf 11437260579116744491030) (lf 136903762043033) (lf 3490135)) (node (lf 47832446984211) (lf 499745) (lf 1876195) (lf 1179683)) (node (lf 10738679958) (lf 58829979639883) (lf 68727597867061) (lf 14362632278)) (node (lf 129205167055019) (lf 118211795902611) (lf 3211535) (lf 14631329882))) (node (node (lf 9731956875) (lf 8120639513) (lf 1810525) (lf 3514795)) (node (lf 118209782145159) (lf 1745091) (lf 8121032807) (lf 16912613500)) (node (lf 352291) (lf 1679437) (lf 1693419988130267224) (lf 16912769148)) (node (lf 11745443982) (lf 5973385237) (lf 3162407) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 14630518874) (lf 1335443) (lf 1335443)) (lf 8929043885775664726162) (lf 12617996333166656897046) (lf 3408193)) (node (lf 936836693155233932) (lf 12685107371) (lf 6510338139) (lf 3482023)) (node (lf 10537361555) (lf 127007486189767) (lf 7315742797) (lf 10940022812)) (node (lf 1324087979878400006) (lf 936862535504150670) (lf 1925339) (lf 117659958689846))) (node (node (node (lf 13356032135) (lf 15436914790) (lf 13356032135) (lf 13356032135)) (lf 16443187381) (lf 66526426882073) (lf 3359055)) (node (lf 12013756563) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 14027399367) (lf 1666395641519685682) (lf 1425443)) (node (lf 12416524425) (lf 1728595) (lf 3195139) (lf 12483076154))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 828762948696850582) (lf 1117012018828214424) (lf 3359067)) (node (lf 118207768879251) (lf 581699) (lf 1892455) (lf 12483428410)) (node (lf 1318945) (lf 99739700883462732043010058) (lf 136905641320661) (lf 1335392)) (node (lf 8633859947400709554314) (lf 133605092909203) (lf 3244315) (lf 1876035))) (node (node (lf 113809185431687) (lf 101717107875993) (lf 53332555816989) (lf 3359079)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 13282196222757368004680) (lf 11678187544)) (node (lf 1400995) (lf 6241787981) (lf 136905641238745) (lf 1597614)) (node (lf 32439284441139) (lf 16443416787) (lf 3244331) (lf 13825253454)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 4094074931) (lf 119311441649815) (lf 3547567)) (node (lf 3422740499) (lf 12550824091) (lf 6376087631) (lf 3506547)) (node (lf 102814874558611) (lf 127007486173319) (lf 1135037413930598604) (lf 10469531676)) (node (lf 100616656707719) (lf 1712209) (lf 2072701) (lf 15369420854))) (node (node (node (lf 900812294652502150) (lf 16242221170) (lf 900812294652502150) (lf 900812294652502150)) (lf 1499191) (lf 53332287234073) (lf 3490127)) (node (lf 29139004497941) (lf 139100905906333) (lf 8634112179769926238370) (lf 3383707)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 16309182643) (lf 12482723875)) (node (lf 58827831861259) (lf 63227623530515) (lf 3326211) (lf 133053390143546))) (node (node (lf 13624500363) (lf 100617260679318) (lf 12765570287955625001034) (lf 3490139)) (node (lf 100615582834823) (lf 1630403) (lf 1612345848116068390) (lf 14362476630)) (node (lf 6509830169) (lf 129206509478091) (lf 136905641074869) (lf 15436374118)) (node (lf 11611234445) (lf 8929206032956583854226) (lf 3490077) (lf 15436636262))) (node (node (lf 11745222795) (lf 833265998702641304) (lf 68725987057741) (lf 3506535)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 1117020815994978472) (lf 13087473688)) (node (lf 1384611) (lf 13758980237) (lf 136905574121688) (lf 1425504)) (node (lf 63225878470707) (lf 14564368533) (lf 3408183) (lf 133054732320846))))) (node (node (node (node (node (lf 1138823) (lf 14362124374) (lf 1138823) (lf 1138823)) (lf 102816619602099) (lf 48934106587207) (lf 3277113)) (node (lf 113811198697607) (lf 33539064487979) (lf 121510733389981) (lf 3506539)) (node (lf 50029725442067) (lf 47834057990151) (lf 1630362445917470762) (lf 10201374744)) (node (lf 1876137) (lf 44535523139599) (lf 2072819) (lf 16241770610))) (node (node (node (lf 4765048839) (lf 1876064) (lf 4765048839) (lf 4765048839)) (lf 7852236853) (lf 118761685827734) (lf 3293509)) (node (lf 10134659219) (lf 4094124061) (lf 12986944728738600517712) (lf 3375481)) (node (lf 14698111123) (lf 1646665) (lf 202317388120144) (lf 10469769244)) (node (lf 127005875298439) (lf 6510223439) (lf 1711436585662906428) (lf 138550679928886))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 11437260579666835947558) (lf 119311441764505) (lf 3408215)) (node (lf 47830433718291) (lf 4228358201) (lf 860261) (lf 3539327)) (node (lf 10403111055) (lf 1663051) (lf 66528306159669) (lf 13825064995)) (node (lf 129204361732267) (lf 102157552558725185994768402) (lf 3514795) (lf 14362001475))) (node (node (lf 112711552868493) (lf 66524279136281) (lf 120410684874907) (lf 3408225)) (node (lf 12282159239) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 15704653930)) (node (lf 88521156264080) (lf 8634004080183119200394) (lf 66528306077785) (lf 16643981347)) (node (lf 96218677297294) (lf 7852433491) (lf 3260709) (lf 16643981379)))) (node (node (node (node (lf 1204363) (lf 133055269191766) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 52232641470487) (lf 3522875)) (node (lf 114909770817679) (lf 11584834534455803985946) (lf 1135028616763703452) (lf 3408241)) (node (lf 50031738707979) (lf 98531217785703672605851654) (lf 15772246187) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 12322848423038629232654) (lf 1990891) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 16643981408) (lf 13355835527) (lf 13355835527)) (lf 16443154611) (lf 53332287348809) (lf 3342663)) (node (lf 10403111059) (lf 8389107765) (lf 12986944727638820388896) (lf 3187075)) (node (lf 8043618171440365453450) (lf 5973352521) (lf 64329148424243) (lf 133051376877596)) (node (lf 12416524455) (lf 114912858284177) (lf 25636356158) (lf 117660227125306))) (node (node (node (lf 11476770955) (lf 133056611369066) (lf 11476770955) (lf 11476770955)) (lf 101717107957927) (lf 136903762026649) (lf 3539287)) (node (lf 47832446984199) (lf 466977) (lf 1908965) (lf 1335440)) (node (lf 10738679950) (lf 50033081278475) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 129204361715851) (lf 133605361361107) (lf 3244303) (lf 786499))) (node (node (lf 96216999387275) (lf 11511308765289750364184) (lf 53332555817045) (lf 3539297)) (node (lf 7896026202252887867526) (lf 1679561) (lf 7047274569) (lf 85772107743256)) (node (lf 417827) (lf 5436448843) (lf 1693419988130267192) (lf 12215238710)) (node (lf 11745411214) (lf 7852499029) (lf 3211559) (lf 117661569302606)))) (node (node (node (node (lf 1597587) (lf 14630559834) (lf 1597587) (lf 1597587)) (lf 8929061900174174208146) (lf 12617996333166656798742) (lf 3440961)) (node (lf 936836693155233928) (lf 12685107355) (lf 6510338135) (lf 3359091)) (node (lf 10537361547) (lf 127008023060679) (lf 68726792478797) (lf 11678220316)) (node (lf 1324114368157466630) (lf 114363102478478) (lf 1925307) (lf 119858981978166))) (node (node (node (lf 7305658333200028598407) (lf 15704342629) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685058197) (lf 66526963769429) (lf 3408207)) (node (lf 14161240211) (lf 103916399599773) (lf 106994141352965631956762658) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 14564270279) (lf 1666395090623021106) (lf 1425571)) (node (lf 15637881001) (lf 50033618231379) (lf 3227907) (lf 15369453626))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 101167352135846) (lf 1794139) (lf 3391835)) (node (lf 10268893319) (lf 614467) (lf 57731273482279) (lf 1179715)) (node (lf 2214830105) (lf 99740291179273090748661770) (lf 136905641320629) (lf 1876003)) (node (lf 8633913990596238000266) (lf 8929206034056162730178) (lf 3277083) (lf 1597541))) (node (node (lf 11745239183) (lf 136901614297257) (lf 68725718605853) (lf 3408231)) (node (lf 101715631349911) (lf 1876181) (lf 136904835915977) (lf 100065759117336)) (node (lf 1466531) (lf 5436448781) (lf 136905641238713) (lf 13825851470)) (node (lf 63225610018867) (lf 14295916693) (lf 3162419) (lf 15369617486)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 7852171315) (lf 118211661586583) (lf 3178821)) (node (lf 5570224147) (lf 12550758555) (lf 6376054863) (lf 3277173)) (node (lf 120407060603027) (lf 127008023044231) (lf 7315726417) (lf 13087506460)) (node (lf 127005875314855) (lf 53331750412365) (lf 68727329366109) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 16643981413) (lf 1138699) (lf 1138699)) (lf 34638441930803) (lf 66526963769369) (lf 3162451)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 8929260084949279064226) (lf 3408255)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 1099011914909499570) (lf 12483584058)) (node (lf 1342104577679573002) (lf 63228026216531) (lf 3350935) (lf 136351925076026))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 12765570287955625000986) (lf 3539291)) (node (lf 118209782161559) (lf 1663171) (lf 1612345298024710182) (lf 14630912090)) (node (lf 10805813401) (lf 113813212455051) (lf 9298276040563618513108) (lf 15704342563)) (node (lf 15906218155) (lf 8929206034056095482002) (lf 3522845) (lf 15704342595))) (node (node (lf 13892706443) (lf 1116994424628740248) (lf 53332555702301) (lf 3309929)) (node (lf 7969822190145161576596) (lf 56630151028807) (lf 1925227) (lf 113259898847256)) (node (lf 1417379) (lf 14832771277) (lf 136905574121656) (lf 1425509)) (node (lf 63225610002451) (lf 16443482325) (lf 3424567) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 15369683030) (lf 1204359) (lf 1204359)) (lf 100617462112403) (lf 48934106587159) (lf 3359035)) (node (lf 13892968591) (lf 32439015923739) (lf 139103053766813) (lf 3244397)) (node (lf 50029725442059) (lf 56630151012359) (lf 1630362445917274154) (lf 15369175064)) (node (lf 1482925) (lf 12322848423588720623686) (lf 2072811) (lf 16644423800))) (node (node (node (lf 13355786375) (lf 15435874400) (lf 13355786375) (lf 13355786375)) (lf 12416622771) (lf 118211594469526) (lf 3342661)) (node (lf 10403094675) (lf 8389107771) (lf 12986944728738600517664) (lf 3408249)) (node (lf 12550627467) (lf 5436416071) (lf 1990771) (lf 15369207836)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 1711436585126035516) (lf 12482797626))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 11437260579666835947542) (lf 136903762043081) (lf 3424599)) (node (lf 47830433718279) (lf 499769) (lf 893029) (lf 10201727000)) (node (lf 87971266216078) (lf 50033081294923) (lf 68727329415221) (lf 13825761358)) (node (lf 102815948431499) (lf 102158438002440724053245970) (lf 3547567) (lf 14362894422))) (node (node (lf 1171471) (lf 3825639449) (lf 14698504347) (lf 3440993)) (node (lf 14429642887) (lf 1646787) (lf 127008761233574) (lf 16241524850)) (node (lf 1335331) (lf 8634058123378647646346) (lf 66528305946681) (lf 16644333688)) (node (lf 11745444006) (lf 6241853525) (lf 3309861) (lf 16644595832)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 133603213631667) (lf 47834326425623) (lf 3350935)) (node (lf 720655664502898824) (lf 11584834533905444192282) (lf 1135028616763637916) (lf 3441009)) (node (lf 10404224881745549475850) (lf 98531217821732469624815622) (lf 1941613) (lf 136349643374616)) (node (lf 1368103) (lf 114912858300615) (lf 1990875) (lf 13087719478))) (node (node (node (lf 11208417415) (lf 16912449632) (lf 11208417415) (lf 11208417415)) (lf 12685090997) (lf 66526963769431) (lf 3162443)) (node (lf 12013723795) (lf 8389107741) (lf 1859683) (lf 3219847)) (node (lf 1286173) (lf 7047094345) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 11342766217) (lf 114912791199944) (lf 3162371) (lf 119859250413626))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 101717107859607) (lf 136903761928345) (lf 3178841)) (node (lf 10268893331) (lf 1441185969646010400) (lf 1941733) (lf 1425552)) (node (lf 10738647182) (lf 58829174300683) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 129205167022219) (lf 133605361377491) (lf 3326223) (lf 1597536))) (node (node (lf 113809185431691) (lf 101717107974297) (lf 53332555817037) (lf 3309923)) (node (lf 1253401) (lf 1745097) (lf 66527500755017) (lf 10200834072)) (node (lf 811043) (lf 6241755211) (lf 1693419988130136120) (lf 12483674170)) (node (lf 96218677297294) (lf 14564368595) (lf 3309863) (lf 119860592590926)))) (node (node (node (node (lf 873787397950750854) (lf 15369715802) (lf 873787397950750854) (lf 873787397950750854)) (lf 1482805) (lf 12617996332616565440534) (lf 3506497)) (node (lf 1204243) (lf 102816351084699) (lf 6510338127) (lf 3391859)) (node (lf 12550643867) (lf 127008023109831) (lf 8389501005) (lf 100066027552796)) (node (lf 100617059377319) (lf 114363102445710) (lf 1794235) (lf 12214599734))) (node (node (node (lf 84122371432583) (lf 15705350250) (lf 84122371432583) (lf 84122371432583)) (lf 16443220149) (lf 53332287332377) (lf 3440975)) (node (lf 14161436819) (lf 139100906021021) (lf 106994141370980030466244642) (lf 3506557)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 134706483585203) (lf 12214255651)) (node (lf 15637749897) (lf 63227757764691) (lf 3260675) (lf 126456320278586))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 101167352135830) (lf 51133398278219) (lf 3440987)) (node (lf 12282175639) (lf 680003) (lf 1612345848116297798) (lf 1597584)) (node (lf 53328528777241) (lf 99740291233316286277107722) (lf 139104933028053) (lf 1335397)) (node (lf 8633913991695749628042) (lf 8043744303020015894674) (lf 3293467) (lf 1876163))) (node (node (lf 13892722831) (lf 136901614297241) (lf 68725987057749) (lf 3424615)) (node (lf 119307817394327) (lf 1026937276964864194) (lf 136904835915945) (lf 102264782405656)) (node (lf 1859747) (lf 7315628109) (lf 136905641107641) (lf 14362722390)) (node (lf 63225878454323) (lf 14832836821) (lf 3277107) (lf 126457662455886)))) (node (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 4094107701) (lf 118761685926086) (lf 3195205)) (node (lf 3422773267) (lf 846779546229620890) (lf 53332555800657) (lf 3309941)) (node (lf 120407060603019) (lf 7896134315035445444742) (lf 893033) (lf 113260167282716)) (node (lf 100617059360903) (lf 5436465229) (lf 68726792364093) (lf 128655075131446))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 31339772796967) (lf 103972048106303450790821912) (lf 3277139)) (node (lf 954862087250813074) (lf 516155) (lf 8929278099347788546210) (lf 3441023)) (node (lf 10805797015) (lf 15638143177) (lf 2007157) (lf 1597475)) (node (lf 1342130965958639626) (lf 50033618214931) (lf 3416479) (lf 138550948364346))) (node (node (lf 95117487743115) (lf 3825655861) (lf 12765570287955624935450) (lf 3244381)) (node (lf 12282159251) (lf 1728707) (lf 128108608413863) (lf 1179744)) (node (lf 10805813393) (lf 129207314800843) (lf 9298262528114529304756) (lf 15704809578)) (node (lf 15906349229) (lf 1744981) (lf 3178789) (lf 15705071722))) (node (node (lf 113811198697611) (lf 1116994424628641944) (lf 68725987057693) (lf 3342697)) (node (lf 7969822186296669536392) (lf 56630687899719) (lf 59930565173323) (lf 117657945423896)) (node (lf 1482915) (lf 8707854109071898132620) (lf 136905573990584) (lf 1876142)) (node (lf 63225878437907) (lf 9003002018649834406036) (lf 3473719) (lf 138552290541646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21661d28497070d 0x216e16982d909ad 0x21760b4816f09b1 0xe5242fc33b05ed) (w 0x19ca430c3990666 0xeac36748638d76 0x209c275882c90cb 0x21a621e870890cf)) (q (w 0xeac1ca486b89d6 0x171c30c486d80f2 0x212443488268c33 0x21be35586a890d3) (w 0x1aac34746158c2a 0x112417b468f8d52 0x21c6160876c8893 0x21ce04280730d9d))) (q (q (w 0x1aa443ac6ab0ccd 0x15bc43bc4ab0d53 0x21ee275856a90f3 0x21f62e486b90b59) (w 0x198a43fc6bb0d49 0x1aec35c48818d76 0x22162d686631107 0x218c35248878956)) (q (w 0x181e35d86069113 0x170c33c488b8cc6 0x1a92446c4dd0cf3 0x21ec2d688839106) (w 0x21fe43f85f8911f 0xe5a448c1b109f5 0xde442f48938052 0x225e35d868a912b)))) (q (q (q (w 0xeb417b48998d72 0x1a8c34343ad8756 0x146617285190c42 0x16b2343c1cb03dd) (w 0x21c0f5489b8d86 0x227e04381ec913b 0x228615f82c10f15 0x228e24984951001)) (q (w 0x228c40184991025 0x229615f876e9147 0x229e40083171031 0x177c2fac6ad0be9) (w 0x542101c1790406 0x98c12248a981d2 0x158611985609157 0x22b62a582a90b45))) (q (q (w 0x22be199833b0849 0x136c29288970ce5 0x1842339c51109d6 0x68427148978c0e) (w 0x22ce22585829163 0x22d635986b50cc9 0x22de3bb80d90295 0x52c06b80d90f25)) (q (w 0x22ee043814c9173 0x22f63e3874b002d 0x22fe3b680870f21 0x1ce4460c07b002d) (w 0x1e22461c76d0f1e 0x23063b587eb1182 0x185c462c66b0cd1 0x18e63498638918f))))) (q (q (q (q (w 0x17f231dc66b0c75 0x1ad430945c18b82 0x1aec32945fd8d66 0x1822465c6631193) (w 0x1d3c00b46098d6a 0x1fac00b474f8f96 0x1f3c00b48cd8ed6 0x1cf400b47538ea6)) (q (w 0x44c08a873d8f52 0xb942de8626919f 0xc5c1c848d18bd2 0x235635f85ac91a7) (w 0x200a224c4450891 0x208246bc497093a 0x17e246cc82f0926 0x18542b745f98d76))) (q (q (w 0x236e2fc86108c2b 0x1aac32348dd8492 0x238635d864291bf 0x1ce400b48e38d4a) (w 0x237c31b47398f1e 0x2396131880e8c6f 0x68412d48e78f26 0x1e4c21787a291d3)) (q (w 0x238433148eb8f2e 0x23be35a86b291db 0x20b2478c44b0afd 0x23d63cb88f384c6) (w 0x17162e286690951 0x632334c07d0299 0xb923a5c8070e96 0x1dac0c648f78c3a)))) (q (q (q (w 0x16f42f4476b9086 0x88431385bd82f2 0x1ec0a6422185ca 0x23e6067814a8bd3) (w 0x12543d648fb8246 0x7243a948fd8f62 0x1ec3ba48ff8ef6 0x5d412d490180fa)) (q (w 0x48c3a7490382e2 0x79a482c12b024e 0x1ec0a849078396 0x109a485c1271213) (w 0x1ce2486c2db05be 0x49c091890f8582 0x244e16087969223 0x17ea48ac08702a1))) (q (q (w 0x4940a549178c12 0x246e09280169233 0x18ca48ec1a103d9 0x247e33186338d76) (w 0x191432ac6b50ca9 0x1922491c45d1243 0xb6c19149258cf2 0x249e0d081ee8647)) (q (w 0x24a642383bd1031 0x24ae15382a50e61 0x24b63db82a50e51 0x24be38a82af0f11) (w 0x24c616d82e109cd 0x5a499c4eb09b5 0x5a49ac7350ee6 0x5a481c90d1206)))))) (q (q (q (q (q (w 0x20a23a3c7c30e8e 0x7240f549378962 0x108249dc07f1273 0x6a2222c4450796) (w 0x19ac36141a982e2 0x1334268857c8d87 0x24fe1068256927b 0x170c348494181a2)) (q (w 0x1ddc21787868b87 0x20bc23a88128d23 0xbcc1d849438e4a 0x1a3c2b8494585de) (w 0xc6c1cb468f8a4a 0x9fc0c1827c928f 0x9fe355869884fb 0x52a34cc6bb0d29))) (q (q (w 0x252e06c894982ba 0xb3a4a6c5110b4d 0x17ea2fec5a50bfa 0x15c24a7c6970d6a) (w 0x38400b49518d4a 0x13ac347495381ce 0x222c256468f8a22 0x1a9e47786a6895b)) (q (w 0xb3a445c1c103d5 0x126c40949558c22 0x1ab42d749578fe2 0x5e400185df12b3) (w 0x25762a1856e92b7 0x91a4afc6b50d2d 0x253e2d58531129e 0x17ec2b78409048d)))) (q (q (q (w 0x1a5c2e485bf0d4a 0x15ba204c5ab0d2a 0x1034201824710fe 0x100e2d584090a66) (w 0x137434b86b50ce9 0xd0401c44098a6a 0x16c42d780028683 0x16be1998322881b)) (q (w 0x1b7a2d8c8ef0d19 0x16bc1ca45bf82be 0x98c38745af8732 0x125c3fd45fb84c2) (w 0x125c3c846759056 0x125c3fe468d8f2e 0x125c3f74695905a 0x168234bc9570926))) (q (q (w 0x1444281487f8a22 0x16ac0fd828e92af 0x171e2e3860c92c3 0x12f2306c0c302a1) (w 0x53a25ec1770996 0x1d436f49638106 0x100e2a0840292cb 0x259e3f884950fd9)) (q (w 0x25a646b88a306be 0x15c24b5c0750db1 0x98c34a496d89d6 0x25be13187e68d2b) (w 0x1f0a4b8c1fb0a69 0x259a4b9c7cf092e 0x236c12348d791ae 0x245c14448db859e))))) (q (q (q (q (w 0x259e3498682922f 0xa2a0ecc1d903d5 0x124c3bc497583f6 0x1a0635a868092ef) (w 0x25e63a984970e8d 0xa224bdc09102c9 0x124c3d8497d8b8e 0x25fe09281230f5e)) (q (w 0x260641384931031 0x187431ec6ad0c79 0x261603b86ce9307 0x14fc2b74987810e) (w 0x18be356862e9313 0x246a4c5c5410ffd 0x24d248dc81f0fce 0x3024c6c083010e))) (q (q (w 0x30605c823107f6 0xe62118c6ab0ced 0xcc21343fb862e 0x21c1ca498f805e) (w 0x264e02b81ea9323 0x96a4cac319084d 0x604140499783e2 0x160c119855e9333)) (q (w 0x10cc2b7499b8af6 0x15fc0da84f8933b 0x7340f7499f8af6 0x268e4b385069343) (w 0x6a24d2c0870731 0x26a612b89a7835a 0x1bc400b49ab84b6 0x1ac42d346f18df6)))) (q (q (q (w 0x256430e45c98b92 0x256a30ec2e50006 0x5a0fcc1f303f2 0x13444cd417b82f6) (w 0x1ac0a649598af6 0x26b6107825a92b7 0x5e24d7c4e90af9 0x42439048d191a2)) (q (w 0x98437949b19002 0x132c25d49b38eda 0x1dd424b877a8977 0x1234179848e936b) (w 0x123e1e78420891b 0x26de2bd81b50afd 0x15ba4dcc20704ad 0x1504441c5ad1106))) (q (q (w 0x221644284a69377 0x116c4dec6550d79 0x124c23889bf8b5a 0xd1c1a6861c9383) (w 0x271615782ce9387 0x14d230ac615059d 0x194a143c509050e 0xea2e4c45b0b92)) (q (w 0x6cc19cc0270672 0x105447684aa8367 0x1a0c34986588ca7 0x1a0e1a5850908b6) (w 0x13ac21e88770ae1 0x21de18b84268d27 0x129a4e3c47108bd 0x15c24e4c45d1196))))))) (q (q (q (q (q (q (w 0x5840a749cb84d6 0x179e2f38178939b 0x273e25482cb0b4d 0x274627683a90a49) (w 0x51a4e9c1190299 0xe1a4eac06b02c2 0x1b3a4ebc4ab123e 0x1a944b649d993aa)) (q (w 0x105432186bb12db 0x276e27584d68c87 0x191e3238875094d 0x12aa43ac3a50a49) (w 0xe9425549dd8742 0x16b435c86bb0cc6 0x277e03586ce8d77 0x64c2dc86610bdd))) (q (q (w 0x276a2f7c4dd0006 0x16b435f86ab0cee 0x16b4361864a8cef 0x1afe35e85ac8d57) (w 0x1c52361c47f1109 0x11c42398789056e 0x27862388884856f 0x1ace35986b50d79)) (q (w 0x1af62d086b58b5a 0xb924f1c3a50951 0x1ac42d146278c4e 0x279e1cd84a893cb) (w 0x52a4f4c06f0d9d 0x220425249eb82a6 0x19ac32546b98d72 0x16b435985a68c97)))) (q (q (q (w 0x22062e386c48d67 0x532147c5ad051e 0x186c30149ed82a6 0x16b412386c50c07) (w 0x107c018842093df 0x27ce0ad888493e3 0xa2a4fac0710d9d 0xc8420f49f78556)) (q (w 0x232c25449f993e2 0x27f610788a493f7 0x160a44cc8990b59 0x27fe27b84e3035a) (w 0x13dc500c19d09c5 0x188631082e49407 0x16c629285b10b41 0x13842718033063d))) (q (q (w 0x281e18d84e6940b 0x2246270889109cd 0x254a504c4e90a49 0x13e2505c7730e6a) (w 0x4ac4524a0d8362 0x284629f85a4941f 0x107c21380dd08a5 0x189631282e49427)) (q (w 0x5a35cc6b90b59 0x254c0a7811300e2 0x22dc38a86cf022a 0x1dcc39a815302b2) (w 0x260c17247358802 0x196e335865a92a7 0x16b24c1c9fd10e1 0x19dc3c048819102))))) (q (q (q (q (w 0x27f644787808cef 0xa2a1ffc0bd07fd 0x3a443848819102 0x285e4c28394942b) (w 0x26f62d689bd08b9 0x216250cc303070d 0xe6c2554a1b8606 0x287e18b841e943b)) (q (w 0x12f2510c2f90715 0x5dc25d44bd85c2 0x8560ba82148977 0x15720d3c171034d) (w 0xb7c1eb455d89a2 0x157e268855e87af 0xc7a25fc177097d 0x5d4109431f85b6))) (q (q (w 0xf6e16f83da8427 0x7520e8c17303a1 0x5cc0e941d582e6 0xf5616f83d483a7) (w 0xf721ecc2df07b1 0x5c40d543dd85be 0xc8616d83208357 0x75a2b0c4d10ac1)) (q (w 0xb741b341d782e6 0xd9616e836486cf 0x22521b4c2dd06d1 0x133427c489585ba) (w 0x13ee26684fa89f3 0x263228dc4cf0a35 0x5ac0df498d80fa 0x153e264854e837f)))) (q (q (q (w 0xd5a187c2d3061d 0xb541aa435785aa 0xd4e16a835286ab 0x1542279c4c509e5) (w 0x13242a645518992 0x8060b682008a9b 0xf120c9c1690325 0xb5c1e343c585ae)) (q (w 0x6f60b581bc878f 0xc320cac1690329 0xb4c185430d85a6 0x12d60b784b48617) (w 0x12da259c16f0965 0x34c22244b782de 0x111603d89a081a7 0x22aa4d0c493138d))) (q (q (w 0x1d9c48d48ab8582 0x80e0b682029237 0x270a329c4950ca5 0x125c4eb49c385aa) (w 0x275e24989e0938f 0x7b24e4c4931391 0x16e400149e180f6 0x16ee2dd80028b73)) (q (w 0xa2d9c5b30005 0x16dc00145b58b6a 0x16de2ef81788007 0x5e22efc5e102f1) (w 0x17940bc45e18bc6 0x178e30f82e482f3 0x16b2172c62305c9 0x1b042d645e58d8a)))))) (q (q (q (q (q (w 0x176e33585da8b5b 0x17722e8c61b0ba1 0x1ab431445dd8c36 0x17ae35685ea8c37) (w 0x16ca2f8c6ad0be1 0x1abc2ef45b38d5e 0x178e35785e28bbf 0x17822dac6a30b69)) (q (w 0x1a8c31045e18d46 0xe34480028c3f 0xb920bcc68902f1 0x19842eb42e58d12) (w 0x16e633085b88baf 0x173a310c6610c49 0x183c2ec45cf8c1e 0x16ee30785ba8bb3))) (q (q (w 0x5a0b8c171002d 0x5dc00b417f82fe 0x59e0b3801682ef 0x5a0b9c173002d) (w 0x5f400b417582ea 0x183e3a0801682fb 0x5a311c757002d 0x1d8c00b46258eb6)) (q (w 0x198638980168c53 0x5a335c767002d 0x1b3400b46898ebe 0x26004818c802f) (w 0x632007c00f0319 0x1d0c0c640138026 0x12d616c84b4831b 0x12da259c2d90965)))) (q (q (q (w 0x130c25a44b785b2 0x12ce26184b2896b 0x12ea25bc4c3096d 0x132c25f46a385c2) (w 0x5de1708176897f 0x183a0b3c73f02cd 0x1f54311460f85a2 0x6363eb818c8c47)) (q (w 0x18a2312c7db0c49 0x1c7433046298fc6 0x19ae3f3866a8cc3 0x5a344c7df0d11) (w 0xbe41c840178dae 0x1abe1a58a188d5b 0x18d2360c5850f11 0x4244fb46c58caa))) (q (q (w 0x1c4e2c888a48d9b 0x1a942d182c70ad9 0x1c7635f887d11de 0x1cfe007800902e9) (w 0xb3a3a0c87d12d9 0xcb44684743854a 0x13be27788d08eaf 0x1d6e00380b11355)) (q (w 0x255a3afc6370719 0xd9a3b1c5ad12ce 0x1d9e1cb839100aa 0x4e23b1c7630f05) (w 0x1f5608a814d0096 0x1f5e07280df02ed 0xf5a3f3c4f111a1 0x8d405f49f78162))))) (q (q (q (q (w 0x52c09c813b014a 0x4e62dd8670817f 0x3c00980091269 0x2866003812c8277) (w 0x1ace3c185110d65 0x288e10880df04ad 0xd4a512ca170ee9 0xfb44684a278092)) (q (w 0x28ae2c787789453 0x270a516c0e102e5 0x1b1422d4a2f8786 0x28c635885a48d8b) (w 0x1726288834b0b91 0x116c29784ff0b41 0x14b422e4a3391de 0x1954366c5a50d9a))) (q (q (w 0x21f435f86b10c12 0x169251ac1090556 0x37c49a452d8a5a 0xc5c4484a3781ca) (w 0x28ee06484129473 0x1ac429288ad0fcd 0xac0b847e78d16 0x28fe29f852e947b)) (q (w 0x12ca33ec6210cf9 0x15449a41398272 0x2906038814e80ab 0x10844f880ad1269) (w 0x2916072814e9487 0x19c523c0c3029d 0x292e28b88d09493 0x29261c58a490829)))) (q (q (q (w 0x293609481251269 0x1492527c5970ef1 0x144429248999132 0x11d408486cc94a3) (w 0x294e01684268d9b 0x4ea52ac58b1149 0x254c1e3413b8efe 0x26604c85ba878f)) (q (w 0x12924a9c34b137d 0x2314208845b0706 0x1afc44d88df0caa 0x7c187438391aa) (w 0xe941c48859061f 0x295e2a285e6937f 0xe0a52cc3a50d71 0x16ec3164383877a))) (q (q (w 0x26fc1e1803f003e 0x116c22f88590712 0x3642104a5b874a 0x122424582f694bb) (w 0x122e1d98a5c8913 0xa1c2304a5f92a6 0xee41e1861c850f 0x142428981bb050e)) (q (w 0x13ac25882fd0a4a 0xbe400f88910f02 0x1dfc1d288590712 0x1e1c39987710efa) (w 0x18ac1874a618696 0x127c2f18389070e 0x56c379430f8872 0x29960ad82ce94c7)))))))) (q (q (q (q (q (q (q (w 0x1a0431d85c314c1 0x226c2d6827f0caa 0x12fc3b788d50d7e 0x161c2c587850f06) (w 0x29863b987890b0a 0x14c42b684eb0965 0x19bc2f3821b043e 0x16842d285170c42)) (q (w 0x21bc4778439086a 0x235435f8a5904fe 0x11c42a0887f0a82 0x1bca10dc6bf11de) (w 0x115c18747358e6a 0x9a42978883077a 0x19bc2f384b30a8a 0x149427584f10c42))) (q (q (w 0x9fc44d863b074a 0x11bc2d685c311aa 0x86c530454588da 0x1df43b887330f0e) (w 0x299e1d9841e94c3 0xc943b8877d0a31 0x29ae17c8a6694d3 0x297c3c485870f05)) (q (w 0x1df43b887330436 0x1a4421e86f30852 0x1512536c78714b2 0x1dc4399821b14d2) (w 0x11bc3c38a610efa 0xa1a10dca6d08da 0x1040de85bb0786 0xc3c18384b10a12)))) (q (q (q (w 0x86c1a588590712 0x196c31d8733085e 0x1afc34088d504fe 0x11bc30f85f30c4e) (w 0x298419287710efa 0x11b43c383a51136 0x295c43d454594da 0x26fe46a886f137e)) (q (w 0x104c230803f0131 0xe2400f89bf077a 0x151410d834b10b2 0x178c31086270c56) (w 0xc94536846f08da 0x18ec325865b14c2 0x1dc43be83a51136 0xf6a04cc7870e66))) (q (q (w 0x86e212841f0162 0x69a2a2c1610d9d 0x1cd24dfc02f01ba 0xc54270473582b6) (w 0x29a62c6878294c3 0x1e14348842914be 0x1e1c21e86f30132 0x88c2a74a5f94b2)) (q (w 0x1092536c56b0ae2 0x11c43604a6f81ba 0x26604c878514be 0x1b061b9836f070d) (w 0xe1c021801b0b75 0x16343c24a5f8716 0x14c410c85e694e3 0x13c4310866f0966))))) (q (q (q (q (w 0x9fc2a089bb0ad6 0x15aa539c8d510de 0x29c22cec5250b3a 0x1dc43be84fd14e6) (w 0xb344dd4a718e66 0x179c45681bc94e7 0x12d43b18505069e 0x29c43c1851114e6)) (q (w 0x23bc34087330efa 0x17cc275866f0d7e 0x1674278861f0c42 0x1dc43be847b08ee) (w 0x16b42e188d510de 0xe9444d88c50956 0x187c32f8480896b 0x16762c487888903))) (q (q (w 0x1de43c38691096a 0x28c1e244b58132 0xd5a051c5310a5e 0xd5e1c583870086) (w 0x1e141d28a730955 0x2643bc87870b1e 0x1de42ce889b118a 0x164c3c1461f8132)) (q (w 0x22b61e889348cbf 0x13fc2cb87e70edd 0x1004399830f0966 0x11ec310866f093e) (w 0x10e421a87710efa 0xc3c258865e861f 0x21f413f863b0146 0x23dc31e88d51136)))) (q (q (q (w 0x1dc43be847b0a82 0x10d421c84010ef2 0x12d43c3861f0b3a 0x1462187c0990ef2) (w 0x12d6275852506ee 0x140a28cc2f90849 0x1e1230fc37706de 0x2643bc858f061e)) (q (w 0x197e2de867e861f 0x169433fc8b5094d 0xb3c46384a68fcf 0x29c62c98778918f) (w 0x150443f4a738132 0x29de2c4877894eb 0x1e0c53a87890132 0x1afc477878514e6))) (q (q (w 0x1de42c78787061e 0xcdc27140998132 0x15140a5430f89ce 0x29e61d289c694e7) (w 0x292a53dc0b304ad 0x169c2d2854b0a92 0x152e18184108a93 0x1e0a53ec5670b49)) (q (w 0x1c449a4a7f8b2a 0x145e28b85249503 0xc5617783150435 0x295a04cc0990ef5) (w 0x83c12a4a578c42 0x2a1607389349507 0x153c543c5bd0d41 0x121424182f69513)))))) (q (q (q (q (q (w 0x17842f981be890b 0x5344ef8a0a837f 0x17860a987770296 0x17ce1ab862f11ed) (w 0x13ca2e2c5c51135 0x11dc23d867d8cfa 0x149425484ab0662 0x16b444d85c3118a)) (q (w 0x2a2e0af86ce93bf 0x12a445ac8b50b4d 0x277a546c47f0556 0x1df426983a50a22) (w 0x1dec04c85630ee2 0x1bca4efc7890f06 0x38406787770862 0x534014806b126a))) (q (q (w 0xfd405f4a8f8296 0x12c3ea88b708d2 0xe240448303068a 0x2a3c03380290716) (w 0x4641c0814b029a 0x11fc38a8a8b017f 0x23141d284a90956 0x1e042d6889b0c72)) (q (w 0x29c43bd877913be 0x19c0a647d58f12 0xcc1c58a4d116f 0x13a427184e105f2) (w 0x18e42e185110a4a 0x29224efc5ad02a6 0x46405f85e10606 0xaac35940bf82a6)))) (q (q (q (w 0x18e405f871508fe 0x1e0446a85ad11be 0x165c3b783a513be 0x1dec3bc87890faa) (w 0x29c43c18773097e 0x138401981a6817f 0x89c10a47d589c6 0x6944efc25b04b2)) (q (w 0x29dc05f4a4981ca 0x231428889ce817f 0x1e0c35f889b11de 0x273e3c4846b074a) (w 0x974547c4290afd 0x231423589e29523 0x121c38a81591136 0x1dec53880bf139e))) (q (q (w 0x38449a40bf8ef2 0x2882243c9f10842 0x273e0a8842500ce 0xbda44ac3ef1129) (w 0x13824f8c4470886 0x13d45304a2189ea 0x11dc21584a494c3 0x2a560fd876e9527)) (q (w 0x2a5e27083351409 0x2a66227844d05ed 0x217a54dc3fd1335 0x107a42fc3f706fa) (w 0xa9c16748ad915a 0x1494198867c953b 0x1564138857c953f 0x2a8e1f186269543))))) (q (q (q (q (w 0x2a96177833d1335 0x6f62db85f10379 0x14ba2f8c5111411 0x1382504c8d504fe) (w 0xbe442c4aa789d2 0x2aa61d98459083e 0x105a555c20d04b5 0x270c18283a514be)) (q (w 0x134c2598535013e 0x19bc31383bd0e66 0x1dc43be83470c42 0x19be138857e868f) (w 0x196c13f834708b9 0x23544e0863b0c96 0xe0c216842b1136 0x11c427e8785077a))) (q (q (w 0xd1e3bd80bf0f12 0x45422e83b31485 0x1c5425485e10206 0x226c51a86630cb6) (w 0x17863bb847110fa 0xd1c1d280bf0f0a 0x16543b7877b0f12 0x1bcc0618a72868f)) (q (w 0x117421884170206 0x192c1de83830606 0x1e1405f889b0cb6 0x1e141d285e08707) (w 0x1e2423887810706 0x16543b78347017e 0x16c21a3c5870ef6 0x1d8c1d285110a52)))) (q (q (q (w 0x2fc23889530696 0xe0e27487830f0a 0x16c62bd853f10fd 0x1e0c04c887d0d62) (w 0x1e241c180bf08e2 0x16ea1c1c3470ef6 0x1184313803f0216 0x21fe00f83bd05f6)) (q (w 0xae615c82bb0275 0xae42d485570435 0x162c3b7887f0eee 0x11ac23684730e2a) (w 0x1e1439987710efa 0x296a43fc2f908aa 0x254c52c83bd0652 0xe24287851310fe))) (q (q (w 0x13dc1d288590a4a 0x264399877109a6 0x13a41c1877b0696 0x196c31d887d0d16) (w 0x2fc1a387831136 0xf0c2dd4a438f0a 0x189c3b782870376 0x1df4237846d0b16)) (q (w 0xa1e28487330ee2 0x1ddc1438a6712a5 0xbe4181830705fa 0x290c3c084b109ae) (w 0x196c118827f0d02 0x1e1444d88d50d7e 0x2fc1a387830696 0xc1e27483830ef6))))))) (q (q (q (q (q (q (w 0x290e22f8aa908b5 0x2164292832b0cf9 0x1dc43be850f074a 0x139233ec4d30ac6) (w 0xe2417c887f035a 0x160c33e83a510b2 0x1bca272c46d08de 0x7ec3b6827714ca)) (q (w 0x14fc12e8531050a 0x162c3b7857b0b06 0x13943c084b10a12 0x18ec32d827f0d02) (w 0x235435f86110d16 0x12fc3c2887d1136 0xd1c3c1834b0ee6 0x2641c1877b017e))) (q (q (w 0x290c3bb4307860e 0x254c31d865b077a 0x1e0c1a587851136 0xc1c3bd80bf068e) (w 0xd1e1dc8a2e860f 0x11c4183842914b1 0x83449a4383817e 0xe0c2c3878889cb)) (q (w 0x129c465845e8cfb 0x1c5415c85a890ff 0x149423584730a1e 0x21f434583a514b2) (w 0x2fc274857309ee 0xe0c3c483070852 0xe0454b42b98132 0x1dcc25f82b9060e)))) (q (q (q (w 0x56c25542b98cfa 0x1bcc287c3a50707 0x21f433182b90896 0x1dec04c83070852) (w 0x15ce2388a588573 0x1dea2a5c3bd0a95 0x1bcc43e86630a1e 0x192c2a587770896)) (q (w 0x10a415c87811136 0xc1c04c8785017e 0xae6355854a817f 0x1f52183c5550cdd) (w 0x10c41c1450f93fe 0x1dea1c1c2770de6 0x28ac21485738ae6 0xe94528466f817e))) (q (q (w 0x161433787888cfb 0x19f4534466f817e 0x2fc274887d0d16 0xca41c346ab8ef6) (w 0xf8405083c70742 0xd2c4a985151342 0x14fc2d0858d0f06 0x1ac431d865b0af6)) (q (w 0x1dc43be887d1136 0x19bc04c80bf0a4e 0x1aac2b9877b08e2 0x4ec13c8a62878f) (w 0xf1e1e3878884f3 0x266337857b0131 0x2a4c21682ad1495 0x1dc43be83a514b2))))) (q (q (q (q (w 0x16842d286630e66 0x1ac435580990a7e 0xf1c3bd847110fa 0x26605f8a2b0f12) (w 0x5321e3c2ad0b79 0x54c0ac87150242 0x2fc2c280988243 0x2fe1a286ac8133)) (q (w 0x14561de89c10822 0x5322b9c2ab0d99 0x1c54337c07702be 0x1c52355c1030212) (w 0x56c4eb46ad822e 0x12941cd85148d9b 0x21f444d86630c96 0xd6450b45158eee))) (q (q (w 0x1aca3eac44d05ee 0x13824ffc8850596 0x1b343794a2b862e 0x1dd428a84290896) (w 0x53228ac4290132 0x1c54367811900ee 0x1f52366c15302ae 0x1dcc36686f3089e)) (q (w 0x221404c87750efe 0x21f433184a50736 0x1e143c485150ef2 0x1dea227c77b0852) (w 0x112c379842913e6 0x116c1cd80be8a2b 0x192c32d84a50822 0x1dd443e889b0cc6)))) (q (q (q (w 0x1ddc05fc3bd0132 0x10a43c2877b0a2a 0x275a227c44f14ee 0xecc24345158e6a) (w 0x1e0425884d6890f 0xe4446986cd85f2 0x287c366841e8fab 0xd144e086cd8766)) (q (w 0x26cc54e4a2f8faa 0x52c05b815d04b6 0x263407081130842 0xbe43c084db031e) (w 0x1dd41c8839511a6 0x121c4e049b38132 0x1782243c34506c6 0x1c5424389b30946))) (q (q (w 0x1dd42ca876f146a 0x21f430884010132 0x1e0c243c8d50462 0x13a404c8775145e) (w 0x1e1446a82310a2a 0x26ce2a388d08bc3 0x224e18c88930849 0x292a2f0c5e10f11)) (q (w 0x1dbc24382a90662 0x1dc43be85950a2a 0xf7c28887830e66 0x16842d2877f1336) (w 0x14fc3c2887d0d62 0x121e3c485e10af6 0x116a28ac557133d 0x17863ea83450d9a)))))) (q (q (q (q (q (w 0x1dbc0fb84ed11a1 0x1ccc3b8877d0b16 0x14c417b83b906d6 0x86c25883110a5e) (w 0x28ac29f85570f02 0x12fc2f084e90af6 0x1dfc3b985870f06 0x121c22a80990eea)) (q (w 0x9fc118889b0cb6 0x14521dcc78511aa 0x6443b6448785de 0x198c39a84a88a2b) (w 0x113c43e83b90736 0x26fc27343b98ef6 0xc5c51584f7084a 0x1cc03789348bc3))) (q (q (w 0x23dc317835480df 0x4dc03186ce86ab 0x26dc38a8279017a 0x14fc15081310afe) (w 0x2a942d085a705ee 0x40c3bf87730f12 0x12a450b858702a6 0xd541b5837106da)) (q (w 0x1dd43b8877d09fa 0x289205ec047068a 0xe0c28741318132 0x135a13cc5f10b06) (w 0x15ec20684e90612 0x14bc29a853f013e 0x8742a843098962 0x2a7a1aac52f0a6a)))) (q (q (q (w 0x1e0413c835509fe 0x1a74098839b0612 0x12fc1a488f705ca 0x1df43b980bd0f06) (w 0x158c04c87330ee2 0x1a2c331842b085a 0x9fc118887d0d62 0x2fc21886f311aa)) (q (w 0x116c22e8047068a 0x1e141de889b0cb6 0x54c4c2814c808f 0x564356876e817b) (w 0x15fc1c1876d03f6 0x14bc29a80bd0a7e 0x58c0318136817b 0xee402387768263))) (q (q (w 0x1b3a023c44f0ef6 0x1dd41af839900de 0x279c3ea406f8132 0x198c118815b06b2) (w 0x235437982f709d2 0x17845308a2b10fa 0xf240378783097e 0x1ddc50f831707a2)) (q (w 0x1dd43c2877f0ee6 0x10c451d406f8132 0x58e0238a70826f 0x143a184c2a70d65) (w 0x16821a4c58304ee 0x10ac28883a71366 0x1ccc3b8877d085a 0x198c34582790d62))))) (q (q (q (q (w 0x1e244ff878310fa 0x1bc0b184bf0b12 0x113c3c2877b0ee6 0x1e0a037c0470ef2) (w 0x22b20b1c7890b62 0x1f5426b836105f2 0x58a13cc8930962 0x1e0c13c84e90b12)) (q (w 0x7f42dd42798f0a 0x18b429a876d007a 0xc2c1d980dd1416 0xca4012841f084a) (w 0x1dc426b84d905f2 0x14ba0fec7770e66 0x13a42bd853f0916 0x12940ad86f303fa))) (q (q (w 0x9e21afc7770952 0x8c413f835f0736 0x21f446a86630d62 0x1ddc2c987830962) (w 0x1e143bc80990eea 0xe441a2876284f3 0x58c27484d705f2 0x12c404c87750f12)) (q (w 0x2354118887d0d62 0x164c2c487850f06 0x2a520b1c7790f02 0x14c43b689850242) (w 0x15ec2c1853f0706 0x2f420284d709d2 0x58c1cd84a9094a 0x2354331823104fe)))) (q (q (q (w 0x164c3c184b110fa 0x1de4037878104f2 0x1dec04c8775008e 0xe5a023c44f0f0a) (w 0xc5c469889300aa 0x14fc12e858080ab 0x1044011830c80df 0x2c421240238826)) (q (w 0x15650f831700aa 0x1e242a082a70b49 0x23bc2ca85870ede 0x11c3c387850d7e) (w 0xbbc188821a817b 0x58e19f88908243 0xc5c023877f00aa 0x1dcc05e84bf1456))) (q (q (w 0x28e202ac0990eea 0x28ac02a833d008e 0x2643ba80bd097e 0x1de202ac7730efe) (w 0x29d42ce40bf817e 0x2fc3c1887d0d62 0x169205fc7850eee 0x1a4405f42798a82)) (q (w 0x11c3c3877b00aa 0x1aa42534055817a 0x94315830a817f 0xe9c2a184d90bc6) (w 0x19dc4fe84eb0752 0x1e0404c87710efa 0xc3625288d50462 0xe9c1afc54314ad))))))))) (q (q (q (q (q (q (q (q (w 0x1dc43be89fd0752 0x1a4425283718e66 0x21f4331830c8707 0xe462f1862a861b) (w 0x1e0404c84eb03f9 0x10a446a827f0462 0x1004186843d0de6 0x12c443e86630706)) (q (w 0x2f43c180550f02 0x1e1402387870ef6 0x1562918570808f 0x153205ec2190405) (w 0x1dba0fec6210d3e 0x80e2c8858d0612 0xc261d383a911a1 0x80e02382030f11))) (q (q (w 0x80a186c153148d 0x1532023c0470b0a 0x38c2104203950e 0xf4c210438387a6) (w 0x113e06b82568773 0x1a7a245c5f70401 0x6ec284450f8c42 0x46433786ce8a87)) (q (w 0x2643ba847f0e2a 0x1e2402384710ef2 0x1dc1cb45818ef6 0x12ac1cd86cf00ef) (w 0x2643ba887d0cc6 0x16c61f783da8b3b 0xc5c21280b1143d 0xc5c2ce877a8bc3)))) (q (q (q (w 0x16763bb80990eea 0x17c605a80ad10ed 0x135a2fbc5870b01 0xa1c28e84d9004a) (w 0xdc41aa84570a06 0x196c3c0859b0962 0x1afc4af86811136 0x188434f88d50462)) (q (w 0x11b43b8877d0752 0xdc6023877b08de 0x12ac1b885f70f05 0x1dec2c0887d0cc6) (w 0x14763bc87850b3a 0xbc0d3824f0afd 0x10941f988910362 0xc5427384e10436))) (q (q (w 0x10a43bf8317143e 0xa1c074851487e7 0x14bc1d984570842 0x13a4198857b0a7e) (w 0x19dc26b84dd0f0e 0x10a42c080470ef6 0x1a0444d865b0962 0x235411886bf12be)) (q (w 0x299c1aa42878f02 0xc2c01284d909d6 0x23dc310861b0d3e 0x1df414382f90652) (w 0x11bc2c0859b0ee2 0x1ddc3bd804708da 0x257c25884290132 0x1e0446a82310d7e))))) (q (q (q (q (w 0x161c3c184bf07e6 0x1dd43b987770a3a 0x1de43c285810132 0x58e0b184e0850f) (w 0x8a1f9c6ab0d9d 0x1a6a28ac8f70c36 0xea428a451d8c96 0x226c331864b0956)) (q (w 0x2643b8877d10fa 0x11c236846f09a6 0x1e1414383bd0ef6 0xdc425545158ef2) (w 0x1e0c28a887d0cc6 0x1e143bd85810bee 0xfcc3b743718ef2 0xd5427f858b08c2))) (q (q (w 0x1a2c32d895f0a4a 0x1dd443e889b0d7e 0x11c236859b0132 0xd2427487830ef6) (w 0x1e143b98587097e 0x1afc4af83548693 0x1e042fb87830962 0x1884379869f0692)) (q (w 0x10bc348842d0862 0xef41b88429093e 0x11bc23682870802 0x1dec3b8877d0ef2) (w 0x1e142c0859b008e 0xd261898a20850f 0xa1a1b8c51f09ad 0x16f2143c5810b12)))) (q (q (q (w 0x15425543f384d2 0x226c46a88c510de 0x16042c2828680ab 0x104e1de8412850f) (w 0x522186c777061a 0xef420841498226 0x128439a830c89ff 0x1dec44d864b050e)) (q (w 0x26143bc8785008e 0x1602023c0990eea 0x16042c480470b0a 0xef42c88784808f) (w 0xa1e2a086148133 0x105a186c0df0295 0x1e1a28ac45b1242 0x15642bf45818866))) (q (q (w 0x17de31d86848b3b 0x129a30ac5c70519 0x1f9a315c47f116a 0x35c0a7462d88fe) (w 0xeec11e82008cef 0x17d4259852f0a62 0x292c2de85b70ce2 0x21ec15882ab09e2)) (q (w 0x29d42d0856f0ad6 0x198c34c85410b4a 0x199c437866511de 0x8f6084845c8403) (w 0x5c2158c4310eed 0x1b421ddc02f0162 0x13c638b84b382be 0x1e422fac05b03d5)))))) (q (q (q (q (q (w 0xfac11046a9874a 0x4d609a813306ea 0x1b42110c1130e71 0xfae3b6837580ea) (w 0x1bd2355c26b0f45 0x1e8c475843d01b2 0x1ace15585a68d5b 0x882366c1b903d5)) (q (w 0x5843684221822a 0x10f413588c68e6b 0x9a415682ce8ec7 0xa8c13382ce8fab) (w 0xd6e1ad886c84cf 0x1e6c009800f0e71 0x224e23989c88fcf 0x5423f3c0090fcd))) (q (q (w 0xe62456c125019e 0x7340f548b580fe 0x13fc1de8922918f 0x266e04383969247) (w 0x27da1bac37502a1 0xde41b349b387de 0x26fe01781ec936f 0x270625388cb08b5)) (q (w 0x1d7e181875f0a95 0x248623089210821 0x279e09381230e71 0x1f9a287c50f14d9) (w 0x222426d47e78f36 0x222613584eb0ae2 0xbda4fbc1b10355 0x112c38143138626)))) (q (q (q (w 0x7a24fec26111ea 0x2a6c2bd41e9831e 0x107c1dd842493ff 0x1374431896c9417) (w 0x1504132894e92db 0x285e4ab882e929f 0x2886070812502a1 0x4a44bc898f03d9)) (q (w 0x259446b86971442 0x112c1308702944b 0x182c2e082450d2a 0x7ec0f581b912c2) (w 0xcc0cf84250d1a 0xf3c33a81ed031e 0x1ec44bc80e7144a 0x16ac081812b0252))) (q (q (w 0x259434b88d71442 0x16ac13088da944b 0x23fe47f81ea91b7 0x236a517c6cd12c1) (w 0x54c0618725054a 0x1c0c074868d029a 0x2594512815101b2 0x28940a685bf11ae)) (q (w 0x163c41545bf92ca 0x3a434685bf03f6 0x259451281510d2e 0x23fc3d845bf91ae) (w 0x28940a880e70b7e 0x259434b88d71442 0x23fe49d87528b7f 0x23fa512c18f03d9))))) (q (q (q (q (w 0x23fe2df80e701c2 0x265451ac5b10849 0x25fc09387530632 0x164445188ff02a2) (w 0x1ec42df89650b2e 0x25fe057817491ff 0x68407681610761 0x28e6199832303da)) (q (w 0x259420e83d905e6 0x15ec4a7882c9477 0x209c4fb81fb0962 0x3a418b87030f2e) (w 0xff40f68a3901b2 0xdf442f84850922 0x20ac4178a3b08d2 0x164c2c785891052))) (q (q (w 0x26944c8814d0666 0x20943a983610252 0x23fc2df89650f9e 0xaac48b43fd8186) (w 0x4f40fd87250496 0x16ac2c784631056 0x6e40ea81db03b2 0x30c2c4882f03d6)) (q (w 0x37c3cb80ad014a 0x3844b481ed031e 0xa0c4df83fd001a 0x752155c96511fe) (w 0x7b40f581ab0302 0x20b4479840288c7 0x20bc26f81fb13fe 0x217c19181ed1056)))) (q (q (q (w 0x11a4199858f0b12 0x1e5c15589a51322 0x2b405880df1006 0x20944df83fd01c2) (w 0x23fc2df89650f9e 0xcc23389a48557 0x4943a983fd83da 0x259415581510252)) (q (w 0x15c23142ab8b7e 0x264c0a8440383d6 0x26dc1cb446792ca 0x592479c9a50923) (w 0x25b248bc0f910da 0x20b429e882b0962 0x245c17b89f107f2 0x63c3e78825071e))) (q (q (w 0xc5c4c0831105f2 0x97415588a30b7e 0xdec4bd494f8852 0xce44a7839506ce) (w 0x65c12b842101f2 0x100c08980b3016a 0xc6418b81710976 0xa0c2df87cf11e6)) (q (w 0x54415588a311fe 0x264c4148965029e 0x25940f6896502a2 0xe5c44a84248673) (w 0xc644ca89a50977 0x1c0c444882c912b 0xbe40c780d30886 0xd6c36f40d38852))))))) (q (q (q (q (q (q (w 0x260419c80d305ee 0x109c18884210be2 0x209444a8171016a 0x25940a887cf08ce) (w 0x7b415588a30b7e 0x25940f640d392ca 0x45433786de8623 0xaac45180e10ea6)) (q (w 0x25942df80d3137e 0xd6e46e82ce8673 0x119e2d582a504c2 0x36438180c302a6) (w 0x228c06980e90f2e 0xce43928311031e 0x532188c8ff0556 0x1d4c18883399326))) (q (q (w 0x228c06989bf01c2 0x25e2069c9650556 0x53c0a680e70252 0xaae46b86971442) (w 0x25e4188c0e11231 0x1a5c155807b0102 0xcd419042ab91ae 0x228e21384210b7f)) (q (w 0x98437e48d787a2 0x170412286950896 0x19d451781fb0c16 0xcc4c78425079e) (w 0x40c2d581ed031e 0x39c0a8812b0f56 0x1a5c04084950fda 0x7b2305c0d3092e)))) (q (q (q (w 0x19d6069849712d6 0x25e234ac1c903c9 0x237634b8129024a 0x1fb40b8896b1441) (w 0x1a5c0698495092e 0x23fe305867512e6 0x54c0af84670e3d 0x36437e87ab0db2)) (q (w 0x54406184950fda 0x19d40c788ff00f6 0x125c155860b11ba 0x119e34b859701a6) (w 0x2374305c19f03d9 0x119c34682ab0282 0xd961b284688ceb 0x15e422982f307ee))) (q (q (w 0xc840d0825909c6 0xf442138421066a 0x54403d80811206 0x1fb4233868d01d2) (w 0x12fc0698495092e 0x25cc34b85930b1e 0x114e0d0825887ef 0x108419a80f90642)) (q (w 0x20448183d1084e 0x19d40a883f700f6 0xaac233868d01d2 0x125c24a87ed0d2e) (w 0x247419142ab81a6 0xd844d289910666 0x3a406f80e5117a 0x21c0a880d3092a))))) (q (q (q (q (w 0x227c15543f78556 0x16ac2fd835a88cf 0x1e74135868e86b7 0x1e8c356879f0dea) (w 0x19cc3de46758f4a 0x24ac49687b90f7e 0x12144ff867506b6 0x11a40e681850b12)) (q (w 0x7ac4fb81ab0b2e 0x163c18b841d0836 0x30c0a6815301b2 0xbe4008808702a2) (w 0x26944c883330736 0x17f21adc18f06c2 0x203c472892b0a82 0x23f4406881108fe))) (q (q (w 0x163c2c487210b06 0x3dc07a84df0b2e 0x1e4c076832302ba 0x2644199846706b6) (w 0x16ac0068361134a 0x54c0a880d3092a 0xfdc1558087029a 0xd6e2cb87ac8667)) (q (w 0x7ec1ad4467854e 0x20421adc46711b6 0x5340a9835b0b12 0x1bfc1fb87930186) (w 0x54419988bd019e 0x125440682ab010e 0x7ba1adc58f01a6 0x26921fbc17302e2)))) (q (q (q (w 0xfda233c2db05ba 0x21c199835b1442 0x5444df82ab08ce 0xfda199c2ab010e) (w 0x4a4233812507fa 0xcce15580870666 0xd6e04380e71129 0xdec07c81b312f5)) (q (w 0x1434231836704ae 0x109c21081eb071e 0x17c408980b3016a 0x24140a780590e9e) (w 0x20041ad808702a2 0x124c1998817092a 0x22221bdc2ab01a6 0xdec4d288a705f2))) (q (q (w 0x54405a84210852 0x125440082ab010e 0xccc06984930e02 0x3e448b89f11236) (w 0x119c12d8257031e 0x44c05980b50842 0x53c1bd874f02a2 0x205c24a880106b6)) (q (w 0x21c06984930666 0x11fc25643fd8556 0x161c40e88d912c2 0xff43ca84030b1a) (w 0x53c0a981eb0372 0xc5c48287af0206 0xdec4c8839b134a 0x108421481130e46)))))) (q (q (q (q (q (w 0x205c1ad874f016a 0x2004155808702a2 0x34c24a84930666 0xaac04381511326) (w 0xff62fa839486f7 0xa9c40e858511b1 0x184426e82cf0962 0x9242ff85f90cf2)) (q (w 0x1c0406185ab04c2 0x1ebc0a9879501b2 0x229c17c881b031e 0x7ac02d89a5039a) (w 0x1d3c49d808703da 0x384155881706b6 0xccc400837b01d2 0xce406984950926))) (q (q (w 0xd6c1bd80e10e9e 0x21c19988171002 0x34c24a84930556 0x139c0d881a681a7) (w 0x56c38041a789c2 0xcce06987788557 0x109219cc9fd0f2d 0xdee18c899507de)) (q (w 0x100e19984930ef5 0x34c3bd446381a6 0x1436070814a895b 0x12b424b80d30ee9) (w 0x1bfc07086f08be3 0x17fe18b84e68bf3 0x12b424a80d30eed 0x19cc188898c8ce7)))) (q (q (q (w 0x125c069877508c6 0x4a454244ad895a 0xc44256814d029e 0xc4606984630ce6) (w 0x25da256ca35084d 0x34c3bd80d3149a 0xcce24983328ceb 0x34c3bf886505ed)) (q (w 0xe4c457837b121a 0xc644ca833308ca 0x4fe188813f0cea 0x1dea18cc1fb0a65) (w 0xc2a09fc0d3027e 0x1dba185c2d30722 0x236c3c281fb0b2e 0x1b3c0af892f0b1e))) (q (q (w 0x30c188815301a6 0x54406c80d30de6 0xec2188c463027e 0x34c3b6433386fa) (w 0x4fe09f88a90622 0x4fa188c95f0a65 0x4fe06984030b12 0x20ca1c8c1fb0489)) (q (w 0x100e26584cd1456 0xc5c1fd84bb10ed 0xcfc19b842488c7 0x34c09f89b488cb) (w 0x108401685be827f 0x10a428c44bb884e 0xac01684e68a33 0x19d62a0856c8b7f))))) (q (q (q (q (w 0x4fc2f880d31309 0x37c45e40d38ce6 0x34076413f81ca 0x3944bf45f1800a) (w 0x168a339c25904aa 0xaa4144468d8d4e 0x265a154c2c303e6 0x12c429842c3831e)) (q (w 0x1a5e1d286d88d1f 0x11a353c2af0e49 0xe941c446ad90e2 0xa9c4be85e48eff) (w 0x11cc4fd845e90cb 0x2431448958b56 0x1cf2453c83b001e 0x22be3da800f0012))) (q (q (w 0x236606a8081029d 0x240b9817103cd 0x272246dc18d001e 0x14451e48dd885e) (w 0x2722472c1eb03ce 0x4c45748fd877a 0xa7c2c8821291ff 0x236e00988da8427)) (q (w 0x96a346c68d0ad9 0x1a3248bc19f01b6 0x542346c51109d6 0x53a48cc0cf0246) (w 0x246e52e80f981f2 0x6a24a7c0bf0add 0xc7a4b0c02b010e 0x6b40f3431f861e)))) (q (q (q (w 0x25b60b08a4092d3 0x196246ec3bd11b9 0x2cc12d4973911a 0x25e60b086d292ef) (w 0x1b4a4bec2bf0296 0x8344be498180ea 0x1504346497d84b6 0x1b9c37486e30dca)) (q (w 0x78c14f82a10dd6 0x16440a5815102c2 0x51a346c58b0b2a 0x1a344c082bf12f2) (w 0x25f41268a730342 0x1a3613b82bf04ba 0x5a4bcc08102a1 0x25f6040807b00ea))) (q (q (w 0x2a024dac68d02a2 0x26d434686cf13aa 0x1a342a281468d1b 0x1cd40a5468d936a) (w 0x532346c2c10d1a 0x35406780f51186 0x1a36160868d01ae 0x279c06a896d0da1)) (q (w 0x1a3416082bf0f16 0x11c423987308e6b 0x26de09186d2936b 0x1ec409381230ea5) (w 0x7ac03a89b693f7 0x1d400b82bf0d1a 0x26de0f5808100f6 0x246a4fec96d0d9d)))))))) (q (q (q (q (q (q (q (w 0x2643bb491b81ae 0x283c3bc83b31236 0x26634688a50e6a 0x49c09189fd1269) (w 0x35c34689b7114a 0x1ed400949b78e6a 0x56446e49fd8246 0x209440b883b08e6)) (q (w 0x244d6883f0e4e 0x45c09d80d7033e 0x1d2c0b988af0256 0x40c15f818d13fa) (w 0x1a444e448af80ae 0x2643bd847302b2 0x1c5409587790206 0x26dc45781c1022e))) (q (q (w 0x1cd4137827704e6 0x22bc0e089f50d1a 0x9bc13b8273136e 0x7b204cc68d0e6a) (w 0x27d60cf86918102 0x1cd404c89fd914a 0x21bc4c4853c8133 0x237435186670f76)) (q (w 0x11cc0ac81a1094e 0x16ac4fd81ed085e 0x1eb43de810304ba 0x9cc45788a5038a) (w 0x2cc39a826f04ee 0x1ebc0898719016a 0x15c04c873d024a 0x260415f868d136e)))) (q (q (q (w 0x24d246ec2bf114a 0x26446e81230382 0x9cc13b826f115e 0x1a344db80570e6a) (w 0xac07c8a0a8133 0xa5c0b9825b0066 0x35c48680570246 0x246c1e7812c81f3)) (q (w 0x2364040821502ba 0x4b61378007122e 0x2d412d81e31235 0x229409689030166) (w 0x26dc02b809901f2 0x266346873501ae 0x2cc12d81e31149 0x53a07cc0e91206))) (q (q (w 0x27c2096c0e902ca 0x4b404882810756 0x24340c3818903b6 0x68419081b3035a) (w 0x4b619a80e904b6 0x1edc13888890f79 0x1bdc0d0812d0026 0x3e415f88a50f6a)) (q (w 0x6b40c781130132 0x108421480b304b6 0x240c05a842705f2 0x3e645281eb01d2) (w 0x4b625d81a10111 0x22920d9c87712c1 0x3e40d984bb0342 0x2cc05a825b035a))))) (q (q (q (q (w 0x239207cc0e91206 0x229402b800d121a 0x1c0207cc0f901d2 0x22a219ac81f087a) (w 0x229415f80f91302 0x11cc38c40f993fa 0xd2c1c343ab8f62 0x1cd6089850c8d1b)) (q (w 0x244207cc0f91141 0x3e40a7814d01ce 0x1436091850c90ef 0x25f40a780e910ed) (w 0x243a43bc0f90a1a 0x3e407380e91272 0xcc51a48af92fa 0x16440f788dd931e))) (q (q (w 0x243c14e81510256 0x25f44578151024e 0xa5c0f2490f81f2 0x243c481819f04b6) (w 0x25f44578151024e 0xad400948af81f2 0x78c14f822f02ca 0x243e106825b035a)) (q (w 0x1b42060c0c10841 0x1b8448789178582 0x48c070815100ea 0x3e404c8877115e) (w 0x22be073897890ef 0x2442487c0e91205 0x96a488c1231206 0xb04461491b833e)))) (q (q (q (w 0x15e451548c38102 0xf2c17b45e18bc2 0x6240ef837f0182 0x22c04682bd091a) (w 0x1784044836902be 0x6a40a8829f14c2 0x1c00681230a1a 0x165425f85970b16)) (q (w 0x6b4140890d0b22 0x5c403581648117 0xad40a581510056 0x240a0d4c90d052a) (w 0xa7c09381df91ba 0x264045813b0352 0x21c412681ad01d2 0x3e42c8859710ee))) (q (q (w 0x49c09181de8117 0x1644045822f053e 0x93407480f90b2e 0x240a045c87710e2) (w 0x4ee074806b00e2 0xa440a881a98d9e 0x3e40748aab04b6 0xe2a0efc87710e2)) (q (w 0x16d41d085cd00d2 0x232422f834d068e 0xf0c25386630c66 0x1c543bd889308e6) (w 0x1ccc3bc87850eea 0xbe42d5877d0ee2 0x108421389950852 0x198c4f142918032)))))) (q (q (q (q (q (w 0x1dec239845d1192 0xdec3bc87750e2a 0x240c14883b307b6 0x40c093812b022e) (w 0x16ac0a788a902a6 0x22c07c8aab135a 0xa4643b887101d2 0x12c0a5813d02c9)) (q (w 0x10940168903024e 0x3a41f783f507e2 0xa02025c3db0276 0x12fc27181b50af2) (w 0x240c03e84bb0b2a 0x12c2108427005a 0x89c0ef82910b2e 0x22c4d6825b1556))) (q (q (w 0x3a404c890d01f2 0x240a025c87710e2 0x96a045c053005a 0x49c14b8903131e) (w 0x3a4213808b1152 0x6cc0af812c8117 0x2aac0608151035a 0x34091850d041a)) (q (w 0x22e074808b000e 0x57c046848d06fd 0x76c2f0808906d2 0x7741408a6105ee) (w 0x12fc0e981870312 0x5440d6858b0b2a 0xf441e583d30eb6 0x48c286820d1556)))) (q (q (q (w 0x3a44868007001a 0x21dc438804b0116 0x96a044c09901f2 0x240c015808b8532) (w 0x12c074815100a6 0x22407c887710e2 0x12e07c804b053a 0x2262d586c50719)) (q (w 0x26d4391847f1041 0x3064c587fa811b 0x3e637585410dcd 0x12b2096c5ab129d) (w 0x2bc109413d8b22 0x191c20941b3853e 0x76e258879c83a7 0x5320efc29d03dd))) (q (q (w 0x1c5a109c8711186 0x26fc0a742918582 0x230c160887113ce 0x1e52109c21310e2) (w 0xb043d242958582 0x84c091814c853b 0xaf603a89168427 0x250a109c8710426)) (q (w 0xa44df4347811a 0x15fc19f8a0c86d3 0x28342c1437b8afa 0xdec2af83f905de) (w 0x87c1b9875686ff 0x87e2d185a10a4a 0x14e0f6805303a9 0xf0e0d6818112d2))))) (q (q (q (q (w 0xfc62088637070d 0x22621fac34b08bd 0x13dc271448d8a22 0x122415d85a8895b) (w 0x12c444685ac8577 0x13de1de85148913 0x1bda2afc09901f9 0x13ea2d0c7bd0866)) (q (w 0x10cc335433d867a 0x10cc38145cd8de2 0x10c441645e1885e 0x1bfa31bc5e10e1e) (w 0xc32323c803087a 0x852362c0df12ee 0x8b429b870f816e 0x49409481708a6f))) (q (q (w 0x18dc323880e8eaf 0x1df61a588508eb7 0x21de37e84310fd9 0x22f2116c22d04a9) (w 0xcdc4fc488d9206 0x10c43854337883e 0x10c441548939052 0x2bc10a48998e1a)) (q (w 0xff2461c25904aa 0x147429a43fd80fe 0x223228ec3bd0826 0x3a445481270246) (w 0xbb41b388609287 0x24fe06f893e929f 0x194a49cc07b1271 0x25cc23049618606)))) (q (q (q (w 0x25a62d5834b0962 0x25a44b9c5950fbd 0x1f8c31283bd0606 0x1f0c4f385910342) (w 0x5c445e82c108ce 0x49c48281231222 0x15ea488c18f0206 0x134417a84cd08a2)) (q (w 0x24440a8497785e2 0x5c423387469313 0x265616087929317 0x26de06780d50e71) (w 0xeea25fc2e1097d 0x10644d943bb85be 0x4fe074813e8833 0x26da2f0c5e10c8d))) (q (q (w 0x4c39f464781ae 0x104e24c84128e7f 0x1aba4b6c0d512d9 0x126c2a546af8936) (w 0x99e15f82668a97 0x2922243c2f5090d 0x13240fe49b3800e 0xae624d82b883fb)) (q (w 0xaea1bdc93d06f5 0x126c34142bb8312 0x26de2638a4a8d07 0x1452490c4991241) (w 0xafc43245158932 0x13be26284ee90cb 0x1cfa1f8c49d07e1 0x125409b473f831a))))))) (q (q (q (q (q (q (w 0x13fe24c84fe826f 0x1dfa090c4470241 0x165c09e4447892e 0x1dfe24b89e2827b) (w 0x254a4dfc49714b1 0x56c3b149538936 0x248e24c89228ec7 0x23ca3afc49d0ebd)) (q (w 0x126427b48f3810e 0x23fe3da88fe89ef 0x277a4f1c02914a5 0xbc0a749fd833e) (w 0x282e033860c93ff 0x2862506c4b109b1 0x28660a88a0f800a 0x27de01984df13ed))) (q (q (w 0x64a315c5ab0c55 0x7740ea4a21804a 0x26e20eec1e713c2 0xd2c3af49b981be) (w 0x1ffc181884a945f 0x28ee19084249473 0xc32316c5ab0c59 0x6841bd4a3d8226)) (q (w 0x37c108825a9487 0x292e4a783229493 0x16c2d74a4d91e6 0x294e02b88e494a3) (w 0x13ea285c50b097d 0x79252bc4e3061e 0xc0c3214a5980ae 0xe944b046438b56)))) (q (q (q (w 0x26e64dc801292c3 0x296e42584eb10ad 0x297606f8a7b0619 0x51a531c1150299) (w 0x299603d81eb00ae 0xe6443088a90645 0x29a606b814a94cf 0x13ca0c9c5ed0325)) (q (w 0x67c0b844f38cbe 0x11cc43f465f8ce6 0x37c07283f690ff 0x29c611b857c94db) (w 0x952539c3bd1241 0x290c12a4a7792fe 0x214a540c2090aaa 0xfda542c84709d6))) (q (q (w 0x3941294a938026 0x4c3354a95833e 0x2a5e41f8009001e 0x29ea18fc31f09cd) (w 0xd8c2d74a7b81be 0x29ec48a4a9b800a 0x119c043865f14da 0x22f409f890c953f)) (q (w 0x15044084aa58016 0xd2c2844aa9901a 0x16ae2d5887e955b 0x15c243fc04b04ad) (w 0xd0c01d40bf817e 0x24603c8090955f 0x14ba558c0dd04ad 0x4c0bb4ab3877a))))) (q (q (q (q (w 0x2ad62658009001e 0x1cfa55bc1a114ad 0x4c0b84ab9840a 0x2af62a087a29577) (w 0x253255fc4eb0ad9 0x28442bf4ac1855e 0x2b1603681ea9587 0xa7a563c201094d)) (q (w 0xbc12b411b8236 0x95a564c20f1506 0x2ae6017819b1572 0x104a077c0ef0501) (w 0xa412c4acb8866 0x6844f0402b8056 0x64e2ef8192959b 0x9e2567c0e304ad))) (q (q (w 0x21f45184ad18d6a 0x2b4e07484529463 0x2ad256ac1fb048d 0x17e255ac27104ea) (w 0x5ca2fcc40101ce 0x1d1a56bc0130012 0x1fd4009800f0012 0x2b6e103825495b3)) (q (w 0x1eb256ec8a5008d 0x1eec3db87af145e 0xd2c4094a2f8f72 0x11cc3a74adf8fe2) (w 0x1d4a570c6610ea6 0x2b8e00780130012 0x3c0098009002d 0x2b9e0ab86c695cb)))) (q (q (q (w 0x2b8a1c8c2bf0721 0x243124ae3904a 0x20ce419800f0026 0x16b2453c013114d) (w 0xafc4404ae9857e 0xfe61fc85609103 0x15ea18cc3bd0631 0x21122b0c4d1099a)) (q (w 0xe2c1c483030696 0x2bb64f0867295d7 0x2662577c3030715 0x180c4554999830e) (w 0x2bc623b86209157 0x22f2579c4a10b49 0x145a57ac14d022a 0x10e43104517874e))) (q (q (w 0x8945444af7886a 0xb3c2b8856d086a 0x221c2898af69513 0x144e2d685c30a4a) (w 0x149623d84770c4d 0x2772101c2230405 0x11ec57849dd8872 0x2bde29388c295e3)) (q (w 0x652503c1a3140d 0x45c3374af98042 0x2bf603c86da95f7 0x251a55ac1c51569) (w 0x1d40a6494780e6 0x276c51084d895ff 0x147c2824a2189d6 0x11cc2e24b01850a)))))) (q (q (q (q (q (w 0x2a263528a889607 0x7aa582c9670a09 0x2c260e68b0780fe 0x1c82585c5bf063d) (w 0x2140f64b0d88fe 0x1ac453e8884961f 0x4544ad4a7d90fa 0x21f453e895492b7)) (q (w 0xeee1b083ba92ab 0x18b2227c099089d 0x67c45e4a7d82ae 0x15fc19f84f89623) (w 0x12b60cc84ac9627 0x2c562888b0515d1 0x245230ac6150bc9 0x2c660618b178206))) (q (q (w 0x22f258dc0750db5 0x33c0a44b1d80ae 0x2c6c3668864963f 0x7ac1b48b1c9643) (w 0x2c6c0a7814d015a 0x2c8e069887c963b 0x2532592c2cf0c22 0x200c35a8b2788e2)) (q (w 0x200415382bf01a6 0x1eb42c6880b0b1e 0x7ec0698b208d6b 0x1eb435a8793101a) (w 0x25342c6880a8d6b 0x2a263088a889643 0x154211ec4730479 0x17ac2db4b2987ca)))) (q (q (q (w 0x2cae03381ea8bd7 0x1d458f88d915e9 0x1b6a57ac15d0db6 0x25d2596cb1d02be) (w 0x7ec4404975857e 0x162440689b1165f 0x1c8406982a50b0a 0x2cb435a88110f26)) (q (w 0xccc1ca46b58f5a 0xafc581433390c2 0x12de25b84d89363 0x14d235ac6b50eed) (w 0x2552581c5311652 0x1bfc57a872102b2 0xafc40084710ec6 0x1eb4153880301a6))) (q (q (w 0x2c6c33b49558b1e 0x203a594c6ff02a6 0x2c440f6495592aa 0x2cb603a81ec9623) (w 0x51c4ea80711179 0x20444aa877680e3 0x1d8c59485fc92ab 0xa9c40180d3057e)) (q (w 0xa1a2fec6b50f5a 0x200c37f875b02b6 0x2bd45864287901e 0xa1c3bb88030bfa) (w 0xafc4aa880d1552 0x203c3d68811054e 0x4640ae88b8850f 0x11c423f88010e42))))) (q (q (w 0x8ec4018ad10bfb 0x1eb415382bf0d6a 0x1bfc4aa880d01a6 0x2044407828704d6) (w 0x9c413a874a850f 0x178c328843e8ec7 0xa2404f80bc887f 0x2c8204fc2bf051a)) (q (w 0x1d2a05ec61311de 0x25f40cb81eb0386 0x2a045118aed0cbe 0x1f1c05e82cf04ba) (w 0x11c43d682a7057e 0x1ad4143858f1002 0x2f63bb88111006 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(17,6937391252185562137352696987500616),(21,101167351849095),(35,11677712446),(37,14429921343),(41,8633913992245572624550),(42,36573585135079579833532448),(55,1121523865060548665),(56,529886699529213650742514163798),(59,114363102445713),(68,227808473316528056540720521230),(69,842273747109200022),(70,1135026963334570077),(72,7674777876003038527624),(76,12416393279),(79,777460802746696892727100358698),(81,916177787583101432530488442964),(94,9298253505519292170272),(95,299612925157463746132197179424),(96,9298248997517256466510),(105,95),(119,1116994424494424089),(124,1135040156668993653),(141,6936818042713054355603),(144,9187568539678377894089),(150,299616551934913580619765579808),(152,56825896802486888877424785),(154,25942769225122153660684405521167855158816384720922),(155,12618009843415447429145),(156,262474119589653374185372729350),(157,968374534997680271),(158,968382784086392978),(159,100615448510550),(164,720662262109593742),(177,9150625517433354133702),(179,80273610948643),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,220458792681506),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(201,3689592037711708176390),(202,161635054706694),(211,8523413684433464967302),(212,968374536876736655),(213,1035927981128999046),(217,56826413423925238221193367),(222,3689610052110486093834),(223,3911160132179350274058),(232,1053944579064430763),(233,2332717293200714834256562932154390),(234,1053944578930204810),(235,1053944579064422538),(236,103915594293390),(237,8486321992267675230262),(238,1067481767030939814),(239,842269348727054478),(244,96218677100583),(252,247607957310063223078268256262),(254,297140974714950986839901093940),(256,480499473734255568198226914068165044748317),(257,36272091640017462015500322),(265,102816552321087),(266,1089973376486105234),(269,8929206035155875692742),(271,4237642504136466479389822913818292476390613026),(272,819741454247182390),(278,1103483076057931942),(280,3449191),(286,104575662488404121520398365),(307,1441184319908610073),(316,14020088512500852293692),(318,136351858475160),(319,3449203),(323,1135043459902029910),(327,3468267141473241481242),(328,100066027626524),(330,119858981978175),(334,138550679928895),(340,11585118260682304167978),(341,981868288160776225),(344,963865984279191577),(347,6973711528656550731867),(348,34760417753075723381891134),(349,76473561164692741804105885),(350,100067303350335),(353,100615380688935),(370,14794739153262386675778),(387,1121529912375042229),(388,30226724537062932370325538),(389,247614002861602096447494873094),(390,100616052621459),(391,127008761258150),(392,1878064824006098994),(393,69823878752919380542677186),(394,8929264583050610270409),(396,111829918476942290041921591),(399,8523413693231168536710),(400,1035941177416278150),(401,1035945575462789254),(409,995409330659524750),(410,9150566928848098377817),(411,70428415467721786926940354),(412,977399328853983289),(414,136355079921832),(416,977373487780929670),(419,138553096110173),(420,1121523315976560841),(425,12175256455500821782538),(426,921139219441970303187357958226),(427,6775141880085588885621298107613254),(429,1026938926433427591),(431,299616854830487293131156373538),(434,579422437386256546727319519370),(435,1053962173263995018),(436,11745288327),(440,1612348596895367238),(442,819751349784854582),(445,1121530463070388391),(447,623997044361362754161677336743),(449,1094493471136735379),(456,11437499272096421175334),(469,837755298839748666),(470,8412670175645416308881),(476,1094493471136465043),(477,8080624277619236724887),(481,1053944579802652841),(482,12470404365078758055954),(483,1842040973782655010),(490,1089990970954121427),(491,981902380739747986),(492,1089988771796639890),(493,1089990970819895442),(494,1089990970954113170),(501,12214984758),(504,26599578134329822517215302),(505,1842038774759366690),(506,104576031423286146071388186),(507,7158124910807975280774),(508,1135043461982658745),(509,1040449725315760270),(510,114363102257291),(511,73752592536779443454320793),(513,125908511481958),(516,34760417784597621097512998),(518,14351864145614343323654),(521,12618090910408166268950),(524,119861331779735),(543,2434136767347830231678982132613144),(546,129204361674891),(547,1504255607157899278),(548,8412692696941886718105),(551,100617260572735),(553,1040432681274695830),(561,8523422700980246069390),(562,128107534688406),(563,13893132463),(576,2515266406971510306941989988876316),(578,8412710713539151020189),(579,1139547610359202005),(580,34760565381074805980643366),(581,14757656497436332810258),(582,4612167960768430080062),(583,1094495120471548054),(584,70730204160228680669446282),(598,1121523315976298665),(601,100066363940918),(602,500916249595990120877827675837286534676546),(603,108211921663782136115421222),(605,8486470663288824971407),(606,16242229475),(607,16242262243),(626,6899906540717149864070),(631,299613227610234533880162320418),(632,100066363097116),(633,36271648864116496652468258),(635,34760011924705551143452694),(636,128108541313192),(637,136355079848104),(639,12618090910408166268998),(645,16242204843),(646,118210050654355),(647,511805285337479959051515661745160391819330),(649,551277541155831907008869210679165036511264),(650,27808651550416138681237526),(651,1657393389329195085),(652,118207567044679),(653,138554371817676),(654,284755831186615783449415794710),(658,123315045737123898500644930),(662,114852565067372739238002739),(667,134704335896755),(673,13355924648406880313355),(674,11678261401),(676,7707625170971151912696707281289250),(677,103367400792108542938767439),(678,13724918087124272185396),(679,13724936101522781667380),(680,13724936103172250435636),(686,1135043461982863572),(687,7969714099905612644415),(688,16711983320),(697,63145348290970495287153816260730904605),(704,1116988371072901145),(718,1139547609419415733),(720,9150422813659485626426),(725,240187873930720264126225162266),(726,28454928446),(727,8486466158039661658246),(728,1089990971155439762),(729,14499438098204019736582),(730,14647012050793696149510),(731,213311967100962),(732,14942159955973048975366),(733,15089733908562725388294),(734,224856839192610),(735,127008760782983),(736,3449143),(737,3481969),(738,3579091739247529934880),(739,3547451),(740,309517352055422027111600873532),(742,74959009283906837427200087),(743,3350799),(744,3547417),(747,3318043),(748,3350811),(749,3514653),(750,3547421),(751,216060746170402),(752,117657945710681),(754,28991799358),(755,222108060123170),(756,96218006110347),(757,162184676409378),(759,59485042142221567771490253207658119174),(760,963870386017198219),(761,3724368744495445259213762556098501381221564482),(762,111612175433867),(763,2974031),(764,968357492902936600),(765,136349642858551),(766,64683176616072501946662966),(767,1040455773166624934),(769,3547447),(771,3383611),(772,3416379),(773,100617059156103),(774,10335928343),(775,80273610948675),(778,3468267142023601274906),(780,3547457),(781,3187015),(782,2028448957264014187361744988487686),(783,1630361895557636173),(784,14942313105852063088706),(785,80273610948709),(786,1035908187906162790),(787,15052993570294320398402),(788,1089951383434608754),(789,309517654397539365418002808861),(790,309520072249178594676352221213),(791,3187019),(793,3383631),(795,136349643120727),(796,3481935),(797,3514703),(798,3187027),(801,299612622593935916802236678166),(803,84122774093878),(805,3514711),(809,29319698144468883111936022),(810,3416411),(813,3514715),(815,7158165463547801387146),(816,702641815480746012),(820,113810192154763),(821,1116972981198831736),(823,113809990828177),(825,873799495061913738),(826,13872514559911175979064),(827,100616052613262),(828,3481959),(830,13577366647034503503951),(831,14056855885013754511392),(832,3416427),(833,32342381650910976496230442),(835,1058448728514674830),(836,1053922586415644778),(838,100949253964441708053258310),(839,13651113095330943262770),(840,11745411207),(841,299612622926008835875686055961),(842,842269348726947979),(843,113259362132049),(844,3383667),(849,15705358563),(851,85770296361021),(852,927841585306673206),(853,1116992766971658265),(854,12215238750),(855,100949254004974105169363023),(857,14020088505352482938909),(858,117660227911766),(860,3579091739248066953278),(861,3579091737048439570464),(862,4612208495364099768382),(863,27918057534),(864,12322848430735546228806),(865,37782510954694209008042013),(866,100616455323795),(870,11745214507),(888,684627416971264024),(903,1089987120784113843),(905,16308879423),(910,37783396497499936804028478),(922,118208238690451),(924,819735405792378934),(926,837749804301860922),(927,1026919683100868776),(928,4464575988282283245624),(929,11806195462790361382941),(931,927821796849270862),(933,963869287847886934),(935,981864992377716826),(937,80273610948704),(939,986394982230483078),(941,136353804386393),(943,284757342233196325944452268046),(945,9187442420744721891414),(947,8634058125577939419334),(949,1135006073687965820),(958,9298212923638247186507),(959,1585320401323024416),(1002,11806479223652149010464),(1003,124806851911818),(1011,819754099772031030),(1049,1035926881885814886),(1068,1504255607157899334),(1069,196819561537603),(1070,196819561537571),(1071,1026942225639678146),(1072,113813011112078),(1073,3383655),(1074,563001634427650090),(1075,136354877743200),(1076,1117019161626460249),(1077,8486186887577254764633),(1078,932357836364963985),(1079,3449209),(1080,12215238719),(1081,13892706439),(1082,1657384043480358991),(1083,7896134288640320413774),(1084,299616551934922587820161171488),(1085,1693419988130259032),(1086,27716730942),(1087,968374537145204799),(1088,423371354281492506),(1089,4464634535077439062072),(1090,3579091739248066805792),(1091,3579091737048506679328),(1092,4464575984982540206105),(1093,102816082665614),(1094,6752183951195412414550),(1095,4464634540025644253246),(1096,9150625517433353994438),(1097,1053925882802675799),(1098,240187873635572358946872336410),(1099,2629947),(1100,1089954680358510679),(1101,28723363902),(1102,13892968618),(1103,13892968614),(1104,12483739711),(1105,8486470663288824971398),(1106,12483674175),(1107,8929251051358054056050),(1108,118209782169742),(1109,1950125162796302374),(1110,120406792102030),(1111,118209245298823),(1112,1044962122311065775),(1113,1121523864993988761),(1114,932356186829086859),(1115,10738679823),(1117,113811198836890),(1118,963850593868234838),(1119,100065155334198),(1120,1134987380043858044),(1121,8929061902373466046630),(1122,3514721),(1123,129204361478283),(1124,3383643),(1125,2892123),(1126,1134987379708313724),(1127,837755852756664378),(1128,30226244885683271100694562),(1129,1040449725382910154),(1130,28186492990),(1131,69521315270132641979064454),(1132,96218006102151),(1133,1026919682832433320),(1134,73148055835466941607329927),(1135,3449175),(1136,3383639),(1137,3088727),(1138,873794546387083410),(1139,1117010367546572857),(1140,1040432131183337622),(1141,1117010367546597430),(1142,2892119),(1143,3416445),(1144,1121530462063755417),(1145,8634058125027579388042),(1146,136351656443961),(1147,14315123807345938333762),(1148,87971266240659),(1149,102815075868819),(1150,284755528881373903497283764250),(1151,837768498281513018),(1152,9597706318),(1153,7932924192900087103622),(1154,102814740168794),(1155,129205167055014),(1156,96217603424395),(1157,102816082477195),(1158,14430003350),(1159,968374534997622918),(1160,56523739179596072250032191),(1161,12214599743),(1162,113811198787734),(1163,12214992959),(1164,102814606057614),(1165,824256600088952967),(1166,127005875363982),(1167,2892111),(1168,27506309415048039130251290),(1169,34760011924706101771681818),(1170,2941271),(1171,1040432130981970062),(1172,8929260079443331440723),(1173,138548934582331),(1174,1035930179346415677),(1175,138550143320125),(1176,15503745190),(1177,1612355193964904486),(1178,95667310641286),(1179,1053905541636317280),(1180,12550791307),(1181,113812004266123),(1182,16711983288),(1183,102816686727315),(1184,842274297670213779),(1185,7932942225440269975638),(1186,14295900304),(1187,1040445877024596103),(1188,86321998798998),(1189,118208037339289),(1190,1711436585058926652),(1191,8634058125027780444298),(1192,1855549573910167608),(1193,3948017612972844769342),(1195,1630371791766306890),(1196,9298280542513307254996),(1197,87971467501707),(1198,13872496542212319518776),(1199,3416435),(1200,31133418919791602167971862),(1201,113810192121991),(1202,11745222752),(1203,3481963),(1204,19109822912278910582534009236425588762),(1205,113261442883662),(1206,10268844167),(1207,136352528539703),(1208,13651108582383788974135),(1209,13087760490),(1210,11585073225236054728730),(1211,136904567341208),(1212,96217603424391),(1213,62870083174197565844455560),(1214,11745247375),(1215,873796744135131270),(1216,102266326605882),(1217,133602676686911),(1218,13892960399),(1219,1695887),(1220,56523739179593322934091839),(1221,6457112607209724887118),(1222,13892731023),(1223,118211594215559),(1224,114363102478511),(1225,96217670467723),(1226,117659958689855),(1227,100616455241779),(1228,136351858401432),(1229,114363102445743),(1230,13872496542762007986201),(1231,9187577553475574890696),(1232,12765709902292852490266),(1233,1914089222441615402),(1234,113813011087535),(1235,1035929630799093894),(1236,69519986937908557633470598),(1237,8486326530506415587462),(1238,1094477526070509718),(1239,136905573728361),(1240,29319919523412165397839901),(1241,1089998115900416135),(1242,1134992874514653275),(1243,37782953631507185939152930),(1244,8412544060559849750675),(1245,37783396492988639521259576),(1246,3468402267056396288026),(1247,436899747296043070),(1248,240188780772735502628699062304),(1249,2028466290842674116885172300431366),(1250,11806479191216153165853),(1251,29319698112943136233275424),(1252,29319845736440270149648410),(1253,1693419987324829721),(1254,84122707042446),(1255,827009236169686802115452338255),(1256,1657384043413250121),(1257,120407261945998),(1258,693638465322098827),(1259,4612122917624927993888),(1260,783711007826690187),(1261,1612355193965133894),(1262,106389936675054051289276448),(1263,8929061901822569136274),(1264,11745411211),(1265,118211594018951),(1266,1855551773738893372),(1267,842273196279382070),(1268,113811131588747),(1269,10335993889),(1270,10335928353),(1271,3468267139824309649430),(1272,9187505488733838868674),(1273,3579091739248066805785),(1274,12282355847),(1275,128106460790951),(1276,69521204589670402503540930),(1277,85221144526906),(1278,73146875099735434166681735),(1279,91819959500935),(1280,1044962122311065769),(1281,1121523315976364201),(1282,70126220951341723301773506),(1283,1040455772629491847),(1284,4280162592940142247998),(1285,10334953487),(1286,13208386729564038815782),(1287,981886983818403975),(1288,1711502556964552764),(1289,74961333870937287085834423),(1290,118209178165311),(1291,13356577675302262276170),(1292,8043618171440029876359),(1293,12322888965331752706122),(1294,12987449133546267672608),(1295,1040450275608510671),(1296,13209192881593852379190),(1297,133603012305043),(1298,11745214503),(1299,12175256455500821782571),(1300,289708195769706060924267692066),(1301,1044962122311327951),(1302,7932973744041195815046),(1303,40213893525859272070707472436092682254),(1304,4612208487667383910460),(1305,567652471836953652352421959925243681923154),(1306,73148055835491134084399250),(1307,100616992120970),(1308,9298194954321929101383),(1309,69521204589668203077222534),(1310,100616052646035),(1311,1666466560019808338),(1312,87970997739655),(1313,9187577528183787217063),(1314,100616052523143),(1315,10738581527),(1316,133602945056915),(1317,4746653365566915461945481910894726),(1318,4746653365566915461932287771361414),(1319,12550783066),(1320,69521130766643865874161798),(1321,873794545380376715),(1322,16979968063),(1323,1117019716348870822),(1324,788221204657979531),(1325,1135043460975263849),(1326,101167351988371),(1327,67963555842068352477073370509482319890),(1328,1121523315976626377),(1329,87971467477131),(1330,96218006077579),(1331,69520872489715433678684294),(1332,100616052621465),(1333,118761684885575),(1334,7158160955548516860042),(1335,972895730301067417),(1336,1121523863249158325),(1337,34759975017706604842237978),(1338,14020088512500852416604),(1339,58639691477378641496719494),(1340,3579064710502537543712),(1341,101167351947411),(1342,309520072249178594676352196633),(1343,12550783082),(1345,1094477526137757862),(1346,1117025763930816617),(1347,205065629892642),(1348,560805946174095097790241645735635690209312),(1349,11678261405),(1350,309517654397566396361548759069),(1351,136905573728345),(1352,136905572950073),(1353,4624869764775942602002249773301894),(1354,828762948696924295),(1355,1116991675178483832),(1356,9187505488733100589209),(1357,8671005660219421343883),(1358,11806479191216354689056),(1359,932346290217803914),(1360,1139547610493149365),(1361,123314123368387317909225538),(1362,878302542450212950),(1363,127008761233513),(1364,9298249001915302977622),(1365,842273746773524627),(1366,13355924648408021327914),(1367,1049431082355728518),(1368,968375087236792473),(1369,13651113095330339184727),(1370,75264303263144142135746731),(1371,9150625516330956480680),(1372,68915671629080378624761991),(1373,564559297457987292910505246854),(1374,9150404784419448447030),(1375,1693419988130259000),(1376,1711436585058926621),(1377,114857140314817161924935740),(1378,96218677125259),(1379,11419330893278696252371847398253531304020580499485),(1380,1094477526137757831),(1381,103367622207080622914215958),(1382,127005875363979),(1383,968375087236792467),(1384,37783396492988639789695036),(1385,1040449723772100783),(1386,93695994050526330485137430),(1387,68915929865476964667949194),(1388,927840490828922958),(1389,828762948898177171),(1390,12483674206),(1391,981897975645864011),(1392,8043483057952845250653),(1393,98967590600800),(1394,1026919682631073936),(1395,684626314707345437),(1396,28454928443),(1397,6774904233074746505169469876854798),(1398,873799495061987494),(1399,100949106390486919353589774),(1400,122408351372412926619615298),(1401,114852565071879088047095841),(1402,963866538062061654),(1403,6863017558368784269427),(1404,161635054706711),(1405,113812004118673),(1406,963884131455983702),(1407,96218006110353),(1408,109411734751287555192741939),(1409,921139219441970303187357696050),(1410,1914089222441812010),(1411,113811198918795),(1412,129206509232267),(1413,8523413693231168536719),(1415,113811198886023),(1416,64684283645923847211925590),(1417,9187577555124976287912),(1418,4612167957469895024682),(1419,113811198754843),(1420,113811197747223),(1421,117659489394774),(1422,117659489534038),(1423,720662262310920334),(1425,3383358),(1426,34088887451680),(1427,14020088504803062931516),(1429,11745443855),(1430,11745411217),(1431,4243174508307478405146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdea2f1c1150cbd 0x181c0d286b11422 0x40c08a828b117a 0x95c12c807103e2) (w 0x9dc06b85fd1446 0x56c39086ff0db6 0xafc05e815302b2 0x204415388030476)) (q (w 0x1c635a82870f5a 0x1d40af80630125 0x12a436d87210736 0x232447788c50ae6) (w 0x184430986170c0e 0xafc12e8763059e 0x1eb415380d30d6a 0x11c4038880d050e))) (q (q (w 0x28c2031c8111006 0x18c5768a430a7e 0x1f1c2c9880108e2 0xa9c40180d3057e) (w 0x1ad414387ad1022 0xda44bf40638eee 0x684229825513c2 0x20242588b148127)) (q (w 0x7b40f581a10372 0x18c40586db00ea 0x34c35a87ad0eee 0x18e038880d1022) (w 0x1d458f85e3028d 0x1b6c13b877701ae 0x5640ad87210dfe 0x1f1c143806302a6)))) (q (q (q (w 0x14d2031c8030d6a 0x34445e40718962 0x295c2c284be817b 0xa1e35a83c30342) (w 0x12c415185eb1441 0x18445448231059e 0x2024275887d11aa 0x8ec15f8749100a)) (q (w 0x15ce3d6880f0d6a 0x9742c3880b050e 0x18c2cd880301a6 0x1b3404f42878eee) (w 0x28843f684b100f2 0x1b6c28985ed074a 0x1f1416385e70bbe 0x1ddc11d8749100a))) (q (q (w 0x171c13484eb0d6a 0x34c46a82310bca 0x15cc40187ad057e 0x166c40180d31012) (w 0x1f1c0494513901e 0x161c40585130d6a 0xa1e3bb8063050e 0x136426b80250b71)) (q (w 0x1414284851f06a2 0x1a8458181ff050a 0xb3c13385bd0bce 0x1844340895f0462) (w 0x12c443e86bf11aa 0x16142c4880d1002 0x1d2440287c51012 0x1eb42b1859b057e))))) (q (q (q (q (w 0x9dc37f825d1016 0x2bf418f42858d6a 0x7b42c284bf0b7e 0xa1635a82850342) (w 0xd4655085591625 0x221c44283a71545 0x160c0fb84290b7a 0x13a427685311412)) (q (w 0x63c1bd84d90a7e 0x1d2440287c51186 0x1afc4af880d0d6a 0xafc40488d50462) (w 0x60c1a8437b8f5a 0x161440684b106f6 0x200c06986b51012 0x161c40582850126))) (q (q (w 0x1ad43e38777050e 0x2802031c06301a6 0x5740a74285836a 0x15c41f4854e850f) (w 0x1a84581437b8ada 0x51c08a8b108a27 0x1ddc06b8075163e 0x56c39086ff0db6)) (q (w 0x1ad4031815302b2 0x8bc12a40639006 0xafc43e454f8452 0x6e403a81ea8ab3) (w 0x178e0cb88c28ae7 0x17f60a98b1d0eed 0x181e39685410e61 0x105a309c263059d)))) (q (q (q (w 0x11a30bc2d305ae 0xbe41c9465183d6 0x1b3623886dc8727 0x1baa3b1c4710b49) (w 0xe8432948b982c2 0x7ba17dc2fb085a 0x10bc3744955810a 0x11fc3754a01894e)) (q (w 0xe2500ca010d92 0x11c45184a118686 0x17ec35586f49443 0x28c60cb81ec8d57) (w 0x290e0c6800f15ad 0x229a540c2f909fd 0x5c412a483b9076 0x1b3636686ea914f))) (q (q (w 0x11e623e84790c4d 0x15aa0cec19d1185 0xb3a23ec4c9098a 0x2ac21f9c47907e6) (w 0x1382461c25d03e2 0x117a270c2e105b6 0x1afc2e2865506da 0xf1c292436d88de)) (q (w 0x2a864eb87a49513 0x168a453c175114d 0x16cc2e54aa38446 0x16d42e9810e8b67) (w 0x172e0ac86c88b6b 0x1fe22e9c30309b9 0xacc56c4ad78a22 0x98c54b4aed8e3e)))))) (q (q (q (q (q (w 0x4544ea4afd8fce 0x10b41d0888693ab 0x7ec1de8534961b 0x1d343e488d09623) (w 0x11c440d4b13902a 0x12c42044b1d90a2 0x2a9c43a44098606 0xedc30e4aa785f2)) (q (w 0x211455f884e8c3b 0x1edc55f87bc963f 0x3c004874e957f 0x10f43fe40138026) (w 0x205c0094b218dfa 0x2ca621e87bc8027 0x2b922cec2710b39 0x2b9c3644ae58dc2))) (q (q (w 0x1c4421e885695cf 0x2ca659486f69663 0x1ffa599c47f0e5d 0x204259ac71f08fe) (w 0x215a59bc7110862 0xe945904b339666 0x1c2259cc4a70952 0x55c38f4b3b8862)) (q (w 0x1b3435c41578dfa 0x207235cc75b0d2e 0x1c8c410874d0402 0x143a100c7c9103e) (w 0xcc451450f87da 0x109259ec259084e 0x47c2344b3f82c6 0xc5c2018b3e823f)))) (q (q (q (w 0x181c43d8728967f 0xc541dd88d28c0f 0x58c448833d143e 0x134c18b84031456) (w 0x10dc313416394ae 0x2cfa18ac3a70752 0x60c0ce433d89a6 0xeee18b8424833b)) (q (w 0x3c0c680091575 0x254643e89509577 0x143a1d5c3ab0f5d 0x223c35283a70752) (w 0x13ac43e8887110a 0x2ac429d84208a1f 0x144435e4b3f81ba 0x2d06449880a8d7b))) (q (q (w 0x1eb2334c1150cd1 0x5325a1c6f70862 0x3945204b458252 0x2d262a0888e968f) (w 0x4ee09d80e9029d 0x55e44289bf02ad 0x1cf427582bf12a1 0x26ea5a5c6250cd6)) (q (w 0x19ac39e88cd057e 0x1f40a84b4d8c52 0x2abe0db8aae969f 0x17e243fc0e910fd) (w 0xafc14545f981b2 0xa3615f828c8517 0x2a92144c2bf0511 0x10044a14aa58022))))) (q (q (q (q (w 0x127624e8aee9287 0x8f2346c49b0d19 0x57c4ad423d8926 0x125e24b89dc92b7) (w 0x6f2279c4c509e5 0xafc14741bd82d6 0x277624c8aea851f 0x18520fcc16d03f1)) (q (w 0x124c0e94615857e 0xdfe49e837e83a7 0x80224ac4951401 0x545524201902a) (w 0x2a9615f8ad49403 0x14721fac49b07e9 0x124c51044998932 0x39406f81728927))) (q (q (w 0x1fdc060887a8937 0x4ac46e89428a3b 0x28d20a0c0e90282 0x1b2243dc9e3005a) (w 0x18a2364c6dd08e6 0x241457088bd11fa 0x228a46ec1270206 0x2cf247ec4bb1432)) (q (w 0x240a387c2570e1e 0x53c0288a5d0056 0x20a24f1c0e90296 0x2b7c3af4a198a22) (w 0x28ca3afc7f11026 0x1d4a510c65512be 0x12c424c4a3392b6 0x16862d087ac946b)))) (q (q (q (w 0x2b563d784750e31 0x11a2575c5cd1695 0x26ec52d4aef87de 0xd1c5684b4b92a2) (w 0x2d46416882b105e 0x104c5a9c3031031 0x185c3e24b55882a 0x2d5e23881d28c2f)) (q (w 0x4b25acc20d02e9 0x1ec2096c6cd01f2 0x122a3d6c7ad085e 0x2d2c542448b8006) (w 0x24c40494b4b92a2 0x150453e4b5b8342 0x1e243bd86f30e2a 0x2a6a53ec785008e))) (q (q (w 0x10bc4084a9b80fe 0x143c4254b5d905e 0x1ef405f87b096bf 0x1364012830a817f) (w 0x67c03d894296c3 0x12c10682590cbe 0x100450080e910fe 0xb6c1758a1296c7)) (q (w 0x7ac0dc828c85d7 0x2d960e281ea9427 0x58a2f1c1830bc5 0x28ac2ff833d0362) (w 0x14e02981e682c7 0x1d2c54b842f15c5 0x17fe3d687bc867b 0x24ca3d6c473103d))))))) (q (q (q (q (q (q (w 0x1372515c2f9031e 0xecc17c85350586 0xfd2161c421084a 0x424239877f1196) (w 0x2d9e1068ace9197 0x278a563c47f158d 0xb7c1754b698096 0x12c416142eb85ce)) (q (w 0x1edc5a487ba96d7 0x8445674b6d8f7e 0x1b603688c696df 0x1a9438684eb0ce9) (w 0x21f421e88691662 0xe9424e46759696 0x2dce13586f096e3 0x1b3c4ad892f14f9))) (q (q (w 0x24fc3ad86cf926a 0x2dd6091830c94fb 0x1c443848b490e19 0x22945a58b7784d6) (w 0x2dee06f8aaa96f3 0x2de453e89a70d9e 0x24e45b949a78eb6 0x165c4d3875b025a)) (q (w 0x1c4413c870c825b 0x2a12162c26b058a 0x15bc2b88aa90826 0x2384477886f058a) (w 0x198c33286670402 0x30c0af8347094e 0x8063ad8151029a 0x1d6c100811711b9)))) (q (q (q (w 0x269c09680750b2e 0x1a5c07c8878825b 0x9740a8891500ea 0x4b449f80df0246) (w 0x1bc2096c9a70eb6 0x25f40a6812702b6 0x8060a98b7502a6 0x9ac38889d70e01)) (q (w 0x4b42cb875b0cea 0x2d32096c9a70402 0x1c644ad815f147a 0x1bdc3698ac704d6) (w 0x1ecc3d3873b0f76 0x4b43ad82bf0f7e 0x15be5bb8674858b 0xb1616286658eb6))) (q (q (w 0x1992333c15b0ded 0x4b41628667057e 0x83c4d489ac825b 0x19962c8812c858b) (w 0x2fc238858f0f5d 0x1edc37b826b09d6 0x2d7a05fc2bf0f7e 0x199456e48798fd2)) (q (w 0x22144ad834691bb 0x29f65b98aea934f 0xe5a554c15f0619 0x29f2525c0791496) (w 0xd1c36689a71552 0x2fc44280630b1e 0x2bae3ad812d0cca 0x1b344d3811314f9))))) (q (q (q (q (w 0x2214575858f068e 0x1d6c3328063017e 0x1f435c4665825a 0xe6c1c9406b80d6) (w 0x30c0ab84a5082a 0x5340a7808d00b2 0x198c325806b14c6 0x2d143ad887d1136)) (q (w 0x1d4573406b80f6 0x29f406f8a3d029e 0x199c15f88dd00d6 0x19940a9859100c6) (w 0x834367406b825a 0x1ac379843d10fe 0x26aa096c06b16c6 0x87a0abc20d01c6))) (q (q (w 0x2174382870b0a22 0x10d44348b3110b6 0x8c42b48567087a 0x19d42b7868b0d62) (w 0x165410fc87d11aa 0x2da2096c591025a 0x1b4c563871902be 0x1cec3dd8b290cce)) (q (w 0xafc3df87b30f4e 0xa9c2a084928727 0x2ca459883350e1a 0x87c2c9856f087a) (w 0x199c05f421f8726 0x2b7205fc2bf1652 0x9ac3a04335825a 0x21e21c9c8190e02)))) (q (q (q (w 0x11f42c7839308e2 0x149c43e88850d4a 0x25f405a84ba894b 0x3a40a7814b010e) (w 0x2fc19a84a502a6 0xcd6096806b043e 0x189c25087d50b79 0x184435885170a92)) (q (w 0x2ba4153887d0b86 0x21ac38286ef0df2 0x10d421c8b291662 0x87c05f8335087a) (w 0x2762035c06b025a 0x24fc49a40bf824e 0x2fe06b8099017e 0x2b1c330897d050d))) (q (q (w 0x188c0b3860f119a 0x35c49f890b0c52 0x4b603580bf0132 0x54c06b897d029d) (w 0x2fc096893f043f 0x2232096c06b0132 0x2fc06b893f1216 0x1ac04c812d085e)) (q (w 0x18945a488cc817f 0x2fc023412d8c52 0x1a9449d851c850f 0x2d2a19ac87d0d76) (w 0xcd4096894104ba 0x4b614380bf00d6 0xcd60a988fb043d 0x4b6143806b025a)))))) (q (q (q (q (q (w 0x12963ae87dd136d 0x234225dc0dd1119 0x150428b87610fc2 0x10e421a84c90aca) (w 0x1526288871c8a3b 0x15a6404880b09d6 0x152654285491099 0x2c7c2de852514e9)) (q (w 0x130c0f88ab104ba 0x14bc299816f05b2 0x37421083b30a92 0x10a43ea851d0ad2) (w 0x1a2c3088439085e 0x257c43e86b10d4a 0x3745b5451d8d7e 0x212c42a8b5d10a2))) (q (q (w 0x257c21485950a3a 0xcd446a82310d7e 0x1ac05f812d050e 0x4b656e80bf8b22) (w 0x1b4c143c0751399 0x15a615f854981ae 0xa9c2a085210b45 0x223a2b7c84b108e)) (q (w 0x13ac42d885d1452 0xe9c1d4847d0ade 0x1a94358823104d2 0x23545a58887110a) (w 0x28f410f456f90fa 0x1a940a981590c0e 0x15a45b6887d0ade 0x15be03580bf025a)))) (q (q (q (w 0x170e238867f0ec5 0x150416782a70f75 0x230c29946078ace 0x2c4a332c7bb157e) (w 0xa9c24985a508f6 0x1f542c986070cca 0xecc21c84350a3a 0x18c06e84290842)) (q (w 0x1ac43528611085e 0x124e35f895f10fa 0x147612d80b713bd 0x124c153854115e5) (w 0x24cc42587b7108e 0x21f446a86b10462 0x14740c7842505f2 0x18c06e84290842))) (q (q (w 0x15bc0358569085e 0x2292249c12d017e 0x2c4a2b4c2bf0a92 0x11dc1d487d50b1e) (w 0x221c4eb861108f6 0x1d022b7c87d110a 0x35c1434607859a 0x2d7a303c6070dc6)) (q (w 0x181c2b787e91082 0x124c2b48527025a 0x2cfa2b4c06b017e 0x130c468456f8132) (w 0x216c42e84d70a2e 0x2c9a28bc7d509d6 0x1edc40c8845054e 0x181c10f85168c0f))))) (q (q (q (q (w 0x184434586b10462 0x10e421a887d11aa 0x374214842505f2 0x96a28bc42f00c6) (w 0x8c4499818f0a76 0x163428b884b11aa 0x109417c8383025a 0x15bc06e8421079e)) (q (w 0x15a4214842f00c6 0x1ae03580bf0926 0x1aa05fc9a91555 0x11cc0e9412d8b16) (w 0x124e23383f6879f 0x80228bc07502c9 0x28944444201866a 0xe943d5899b05f2))) (q (q (w 0x1b4c34980750736 0xafc3db86f704d6 0xafc09688a50a92 0xafc2a48b28866b) (w 0x87c08987188a77 0x54c333815914d2 0x4b4452853b066a 0x14ee0238335857e)) (q (w 0x198205ec0dd0179 0x1bc22a4c123022e 0x1084031456994d2 0x240a2b7c429085e) (w 0x1bc2303c125027e 0x1fda05ec0ad017a 0x104c17c850f1336 0xe6c23e8617082a)))) (q (q (q (w 0x221c35d86a50c96 0xe4a287c87d1136 0x18c2cd850f0b12 0x30c06b875b0b16) (w 0x1ac03d81511152 0x1dfa1c9c53b066a 0x9a4514450f88e6 0x216c42e8741111e)) (q (w 0x11f446a823109d6 0xdea23ec87d0d4a 0x99c2de437b950e 0xe9c1d4847c8ccb) (w 0x14ea1d3c887110a 0x15c006801111ca 0x4447243938726 0xfca23ec057001a))) (q (q (w 0x221c44286110752 0x28ac28e43f390fa 0x38c1c1856f084a 0x12ee25d86f08ceb) (w 0x10bc21e80630cea 0x235411883a70852 0x105406189148ceb 0x1fdc03c839705f2)) (q (w 0x1aec325839b0dc6 0x19fe031889b110e 0x38c35d89150fed 0x4c4371467f8cfe) (w 0xb3c41987290542 0x196c12e826f047a 0x65c56788190c22 0x2dc1e8887d1136)))))))) (q (q (q (q (q (q (q (w 0x15bc28e83b30156 0x21a403180dd0706 0x1edc33f8429085e 0x1ac2c586750c4a) (w 0x1ae1c9853b066a 0x23241cb86631439 0xd14490846105f2 0x5fc07740ab8b5e)) (q (w 0xbac25d88a702f6 0x2f444640b78802 0x18941d3842f087a 0x292c2c68928817b) (w 0x1b8c3fb80790156 0x206444386bb0736 0x2d4056856f0206 0x19d4404806b017a))) (q (q (w 0xcd429d8393025a 0x1ca449683f28157 0x2b42b780ab023a 0x1d6403580bd016a) (w 0xe4c33a88310fb2 0x152055c12d066a 0x15bc0558acf04ba 0x2cc05680b5025a)) (q (w 0x1ac1c98335017a 0x2ae0a985e880d7 0x54c055815b0ad1 0x1ac0a9853b061a) (w 0x80410f8a7c8157 0xd0407d40bd8a76 0x65c03a8ae701fa 0x29c51e8253029e)))) (q (q (q (w 0x97405e80b3015a 0x11f40a9842f0e82 0xcd429d806b0156 0x28f404388fc814f) (w 0x2dc303814f016a 0x1ca205bc063027e 0x29c3128159147a 0x11f40a98201016e)) (q (w 0x1ae29d806b0156 0x1e1a053c5c71425 0x2b1437440ab80d6 0x2de055806b0392) (w 0x54405ec0750dd1 0x1ac05b866b01be 0x86446840b78156 0xdb444083a907c2))) (q (q (w 0x26c411e82cf110a 0x184415284730212 0xafc44d865b10fa 0x3ee4ad86e881df) (w 0x1d9440f80ef0e5e 0x2dc3de883d0fca 0x1074234411d80d6 0x12c4214846b0586)) (q (w 0x214c42788870b8a 0xe642c785930736 0x1fc1b085af072a 0x8c435f895f0156) (w 0x2dc3de82bf11aa 0x4b608e806b1092 0xb3a098c5891665 0x3ec09842019546))))) (q (q (q (q (w 0x47409687fd0efe 0x1ef415f887d0cc6 0x22a207dc06b016e 0x37c48a411d80f6) (w 0x3ec33580ab025b 0x6c20b413180d6 0x1dfc21584571386 0x2c34181849d1436)) (q (w 0x4c43fe83a50d76 0x25c41e8765103e 0x198c40780fb0cd6 0x226c325863b10fa) (w 0x212405b87bd057e 0x19c456421f80d6 0xe9435d849d0eb6 0x18ec10f81310ffa))) (q (q (w 0xafc424880f1136 0x3ec33580b70f7a 0x10a44e7413180d6 0x4b43fe83a50d76) (w 0x4c4071889b0c76 0x1ef415f80fb0cd6 0x2ae03580ab016e 0x15c02881eb0f0d)) (q (w 0x19aa05bc06b0156 0x2ac03580b70246 0x3bc089872e81f7 0x1ef441e87e50eca) (w 0x16141fc412d903e 0x4b433541318a7a 0x1ac07d80ab016e 0x1ac05b866b024a)))) (q (q (q (w 0x49c33540ab8156 0x256c33540b78246 0x56439786e9147a 0x1ae03580ab02a6) (w 0x1fea055c15d14d1 0xfbc51d40fb8606 0x14d2096c3db05de 0x2fa10fc16d02de)) (q (w 0xef403840bf841a 0x105407d884680e3 0x4b445140fb8826 0x94e0a18a6c825b) (w 0x16602c80510b5d 0x9be20081290c0d 0x1b1a098c131159d 0x56433042c382b6))) (q (q (w 0xcd61e0861c85d7 0x182a146c8970519 0x12fc27343418106 0xe4e003887a86db) (w 0x27a21d3c0870925 0xb1c2d143d180fe 0xf860c789e087b7 0xfce0088015002d)) (q (w 0xfe616f82db083d 0x229c12d80d70501 0x5fc0bd817102ea 0x107e07188d68503) (w 0x672249c4670ee5 0x2b41b2419d850a 0x14442524285801a 0x12960738a4086cb)))))) (q (q (q (q (q (w 0xee225dc0d9050d 0x3544b143b981c2 0x5c40bd8a568a77 0x202c560881082f7) (w 0x165435a45698e42 0xfce00583f28c0f 0x194209cc2d90271 0x55438c461d81a6)) (q (w 0xafc54e46518dee 0x1c040aa87228ceb 0x1ae60ad870a8cff 0x1b7a367c15f0da5) (w 0x56c3a942c38586 0x1bbe12e8ac28dc7 0x5da2e4c0d30b91 0x9dc558470593c2))) (q (q (w 0x1d8e2b0899e8e3b 0x1fba09dca3d0275 0xd2c4ab47d5874a 0x1ae635c8828901f) (w 0x139a356c0d30d59 0x2b7218ec31d0346 0x2864417485381a6 0x11e069804690b7)) (q (w 0x26f242ec1c902e5 0x145c0a8486981a6 0x106412b45178296 0x30606087fc8833) (w 0x12aa208c0d30821 0x34c25344ab81a6 0x117e069845e894f 0x116a22ec0d308b9)))) (q (q (q (w 0x34c254445b81a6 0x105606984148953 0x118220bc0d3082d 0x34c1c4446181a6) (w 0xe2e069838a8713 0xe321c3c0d3070d 0x34c442438d81a6 0x21e606989ba90d7)) (q (w 0x27ba349c0d30d25 0x34c441487b81a6 0x179606985e490fb 0x1afa441c0d311a9) (w 0x34c44d46bf81a6 0x16b606985ac910b 0x297a1abc0d306ad 0x34c147488981a6))) (q (q (w 0x1b0606986c0851f 0x2a32446c0d3139d 0x34c2f9488f81a6 0x156606985588be7) (w 0x221a011c0d30045 0x34c432488781a6 0x1236069848c90cb 0x2822244c0d30911)) (q (w 0x34c4f9489781a6 0x171606985c49137 0x2202461c0d315a1 0x34c574488181a6) (w 0x23560698b149193 0x2ce230ac0d30c29 0x34c59748d781a6 0x1d06069874091bb))))) (q (q (q (q (w 0x2d4235ec0d30d79 0x34c5aa48e581a6 0x240e069895091fb 0x185a361c0d30d85) (w 0x34c510461781a6 0x1ae069806a9243 0x3ea2e1c0d30b85 0x34c35d40fb81a6)) (q (w 0x15606980548d77 0x2702077c0d301dd 0x196c44240d381a6 0x24ce3258414925b) (w 0x202a20cc4190a79 0xe4a4a8c34b13ba 0x10ec31340298052 0x19d43dd4393886e))) (q (q (w 0x8cc13d44378b2a 0x9ee0af89d28467 0x258e12e8093008d 0x24e3d087e30125) (w 0x15fa3f1c963059d 0xdb2116c271045a 0x26cc0d2831b0b2a 0xe7423784a88637)) (q (w 0x119623284f886db 0x80208dc20d0235 0x80629285bd078e 0x258e08b815f0295) (w 0x267e0a581130c51 0x1cb437389d512da 0x54c0ad870d02b2 0x3544ad8628934f)))) (q (q (q (w 0x1cb437389a7019e 0x1c360ad81590e1a 0x269e06a80cf0c51 0x294a4d4c8ef0d7d) (w 0x1c3441549ab801a 0x8ac05482148e1b 0x12ac48f838a8457 0xf1c167491f874a)) (q (w 0x26de1d284aa9363 0x35c4a0890b0cbd 0x11c422d49418132 0x124624883989377) (w 0x95c0cf820d02e1 0xad408d49bd84b2 0x1504471899c8237 0x23b420a48e39596))) (q (q (w 0x273613a82569383 0x26224e7c1a109cd 0x77c0a849d58346 0x2776019849093b3) (w 0x26220efc59503be 0x15044ce49e9833e 0x2b240a08258933b 0x84a4f7c0e70246)) (q (w 0xef443449f396d2 0x284e1de84609413 0x2600780091525 0x754002807f14a1) (w 0xbe41c641d183a2 0x136449280fa9433 0x153c12b818f0186 0xfc20640fb8452))))))) (q (q (q (q (q (q (w 0x13862708a0489b3 0x105a2a7c3bd08b9 0x1d0c3924a05877a 0x3944ef4a1d8f62) (w 0x9fc4414a21800e 0x28a613586fc944b 0x21ea515ca250a69 0x192c20b4a3b83f6)) (q (w 0x292e30185e49483 0xe22528c64b1109 0xc4435f495192a2 0x268e4d185ac8623) (w 0x129a529caf50eed 0x2140ef4a5f88e2 0x77e1178a70810b 0x8ce2bd82330b05))) (q (q (w 0x2792531c9670b59 0x7b24f2c5111646 0xc542544a718332 0x29d6238877e862b) (w 0xe541cb83590625 0x72c0f54313875a 0x2a162c586b494fb 0xf6a543c9951645)) (q (w 0x202c288857f0a7e 0x1ac4473825d0c0e 0x20021edc811150e 0x10a44018a5f0b2e) (w 0x17f435a881107b6 0x1ad42c58a870cc6 0x181e0d1895487b7 0x1b6c12480c312c5)))) (q (q (q (w 0x17944e286030e42 0x2a144088b230c22 0x1e4c2fe899507b6 0x11fc2b443db8d6a) (w 0x226a2b4c7211022 0x10ec2554315862a 0x26c418a82010752 0x144452986ff04c2)) (q (w 0x201454288110ad2 0x1e4c2fe87c50e92 0x198c30884fd132a 0x265459188030d62) (w 0x804483880a8403 0x1ad43bb83db031e 0xc5631d88848403 0x236a1edc34b1345))) (q (q (w 0x1182159c2b50566 0x1e443cf83bd0696 0x26a42d345698f2a 0xafc109878a8b4f) (w 0x10ac21686268d6b 0x1abe18a86ae8dff 0xe7e1d1839f0c4d 0x10c425588ed0825)) (q (w 0x1e4e23f85c48747 0xc0c473c9331109 0x2656110814a9267 0x169a4d1c3a50f2d) (w 0x298c28445a7854e 0x26c613187bc8a13 0xa3650e82a50519 0xec2147c1fb051d))))) (q (q (q (q (w 0xfb42a6433b8676 0x1ac415385a70b46 0xe943d543b19646 0x297e1d2869294a7) (w 0x194a531c2610491 0x1ffa329c39b05f2 0x24d2542c82f088e 0x7ba543c20d12fa)) (q (w 0x2a1c12884e50532 0x1fdc03887ec8533 0x13963f787fb0ff2 0xa6249bc937104d) (w 0xc0c502429981ca 0x1a3e347881a940b 0x1e0c3c08a350ef1 0x1dea51ac7850eee))) (q (q (w 0x1a52158c6f30562 0x7c451a4a8780fa 0x94414c8a870186 0x3a4158820f01d2) (w 0x94414c8a8701ae 0xd7428d81e0946b 0x592027c1c7009e 0x53202fc06100be)) (q (w 0x49c0028aaf12f6 0x162c15a804e80c3 0x49c0a6805f00ba 0xe3c03081c700fa) (w 0x1cfc0e3805f00ba 0x139c2718a03099a 0x81403e814d146a 0xa6409380d704a2)))) (q (q (q (w 0xe8a027c20f097e 0x1de43bd83a502b6 0x1dd437987850eee 0x13c06b80e90186) (w 0x1ec0f2404f841e 0x944027805d8392 0xadc0e9404f8532 0x1ddc3bd82b102b6)) (q (w 0x1654027405f8de6 0x1a5c36f404f8b2e 0x24f413b897680c3 0x7964e084a683c3) (w 0xc1a102c3a510ed 0x9c410485550832 0xc7c2df81ec8413 0xda44c542998342))) (q (q (w 0xad604381ed1276 0x21c45d80ad029d 0xa6c4ee825a856f 0x28dc49a898d0b2a) (w 0x1dbc09581270246 0x2632183c76d057e 0x20e0a88083017e 0x16443c2805f053d)) (q (w 0x35c06185970ef2 0x263407485af00b6 0x20c0728a3701be 0x126202fc2bf0ede) (w 0x17c0f8804f0b02 0x3a406b87770de6 0x1e0425880830186 0x16543c185910f0a)))))) (q (q (q (q (q (w 0xafc3b785970ef2 0x1e1c13588e280bf 0x35c02787770de6 0x26345a788a90186) (w 0xafc3b7820d02ea 0x11c43bd40838ee6 0xe3e4c2815086bb 0x54c3bd82b116ad)) (q (w 0x30c06f898d029a 0x21fc3bb844f071e 0x1de402f831b0106 0x1dbc2c885970f0a) (w 0x29541838789057e 0x17e160876d0eea 0xef40e98b191391 0x38415a40838862))) (q (q (w 0x8041ad89e7122a 0x1ad40a9879b0106 0x1e9423885910f42 0x17c2cb87950b16) (w 0xb0415f878b0f22 0x242c04289e68107 0xad2042c597122a 0x22fc04186f51232)) (q (w 0xafc3c58791010a 0xb043cb82c100be 0x2164f486868107 0x29b454d81cd124d) (w 0x736043846701d2 0x39456685f50b5d 0x3a4043846714da 0x20c49c8a6c856b)))) (q (q (q (w 0xc1e02f808708ce 0x21c23385f514d9 0x269432989908637 0x1ec40318b430636) (w 0x3a406b82c3060e 0x17c04182bf0186 0x1660028058860f 0x2a5218dc2bf0da5)) (q (w 0x67c4aa8099052e 0x48c08b83f702ca 0x24540a7831b1216 0x21c2338083060e) (w 0x21fc5a1430780be 0x1c643d780b30b56 0x26240b8875713f6 0xe3e08182bf033e))) (q (q (w 0x2cc1a2887f0b5d 0x6840cf8171071e 0x54c0af89ab03da 0xad448a8287029e) (w 0x17c2338087060e 0x182c1fb42b58106 0xafc3d587c30246 0x54415a805f0106)) (q (w 0xad44b5805e860f 0x1eac02f890b060e 0x1eaa183c2bf056a 0x1d1c48082bf0d2a) (w 0x20c18380e501be 0x1ff21c7c2b500be 0xe8e21484330afe 0x13a449081df0181))))) (q (q (q (q (w 0xe8c20980fb0c8a 0x2bb41de823708ea 0x76425887ef15b2 0xa7c3ff87f90b2e) (w 0x944127858b0b2a 0x1fec3fb838f032e 0x49c0e48591124e 0x35c3a386fd1202)) (q (w 0xc1c06180e501be 0xad43d58b630fda 0x17e15f805f0106 0x20e46d819700a5) (w 0x30616d82dd0731 0x3ee1cc8379072d 0x9620efc079072d 0x38c213404f809e))) (q (q (w 0x11a071c31707a6 0x10bc25342b580be 0x13e0278254860f 0x5421bcc0750dc9) (w 0xe5e040838f81ca 0x9d402743a38256 0x49c2a4419b8336 0x55e00381568833)) (q (w 0x107a28dc1131551 0x22402f441f800e 0x2fe00380be8113 0x27e22a4c2bf0e85) (w 0xfe419b455587f2 0xfe6321805e866f 0xa122c0c96100bd 0x63400442858162)))) (q (q (q (w 0x6360b581be8013 0x17a0dfc2bf0b4d 0x21c52645a792d2 0xcd616b83348b7f) (w 0x1aa077c15901dd 0x27bc4f145f58ac6 0xd4613883508c87 0x7b20a0c1230281)) (q (w 0x3544bc4653805a 0x1a5e08c89488d2b 0x200235ac89d008d 0x1d0e4a8838b16a6) (w 0x1d5e1d28511111d 0x1c023b7c431138d 0x12a42188b3708e2 0x1ec23b9c4010956))) (q (q (w 0x98c43d46678cce 0x1bdc13587bc8eeb 0x6d60da8a56911f 0xf6a3bec77d1041) (w 0x204c3f8882910b6 0x1ffc3be8a84917f 0x238e4d8878a91b7 0x2212349c26b0d25)) (q (w 0x170a46bc8d7118a 0x17dc1c645c3854e 0x11c43ff45f7955a 0x1c6415787be9203) (w 0x24043f749219256 0x252618184109203 0x23a24a8c15f168d 0x12bc25e853503e2))))))))) (q (q (q (q (q (q (q (q (w 0x3dc45d44bd8a4e 0x172c36f4955922a 0xd0e1a180fe8b97 0xe1c1b782d50be5) (w 0x26dc476894886df 0x23b60ae89d28be7 0xa2c14480450319 0x4d619681349293)) (q (w 0x2532162cac90589 0x15dc29e49619352 0x4c41c1821116de 0x8441e980e30d46) (w 0x24b41fa40e38706 0x8461a583888263 0xc0c1c1c4b113b5 0x14f61b582e487a7))) (q (q (w 0xad22bbc2610e01 0x2d8426b42b58702 0x25ae28584e692d3 0x25de08482a50c29) (w 0x25e60a980bd028d 0x7c2d9c5b300d1 0x198c31983890d1a 0x22542548107020a)) (q (w 0x56438141058696 0x55439243898dda 0x1eda319c38902b6 0x1e7a44ac7b90962) (w 0x10bc44341db83b6 0x6de0db8a1092f7 0x164c0a5866f0509 0x11a142c15f0232)))) (q (q (q (w 0x26161c0805f0682 0x262e4148937142d 0x205441c8ab31009 0x122a402c4c90986) (w 0x27f204dc21d0136 0x1e415a49a9800e 0x171429081be9357 0x270619884f29363)) (q (w 0x138a4e9c93b008d 0x1a0440741b5836a 0x37c0728660901f 0x279e06d89a893c7) (w 0x27a608a81130cd5 0xc5c20180fb05ed 0xc404589de93df 0x142c4b5831f000e))) (q (q (w 0x142e59d88268117 0x1c5449784750b91 0x26ca4b5c59b0f06 0xc7c016803113b2) (w 0x1e82016c1a1139e 0x27e616088a10b22 0x12fc52480e50e09 0x14e447447058342)) (q (w 0x1eea382c4bf0e0a 0x68438284b9120e 0x1e12382c9f9057e 0x1c1638289078e26) (w 0xa6602f83810531 0xc7a4fec04b15a5 0x6844e789fd0ca6 0xe044fc8705120e))))) (q (q (q (q (w 0x27f4016465380be 0x25aa382c05f0702 0xef4452805f0b2a 0x194c29387050eee) (w 0x6940d4894292d7 0x12c0748b6704b2 0x149c38288a512d6 0x165425f41a58ca6)) (q (w 0x194c29381a5114a 0x1ef455a81e69287 0x12f434c86a5133a 0xafc03186f7077a) (w 0x11143eb809904ba 0x5da34cc527097e 0x1a643438aab0102 0x27f422286730fae))) (q (q (w 0xb8425f89430342 0x6963298527034a 0xaf60d282bd10e1 0x21c415e89d513b1) (w 0xc7a15ec1a51142 0x7bc01881c9145a 0x24e439c469989ce 0x50c34c81a301c2)) (q (w 0x84c2ca84bf057a 0xb043c786530a4e 0x21c402f83811142 0xef42e44143834a) (w 0x16543cf81430402 0x22841488475055e 0xb0402f8653034a 0x84c0af89168287)))) (q (q (q (w 0xaf60a188a1034b 0x16442e4c4bf0e09 0x1a440bb46538b2a 0xc141cf83868d23) (w 0xfd408785b50bb2 0xefc342863b0cb6 0x6e43418aad076a 0x1a4401e807b124e)) (q (w 0xd2c5248299095e 0x68402f87b90b92 0xafc3d387b30e76 0xa6201ec9fd00c6) (w 0x31c20b410f8972 0x11741a685b5060a 0x1a6c325865b08b6 0x1f5c0bb84bd012e))) (q (q (w 0x1eec38289b3077a 0x19cc04c86f7021e 0x1e9c031803d088a 0x27f449886530e76) (w 0x4bc02f82bf0342 0x31c1a685b4807b 0x74c06989c9018a 0x165445240c7877a)) (q (w 0x1dec15880d2821f 0x1ddc1de877b02b6 0x74e02f834b0de6 0x1e140e98a8b13e5) (w 0x2ac08787830e26 0xf601e88a5022e 0x54c3bd82b1018d 0xafc2c8814b0f0a)))))) (q (q (q (q (q (w 0x1ccc3b8812f00be 0x229408b80ab0de6 0xf40a1410f8eee 0x20439e403d857a) (w 0x29120a1c14d0bd2 0x194c3d841d38102 0xaf401e84710ef6 0x2544369403d857e)) (q (w 0x44c15f81150e7a 0xac61c7873c8533 0xac406f86cf028d 0xafc4c08299057e) (w 0x2d0c0f242b19142 0x51c06180d70cce 0xc0c3d884710d9e 0xac408e807b00c6))) (q (q (w 0xafc3db88a10532 0x1d4a08ec03d00be 0xef41a5851508e2 0x4fc31486890606) (w 0x17c06180df01ca 0x78c08d8aba83cb 0x2aac3ad89cd04e2 0x20943af820d127e)) (q (w 0x1d4c41488031056 0x31a08dc08100ce 0x1b2c36a80c78862 0x17c15f86e70d8e) (w 0x54c08d86db08e2 0x7944b181510296 0xe0422a85910b2a 0x2ac5b1812f00be)))) (q (q (q (w 0x46e08e8939022e 0x211a0d2c1a50239 0x11c40ad80c70b22 0x1d640558709104e) (w 0x2d8c08d88090fb2 0x4bc08e8117034a 0x31e01e805f057e 0x554413843101a5)) (q (w 0x250423a834b0e12 0x1f6c39488451252 0xf402f84551012 0x16542c88b63018e) (w 0x224505851481a7 0x213c4d784da8113 0x9e40c7824f0a7e 0x19e447781ef0b4a))) (q (q (w 0x1924322807b0392 0x37c07284170d12 0x46e02f83030186 0x4761de834b0111) (w 0x19c1c6880f0c69 0xd2c18184b102a2 0xe9408241a580be 0x1f143a4880b1006)) (q (w 0x2d8c02f87210bfa 0x31c2cd83470b2a 0xe740fe41e588aa 0xbec2fa862d042e) (w 0x1d8444c883b020a 0x13dc16b83b51056 0xf402f834b0112 0x2d041e74105855e))))) (q (q (q (q (w 0x3940828829109a 0x28c40a981610186 0x1d457f81511116 0xd1c2ca859116c6) (w 0xc0c22a80c70b36 0x41602f80d303ca 0x25041de811b0a2d 0x16542c887df109a)) (q (w 0x31c2cd834701a6 0x1b9a08dc1e508aa 0x46c1a58089077a 0xd1c2c882af020a) (w 0xc0c22a80c70b36 0x41602f80d303ca 0x414395811d0e59 0x11541a381e50606))) (q (q (w 0x1644063859b00be 0x246a082c0d30b2a 0x46e093841913c6 0x47612d819f1221) (w 0x4fc0f2c30309ed 0x39434486290696 0x46c23a811d0186 0x41409181270536)) (q (w 0x17c2c8859501a6 0x1dfc48940d3818e 0x17c4a686b7118a 0x16543cf82af02a6) (w 0x34c109829108ea 0x1ec2069c0c70582 0x253435b88c50efe 0x115415f8ad500be)))) (q (q (q (w 0x31c2cd80d31242 0x1b432f410582a6 0x1a4c3de82711372 0x58451888ff0dee) (w 0xe9418d807516ca 0xf43db805f0f62 0x54c3d487b51142 0xafc06981050f72)) (q (w 0x14442c687b8820b 0x1eec49087190c56 0x129c33188e10a96 0x11540638ad50ca2) (w 0x17c01e87b700c6 0x4145b482bf1686 0x46e06988a10b36 0x105a0a1c30d0285))) (q (q (w 0x177446f813301e2 0x248c22e865d0cae 0x46c3d840f1877a 0x197a08dc2bf01a6) (w 0xafc3d48a2314ca 0x4ce45080d70132 0x10a42af822b089d 0x35c5b480631246)) (q (w 0x51a0fec2bf0f76 0x4cc0fe81031302 0x18c181811b01ae 0x228456a810516d2) (w 0x115406380d30f6e 0x31e01e805f057e 0x19dc093802b1269 0x26435688fb14d2))))))) (q (q (q (q (q (q (w 0x1dda069c0c7114a 0xe041d983bd167a 0x1514069410580be 0x102453f40d3818e) (w 0x7c40c7812d0eee 0x95c12c80bf0056 0xe0422a8151020a 0x22943c086ad00be)) (q (w 0xd2c53f402b8a4e 0xc0c1de8089017f 0x1e0402f8a150eee 0x31c38a8475114a) (w 0x69453f4089807a 0x224015804b0eee 0x31c452803d0f02 0x241a015c0c7120e))) (q (q (w 0xc0c0784089818e 0x12c32140f180be 0x24d404480f10eee 0xac0818123024e) (w 0x11d406986f302aa 0x1ab42cd8715125e 0x31c452803d0f02 0x4b401488a88057)) (q (w 0xe043bb80e902ae 0x149c45286ad00be 0x31c1ae4029920e 0x30c05f81e48113) (w 0x241c014805f0f02 0x31c452802b022e 0x43c0448455007a 0x45c01484010112)))) (q (q (q (w 0x31c35688a50056 0xec2015c455007a 0x16f4295803d8d42 0x1444154850510ca) (w 0x17942e388c912ce 0x22615f82a713ca 0xf615f85bd0079 0x10443fe816300c5)) (q (w 0x18ec2808529070e 0x105205fc5270c96 0xf142dc838b0036 0x255c22b80a106a6) (w 0x13b442480bf0a6a 0x1d94313832b0662 0x192c31d883d0fca 0x257c4648967110a))) (q (q (w 0xa9c4f283ed0d7e 0x6ec28881bf057e 0x28632086310f7a 0xb8c30f84b109e5) (w 0x23244b385230142 0x144401e85bd037e 0x20f43b285e70f7a 0xe7c44e87fc8143)) (q (w 0x25d425f80a1091a 0x11c0dc852703f6 0x1d9404485bd007a 0x17942e3883d0fca) (w 0xafc15389e507da 0x1ef44278511037e 0x30c08189788113 0x1e1c33a82471102))))) (q (q (q (q (w 0x1864044825f03e6 0xa9c15f85e50c06 0x15cc37440898f7a 0x1cd431440a18f0e) (w 0x215205fc4a512b6 0x162c2cb881d0056 0x189a063c2bf0f76 0x21ac443846d0742)) (q (w 0x2214462836d0726 0x3c64d3899e81a7 0x1e4c59285db0269 0x41623f88850d86) (w 0x3c4087c1150bd1 0x3c63c2815d11b2 0x24a08dc2611649 0x31c592825d04c6))) (q (q (w 0x1eec42a82a70f0a 0x4ce1d287928127 0x14e0c081b100a5 0x95a09ac5891039) (w 0x102c1c5415784ee 0x23a20d2c6bb074a 0x35c22941b1844e 0x226405f880c83cb)) (q (w 0x124205fc0f102be 0x253a078c39900b6 0x7f619185af00b6 0x171423980bf0e59) (w 0x1b9c38680c7110e 0x2c9209ac135017f 0x16f41e389e50446 0x123419885250427)))) (q (q (q (w 0x1d84426813510aa 0x171444388390fc2 0x20742c9870d018e 0x1c3421b40bf817e) (w 0x88e2178054826b 0xe943fd81df0dcd 0x21320efc39b0f0a 0x6e41a285070b0e)) (q (w 0x1b9c03c81eb072a 0x1e141d285210ff6 0xe6c06385ad12ce 0x6845554227817e) (w 0x1eec049803c8457 0x4d42ca87a104be 0x141c423884d0342 0xd140c781b909b6))) (q (q (w 0x1e41ca81ed03d6 0x77c3fd86e705f2 0x21541d285210a46 0x1e1441c8761044e) (w 0x184444182310e1a 0x31c2d689671646 0x1a32049c0bf0736 0x24c41540bf862a)) (q (w 0x5f406889988127 0x163404940c783aa 0x4d62c7809281a3 0x19d20efc54113c9) (w 0x1bc2113c2a70dde 0x1d40a780ad06d2 0x2b6379810f15fe 0x9e6236846f11ed)))))) (q (q (q (q (q (w 0x54c16180ad0711 0x1d42fc814e815b 0x24a148c6f3021e 0x10cc40f42998b0a) (w 0x105420b83bd0e02 0xaa62c880928537 0xa22158c5370841 0x1e437441f983f2)) (q (w 0x1d40a842bd83d6 0x21a4358852c85c7 0x1efa17dcb231102 0x97c4a4430d8056) (w 0x121408f431583f6 0x149c10a411f86c2 0xc6e293855c842b 0x24a191c527097d))) (q (q (w 0xf34049432b8a72 0xd7629383d4869b 0xf721c4c52707b1 0x149c2cc438b8a4e) (w 0x83e1078092871f 0x25621c9c5530125 0x260c049439d8a4e 0xe864d68092873f)) (q (w 0x26ca10dc5270435 0x149c09043b18a4e 0xed629389de8243 0x3e21bfc52706fd) (w 0x2a0c04940f98a4e 0xf362938a2e877f 0x1c3a0b1c52702c5 0x149c47243cf8a4e)))) (q (q (q (w 0xf6629385e287ab 0x14720a0c5270281 0x149c09643dd8a4e 0x676293819c825b) (w 0x28821dcc3b90125 0x149c27244378a4e 0x121629385b088af 0x24a104c2090125)) (q (w 0xb1404940e381c6 0x12be29385c8858b 0x26a225cc5271009 0x149c01644bf8a4e) (w 0x139629389e6805b 0x22a247c48f0125 0x2924049408b8a4e 0x13ce1de88128127))) (q (q (w 0x3fc0d781610071 0x2bc054800701fa 0x112c1584039849a 0x9dc478871d01ba) (w 0xe40548342815f 0x9dc2ce8583042a 0x1ec44c48aaa8073 0x2a606f8007057e)) (q (w 0x6e412e828d0e49 0x48c53d89fb0226 0x5440f581530206 0x2a406f8007029e) (w 0x21c23140a992ca 0x2764019813c81fb 0xa72003c0e7000e 0x20ba07fc2950056))))) (q (q (q (q (w 0x1a09ec8130056 0x1eb441640078102 0xa362588aac842b 0x20ba09ec13d07a9) (w 0xac3d242959662 0x2b7c4c5429d8f2a 0x206c01588508563 0xac23a81308687)) (q (w 0x1d1c344858b119a 0x106448283a70b2a 0x1c0818123024e 0xd2c4d087528263) (w 0x5340af801687ab 0x1066003813112fa 0x14a40dec1bd0a11 0x41c4a985a50a8e))) (q (q (w 0x106433082af08ea 0xa0c2c588cd07aa 0x196c59186b10c46 0x1d1c1a582c1110a) (w 0x1d3a083c007074e 0xaa400381070b2e 0x41c2ca8688820f 0xde40a84107800e)) (q (w 0x1654083813101c2 0x18424688da86f3 0x165c0a8806709fa 0xb04442863b0b16) (w 0x10921eac4e901c2 0x1504214877d1432 0x2c8c352856d1206 0x106627e88850c76)))) (q (q (q (w 0x54403a891507a9 0x1b621eac13101c2 0x3840a88075122a 0x148c44644758262) (w 0x10a407c887c89ef 0x1064442863b09ee 0x1d403382c108ea 0x162c154859702a2)) (q (w 0x204a07cc13101c2 0x10a40308211110e 0x106616088850c76 0xf2e21083cb0739) (w 0x2f41e584190db1 0x14340a9891501f2 0x165c0a8807500ce 0x4c4070858b0552))) (q (q (w 0x275c38840f987aa 0x22cc21485770e06 0x98c13080bd0796 0x162c1ea80f904ba) (w 0x54416085970552 0x14340a9813101c2 0x1ce207cc10706f2 0x4c41ba4107921e)) (q (w 0xa84592437581c2 0x2aac12e81e3053e 0xdd45b38b63041a 0x384286815102a6) (w 0x4c400380f9020e 0x1ec46340079272 0x4c608a890881f3 0x29e25380a70cd9)))))))) (q (q (q (q (q (q (q (w 0x22bc486890902e1 0xdd65258248841b 0xb0423e89090186 0x92a1bcc9e1031e) (w 0x1bdc0fd8a4b07c2 0x30c18e82610de2 0x3a445080d901c2 0x28ec39e43cb800e)) (q (w 0x30c18e83cb06f2 0x1c07488a101c2 0x16b42588b04863b 0x204c217881e86f3) (w 0xf5613183908797 0x1e24023802b0ef1 0xafc18687ae87c3 0x10662128062861b))) (q (q (w 0x11d639584890e51 0x129e3dc84890f6d 0x207c3ca81fb0ee9 0x162c3d782bf0532) (w 0x31c0f344f78b12 0x161c2c5824f13c2 0x278453b40c786d2 0x20642758a0d031e)) (q (w 0x1f2c1b480c716b6 0x207c2d686791036 0x1ebc15f85870532 0x30c27b85890b16) (w 0x13da063c58b10a6 0x10142058535132e 0x10a417c842500c6 0x2064258874113b6)))) (q (q (q (w 0x19e440d8323036a 0x207c35f895f0b5a 0x1ebc15f85870532 0x97406385890b16) (w 0x10162758a0c836b 0x1e540238ab71032 0x6d40c781ad0722 0x180c40d832304ba)) (q (w 0x207c2d686790bca 0x1ebc15f85870532 0x214a0dac5890b16 0xf543ca45058342) (w 0x63c20288190a0a 0x19e42f286031036 0x161c14c881f0b5a 0x16242c587af057e))) (q (q (w 0x207c45585e487ab 0x9643ca81fb057e 0xa640da80c707aa 0x141e2c4858b0f5e) (w 0x10a420382f90831 0x12c43a089db0a6a 0x214a20cc2990b16 0x206452b84e300a6)) (q (w 0x7ec28382410832 0xf5412c879509ee 0x19e44af80c7036a 0xc8c40f85ad0d7e) (w 0xafc2c3881b0532 0x31e2c4858b0f5e 0x17b414482a30bbd 0x1d340f381950372))))) (q (q (q (q (w 0x17942e381fb102a 0x11c0c784d30532 0x16242c587af057e 0x7ec1c882470042) (w 0xafc14c85e50c06 0x862c4858b0f5e 0x15dc0cac2870db9 0x162c42980c30b12)) (q (w 0x6e41638288836b 0x16242c587af03ce 0x6d4125818f008e 0x171c30181fb0042) (w 0x1ebc15f82990bca 0x11a010c5890b16 0x15fc19f84f900a6 0x1a3c29f80c70afa))) (q (q (w 0x257c0fd80211032 0x1ebc15f85870d7e 0x14e14c85890b16 0x119426b840f00c5) (w 0x18a0dac0c309d2 0xecc17c840f084e 0x14f431f433f8186 0xf1603183c513e2)) (q (w 0xf1406481950e01 0x15ec19f84d709da 0x27402383c3036a 0x14c12e82470186) (w 0x1a3c29a853f07ca 0x257c01088190962 0x16b435f86030cf2 0x205c14c81fb0bca)))) (q (q (q (w 0x206c3e588150f92 0x162c3d782bf0b0e 0x144a010c0c70b12 0x204a029c2670b7a) (w 0x1c0402981958556 0x1a3c29f857d04ee 0x1ebc40a874d0b36 0xa6425885630b16)) (q (w 0x14e2c485871036 0x16b44b38b011649 0x35c0ab41b5857e 0x1202155c589032a) (w 0x221c1b983e308f2 0x181413688131136 0x14fc44b81790b7a 0x9742c1857d0852))) (q (q (w 0x7c40fb82ab036a 0x166c27484ed00a6 0x158c40a874d0f92 0x12c40108795018e) (w 0x257c2ac86111036 0xafc2c382990d7e 0x14e2c4858b0f5e 0x64a0bcc18306a1)) (q (w 0x9dc380819504ce 0x63c012817915ee 0x19e40298a0d09ae 0x156425885ad0c22) (w 0x20543a6829909a6 0x1ebc15f85871036 0x843ca80c70b16 0xaec39140538b12)))))) (q (q (q (q (q (w 0x2c94152804703ba 0x1ebc15f87cb0b0e 0x138c2ba85890b16 0x4c13b8195061e) (w 0x9740ce80c704e2 0xc8c2c580210f2a 0x14c40c85870532 0x1e542c585050b12)) (q (w 0x162402988190042 0x1e542c585048027 0x162402988190042 0x106c4738062832b) (w 0xbe4061822d0852 0x654273825915ee 0x1e5402988190026 0x1ebc15f80c70042))) (q (q (w 0xa6419185890b16 0x56c05640138b0e 0x28ca029cae30043 0x1aec3d540c7894a) (w 0x1aec3c841958f62 0x25b43238994836b 0x1aac43c41dd92b6 0x9b62c5878a845b)) (q (w 0x165c14e42ab857e 0xafc3c582ab8556 0xc3e2c487948577 0x564435871708e6) (w 0x1e5c38b82bb0852 0x564361433f8f4a 0xcfc38b82bb0852 0x9a418442bb8f2e)))) (q (q (q (w 0x8b611687a284d3 0x8b219fca510825 0x664596422d8852 0x1c5c0ac879686a3) (w 0xf0c0a981dc8787 0x56c3cb41dd8da2 0x122a0eec1dd0dea 0x11c42e2421d843a)) (q (w 0x28605082888787 0xf1638c81590f61 0x17144bd82150e5d 0x70e0e18b06842b) (w 0x9121eac8f51439 0x1d02123c24715f2 0xe6c443440f885e 0x104e3cb842903ba))) (q (q (w 0x104c4a382850e71 0xbdc1f7811f0da2 0x11ac15d878f0f36 0x774214879710d6) (w 0xd4a142c38100be 0x76c1bc85030376 0x165c3c582850f3a 0x164c3cf851108aa)) (q (w 0x23dc31786bf0d02 0x21ac1b984770752 0x17c21481dd110e 0x1e343cc87970702) (w 0xde451385028377 0x1e7c02f879d03b6 0xd2447b862f0a22 0x1e443c68799064a))))) (q (q (q (q (w 0x164c0dd83230f3e 0x1a0444383730f22 0x1e5443584770d7e 0x774214879713ae) (w 0x10a40ee8887074a 0x2a043b341bb8f2e 0x1da142c5890026 0x164c3ca84ff05f2)) (q (w 0x80420986d1050a 0x1e943c7879b13e2 0x237c0dd89a30f22 0x10a43cb88871106) (w 0xfb444b41bb83ba 0xbfc26b4285876e 0x86427742ff865e 0x2af443c85310ad6))) (q (q (w 0x76c14282ff0902 0x1e3439b87990f3a 0x21ac1b982bb025e 0x1e5c21481dd110e) (w 0x220c13f823110de 0x2a240ef42198f46 0x1e6455e856b065e 0x1e5c214878d0e6e)) (q (w 0xef401141df8f46 0x164c0ef879e8047 0x221c43589d70f2a 0x21bc3cb842903ba) (w 0x77e02f81bb1106 0x12041f685230ad5 0x21bc097878d0f32 0x221c1d483731106)))) (q (q (q (w 0x1e5c3d1886b0576 0xbfe21481dd00be 0xbfc13c861b0045 0x21ac3c687990402) (w 0x221c1d4888311be 0x1e5c02f842903ba 0xbfc18b807685ff 0x104c0dd86d103be)) (q (w 0x1de3c8805f09a6 0x77e15f826d0539 0x1e3439b879904d1 0x6ec3d1846d110e) (w 0x10a43cb81df10d6 0xd7a134c79503ba 0x9a4481887d065e 0x221c3c687370f32))) (q (q (w 0x21ac0dd87a308de 0x774214879703be 0xcbc24041df8f2a 0x8b4355895d1206) (w 0xaec097878d0f32 0x221c1b9888310de 0x774214879710d6 0x164c10c422d8f46)) (q (w 0x77c22a838100ee 0x112410081b50376 0x10a43cb879b0f1e 0x11540dd822d03ba) (w 0x165c3c5407783be 0x1de0ef8077057e 0x14cc44082250aa1 0x53a0dac1ff0216))))))) (q (q (q (q (w 0x1db404080e70966 0x12cc15d41bb8576 0x43c39a810683bf 0x1db415d81bb03be) (w 0x191c11081508377 0x57408788d907d6 0xbb415d81bb08a2 0x1de3b6807705e6)) (q (w 0x22fa0ddc3ef06b9 0x18407f85cb0b8a 0x133427041df868e 0x1aec3cb41ff85e2) (w 0x21e210cc1dd0f22 0xcfc410881f04ca 0xd4436942218192 0x8b627d84e0844b))) (q (q (w 0x249a132c1cb0645 0x1ce2134c8e9052e 0xc8a0bfc17f12de 0x5dc18f426d8d0e) (w 0x7fe26581fe852f 0xa7604081a303dd 0xa5a15dc8770fe1 0x72c343829d131a)) (q (w 0x1a241a58746852f 0x40c09189051426 0xa6a178c92d05db 0x924300864b0b2e) (w 0x54448c80c30d56 0x1e8c15e80b710ba 0xe0402f808708ce 0x8cc21488e6816f)))) (q (q (w 0x290444242338332 0x5440618232857b 0x17c04381231232 0x8ce26f82f90702) (w 0x17a44aa80f50b05 0xe9c48581270be2 0xbe426f80b70466 0x227c0c78323140e)) (q (w 0x24e42cb8490816f 0x21c53e8087016e 0x126c115885c816f 0x6844c28927150e) (w 0x7ac08708ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(3,14429937839),(4,8412526041763293757582),(7,1026919682631073931),(9,2072666),(11,80274013634694),(16,10201341985),(17,6937391256114866212516770131591240),(20,8486484154293007597631),(21,8389353535),(22,69823804974949733793914995),(28,42041886221535592520729387290466631795),(30,309521281802277600145097261090),(35,1425470),(37,14429921343),(39,1121499123901980838),(41,810742502202212385),(42,4464548963384239259680),(44,1035945575932190859),(46,102816082608267),(47,639039),(48,13825605713),(49,14362820694),(53,1117019163707097185),(54,129204361502859),(55,1121523865060548665),(56,111829881547431942942285874),(59,119309226369078),(65,70730573000523566361731244),(66,71031291808897980530016319),(68,9150639005135713271863),(69,69823362217050522556612723),(70,1135026963334570077),(72,7674777876003038527624),(73,100616455217266),(76,12416393279),(77,2373205349243847972272472986828806),(79,777460802746696892727100358698),(80,11585672236971910979634),(81,916177787583101432530488442964),(83,3549773284930045095102916887576602),(84,100617059197024),(85,100615851294873),(86,10200817688),(87,1121514517198987417),(91,4685766519349161077781446538453079),(94,136351187067000),(95,3948013103325702045758),(96,13893132430),(99,7932820613956948336736),(104,1925234),(105,8275470735617547397922289581555737),(113,8634044614227690414194),(119,30226724568579882954801181),(120,8634058125027579355278),(122,1040445325926916271),(124,15772016779),(125,113813212414094),(126,8523422700980246274198),(127,138553096323135),(130,20771215915279992866218294565293760538),(131,968354193495605302),(135,96218006134923),(141,279256165937053721),(142,56524034377051842955886655),(143,564566854351322172346376364171),(144,9187460451637516640371),(150,569518312461471699435135221875),(152,96217804750987),(153,4612122911026113151005),(154,1794162),(155,12618009843415447429145),(156,32040297801453765893636102),(157,968374535937302673),(158,76171477202652686336131132),(159,100615448510550),(160,64986662710820437348278387),(161,6863013050369768112186),(164,720662262109593742),(171,1121496924475826326),(177,9150625516333104226419),(179,80273610948643),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,1139547610358931637),(189,74961924229789240857280646),(190,873793445264703622),(191,74960116246181645273579577),(198,477436539572674570),(201,3689592037711708176390),(202,7600896276281699024928),(205,1121499123834757255),(206,8523413677836462268531),(210,826973265903848965673133989902),(211,8523413684433464967302),(212,968374536876736655),(213,1035927981128999046),(216,8523229028602338467990),(217,56826413423925238221193367),(218,61816606602597340968607646540515205139),(219,128102769434758),(221,981904030141407347),(222,264949395168456883466030972938),(223,68726725247035),(225,113811198943371),(230,1058459724167897239),(232,70730646913613845308473515),(233,100617059303559),(234,1053944578930204810),(235,1053944579064422538),(236,103915594293390),(237,8634112154473641828406),(238,12214255649),(239,623992510003987372082510037034),(240,136904567341239),(242,1040432681274695833),(244,96218677100583),(252,6368924223503971487847260660776966),(254,4746653365566915461945483857084550),(255,127008962691278),(256,14362787926),(257,36272091640017462015500322),(258,7896134288640320413777),(260,9187496482082192269426),(262,7932888173449453944978),(263,102816619585650),(264,12322906976431257542670),(265,123617277223554400372670496),(266,614084151698538661635347169312),(268,927841584702537782),(269,8043753311868605218931),(270,2373205349243847972272472651284486),(271,203417369329699),(272,5111781304270406811949900633661465),(273,4464548962834483445792),(274,1040433780249403450),(275,940931153109909574209830871072),(278,74961924229800240000598184),(280,3449191),(286,12765583798204147130397),(291,93702598165050352866877490),(297,7158160955549188022410),(306,1022419931495751795),(307,1441184319908610073),(308,69822365989283351690920078),(310,8375664078812863381619),(311,986406528176316550),(316,117269494288334069109948482),(317,120407060521102),(318,136351858475160),(319,3449203),(320,9150458859502760444038),(322,4243192540849809039422),(323,96217536315537),(324,1414163272303001642),(325,1414163272303001626),(326,109412029908202684592807978),(327,517946396431958042),(328,7932820613957350989848),(330,1135043455740772441),(331,581901641826260206933842739338),(332,2072690),(333,846825948315481241548315213846),(334,127005338452103),(340,1532018),(341,102816551526454),(344,7342856269032351456755143421026400),(345,8412566580757211185309),(346,1695918),(347,113811198836883),(348,34760417753075723381891134),(349,963883580156223566),(350,391858252256100374),(353,10201727009),(354,69520134538887693346193522),(369,96217603424401),(370,14794739153262386675778),(373,5756041752418271895585),(374,7018293141068443015225189143044183),(376,4746593935073677635094102693044286),(381,309519769833269760531089547290),(387,12987052816778924843040),(388,30226724537062932370325538),(389,247614002861602096447494873094),(390,138553096355903),(391,139100435464246),(392,522480784197009458),(393,571997215002192502084613578894),(394,777461105199692869803893530679),(396,111829918476942290041921591),(397,1135043461982617715),(398,69823804979436288843079735),(399,8523413693231168536710),(400,1035941177416278150),(401,15705333875),(405,15235178610),(409,995409330659524750),(410,2332724718724998253256490438705158),(411,8597218685024632193230),(412,977399328853983289),(413,119311039037584),(414,9150548929847785488473),(415,4243161012903638188054),(416,113811735830663),(417,1135035763588415551),(419,138553096110173),(422,120410819158130),(426,921139219441970303187357958226),(427,827043686533867342118183862342),(429,1026938926433427591),(434,8633639236378512916532),(435,1053962173263995018),(436,11745288327),(438,12986944727088460570656),(439,55497419007054343473973257905663180870),(440,1612348596895367238),(442,279253966913847318),(444,4243237584543737692202),(445,7626493056676983223133020365422626),(447,76171514150199426809127027),(449,13208413755560050876486),(451,1504246261309063238),(452,963886882650996851),(453,981902380672106611),(454,1504245711217672206),(455,1135035763589070963),(456,11437499272096421175334),(457,136905641074802),(459,100617059254407),(462,9298280537014675341427),(463,98417968562239),(464,842273746773524594),(465,986391135013691527),(467,932341339932147846),(469,981886983817895994),(470,8412670175645416308881),(472,1040433780785995891),(474,6863013045421294633075),(476,118761685409906),(477,1040450275608486038),(479,842274297670320242),(481,4612122917624391122976),(482,102265050841121),(483,1842040973782655010),(485,1117012560395837527),(486,38884584370724170689115804658775310350),(487,4665486585323319638737845700706419),(488,13892706443),(489,108203325485547936780312655),(490,792356585406468019264755843104),(491,981902380739747986),(492,6863017558368448749683),(493,3984978655114472964138),(494,7785363769252576936051),(496,16913219758),(504,26599578134329822517215302),(505,1597584),(506,12765628834750780792858),(507,7158124910807975280774),(508,36573806468986316895223830),(509,1040449725315760270),(510,114363102257291),(511,73752592536779443454320793),(513,125908511481958),(514,13208413755560050876454),(516,284758551601733291994249576486),(518,14351864145614343323654),(519,4464575989931483578424),(520,1540279456911474758),(522,1540279456911376406),(523,1540278906820018198),(527,8486488680436113793171),(539,837770147146031219),(543,2434136767347830231678982132613144),(546,129204361674891),(547,1504255607157899278),(551,100617260572735),(553,1040432681274695830),(555,7505070978810781986970028349177906),(557,1558296054712647754),(558,1558296054712647706),(559,1558296054712582170),(560,1558295504352788506),(561,8523422700980246069390),(562,1049465171444301974),(570,579425457376087913271931486236),(572,123314123386407213708361757),(574,11745321099),(578,981904029939548275),(579,1139547610359202005),(580,4243233078742872473638),(582,563008784273375294),(583,986407080079573106),(584,8634058125027579117706),(585,1695939),(586,871585959133831136440144814112),(587,12987052816778052313120),(588,34760233285634986286137366),(589,873798944500670602),(590,12322888959833724805134),(594,118208238592135),(595,579425458482892557694504747046),(596,1585320401323032608),(597,1585320401054597152),(598,1121523315976298665),(599,8634116658627051675711),(602,500916249595990120877827675837286534676546),(603,108211921663782136115421222),(604,1666451723256750181),(605,118209245290641),(606,111834013960417611940257874),(607,6863013050369096867955),(620,117570471080877648846643206),(626,6863013050369298194547),(632,100066363097116),(633,981847947128528979),(639,12618090910408166268998),(644,481939041164967978),(645,1035911484024758359),(647,12986944727088460202013),(651,788215707032813718),(652,118207567044679),(653,100615851237521),(658,123315045737123898500644930),(669,113810192146567),(673,13355924648406880313355),(676,1441184320109936669),(678,13724918087124272185396),(679,12765664863547799822362),(682,8486475169637500305608),(684,3383355),(688,16711983320),(692,7018293144695921571928420030791706),(695,7748470262960195641433),(699,981868287690743863),(704,31133418919791601094230038),(718,1139547609419407541),(720,9150548933144977547322),(723,2332742054721546701964535277076506),(725,240187873930720264126225162266),(726,3473470),(727,8486466158039661658246),(729,2435123350013602775046),(731,213311967100962),(733,15089733908562725388294),(734,224856839192610),(735,579425459663930110099156189318),(736,3449143),(737,37783211944481459865608224),(738,436899746759032864),(739,3547451),(741,10470162465),(742,74959009283906837427200087),(743,3350799),(744,3547417),(745,13208332681419566997542),(747,3318043),(752,117657945710681),(754,3539006),(755,222108060123170),(756,96218006110347),(757,162184676409378),(759,59485042142221567771490253207658119174),(760,963870386017198219),(761,31133418919791602369683488),(762,1035928528602734689),(763,264948790447315183715521740814),(765,136349642858551),(766,14362001441),(767,1117010367815032890),(769,3547447),(771,1040445325121503367),(772,3416379),(773,100617059156103),(774,10335928343),(775,80273610948675),(777,11806461176817912307744),(778,32989308600346),(779,188030850195478),(780,3547457),(781,3187015),(782,11409670206),(783,1630361895557636173),(784,14942313105852063088706),(785,80273610948709),(786,1035908187906162790),(787,15052993570294320398402),(793,10470228001),(795,136349643120727),(796,3481935),(797,3514703),(798,3187027),(805,3514711),(810,3416411),(813,3514715),(815,7158165463547801387146),(816,702641815480746012),(818,123624471422195407838773273),(819,102264782405665),(820,113810192179339),(821,1116972981198831736),(823,113809990828177),(826,1441220604195176480),(827,100616052613262),(828,3481959),(830,13577366647034503503951),(831,981870490875019297),(832,3416427),(835,1058448728514674830),(836,1053922586415644778),(838,12322906976431257542726),(840,1022413333821800586),(842,96217603448967),(843,120407060586646),(849,15705358563),(851,85770296361021),(852,927841585306673206),(853,136351656902713),(855,32342566113845914806902846),(857,14020088505352482938909),(858,13892927550),(860,128653061865505),(861,436897547668668448),(862,563013732277125182),(863,3407934),(864,1504253408134668358),(866,100616455323795),(868,981870490338205789),(870,1135026962529263709),(881,657601420891267097),(888,684627416971264024),(895,123314123386405015691821122),(922,118208238690451),(924,819735405792378934),(926,837749804301860922),(927,1026919683100868776),(928,544992185666748472),(929,827014676889565655717609332750),(931,927821796849270862),(933,963869287847886934),(935,981864992377716826),(937,80273610948704),(939,37782879903081534077534237),(941,136353804386393),(945,1121530463070650568),(949,1135006073687965820),(951,240186664709775268365698596889),(953,871585958027008451779867836448),(958,9298212975317508284491),(959,1585320401323024416),(969,4612122911575868964893),(1002,981897974974726225),(1003,124806851911818),(1009,96722588838731324974399520),(1011,819754099772031030),(1049,1035926881885814886),(1065,1523886),(1068,1504255607157899334),(1069,138554169466976),(1070,7158178969948368552070),(1071,1026942225639678146),(1072,113813011112078),(1073,3383655),(1074,68723436568618),(1075,136354877743200),(1077,436899747295903776),(1078,932357836364963985),(1081,13892706439),(1082,1657384043480358991),(1083,7896134288640320413774),(1084,4612231017210124419128),(1085,279253966913945622),(1087,118209782366271),(1088,32989308665882),(1089,3440702),(1090,3506238),(1091,436897547735777312),(1092,8296332496021207130562548075782162),(1093,102816082665614),(1095,1116994972370288697),(1096,9150625517433353994438),(1097,1053925882802675799),(1098,8634112156672665083962),(1099,522480785270915134),(1101,436899747295903769),(1102,13892968618),(1105,8486470663288824971398),(1106,12483674175),(1107,7158165463545855164550),(1108,118209782169742),(1110,120406792102030),(1112,1044962122311065775),(1113,1121523864993988761),(1114,932356186829086859),(1115,10738679823),(1116,138549270880380),(1117,113811198836890),(1118,963850593868234838),(1120,1134987380043858044),(1121,4612231017210392854588),(1122,3514721),(1125,32342344752912630836101149),(1126,1134987379708313724),(1127,837755852756664378),(1128,30226244885683271100694562),(1129,1040449725382910154),(1130,563008783870550058),(1131,74961001559265853015834656),(1132,96218006102151),(1134,517946946456313882),(1135,3449175),(1137,1116994974383554617),(1140,1040432131183337622),(1141,1117010367546597430),(1142,120407060586638),(1143,3416445),(1145,8634058125027579388042),(1146,136351656443961),(1147,14315123807345938333762),(1148,87971266240659),(1149,102815075868819),(1150,846820508149126327687409426454),(1152,9298140911124588765262),(1153,544992735422562360),(1154,102814740168794),(1156,96217603424395),(1157,102816082477195),(1159,968374534997622918),(1162,113811198787734),(1164,102814606057614),(1166,127005875363982),(1167,3579064710502268796942),(1168,138550948626493),(1170,2941271),(1171,1040432130981970062),(1173,138548934582331),(1176,15503745190),(1177,3800425643785434152982),(1179,1053968764360220768),(1180,12550791307),(1181,113812004266123),(1182,16711983288),(1183,102816686727315),(1184,7158178974346683555903),(1186,14295900304),(1189,118208037339289),(1190,1711436585058926652),(1193,3948017612972844769342),(1195,1630371791766306890),(1197,10537279627),(1200,563008783467921468),(1203,3481963),(1204,59485062437019639940397353020015870024),(1206,10268844167),(1208,13651108582383788974135),(1209,13087760490),(1211,50031738830877),(1213,4464548962835691454496),(1214,11745247375),(1215,873796744135131270),(1218,13893034119),(1219,1695887),(1220,56523739179593322934091839),(1221,109417084888105854285119562),(1223,118211594215559),(1224,114363102478511),(1225,96217670467723),(1229,114363102445743),(1232,12765709902292852490266),(1234,113813011087535),(1237,13892722831),(1240,4612122918172938952736),(1242,1134992874514653275),(1243,1585320401054588960),(1244,8412544060559849750675),(1245,12765709902292852555850),(1246,58639802162356030840946826),(1247,436899747296043070),(1248,4427691511732232421410),(1249,2028466290842674116885172300431366),(1250,11806479191216153165853),(1251,29319698112943136233275424),(1253,1693419987324829721),(1255,1040455772025577647),(1256,1657384043413250121),(1257,113812003971134),(1258,69822365953250156289835071),(1259,4612122917624927993888),(1261,1612355193965133894),(1262,70730204160208885702017159),(1264,11745411211),(1266,563013732276879420),(1268,1116979029653635192),(1269,10335993889),(1270,10335928353),(1271,571993285735001815661434486886),(1272,9187505488733838868674),(1274,12282355847),(1275,128106460790951),(1277,85221144526906),(1279,91819959500935),(1280,13087727702),(1282,103367400792108542871592982),(1283,1040455772629491847),(1284,4243165518152533000218),(1287,981886983818403975),(1289,12765664862997775466522),(1293,12322888965331752706122),(1295,1040450275608510671),(1298,3039294),(1300,927825094242844729),(1301,517967838720802866),(1304,100617059377294),(1307,100616992120970),(1308,9298194954321929101383),(1309,4243030392569445408790),(1310,100616052646035),(1311,1666466560019808338),(1313,1026919682631098536),(1315,10738581527),(1319,12550783066),(1320,2809918),(1321,927843784329928762),(1324,788221204657979531),(1325,1135043460975263849),(1326,101167351988371),(1327,36573806509514315025088537),(1328,1121523315976626377),(1329,11437260579115939078166),(1331,69520872489715433678684294),(1332,100616052621465),(1333,118761684885575),(1334,7158160955548516860042),(1335,972895730301067417),(1336,127005338443918),(1337,34759975017706604842237978),(1338,12987070831177367150624),(1340,3579064710502537543712),(1342,129205167054990),(1348,309515236545922659105995464738),(1351,136905573728345),(1352,136905572950073),(1355,1116991675178483832),(1356,9187505488733100589209),(1359,932346290217803914),(1360,623976789503702350425024282656),(1362,11437499272096421175318),(1363,111229698818180833809653831),(1366,13355924648408021327914),(1371,9150625516330956480680),(1372,68915671629080378624761991),(1373,1026919682631073959),(1382,127005875363979),(1385,1040449723772100783),(1387,1053955570891857998),(1389,828762948898177171),(1392,8043483057952845250653),(1394,98967590600848),(1399,8117553800061904306330),(1400,122408351372412926619615298),(1403,6863017558368784269427),(1405,113812004118673),(1406,9150404814659709632569),(1407,96218006110353),(1409,921139219441970303187357696050),(1411,113811198918795),(1412,129206509232267),(1413,8523413693231168536719),(1415,113811198886023),(1416,111829881506892948957519927),(1419,113811198754843),(1421,117659489394774),(1422,9298212975316300472413),(1424,9150512885652569923662),(1425,3383358),(1426,34088887451680),(1428,9150422813660022513722),(1429,11745443855),(1434,9298086840441269624910),(1435,9298122867041077305433),(1440,1053959970750283865),(1441,7896044216647773003834),(1443,100616052547719),(1452,7158178974346951868550),(1454,1135024762164027481),(1457,968376736504209471),(1458,129204361732238),(1459,968376736571383955),(1460,118209782218815),(1464,12322888965331752706062),(1469,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc17c8a510535 0x24641c0805f0b2e 0x342ca80c30ac6 0x2dc043812302a2) (w 0x281a05bc0f50402 0xe9a07ac60704ca 0x2de05b80f51272 0x3d64ea82f102a1)) (q (w 0xc7a0efc15d03bd 0x2dc0f381cb0646 0x82c4be422b8102 0x3fc2ca82f1053e) (w 0x78c03d80810b2e 0x15da119c1a10402 0x30c0678249067e 0x6ec36b81710172))) (q (q (w 0x17042bf86d10852 0x8040c782f11106 0x8a42cb80ff046a 0x230a05cc22f046e) (w 0x2f407f86eb068e 0xacc2cb85950172 0x7fc55d82330542 0x1d411581990342)) (q (w 0x162c05b808100f6 0x1aac48c817e8173 0x5fe14981ea817b 0x1ce207fc59701fd) (w 0x8b20ccc18f06ea 0x9f411c831b05de 0x66448c820b014a 0x80407a80bd0186)))) (q (q (q (w 0x60c2ca832301fe 0x12543cb40a58346 0x2c8c2e086630496 0x5740b081f11106) (w 0x17c414f80c302a6 0x72448581270bd2 0x3fc100818f014a 0xcf443c40a583da)) (q (w 0x1f9c3b58a9704c6 0x2dc0bf80a514e2 0x2962c580ff0172 0x2f60d1890b01e9) (w 0x3d61ed859f12a5 0x5fe3ca85770491 0x6663d28a630e21 0xcfc15d80f51125))) (q (q (w 0x17040bf8199077a 0x30c0c782011106 0x3d40b081de81eb 0xbc405e8597029a) (w 0x3d610081a301fe 0x7c4105824b0e71 0xbc407a81b9053e 0x63c07f88830b82)) (q (w 0x80405e80c30346 0xca40b688d081eb 0x169420b853307ce 0x5fc0cc83bd067e) (w 0x5c417b891906d6 0x220c13f88df0b82 0x5b60c786bf11de 0x5b44b989e50fd5))))) (q (q (q (q (w 0x9742bf853f0ab6 0x5340a98217164a 0xcfc0bf416d85e2 0x220c2e0842901ee) (w 0xa8407a40f78186 0xbbc27a839c81eb 0x12e407b80f502da 0x24e4178814d0b2e)) (q (w 0x68c05e80c30c2e 0x9fc00481ed031e 0xc8c44184ad11be 0x2dc0ff80ff0402) (w 0x2e42c580a514fa 0x684136802c814b 0x29605b80b9014a 0x29405bc59707c1))) (q (q (w 0x4a439e40a58b16 0x14441bc40bd824a 0xac2c5884281eb 0x165c15f87b5102e) (w 0x27aa07bc2bf0f6a 0x258441b40ff8186 0x3dc023416d8b2a 0x5fe2c9883682e3)) (q (w 0x666383815d1175 0x12fa0d1c2630445 0x6ee03580eb81d6 0x209426684cb1162) (w 0x14c25d8ae483bf 0x14e0c4818b030a 0x100c41f82f90705 0x10a43fa85610436)))) (q (q (q (w 0xbd4029886b0efe 0x3dc4418231104a 0x21c33783328417 0x254c22d87f5068a) (w 0x1d2c50483bd0206 0x1564331846b0416 0x1c9c07b86bf0caa 0x6143e9875501de)) (q (w 0x209426081890316 0x7841a0806a8417 0x209426684cb1162 0x4dc081819883c3) (w 0x237c0f0879b11ba 0x3bc39380f71106 0x209426087d30eaa 0x20dc10585a90542))) (q (q (w 0x133c3da85890b0e 0xa641de840109a2 0x1abc41941998026 0x6643fa81ff074a) (w 0x6240c2818b0802 0x20dc009882501ee 0x77c57e41998b0e 0x14c167825d127a)) (q (w 0x16a41508199100e 0x13442ac86110416 0x6240c58185099e 0x162414c87b501ee) (w 0x11c2c388370026 0x2744292405381ee 0x1d5426085110426 0x5fc41280f70fa6)))))) (q (q (q (q (q (w 0x20944d88471102e 0x614029876b0f6a 0x5fe07b818b0312 0x11c417d810315fd) (w 0x3dc03a88ed102e 0x54c029876b054e 0x564393815b0e0e 0x1564345817f15ca)) (q (w 0x61441288330f6a 0x3dc023818b0312 0x9742be8afc82ff 0x13442f28603048a) (w 0x62c0c4818501ee 0x132c26684e3031e 0x22c43cd81fb0f36 0x1ed426684cb02e2))) (q (q (w 0x4d440b417182fe 0x209407b896108e2 0x614029876b054e 0x5c43da81890316) (w 0x14c068883680a7 0x5c6003805382e2 0x11a0bfc58b00a5 0x205a0b8c0f702e2)) (q (w 0x5fc3b584710b2e 0x62c0c48053104a 0x158419e4199830a 0x3dc3fa89bf0852) (w 0x62c0c48171104a 0x5b20b8c199030a 0x1c9c0bf876b055e 0x3dc0c4818b030a)))) (q (q (q (w 0x1b8207bc19900a6 0x14c0b880f715f6 0xaa42cb838a80a7 0x5b60ce8ab681ef) (w 0x2c3a0b8cb5d10ad 0x1b34254402f805e 0xbc15a417f8dbe 0xe0402f89d2805f)) (q (w 0x62603c8016830b 0x17c0c5c3a7008d 0x67605881998702 0x4d20efc99b0569) (w 0x6840e841e18712 0x21c44e81ed0386 0x7860f083d683a3 0xfdc0e680f703a1))) (q (q (w 0x39405882df010e 0xe0402f804701d2 0xe0402f86b481ef 0x6720ffc05b03a3) (w 0x17c30e419d81ce 0x16c0ce807d0702 0x2c3c023407d833a 0x3b20cec38100be)) (q (w 0x3dc03e80b1005e 0xbcc1ac83d6805f 0x17c1b1818a80fb 0xbc06a80b10702) (w 0x1f40ff836681db 0x3b4058802f01b2 0x1f41b0818a80fb 0xe0402f802f01aa))))) (q (q (q (q (w 0x2694023402f8162 0xbe017838100be 0xbe420e82bd0401 0x30c1c0805f005e) (w 0x43a017c0f70766 0x15040b8407d82ba 0xbda058c56d0ae2 0x14c44840ed80a6)) (q (w 0x3e029800e81ef 0x217a0c5c05313e1 0x14c54c41ff80a6 0x85e029835a8417) (w 0x1cfa10dc05308c5 0x14c4dc422380a6 0x8ae0298ab88453 0x22116c0531485))) (q (q (w 0x14c159400980a6 0x8ce02983ac845f 0xc4a041c0530105 0x14c08f423580a6) (w 0x14e02980fc823f 0x80a07ec3451321 0x27944b08b2507da 0x9c4115804e8407)) (q (w 0xbc1dd422b830e 0x2cac1c64239943e 0x2214284863b0372 0x91616c82d505a6) (w 0x25c2132c18b0471 0x26ea136c2d705b2 0x118213ec2d705aa 0xa4e16b82d5162e)))) (q (q (q (w 0x183a136ca2504d9 0x1f7414980f901c2 0x1f2444285090cb6 0x85c0f581b9026a) (w 0x1dc416c82d5010e 0xad61c082b380be 0xaf432d80c30525 0x17c16b82d3110a)) (q (w 0x1f143e482938702 0xaf216fc771056a 0xb5c16989150186 0xad43e2838100be) (w 0x54c2a442f18ee2 0x30c26e814f0482 0x179415e82310c32 0x4ac38d87a71106))) (q (q (w 0x21c16f82f10232 0x1f6416b82d905a6 0x1f141c0805f0ee2 0x1e436a4241856a) (w 0x16540de87dc856b 0x220c13f853503ea 0x1f4416c82d50506 0xe0402f82d70002)) (q (w 0x413687a68003 0x61c0805f0482 0x1f320dec2bf04d9 0xb4c2d6863910b2) (w 0xb0400087c105aa 0x7d616088848003 0x6e43038b070c1d 0xb542ca87dd0a12))))))) (q (q (q (q (q (q (w 0x1dc400082c105b2 0x9040de87a68483 0x49423087c88483 0x185c06189150206) (w 0x192c3b882d705aa 0x86a136c1f50cb6 0xad4000826d01c2 0x1f72000c2410ee2)) (q (w 0x1f043b882c1048a 0x19c3d38a7d0002 0x43e0838d037a 0x18ec3b882d505a6) (w 0x6f6068800183ea 0x255c0fac2990fd1 0x6f43ee85ad12ce 0xb0416c82d50002))) (q (q (w 0x6f606b86968003 0x1dba10dc429044d 0xb4c3e683a50042 0x214a113c6f905aa) (w 0x4d43e482a90526 0x38a120c7c10f8a 0xacc3e040e381a2 0x35c0a342418482)) (q (w 0x22a43e2822702ba 0x118411e81030e36 0x1f3442c86350caa 0x1e9c16b82d505a6) (w 0x90409a87c90552 0x7d20a3c0010f1a 0x4d43e487cd04fa 0x19c1c686350caa)))) (q (q (q (w 0xb541698241028e 0xcc2428424828f 0x44c1da860f131e 0x51c08c8117022a) (w 0xce000878d01d2 0xcc0a5815f0da9 0xce000878d01d2 0x28f436a895b0c1d)) (q (w 0x7d6000878d130a 0x1be432584310821 0x7d402f815d110a 0x1f1416b82d30702) (w 0x294420841f58066 0x1f14113c2d705a6 0x7c4515423d8066 0x1f9437c80d702ae))) (q (q (w 0xb6411e842f0862 0x1f14000878d05ae 0x1be211ec1470066 0x1e9c16884311282) (w 0x43c68771057e 0x9041d283f08483 0x1f140fa87c1047a 0xb5c16a82d30066)) (q (w 0x90453c40338f9a 0x1e9c3b88b630f8a 0xb5416982bf00be 0x89c0fac0010f1a) (w 0xb64515422782b2 0x51e0f8814705ae 0x1f9437c80d702ae 0x7d4113842f0862))))) (q (q (q (q (w 0x89e000878d02b2 0x1c6c0ac81f5028d 0x1dc20a3c7cd0066 0x19e42d6423d91d2) (w 0x90616c82d309ba 0x63c120823d0fb1 0x1f14074814704b6 0x1c6c0ac81f5044e)) (q (w 0x1f34000878d0066 0x8ac0cd822c8003 0xcfc29f8a908067 0x23320a3c31110f6) (w 0x4ea070c0e701c2 0x2a843cb413b82be 0x1c0c064887a8337 0x89e0aa854883eb))) (q (q (w 0x29620a4c15f0291 0x10dc1da873d028a 0x12c426e818f0d8a 0x50c2c387b90532) (w 0x2da40318303114a 0x17c16082bf0f16 0xc0c20a86490cf2 0xafc3c58b6900c6)) (q (w 0x1ec2115c05f0582 0x2da4115823d9686 0x26416082bf0f16 0x101c0c785a68457) (w 0x1cf41e687af0d8a 0x20403d8299017a 0x53c08187b900ce 0x134c45281430b0e)))) (q (q (q (w 0x1e2c5b480630606 0x30c02f82c1057e 0x161c257422b8456 0xb0415f878b0532) (w 0xef42d34241914a 0x4a457b87af031e 0x40c3dc865f0532 0x8ac0a1858714ba)) (q (w 0x17c12087b70606 0x2da403187a9114a 0x8ae16082bf0f16 0xa64181834b14e5) (w 0x4a43dc87b70f5e 0x50c2c382410206 0x2da403188a500be 0x197c16082bf0f16))) (q (q (w 0x167413882290852 0x1ea4452822b030e 0x8a616082bf0f16 0x1e2c0a181d30179) (w 0x74e45282c1057e 0x15c49383f90f6d 0x30c06f80e50e7a 0x19dc0a7888f0b42)) (q (w 0x50c3de8b6900c6 0xafc45282c10f16 0x23a42fa87b08457 0x1ec0a2873d0166) (w 0x22940a1822b0102 0xafc3de82c10f16 0x74c18682290167 0x6c02185b28287)))))) (q (q (q (q (q (w 0x247c2c08a790782 0x17c18187b10be6 0x1edc0a181530e76 0x832021c001057e) (w 0x964083812d0252 0x12c25f83cf040e 0x17c1c080e910fe 0x229416082bf0f16)) (q (w 0x4a615f85fe820f 0x51605e82e30da5 0xafc3c588a5097e 0x35c11e41d38582) (w 0x41c031804303a6 0x74e16082bf0f16 0x9dc06b803904b1 0xc343d88b43089e))) (q (q (w 0x10c214812903a6 0xb043c5810700c6 0xa641864043857e 0x10e0218107826a) (w 0x10c09a82410619 0xc3412981448253 0xec42578241088a 0x6840a187a90252)) (q (w 0xb0415f878b0086 0x8944524043914a 0x41a094c2bf0086 0x1e2c021827507b2) (w 0x41e15f88a50582 0x223c03185a107f1 0x96406180d701d2 0xb043c58043032e)))) (q (q (q (w 0x1edc15f87bd114a 0x297c3d84143857e 0xafc37b87bd00be 0x97413980b302a6) (w 0x4a43db81070286 0xb0415f878b0086 0x2da059c2a90087 0xa5a05bc0430b16)) (q (w 0x24fc0d084af088a 0x10c1548043016e 0x5040d488a8820f 0x1c5b38259073e) (w 0x41c0748b6910fe 0x165c01441078086 0x1c12c82c50282 0x10c20080e916d2))) (q (q (w 0x162c1f04029820e 0x10241de87ca8253 0x7c410786890b2e 0x1f1c3ed8595031e) (w 0x26f412c82570016 0xa4083805f1216 0x50602180b7127e 0x50e26e89251409)) (q (w 0x165c18184b10f96 0x189432f86890552 0x30c49f805f027e 0x2dc2ca818f01ca) (w 0x51608381410086 0x28e442584b10285 0x17c1c0802b1022 0x1054547829a8287))))) (q (q (q (q (w 0xc0c26e867b0c96 0x50c40c88010962 0xd0c0ec8009046e 0x162c2cb82a9053e) (w 0x16540a281c900f6 0xa4083804300be 0x65c0c780d70186 0xa60a08251016e)) (q (w 0xc0c1de85a70fbd 0x189432f85950552 0x40c0938905027e 0x41c02f818f0052) (w 0x39402180b7127e 0x12643e540298282 0x17343ef85970962 0x25fc09f86250b2a))) (q (q (w 0x35c07280c3127e 0x10c1df804f0282 0xa412a81f1020e 0x2dc021802900ba) (w 0xac2c588cc8053 0x48c09380e5120a 0x31410e405d8086 0x1c4297801b0082)) (q (w 0x9fc1c68aad082e 0x195c31c896711be 0xef41a584b10cb2 0x59c378868905da) (w 0xb041c082bf120a 0xc0c0218123024e 0x26a083c00100be 0x1c41c6852f0082)))) (q (q (q (w 0xafc1a584b1155a 0xef402f83030582 0x162c1a140418002 0x9fc020409b8086) (w 0x196432b863912ce 0xd2c2d38a1302d2 0x26c1de805f0606 0x165408380190206)) (q (w 0xa404c80430256 0x1cac23988288083 0x1954230845d0696 0xef40208a050c8a) (w 0x10c2ca81170206 0x2ec0c9404180be 0x174433c80f309ba 0xb0447e864d0c92))) (q (q (w 0x12c402f830309a6 0x1c0421888128137 0x10c09580290132 0xd3c43185ee8177) (w 0x204c25589c70cc6 0x1d3400c82c100be 0x3ce000881b0962 0x204c02f83810fa9)) (q (w 0x2ec04d80c501e6 0x1c8c380867f1036 0x64020874d102a 0x26412e8595020e) (w 0x10c08b812b0052 0x47200cc05f0606 0x10c02e8019041e 0x6409480428033)))))))) (q (q (q (q (q (q (q (w 0x4a200cc0430256 0x209a020c0430256 0x1ca41a581550b56 0x9a442287091032) (w 0x17c0728081010a 0x4ac08180290132 0x189202ec043022e 0x17c1c08177005a)) (q (w 0x48c09380290096 0x9a428540858086 0x214072808100ba 0xa404c80430082) (w 0x6602182a90032 0x643bb89f51179 0x12c02181270246 0x1061cb80198052))) (q (q (w 0x7ba02ec01902a1 0x17406f824f10ba 0x1ddc02087c70086 0x1ddc58d80290096) (w 0x17da02ec0290096 0x165c3a780858696 0x1a2431284b10606 0x6e402e804300be)) (q (w 0x216042805e8137 0x19c05c8b7b0135 0x70402080290096 0x2cc02181cb0392) (w 0xae015874e8137 0xaa204dc09b03d9 0x71c014804b014a 0x218c1e940b38086)))) (q (q (q (w 0x13ac2b882a90d4a 0xa412e804300be 0x2cc3c0805d0866 0x1e0c01480990de6) (w 0x2ce04d8043039e 0x1e1c13a8271001d 0xa402181c70166 0x28dc0a8400f8136)) (q (w 0x3e04d8019001e 0x1e0c2588085149d 0x3c15480670372 0x17418180430136) (w 0xe04045400f80be 0xaa4014804b00be 0x1654007404b8086 0x10c04d804b0f02))) (q (q (w 0x12e2cb8042801f 0x1ec5bd802b1181 0x104025858b03de 0x3e021800f016e) (w 0x78c14f822f0a2d 0x6b404c80411312 0xa4007824f049a 0xaac05b80190086)) (q (w 0xe1a007c2c10086 0x193a00cc45b093e 0x11041c6846109b2 0x1d62014c0011386) (w 0xae0b4816f0ba6 0x1ff2020c50b1011 0x12aa021c00f12f6 0x2b6c57b404b8862))))) (q (q (q (q (w 0x8e4225816280bb 0x171c04f82ce80bf 0x105a042c00f0c32 0x22e00784890486) (w 0x24a04cc00f0235 0x57c57f40938342 0x27e00782488137 0x21aa059c00f0495)) (q (w 0x3c4e240b7801e 0x2ee00789d68173 0x2c8a062c00f10f5 0x3c2f240f3801e) (w 0x46e0078882820f 0x221208ec00f0d7d 0x3c2d64127801e 0x4ae00789528253))) (q (q (w 0x16ea001c0010005 0x425a413f8002 0x50e00082e48283 0x23da0a2c0010c41) (w 0x431341558002 0x6a6000840c8327 0xae20e3c0011111 0x3c02341cf801e)) (q (w 0x74e0078886808f 0x12220f7c00f0919 0x3c44b41f1801e 0x83e007889a840f) (w 0x2bc210ec00f0b89 0x429242258002 0x8ae00084788453 0x1af2117c00f0e81)))) (q (q (q (w 0x3c4814237801e 0x90600786ba847b 0x3ba02ac00f00a9 0x3c50440ef8002) (w 0x91600787e28487 0x10fa124c00f1265 0x3c4f2424b8002 0x93e00086fe849b)) (q (w 0x1e4a128c00f07b5 0x3c3574253801e 0x95e007831084ab 0x2c9212cc00f11ad) (w 0x4184425b801e 0x9b600789b084d3 0x34e000800f01a5 0x416000800f0209))) (q (q (w 0x84a099c00f0265 0x45444213801e 0x7e600081f884e7 0x234213cc00104f1) (w 0x3c05f40018002 0x69600781a4817f 0x11d213ec00f12f5 0x3c10a4293801e)) (q (w 0x68e00781a2842b 0x103a14bc00f0c25 0x3c07a429b801e 0xaae00782bc81eb) (w 0xcfa159c00f1475 0x3c0ca42b5801e 0xae600783c2832b 0xde215ec00f12c1)))))) (q (q (q (q (q (w 0x3c25342bf801e 0x91e00782468583 0x88210cc00f0431 0x3c1424221801e) (w 0x80e0078202850b 0xf520a3c00f028d 0x3c0cd42c5801e 0x3e00781f48337)) (q (w 0x11a0fac927008d 0x2b3453342cf88fa 0xf440238361000a 0x6040d542d1859e) (w 0xb4e03f89928303 0x11ac0a9821d0589 0x251408f8469011e 0xe541cd88610792))) (q (q (w 0x6b41bf81af009a 0x41c30c81ab0306 0x140f5858913c2 0x24ec16981350022) (w 0xb4403f836107f6 0x11a40178914800b 0xb4c00280ed06fa 0xd841ca88610022)) (q (w 0x784234400580fe 0xe5400689450666 0x11f4002836100fe 0x360ff8aee800b) (w 0x160c35581610bd1 0x256c490825b04ba 0xe54119800d13da 0xb444fb85970b12)))) (q (q (q (w 0xd8423e89e1116a 0x16002801100fe 0x20bc39286b30f61 0x14023400d90b6) (w 0x4653e8046800b 0x11a017c19f008d 0x1b04127404d8392 0x1fe065840b038e)) (q (w 0x150a047c1ed008d 0x114145411f869e 0x6a42db40458512 0x1d404386d88307) (w 0x6a64ff83a6833f 0x19a429d82b7074d 0x33c0a441ad808e 0x71e0e581a68293))) (q (q (w 0x7263a3851104a1 0x1a243a781e30182 0x4d446681a709ce 0x5dc0dc829901a2) (w 0x2ca0f0c17305b6 0x46c08185c10c1a 0x1cf40fd81b9051e 0xb6c27381e3031e)) (q (w 0x8ec0d3817702e6 0x7fe0b982db02ee 0x1e3c128c9cf008d 0x5cc16d817703fe) (w 0x273c06881d683ff 0xb6c0bb81ff03c2 0xb6c12841d782e6 0x3da0f0c17702e6))))) (q (q (q (q (w 0x75a07bc2db05ce 0x165c0eb41ff8b16 0x78c24881c884a3 0x71c0d384e70d12) (w 0x5cc16d81770372 0x9443a781e103ae 0x3020d3c1ff119a 0x1f0c02381730312)) (q (w 0x3d4344418982e6 0x7540c081ec838f 0x11c11d80d10303 0xa9c04241c9834e) (w 0x6e40e48299119a 0x19c083873d0c46 0xae40da40858552 0x5141c289c30d3e))) (q (q (w 0x10bc216842b0032 0x281400d875306da 0x22f418181cf077a 0x18ec3118167121e) (w 0x9fc093865b0c96 0x34c37840198236 0x22f40c8894b027e 0x1d4c3068a050166)) (q (w 0xfc08581090cc2 0x1ce414781fb0206 0x1f7c0e5873d0032 0x192c4b385c1051a) (w 0x49c094811b0cc6 0x59c0dc808501e6 0x69c31281890c46 0x5cc023874f00ce)))) (q (q (q (w 0x6e0a988b68033 0x233c0c0828f01a1 0x1ce400d8103022e 0x6403381a70372) (w 0xb2c30a401b808e 0xe1c2518752807f 0xaa439e803f08b2 0x49c155863b077a)) (q (w 0x243c45e83030492 0x18940c481b90036 0x6e00c874f034e 0x6c0b982eb0f9d) (w 0x54c0338a470032 0xabc08240198032 0x4d42c981c68037 0x18940dc8589119a))) (q (q (w 0x660d38019007f 0x111a01fc1a7007d 0x6241a581270c76 0x1d3c2ca86890032) (w 0x6bc0d54085807e 0x57c0f6890f012a 0x127436b897d117a 0xba417383af074a)) (q (w 0x25dc33086250702 0x21439e81270c76 0x640d381890372 0x5cc023803f0e9e) (w 0x14c200cc1730f9e 0x6c4229403f89aa 0x13142638874810b 0x41648e8046812b))))))) (q (q (q (q (q (q (w 0x2ca063c735018d 0x9c0db4109831e 0x179a013c101084a 0x54c0a74101844a) (w 0x20604080468217 0x53a085c0e70216 0x39e073813f8102 0x11a0b3c287008d)) (q (w 0x248446e410f821e 0x62606c816682e7 0x31a0d3c6330b96 0x11a063c1a702a6) (w 0x53c39a81ab92fa 0x820d7c1a702a6 0x8606381af01b2 0x42c00b81530e69))) (q (q (w 0x69c0108153021e 0x31e03a80468043 0xaca044c08910ad 0x11a085c8dd0592) (w 0x1c023410f93c2 0x180c0f4809e800f 0x53c08382610186 0x11c25d80750522)) (q (w 0x1cd44ad87390032 0x6609d815f094a 0x10a419c82410df9 0x97401085831166) (w 0x33c4ad868880eb 0x44c344415f8296 0x1cac4b6815f022a 0x54c35c86e502b2)))) (q (q (q (w 0x7400f81f082bf 0x7e0e08046803b 0x9120d3c25d04b5 0xa9c04c41af854e) (w 0x1e540e7879c8363 0x68402341b58f22 0x70635580c4836f 0x11a0e3c1eb008d)) (q (w 0x63c04f4197832e 0x21604280468393 0xc9c011861b04f1 0x2dc0e9864b09fe) (w 0x23f43f74023824e 0x32446f81cb856a 0xc520dac1b50236 0x23ac10c41d5858e))) (q (q (w 0x7862de824e83af 0x7a621785410b85 0x74a0f5c2410fed 0x75433a41ff8752) (w 0x47430480f30c22 0x9462ff8194844b 0x3213cc3350555 0xa9c101400d868e)) (q (w 0x208c4178829050f 0xe9412a42898ea2 0x1ff440f8849109e 0xa3609587fc8517) (w 0x25320f2c27703c9 0x1e7a148c82f0d4e 0x1e443c587170eae 0x1e2c143879e855f))))) (q (q (q (q (w 0x1ff2159c7990e6e 0x91a162c77f060e 0x9ac11342478bd6 0x3741ee856e844f) (w 0x1b7a06ec7fd1642 0x8e403142c78d92 0x1ec2164c429085e 0xb2e3de88e300aa)) (q (w 0x152168ca6b0d19 0x1bf2169c79711d6 0x9ac02e88a709ca 0x374031405d84ba) (w 0x17206ec7fd085e 0x68406e805513c2 0xa8c123405d8ffa 0x5b60b6804681bb))) (q (q (w 0xf7206ec0dd052d 0xc8c0b641a1883a 0xddc55386c085ab 0xb660d181d685af) (w 0x22211ac0790469 0x10d40a042df84c6 0xe94120877f092e 0x26140354141812a)) (q (w 0x7ec13180dc85c7 0x184441887590f3a 0x37608d85c101e6 0xf7c21c861f0615) (w 0x8cc0e9827d043a 0x11a172c3810736 0x29bc14a41bb8376 0xd20b8c42902e2)))) (q (q (q (w 0x1c44039803701b6 0x15c4120826b0ffe 0x296c42b85f502e2 0xecc2148422806b) (w 0x14d402a80b10186 0x1e940fd8263018a 0x1bac0c782f9006a 0x12c452d840513b6)) (q (w 0x1a94425885710a2 0x46c13f823101e6 0x14444e88228806b 0xca40c940378426) (w 0x2c6305804680e7 0x36e26484c70b45 0x11a0b8c55701d9 0xae43df42959162))) (q (q (w 0x13a403742e78f5e 0xa9c0f7824d0cea 0x2d94518800880df 0xba62358468849b) (w 0xf620d0c1a109cd 0xcdc2bd42eb84ea 0x20d4112885085db 0x1d8c1d98a3e85e3)) (q (w 0x23543b442f58aaa 0x5ae0b5816f0eba 0x27ba01bc03704d9 0x30426982390886) (w 0x234c03c833a8183 0x3da03cc23907f6 0x57c41440f785c2 0x5be1d982e882bf)))))) (q (q (q (q (q (w 0x2c420ffc43903fd 0x7b209cc0cd0272 0x21e04382b70352 0x1efc1cd80fd1341) (w 0x21a07ec7af05ce 0x15e45d889d00ae 0x6a615b80f9074d 0x96410e84bb00c1)) (q (w 0xc0c04a836e83db 0x10b421583a50efe 0xade594819484b3 0x25a2170ca5305cd) (w 0x13ac237846d03fe 0x1fcc3f787fd0962 0x7fe08d82310fee 0xecc27481ef06a9))) (q (q (w 0xb9e2b182ed0af6 0x14fc10382d10145 0x50c31e869d05ce 0x187c17a832502aa) (w 0x294c3bf842907ce 0x18ec3d98895032a 0x46c13f8127118a 0x28e200811d0d02)) (q (w 0x1b041a7801d04f1 0x2dc43bf842d00fe 0x65452983031436 0x231431d87b30f6e) (w 0x46c118802b024e 0x2314046877e803b 0xfc2b6408d824e 0xfe0fd85410722)))) (q (q (q (w 0x50e0d48a0f1175 0x53a0aac17702f5 0x71402341778062 0x7160f3804682f7) (w 0x11a03dc07b008d 0x76402341e383c6 0x79e436804683b3 0x11a13cc445008d)) (q (w 0x85c02342d187fa 0xb9e4798046842f 0x11a174c3f7008d 0x1a1c02342f591b2) (w 0xbee48a804685ef 0x11a17fc65f008d 0x2a7c023430794da 0xc2e1b480468613))) (q (q (w 0x11a048c091008d 0x16fc023430d9272 0xc4e56980468623 0x11a18ac88b008d) (w 0x17a4023431b9612 0xcbe4848046864f 0x11a036c06d008d 0x2bfc02343339216)) (q (w 0x260048046866b 0x11a19bc8e9008d 0x20c023433b8746 0xcf634a80468107) (w 0x11a0e6c1cd008d 0xb4023433f897a 0xd063488046805b 0x11a1a1c85d008d))))) (q (q (q (q (w 0x834023407d80fa 0x29e0538046841b 0x11a029c053008d 0xc740234349940e) (w 0x70e0e18046863b 0x11a07cc0f9008d 0x2a4023429d853a 0x4c609880468153)) (q (w 0x11a049c093008d 0x794023409b8136 0x6060c0804683cb 0x11a0cfc19f008d) (w 0x93402341ed83da 0xbae1758046849b 0x11a043c087008d 0x1e402341a98352))) (q (q (w 0x15e02b804680f3 0x11a02ec05d008d 0x3f402340eb81d6 0x8d611a804681fb) (w 0x17f2023c143008d 0x2b8422f41438042 0x51e1de8146869f 0x5c627a81710afd)) (q (w 0x802110c4310441 0xd4621484310472 0x1eda1a9c987011d 0x23a14dc7b10536) (w 0x180c1c88355831e 0x5740d64359820e 0xd6e0c486d2835b 0x8bc100835d9652)))) (q (q (q (w 0x1ef43db87b10536 0xdea14dc23b11c6 0x3cc12d86a50546 0x44c47c435f84c6) (w 0xd8e0d1820086c3 0x24ac1a38429014d 0x40c08981250772 0x38410b82fb0332)) (q (w 0xd842e540a7930e 0x6a618581a881c3 0x30c06481670ded 0x23c369818f013e) (w 0x3b210bc1070c06 0x3b6090818b090e 0x62e26484c30a61 0x85e10b80c70da5))) (q (q (w 0x1c6410080190da5 0x184411d80b9042e 0x58402340b981e6 0x11e0d685930da6) (w 0x1bdc023859305c1 0x1ec43df80b904c2 0x31c37540478b0e 0x62c11281d506b2)) (q (w 0x41c08d85c704fe 0x11c0fd858709fa 0x1b4c467809a808f 0x54c33383c505ea) (w 0x23340638148844b 0x54c17a86eb0e62 0xc2e06781aa8293 0x6e408181c70296))))))))) (q (q (q (q (q (q (q (q (w 0x524153886511ba 0x54c0ac815b015a 0xc2c161414983f6 0xc2e19a814b029a) (w 0x20bc15388dd0206 0x161c07c82250292 0x6a023c04702a6 0x11c068401b8206)) (q (w 0x11c410d80ba808f 0x2ee07986b10c22 0x34a07cc1670da5 0x62c07986110cca) (w 0x34e0fd811b04fe 0x57417a83610c49 0x44400185d48293 0x220402280cb019a))) (q (q (w 0xe08385c7018a 0x94204cc9210131 0x86e3d882b706b6 0x552128c081011d) (w 0x5560ae807d0e6a 0xade03082c70439 0x39e0ae80e702a9 0xe441518169048d)) (q (w 0x62c083860304b6 0x5560fd811b04fe 0x1f417a83611199 0x23e4335424782ba) (w 0x57403e82f513d2 0x82c0b88582858f 0x49609282fa82e3 0x1e613282dd00f1)))) (q (q (q (w 0x51a105c2e10f61 0xd5a132c10301fe 0xb8631881930652 0x9b42a389d10201) (w 0x7405182008203 0x11c3dc823b0f56 0xbe41b8401d8f62 0x7440dc80f1057e)) (q (w 0x8c400e89870b12 0x1ee444a87b70236 0x71a00ec0470536 0x3d436981b9018e) (w 0x1edc3dc801d0f7e 0x63c087401d808e 0x30c01880b30302 0x3c4147810305f6))) (q (q (w 0x261c2c481d10372 0x11c08386030476 0x50442240a383f6 0x198c414884f0ff2) (w 0x802078c0f30d16 0x212207ac1ed058a 0xa8c0c140dd81ba 0x96c0b48191013a)) (q (w 0x41c3018391154a 0x46c13f81fb0316 0x92c17e80be813b 0x2742b38261103e) (w 0x7fc4db83a5023e 0xf940c580f30cc6 0x46c13f85310a6a 0x474340861f03f6))))) (q (q (q (q (w 0x50611d80dd0962 0x3d40a081a30515 0x3d611d80f30cc6 0x23d43f8811f0139) (w 0x374258853501ea 0x46c13f823b01e2 0x3c60fd811d0d02 0x57417a83610d11)) (q (w 0x3bc385872b00fa 0x1d743fc881b01a6 0x9fc0fd818b1052 0x6403040f58236) (w 0x3bc214871f03a6 0x115c3a287ef05da 0x50608d827f0316 0x2c0c21681450d3d))) (q (q (w 0x274176825f0402 0x1dfc08f84290c3e 0xf9429f8141136e 0x12c429a85310766) (w 0x1a0407986630476 0x9fc0fd818b023a 0x1ca0a0c5630236 0x16f41b680bf08da)) (q (w 0x206412f83a50efe 0x1d640aa81eb0fee 0x62c07986630282 0x3d408d827f03f6) (w 0x27419c82ec80e7 0x47c10083b30a7e 0x24dc03885350a62 0x1cc41387f11026)))) (q (q (q (w 0x28c2c480f101ea 0x46c13f823b0b36 0x7ec023811d0d02 0x4640b94073803a) (w 0x30c08440a38206 0x261c078c2fb011e 0x14d41a2816e81eb 0x37401f80888213)) (q (w 0x1a9411d82df006a 0x9fc083860301e6 0x15fa01ac0470236 0x47c214809d04ba) (w 0x1a040798663136e 0x14c429f8535023a 0x7ec08d827f0962 0x1ffc2888100807f))) (q (q (w 0x1a2c2588531007e 0x46c13f81fb0316 0x270433e403f81e6 0x7ac3fb884b04be) (w 0x1a2c0b5803f02aa 0xd42b182f101e6 0x28c083860301ea 0x74023807303f6)) (q (w 0x262c08481be806b 0xd442d882f126e 0x1a0408d827f0146 0x740fd8047023a) (w 0x40c078403580e6 0x261c0e881b9051e 0x740fd81070c06 0x34c1238710807f)))))) (q (q (q (q (q (w 0x2763ff8821011a 0x23741a381030135 0x274153826d0d9a 0x1cc01a803f02d6) (w 0xbc4158801d008e 0x740398035007e 0x76023811d0d02 0x53408180c30215)) (q (w 0x1d0a01ac153029e 0xd403380c700c2 0x9fc093863b08ae 0xfe0fd80210236) (w 0xfc2c480a30615 0x740a9822500ae 0x28c07a401d808e 0xfe0fd81070c06))) (q (q (w 0x3cc30882970141 0x1ce0fd81070b8e 0x86a04ec2f9017d 0x238c10b820102c6) (w 0x7402383230476 0x294c28c80be8143 0x14c00981950f56 0x11c3dc8323063a)) (q (w 0x79a029c7b1003a 0xeac369845b068a 0x7840ca40a3835a 0xef40b8836b0146) (w 0x98400985890dee 0x80410b825d04be 0x7411d87b100a6 0x1ecc39d81270cb6)))) (q (q (q (w 0x1cba029c0a10f52 0x1cc2fd82a5058e 0x1ce269815504c6 0x17c06089ab0d8d) (w 0x1404414405f94c2 0x40c011828f1426 0x30c2bf82fb0852 0x2c4418c81470a7e)) (q (w 0x8ec1c0805f0402 0x62c093865b0646 0x97408d827f03f6 0x17e269815504c2) (w 0x112c38f815d004d 0x1fc437e80ef0312 0x27421240278e8a 0xe944db842903aa))) (q (q (w 0x62436f409d8cc6 0x3cc013809d0e06 0x7ec0c581070b8e 0x98412e811b04fe) (w 0x8ec18e807502aa 0x134c0aa82610646 0x8c3f8402780be 0x2860b386de80eb)) (q (w 0x10a403a89b70e06 0x51c29f80c30afe 0x17c01382010632 0x3cc331823b0026) (w 0x46c13f81fb0316 0x554130825d008e 0x74029807309a6 0x6ac07082c2804f))))) (q (q (q (q (w 0x19aa029c0c702a6 0x3fc06780c504c6 0x17e0fd81530296 0x12406585010271) (w 0x196c147810b1426 0xef410f8b11024e 0x12608d827f0286 0x40c07f805f0381)) (q (w 0x7ec11d86dd0092 0x4c132804880bf 0x1ec063858900be 0x8940fd80350102) (w 0x9c0a1801d09a6 0x2f407e820a804f 0x5844b683350206 0x2e413086d30dee))) (q (q (w 0x1efc093865b0f62 0x6243754049804e 0x274088405f8e22 0x67c04b86df0266) (w 0x71c10685d7018e 0x6e408181c50bce 0xa9c43288dd008a 0x171c079816b00be)) (q (w 0x9fc0fd818b020e 0x554130825f0236 0x1ce19184d3063a 0xfe023803f071d) (w 0x10b42de822b0e61 0x1c444db877f048e 0x1d6331882f0ffe 0x67c05981a50dbd)))) (q (q (q (w 0x71c0c78067018e 0x1d443281b9038a 0x180c079816b007e 0x62c093863b020e) (w 0x11c08d827f03f6 0x8040aa826104be 0x74269823b00e6 0x760248047004e)) (q (w 0x7411280530069 0xb2c1ae85fe803b 0x7414c40278f62 0x2dc1f4854c806b) (w 0xcc40f7403f846e 0xfc13983a903a6 0x80c15683c70d42 0x1cec3d880270ac6))) (q (q (w 0x1efc00e823b0f66 0x9e02387b9006a 0x261c18b80fb00f1 0x30c0e4808e807f) (w 0x9e11280268093 0x1b7c363843d00a9 0xd7a02ac0e70032 0x22433a884114b6)) (q (w 0x18440b5801d05be 0xd4013804701e6 0x20bc02a836280e7 0x22412d86751242) (w 0x3dc079861105be 0xd4013823b00e6 0x1240a74055808e 0x180c0a982df00a6))))))) (q (q (q (q (q (q (w 0x11c01a8055020e 0x11341a683fe8093 0x15611a83930906 0x21140c8830109b5) (w 0x6340fc83650a3e 0x9b401e828708ee 0x8c408385c702d6 0x1ac415380db0236)) (q (w 0x3cc308867504be 0x99c21d800080e7 0x74c38883e708de 0x20841cd80d9043a) (w 0x4d416782d1065e 0x1da4013801d014e 0xd407986111082 0x12c1f182688003))) (q (q (w 0x2cdc1078267026e 0x410088b90e22 0x1844013823b00ae 0x49c32580f30cc6) (w 0x601a88410ed2 0x4d404680190dd5 0xd400087ff003a 0x286c09a877c80f3)) (q (w 0x43ff80790402 0x18ec00e823b1096 0x1e60238035024e 0x19c4422823f096d) (w 0x16f414380450a3e 0x171c0b58073007a 0x36c08d8231020e 0x19d412f86b1054e)))) (q (q (q (w 0x7403c80f30c22 0x158c0238035004e 0x6404c40458092 0x97c04f405f80be) (w 0x804218807500fe 0x31c047818f00be 0x9041d2877f0dd6 0x180c31d80010ffe)) (q (w 0x3cc08381270cc6 0xd411d87691082 0x1541708ad68003 0x1cac38586e503a6) (w 0x11ec29087df163a 0xa1c23f847708e2 0x5ac136803d0b7a 0x36c093863b0ac6))) (q (q (w 0x97c15380f30d62 0xd400e81b104b6 0xa9c0228049008e 0x7414480270002) (w 0x158c0238035004e 0x91c39840018092 0xf40f98002808b 0x144415e8471059a)) (q (w 0xa9c06d815902d6 0x1140a180f30d62 0x57c0ad8159015a 0x3c06180a08007) (w 0xf412f81f3018a 0x1d44411885b105e 0x158c00081430006 0x7402380350092))))) (q (q (q (q (w 0xd240cc4001804e 0xe4c38005115a 0x662007c07d0291 0xbec4c381130162) (w 0x1e54238826c803b 0x43c587970f4a 0x283c035813c804f 0x73417d801d1242)) (q (w 0x161c2c9831b004e 0xbe417281de806b 0x13ac26b86d1004a 0x1e743cf81db080a) (w 0x43cc87970f46 0x474340811b0462 0x1012012c0350926 0x209c416882906aa))) (q (q (w 0x261c012898500d6 0x9601a811b0462 0x34200ec1310039 0xa640134035804a) (w 0x178411e403d826a 0x7438180e904d6 0x4d40064045835a 0x3cc35880450532)) (q (w 0x2614035882d10ce 0x360128035007a 0x8043d281e90f29 0x1dc11c85870b26) (w 0x43c587970f46 0x960068987020a 0x8c35580030f29 0x1e8c10088eb05a6)))) (q (q (q (w 0x5b40b187990f2e 0xe0400080250646 0x1e52012c00d09a6 0xb2414c81350336) (w 0x3401287970f46 0x344c381050002 0x164c2c38026801b 0xc24138824c804b)) (q (w 0x344c380250636 0x4c07784f0804b 0x1e92013c7990e6e 0x1a2c02b8027006e) (w 0x1e5c3ce879f0ab2 0x43c587370f32 0x1940484027804a 0xbcc01d81650466))) (q (q (w 0x2bc090814f003a 0x124c4c280e901da 0xbac4c381790012 0x16c0e340098b12) (w 0x162400483110b5e 0xba2004c987130a 0x261c0028307024a 0x241c780058926)) (q (w 0x340128027130a 0x760e180828013 0x38c45482cf0331 0xc42012c985130e) (w 0x1a8c1048025003a 0x9c4c2800501a2 0x712002c00d0012 0x6b437a400982f6)))))) (q (q (q (q (q (w 0x1e9200ec71706a2 0x164c2c387950176 0x3bc00e8022804b 0x1e6439b84d30702) (w 0x99c23b8268803b 0x1e9437a826d00de 0x743ca80130006 0xc8c3cf80f30c22)) (q (w 0x1e643cb8077004a 0x18c000878b0e6e 0x414002800d007e 0xa64001c005130e) (w 0x8e00086d0803b 0x158c00e82b30f49 0x4006800301a2 0xc0db83528007))) (q (q (w 0x1641934003800a 0x160108153010e 0x360e381fd0921 0x23a002c0050005) (w 0x77400281b700a6 0x1c92001c0010006 0x16161875312b6 0x10f436881890de9)) (q (w 0x43d181d70432 0x247c02e401d8006 0x1084213842905f2 0x6dc08283dd00ce) (w 0x10040dd80e91402 0x25b451440218006 0x1fdc0358061045e 0x1f0c02e8043085e)))) (q (q (q (w 0x8403180030ffa 0x59c3744025803a 0x90413e875b01ae 0x840318025074a) (w 0xbc128401d803a 0xae43ca402180d6 0x42c385930f4a 0x1c5c00c86d0804b)) (q (w 0x6415740279196 0xc00087a50046 0x6401380128033 0x943cf87910f16) (w 0x6600080030d52 0x8e3ce8255061d 0x173c182810d00d1 0x93c05f82110ad2))) (q (q (w 0x8c16b80130b12 0x18ec32d806f0f4a 0x49c10e86110d16 0x6403180f30432) (w 0x1aa401283230f3e 0x1e2c3cc80770f22 0x4e00e80030002 0x109419082ef0739)) (q (w 0x3a400181d30852 0x742c382eb08ca 0x8e00980e901d6 0xcdc04280090445) (w 0x741758023036e 0x1c7a004c01301d2 0x31c09d88a90036 0x1843a287f30ffe))))) (q (q (q (q (w 0x161c0018009074a 0x6f459a40098026 0x1baa00dc8771202 0x8e38880d702ce) (w 0x964394800f0a15 0x6c01182b904a6 0x198c0e9821d0096 0x49c31d80f30d16)) (q (w 0x240413d8b34801f 0x1843ff826d018e 0x9600183a514a6 0x24c459b81af1685) (w 0x74c00781b703ca 0xc0798611004a 0x13f42c3800900c6 0x1b62004c013003a))) (q (q (w 0xa4c0c9813b0d82 0x130c0fb82a50b7a 0x95c12d82c1064a 0x97417c8321040e) (w 0x15ec2c184250a7e 0x9fc21483e7043e 0x46c0e9821d0c76 0xc45183b3024e)) (q (w 0x9bc106402781d2 0x9a01ac0e9083e 0x2d445480c700c2 0xf740c78035025a) (w 0x7417588a308ca 0x3a407580030012 0x15e421040278026 0x6dc18982950342)))) (q (q (q (w 0x7400980e9004e 0x2bda013c0090646 0x9dc06b81570072 0x21dc00d859d006f) (w 0xc0e9821d0852 0xe606b81668037 0x2dc133828504d1 0x18401c82bb0dfa)) (q (w 0x1fcc3fb84b10036 0xb43d587f90e8a 0x3cc30883230026 0xc004802700c6) (w 0x1624380401b803a 0xdc5a0804104aa 0x18c191802d02f2 0xde21483a50006))) (q (q (w 0x3c01182130451 0x254025842d006e 0xe9401582410efe 0x198c34582310036) (w 0x18c01680f30236 0xc0048323004e 0x4b2004c013003a 0x3a41da81b7006a)) (q (w 0x1e5c054800301d6 0x272c38140138002 0x219c36f80390c6e 0x1624279401b905a) (w 0x9e441787d7067e 0x6dc12282d5054e 0x43cb801b02da 0x1a9430887cf0f62)))))))) (q (q (q (q (q (q (w 0x18c08d827f01e6 0xbfa00ec0090026 0x19d412e86df00da 0x2a43e78587105e) (w 0x20bc291806e804f 0x92440984290b12 0x63c1da80c3140a 0xc0c49b81f109ae)) (q (w 0xc3f887b1104e 0x49c32580f30c22 0x43cb811b0462 0xc8c016402b9052) (w 0x7405480270056 0x4c03180f30c22 0x400487970f62 0x10a40e940098006))) (q (q (w 0x3a414c848f004a 0x1b32009c0090032 0x9410e83470276 0x2400c80130532) (w 0xa1c14c87a48027 0x1e7c13e87990e6e 0x43c586a901a2 0x4c03180090006)) (q (w 0x2c2a00ec0210033 0x6dc08283370656 0x39408782808043 0x6dc04980f70042) (w 0x640098003003a 0x3e437b401d8012 0x12c214802300de 0x184433181d3001e)))) (q (q (q (w 0xc03180f3004a 0x4c00c801d0532 0x1bc59b40218012 0x74c00784291686) (w 0x18c07980250c22 0x4c00e82990006 0x6401080d70012 0x20403d8174801f)) (q (w 0xd0200ec105066e 0x74072831f021e 0x3c0db80931262 0x2400180130032) (w 0x1c9411387028007 0x1b7c031813b0312 0x3cc30c86a50036 0x43cb882d020e))) (q (q (w 0x9c414400f8f62 0x20bc08382870c32 0x1d4441187b10532 0x1e5c004800f0ac6) (w 0x1d4a009c0030002 0x6dc00e80e5021e 0xc3cb87cf0126 0xe00980090002)) (q (w 0x263a78a050e8d 0x4e0db80c7011d 0x3e5a3806b001d 0x54c16180530ced) (w 0x3c000800303ba 0xc00081dd02a6 0xc0ee8013001f 0x35c00e40138002))))) (q (q (q (q (w 0x54c2e582c3147a 0x3c000800303ba 0x144453400f8026 0x9dc534867714ba) (w 0x146c0ad80048027 0x4c0568633025e 0xbfa002c153168e 0x28f4055811504ee)) (q (w 0x54c00285cb0586 0x3c00081dd000b 0x56c3e7400f8006 0x7741f980390df6) (w 0x600780030002 0x1b8a001c5f50ea5 0xb0c0568b4712b6 0x2814384400f82a6))) (q (q (w 0x72a009c6fd0e02 0x200cc1270c96 0x1654000401d8506 0x8e2cb80008043) (w 0x2012c1170001 0x162c00040278246 0xb614f80008057 0x201ac2a90001)) (q (w 0x134000401f803e 0xe647d8000806f 0x201dc9050001 0xe84000403d830a) (w 0x7600e89fa807f 0x2020c1b30001 0xc34000404385ee 0x11e18a8000808b)))) (q (q (q (w 0x2024c3330001 0x44000404b927e 0x13619d80008023 0x2027c04f0001) (w 0x1c00040518686 0x1560528000800f 0x202bcb590001 0x65c02740018066)) (q (w 0xc335403384ea 0x21cc4ee819c8007 0x13a02dc00d00b3 0x7c0f1822d04e2) (w 0x402840338066 0x11cc1214001803e 0x261c01e805a809f 0x16e00380230042))) (q (q (w 0x8410082d90515 0xef4045405d800e 0x17e3f8830300e2 0x1e5c41388131052) (w 0x46c46f827f00ba 0x8c010820100b6 0x5dc006405d800e 0x1c4c3803d05ce)) (q (w 0xe4024801680c7 0x2b4061816705ea 0x8040ee82210032 0x1c010815300c6) (w 0x12841de828c802f 0xac00b83cb085e 0x54c031815f0402 0x8c003802100ba)))))) (q (q (q (q (w 0x209c02f8812802f 0x46c46f827f002e 0x57c0a981dd00c6 0x804011802100ba) (w 0xfd200bc035000e 0x54c185401988e6 0x53c0d480628073 0x1a9400d4049930e)) (q (w 0x1ac07980071006 0xad200dc017009a 0xbec06180d70eb6 0xb8c4098803003a) (w 0x760038985006a 0x136072808102a1 0x64390405d80d6 0x6640588010fda))) (q (q (w 0x13e3f7804f0e3d 0x196c00c8215074a 0xbc01f8043024e 0x9c00180e50102) (w 0x1740818025059e 0x81a001c01d000e 0xef40e784d70aca 0x4a401a84b10cf2)) (q (w 0x209c18188131052 0x20b43f880211006 0x1c00d801d0006 0x3c3194003802e) (w 0x14c0a7867701be 0xe00b800302a6 0x4417380310019 0x1c4c3803d05f6)))) (q (q (q (w 0x3e21881b4801b 0x5741a380610439 0x52c0a880c70d8e 0x804011800d001e) (w 0x189200bc02b000e 0x1440e3807b0012 0x5c0618013019e 0x49c3258201001e)) (q (w 0xd4011800d000e 0x4e00780128013 0x1f5405b809b1369 0xa643b9820500c2) (w 0xcf40a880c30026 0x24331864b0102 0x80400680f3024e 0x42004c023000e))) (q (q (w 0x6640118059130e 0x3600482cf004e 0x40c01d8ae10a9d 0x4601382cf004a) (w 0x5e376850f0e01 0x4e06180d50025 0x198c15b8161002d 0x94081804f01e6)) (w 0x192c009813f001e 0x34093865b0022 0x1c10080230012 0x9806a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121502972125470866),(1,2031846),(2,136902218276897),(3,215),(4,1035934579137716256),(8,12766128768946921168983),(9,56829162313818116974266173552058966103),(15,1417387),(16,235),(17,219),(18,1286299),(19,1269907),(20,17377065107396725235215872413134773559489896203139951542550534),(21,253),(22,103366039781530),(25,136901479981199),(26,114),(27,1400971),(28,1261601),(32,6936795525814429106327),(34,139),(35,1417358),(36,126458468622496),(37,12349530259),(38,12282183815),(42,127007955714163),(43,873798945037435014),(45,1884367),(48,13825605713),(64,1171591),(77,10537353361),(95,481935193277063238),(99,1187983),(121,413),(147,428),(149,481935743771099215),(159,10738647175),(190,873793445264703622),(191,12987642854854053462048),(211,12415631392),(219,15503646887),(227,1392782),(231,4243215057748501389391),(236,12684992654),(250,127005875323022),(256,14362787926),(270,53332488618016),(322,517967839459205205),(328,14020660488894444994652),(334,15503540359),(341,47834259308566),(359,1269899),(381,13892796566),(383,873799495061749898),(401,15705333875),(419,138553096110173),(423,7018253511874100428296087929438234),(547,1504255607157899278),(589,873798944500670602),(797,3514703),(805,3514711),(813,3514715),(931,927821796849270862),(935,981864992377716826),(937,80273610948704),(1118,963850593868234838),(1122,3514721),(1126,1134987379708313724),(1179,1053968764360220768),(1219,1695887),(1338,12987070831177367150624),(1413,8523413693231168536719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x32c19682850051 0x18ec32d80cd0192 0x24dc15580bf0256 0xef40e78829024e) (w 0x1d4441187970042 0x209c3f883031026 0x2402d8035001b 0x80400185630046)) (q (w 0x4c09f4009800e 0x192c32d80390022 0x8042b1800d024e 0xd40a98049000e) (w 0x2600180090046 0xdc019849b02a1 0x69c02582fe801b 0x3402b802d0542))) (q (q (w 0xc0048045009a 0x20400888bc801b 0x1c093865b038e 0x401a8027059e) (w 0x24011800d004e 0xc00480050006 0xe030817e8003 0x261c17d81d90081)) (q (w 0x7c14e817c800b 0x2601382cf0002 0x49c462809b0005 0x31c02340038046) (w 0x8741488828801b 0x8c0018061068e 0xac01080f30d62 0x61c00f8009000a)))) (q (q (q (w 0x40038055001a 0x402a80090072 0x2c2a001c035000e 0x7d401089870646) (w 0x6dc0038055003e 0x601a80010006 0x23343a38a750ea5 0x2c00040038e9e)) (q (w 0x1e16d8000800b 0x2004c0150001 0xac001400b85ba 0x1140118127118a) (w 0xd3a001c009000a 0x19c0a68103004a 0x1f3c001844702a6 0x1f0c01087df0696))) (q (w 0x49c32d863b0f96 0x2400280450046 0x2c00383990002 0x1b5c0004003818e) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h79 h112 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1256,Z2170,Z3578⟩,⟨(R u79 Z343 79),(R Z1446 u96 96),Z2354,Z3803⟩,⟨Z616,Z1756,Z2719,Z3930⟩,⟨(R u82 Z906 82),Z1958,(R Z3121 u123 123),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨(R u1 Z424 1),Z1500,Z2448,Z3849⟩,⟨Z654,Z1795,(R u56 (R u24 Z2875 24) 56),Z3950⟩,⟨Z961,Z2016,(R (R Z3198 u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4151,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1349,Z2249,Z3706⟩,⟨(R Z511 u66 66),(R u63 (R u32 Z1560 32) 63),Z2541,Z3884⟩,⟨(R u79 Z752 79),(R u98 Z1840 98),Z2966,Z3991⟩,⟨Z1051,Z2080,Z3333,Z4079⟩⟩,⟨⟨Z281,(R u32 Z1400 32),(R Z2302 u61 61),Z3756⟩,⟨(R u79 Z551 79),(R u98 (R u65 Z1695 65) 98),(R (R Z2641 u119 119) u123 123),(R Z3911 u8 8)⟩,⟨(R u79 Z808 79),Z1893,Z3017,Z4011⟩,⟨(R Z1126 u88 88),(R u34 Z2119 34),Z3489,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1265,Z2177,Z3591⟩,⟨Z349,(R Z1469 u61 61),Z2374,Z3823⟩,⟨Z628,Z1766,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u82 Z912 82),(R Z1982 u55 55),(R u127 (R u125 Z3153 125) 127),(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4136 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1319 82),Z2223,Z3642⟩,⟨(R u65 Z440 65),Z1507,(R Z2459 u64 64),Z3860⟩,⟨(R u79 Z659 79),(R u34 Z1801 34),Z2920,Z3955⟩,⟨Z966,(R u56 Z2028 56),(R Z3229 u128 128),Z4052⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1366 u59 59),Z2258,Z3721⟩,⟨Z522,(R u32 Z1618 32),(R u34 (R u18 Z2561 18) 34),(R Z3896 u8 8)⟩,⟨(R (R u79 Z772 79) u111 111),Z1860,Z2977,Z3995⟩,⟨Z1063,Z2091,Z3341,Z4083⟩⟩,⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),(R u32 Z1407 32),(R Z2324 u111 111),Z3762⟩,⟨(R u79 Z557 79),(R u98 Z1731 98),Z2647,(R Z3916 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1904,Z3091,Z4015⟩,⟨(R (R Z1178 u88 88) u119 119),(R u34 Z2131 34),Z3496,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4123,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1277,(R Z2191 u59 59),Z3614⟩,⟨(R Z402 u88 88),Z1479,(R Z2381 u112 112),Z3829⟩,⟨(R Z640 u15 15),Z1777,(R u56 Z2755 56),Z3939⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127),Z4038⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1328 82),Z2230,Z3670⟩,⟨(R u65 Z447 65),Z1519,Z2499,Z3873⟩,⟨Z674,(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨(R u82 Z1000 82),(R (R Z2063 u112 112) u120 120),Z3318,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1381,(R Z2271 u112 112),Z3726⟩,⟨Z541,Z1659,(R u98 (R u82 Z2587 82) 98),(R Z3901 u8 8)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1872,Z2991,(R Z3999 u112 112)⟩,⟨Z1071,Z2103,Z3439,Z4087⟩⟩,⟨⟨(R u79 Z331 79),Z1424,Z2332,Z3774⟩,⟨Z569,(R u98 Z1737 98),(R u56 Z2664 56),Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R (R Z3096 u59 59) u64 64),(R Z4020 u23 23)⟩,⟨Z1235,(R u98 Z2148 98),Z3517,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,(R u18 Z1290 18),Z2200,Z3619⟩,⟨(R u1 Z417 1),(R u125 Z1491 125),(R u63 Z2394 63),Z3837⟩,⟨(R u79 Z648 79),Z1790,(R Z2778 u22 22),Z3945⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),(R u125 Z3175 125),Z4042⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4147,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1337,Z2240,Z3684⟩,⟨Z455,Z1545,Z2525,Z3880⟩,⟨Z719,(R u98 Z1829 98),(R u125 Z2956 125),Z3984⟩,⟨Z1023,Z2070,Z3325,Z4060⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),Z2294,Z3738⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),(R Z3906 u8 8)⟩,⟨(R u32 Z793 32),Z1880,Z3004,Z4005⟩,⟨(R u82 Z1107 82),Z2114,Z3449,Z4091⟩⟩,⟨⟨Z336,Z1436,Z2342,Z3789⟩,⟨Z610,Z1746,(R Z2696 u120 120),Z3926⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z1932 98),Z3117,(R Z4024 u23 23)⟩,⟨Z1247,(R u98 Z2157 98),Z3572,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4115 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1259,Z2171,Z3579⟩,⟨(R u79 Z344 79),Z1447,Z2362,Z3806⟩,⟨Z618,Z1763,(R (R Z2721 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨(R u82 Z907 82),Z1959,(R (R Z3122 u123 123) u128 128),(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4133 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1303 18),(R Z2220 u123 123),Z3637⟩,⟨(R u1 Z426 1),(R u32 Z1501 32),Z2453,Z3854⟩,⟨(R u79 Z656 79),Z1796,(R u56 (R u24 Z2878 24) 56),Z3951⟩,⟨Z962,(R u56 Z2017 56),(R (R Z3199 u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4152,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1355,Z2252,Z3716⟩,⟨Z512,(R u63 Z1566 63),(R u34 (R u18 Z2551 18) 34),Z3885⟩,⟨(R u79 Z755 79),(R u98 Z1841 98),Z2968,Z3992⟩,⟨Z1052,Z2083,Z3335,Z4080⟩⟩,⟨⟨Z287,(R u32 Z1401 32),(R u125 Z2310 125),Z3758⟩,⟨Z554,(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),(R Z3912 u8 8)⟩,⟨Z814,Z1894,Z3071,Z4012⟩,⟨Z1167,(R u34 Z2122 34),Z3491,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1267,Z2179,Z3593⟩,⟨Z381,(R Z1470 u61 61),Z2375,Z3826⟩,⟨Z637,Z1768,(R u125 Z2744 125),Z3935⟩,⟨(R u82 Z914 82),(R Z1983 u55 55),(R u127 (R u125 Z3154 125) 127),Z4034⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1322 82),Z2224,Z3644⟩,⟨(R u65 Z441 65),Z1510,(R Z2460 u64 64),Z3861⟩,⟨(R u79 Z660 79),(R u34 Z1802 34),Z2921,Z3956⟩,⟨Z967,Z2041,(R u63 Z3246 63),Z4053⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4157,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1367 u59 59),Z2259,Z3722⟩,⟨Z528,(R u32 (R u24 Z1620 24) 32),(R u98 (R u82 Z2577 82) 98),(R Z3898 u8 8)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1866,Z2978,Z3996⟩,⟨Z1064,Z2094,Z3384,Z4084⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1413 32),Z2329,Z3763⟩,⟨Z558,(R u98 Z1732 98),(R u56 Z2652 56),(R Z3917 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R (R Z3092 u59 59) u64 64),Z4016⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2132 34),Z3498,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1285,(R Z2193 u59 59),Z3615⟩,⟨(R Z403 u88 88),(R u125 Z1482 125),(R u63 Z2385 63),Z3830⟩,⟨(R u79 Z645 79),Z1778,(R u56 Z2756 56),Z3942⟩,⟨(R (R Z938 u20 20) u23 23),(R Z2006 u111 111),(R u127 (R u125 Z3164 125) 127),Z4039⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1329 82),Z2233,Z3680⟩,⟨(R u65 Z449 65),Z1532,Z2511,Z3874⟩,⟨Z694,(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨(R u82 Z1010 82),Z2064,Z3319,Z4057⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1388 u95 95),(R Z2275 u112 112),Z3733⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),Z2594,(R Z3902 u8 8)⟩,⟨Z777,Z1874,Z2994,(R Z4000 u112 112)⟩,⟨Z1072,Z2106,Z3445,Z4088⟩⟩,⟨⟨Z333,Z1428,Z2333,Z3784⟩,⟨Z588,(R u98 Z1739 98),(R Z2671 u20 20),(R Z3922 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z3111,(R Z4021 u23 23)⟩,⟨Z1236,(R u98 Z2151 98),Z3521,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1293 18),Z2205,Z3620⟩,⟨(R u1 Z420 1),(R u125 Z1492 125),(R u63 Z2396 63),Z3840⟩,⟨Z650,Z1791,(R Z2800 u120 120),Z3947⟩,⟨Z951,Z2011,Z3177,Z4043⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4148,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1341,Z2241,Z3686⟩,⟨Z471,Z1546,Z2537,Z3881⟩,⟨Z721,(R u98 Z1836 98),(R u125 Z2957 125),Z3985⟩,⟨Z1043,Z2074,Z3327,Z4062⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R Z2297 u61 61),Z3739⟩,⟨Z546,(R u98 (R u65 Z1689 65) 98),(R (R Z2619 u55 55) u59 59),(R Z3907 u8 8)⟩,⟨(R u32 Z796 32),Z1881,Z3007,Z4006⟩,⟨(R u82 Z1108 82),Z2115,Z3456,Z4092⟩⟩,⟨⟨(R u79 Z340 79),(R Z1441 u96 96),Z2343,Z3791⟩,⟨Z612,Z1751,(R Z2699 u120 120),Z3927⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),(R (R Z4025 u23 23) u112 112)⟩,⟨Z1248,(R u98 Z2158 98),Z3574,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1262,Z2172,Z3585⟩,⟨Z345,Z1452,Z2364,Z3808⟩,⟨Z625,Z1764,(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨(R u82 Z909 82),Z1962,(R u127 (R u125 Z3151 125) 127),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4134 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨(R u65 Z434 65),(R u32 Z1503 32),(R Z2456 u64 64),Z3858⟩,⟨(R u79 Z657 79),Z1799,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3952 u112 112)⟩,⟨Z963,(R u56 Z2019 56),(R (R Z3200 u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1363 u59 59),Z2253,Z3718⟩,⟨Z516,(R u32 Z1607 32),(R u34 (R u18 Z2557 18) 34),Z3886⟩,⟨(R u79 Z761 79),Z1852,Z2969,Z3993⟩,⟨Z1053,Z2086,Z3337,Z4081⟩⟩,⟨⟨Z289,Z1404,Z2320,Z3759⟩,⟨(R u79 Z555 79),(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),(R Z3913 u8 8)⟩,⟨(R (R Z829 u96 96) u112 112),Z1901,Z3085,Z4013⟩,⟨(R (R Z1176 u88 88) u95 95),(R u34 Z2125 34),Z3493,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4121,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1273,Z2183,Z3596⟩,⟨Z388,(R Z1471 u61 61),(R Z2378 u112 112),Z3827⟩,⟨Z638,Z1769,(R u125 Z2746 125),Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1984 u55 55),(R u127 (R u125 Z3161 125) 127),Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4139 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1323 82),Z2228,Z3651⟩,⟨(R u65 Z443 65),(R u32 Z1513 32),(R Z2461 u64 64),Z3866⟩,⟨Z669,(R u34 Z1810 34),Z2922,Z3958⟩,⟨(R u82 Z998 82),Z2044,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4159,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1369,Z2265,Z3724⟩,⟨Z532,(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2583 82) 98),(R Z3899 u8 8)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1867,Z2989,Z3997⟩,⟨Z1065,Z2096,Z3385,(R Z4085 u112 112)⟩⟩,⟨⟨Z329,(R Z1418 u20 20),Z2330,Z3764⟩,⟨Z562,(R u98 Z1735 98),(R u56 Z2653 56),Z3918⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R (R Z3093 u59 59) u64 64),(R Z4017 u23 23)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 Z2134 34),Z3500,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1286,(R Z2195 u59 59),Z3616⟩,⟨(R Z404 u88 88),(R u125 Z1483 125),(R u63 Z2388 63),Z3833⟩,⟨(R u79 Z646 79),Z1780,Z2761,(R Z3943 u23 23)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3165 125) 127),Z4040⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,(R u82 Z1331 82),Z2235,Z3682⟩,⟨(R u65 Z450 65),Z1534,Z2512,Z3875⟩,⟨Z695,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨(R u82 Z1011 82),Z2065,Z3321,Z4058⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1389 u95 95) u123 123),Z2276,Z3735⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1666 1) 34),Z2598,(R Z3904 u8 8)⟩,⟨(R u32 Z789 32),Z1875,Z2995,Z4002⟩,⟨Z1074,Z2111,Z3446,Z4089⟩⟩,⟨⟨(R u79 Z334 79),Z1429,Z2339,Z3786⟩,⟨Z597,(R u98 Z1742 98),Z2681,Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z3112,(R Z4022 u23 23)⟩,⟨Z1239,(R u98 Z2152 98),Z3553,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1297 18),Z2211,Z3632⟩,⟨(R u1 Z421 1),(R u125 Z1493 125),(R u63 Z2399 63),Z3847⟩,⟨Z651,Z1792,(R u56 Z2871 56),Z3948⟩,⟨Z952,Z2013,Z3194,Z4044⟩⟩,⟨⟨⟨Z194,Z4149,Z194,Z194⟩,Z1342,Z2242,Z3697⟩,⟨Z498,(R Z1552 u96 96),Z2538,Z3882⟩,⟨Z722,(R u98 Z1837 98),(R Z2962 u123 123),Z3986⟩,⟨(R (R Z1044 u22 22) u23 23),Z2076,Z3328,Z4063⟩⟩,⟨⟨Z244,Z1394,(R Z2299 u61 61),Z3741⟩,⟨Z548,(R u98 (R u65 Z1692 65) 98),(R (R Z2620 u55 55) u59 59),(R Z3908 u8 8)⟩,⟨(R u79 Z804 79),Z1882,Z3012,Z4007⟩,⟨(R u82 Z1109 82),Z2116,Z3458,Z4093⟩⟩,⟨⟨(R u79 Z341 79),(R Z1443 u96 96),Z2344,Z3799⟩,⟨Z614,Z1752,Z2700,Z3928⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),(R Z4026 u23 23)⟩,⟨Z1251,(R u98 Z2160 98),Z3575,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1264,Z2174,Z3589⟩,⟨(R u79 Z346 79),Z1464,Z2365,Z3813⟩,⟨Z627,Z1765,(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R u127 (R u125 Z3152 125) 127),(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4135 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨(R u65 Z437 65),(R u32 Z1504 32),(R Z2458 u64 64),Z3859⟩,⟨(R u79 Z658 79),(R u34 Z1800 34),Z2912,Z3954⟩,⟨Z964,(R u56 Z2025 56),(R (R Z3201 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1364 u59 59),Z2257,Z3719⟩,⟨Z521,(R u32 (R u24 Z1617 24) 32),(R u34 (R u18 Z2560 18) 34),(R Z3895 u8 8)⟩,⟨(R (R u79 Z771 79) u95 95),Z1854,Z2972,Z3994⟩,⟨Z1057,Z2088,Z3339,Z4082⟩⟩,⟨⟨Z300,(R u32 Z1406 32),(R u125 Z2322 125),Z3760⟩,⟨(R u79 Z556 79),(R u98 Z1730 98),(R (R Z2646 u119 119) u123 123),(R Z3915 u8 8)⟩,⟨Z830,Z1903,Z3087,Z4014⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u34 Z2128 34),Z3495,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1274,Z2185,Z3613⟩,⟨(R Z400 u88 88),(R Z1473 u61 61),(R Z2379 u112 112),Z3828⟩,⟨(R Z639 u15 15),Z1770,Z2753,Z3938⟩,⟨Z917,Z1985,(R u127 (R u125 Z3162 125) 127),Z4037⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4140 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1325 82),Z2229,Z3661⟩,⟨(R u65 Z446 65),(R u32 Z1516 32),Z2488,Z3868⟩,⟨Z671,(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨(R u82 Z999 82),(R (R Z2058 u112 112) u120 120),Z3317,Z4055⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1375,Z2269,Z3725⟩,⟨(R u79 Z539 79),(R (R u32 Z1629 32) u64 64),(R u98 (R u82 Z2586 82) 98),(R (R Z3900 u8 8) u23 23)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1868,Z2990,Z3998⟩,⟨Z1069,Z2102,Z3390,(R Z4086 u112 112)⟩⟩,⟨⟨Z330,Z1423,Z2331,Z3773⟩,⟨Z565,(R u98 Z1736 98),Z2655,Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64),(R Z4018 u23 23)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3505,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4126,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1288,(R Z2196 u59 59),Z3618⟩,⟨Z406,Z1490,(R u63 Z2390 63),Z3835⟩,⟨(R u79 Z647 79),Z1789,(R u56 Z2767 56),Z3944⟩,⟨Z948,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127),(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z172,Z4144,Z172,Z172⟩,(R u82 Z1332 82),Z2236,Z3683⟩,⟨(R u65 Z452 65),Z1536,Z2513,Z3878⟩,⟨Z718,(R u98 Z1828 98),Z2948,Z3983⟩,⟨(R u82 Z1012 82),Z2067,Z3323,Z4059⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1390 u95 95) u123 123),Z2281,Z3737⟩,⟨(R u79 Z544 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),(R Z3905 u8 8)⟩,⟨Z790,Z1877,Z3003,Z4003⟩,⟨Z1075,Z2112,Z3447,Z4090⟩⟩,⟨⟨(R u79 Z335 79),Z1430,Z2341,Z3787⟩,⟨Z598,(R u98 (R Z1745 u66 66) 98),Z2682,Z3924⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z3113,(R Z4023 u23 23)⟩,⟨Z1242,(R u98 Z2154 98),Z3559,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3633⟩,⟨(R u1 Z423 1),(R Z1494 u95 95),Z2446,Z3848⟩,⟨Z653,Z1794,(R u56 (R u24 Z2872 24) 56),Z3949⟩,⟨Z960,(R u56 Z2014 56),Z3197,Z4045⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1343,Z2247,Z3703⟩,⟨(R Z509 u66 66),(R u63 (R u32 Z1557 32) 63),Z2539,Z3883⟩,⟨(R u79 Z751 79),(R u98 Z1839 98),Z2965,Z3990⟩,⟨(R (R Z1046 u22 22) u23 23),Z2077,Z3331,Z4064⟩⟩,⟨⟨Z276,(R u32 Z1395 32),(R Z2300 u61 61),Z3745⟩,⟨(R u79 Z550 79),(R u98 (R u65 Z1694 65) 98),Z2630,(R (R Z3909 u8 8) u112 112)⟩,⟨(R u79 Z805 79),Z1892,Z3016,Z4008⟩,⟨(R u82 Z1120 82),Z2117,Z3488,Z4094⟩⟩,⟨⟨Z342,(R Z1445 u96 96),Z2345,Z3800⟩,⟨Z615,Z1754,Z2706,Z3929⟩,⟨(R u82 Z903 82),Z1955,(R (R Z3120 u123 123) u128 128),(R Z4027 u23 23)⟩,⟨Z1254,Z2166,Z3577,Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
