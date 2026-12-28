import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128655343566906) (lf 90119) (lf 90119)) (lf 58827026554891) (lf 14832738507) (lf 3260675)) (node (node (lf 96216999387275) (lf 133056342933606) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 53332287348809) (lf 3260741)) (node (lf 101715094462601) (lf 101167352135846) (lf 6912794663) (lf 9664225296)) (node (lf 53328528744465) (lf 9298023808193998979228) (lf 1990771) (lf 16241279006))) (node (node (node (lf 11208302727) (lf 639043) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 62128917192783) (lf 3522841)) (node (lf 7674638256168252850312) (lf 8855301943827363070096) (lf 14832722075) (lf 3473761)) (node (lf 32437673631771) (lf 106115288719541) (lf 132506789404841) (lf 100065759117336)) (node (lf 1859747) (lf 11953940565911115726914) (lf 68727597867093) (lf 1335392))) (node (node (node (lf 1006739467) (lf 16107044942) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 14430134419) (lf 3326245)) (node (lf 7748434236364146507923) (lf 8929061900174174208146) (lf 14832803997) (lf 3309933)) (node (lf 85837127663781805736230924) (lf 103916399648923) (lf 129758144315562) (lf 10940022812)) (node (lf 96218610196615) (lf 1646665) (lf 843831) (lf 11677491246))) (node (node (node (lf 9887797121270329483274) (lf 16107044960) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96768768655502) (lf 16443482325) (lf 3359035)) (node (lf 118207768879251) (lf 12685058197) (lf 133606435250403) (lf 3187075)) (node (lf 1288047087694561294) (lf 68723839311925) (lf 9298240007368016167116) (lf 138548935098396)) (node (lf 11879653543) (lf 58829174317131) (lf 1711436585126035516) (lf 12214599734)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 15906513101) (lf 3482023)) (node (node (lf 95667176464518) (lf 15704457322) (lf 95667176464518) (lf 95667176464518)) (lf 132503030849705) (lf 66526963769429) (lf 3162443)) (node (lf 119309428007061) (lf 100617260679318) (lf 127558852821190) (lf 15369109520)) (node (lf 106113677893785) (lf 1441187618913452064) (lf 13651113095330339110962) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 15435874371) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 62128917192777) (lf 3490077)) (node (lf 1812111379) (lf 102816619602099) (lf 14765670554) (lf 3162467)) (node (lf 102814874558611) (lf 101717107875993) (lf 59930564976683) (lf 10201186328)) (node (lf 1417379) (lf 1745101) (lf 139104664576181) (lf 15436374118))) (node (node (node (lf 9597722763) (lf 14362083414) (lf 9597722763) (lf 9597722763)) (lf 8707709976289488486540) (lf 6241853525) (lf 3326247)) (node (lf 117108525703317) (lf 4094107701) (lf 139103053717661) (lf 3457393)) (node (lf 121506572181645) (lf 103366643826842) (lf 62129722712141) (lf 105563585773596)) (node (lf 127004935774343) (lf 14027399367) (lf 8121131097) (lf 15369355310))) (node (node (node (lf 112710479093899) (lf 15435874405) (lf 112710479093899) (lf 112710479093899)) (lf 62125695688749) (lf 5973401671) (lf 3522875)) (node (lf 118209782145171) (lf 1499191) (lf 1876069) (lf 3416479)) (node (lf 18144022470673) (lf 106115557187765) (lf 62129722695761) (lf 12214255646)) (node (lf 12416589993) (lf 13758980235) (lf 16980484317) (lf 128655075131446)))) (node (node (node (node (lf 89070240874630) (lf 12885688384) (lf 89070240874630) (lf 89070240874630)) (lf 129204227498123) (lf 8707854109071898132620) (lf 3178761)) (node (node (lf 114910844559503) (lf 138554572243056) (lf 114910844559503) (lf 114910844559503)) (lf 106114751766673) (lf 66526963769369) (lf 3457359)) (node (lf 7969714099905612644488) (lf 66524279136281) (lf 127008761233574) (lf 133050571571216)) (node (lf 105563922071704) (lf 12953559217) (lf 134156727894194) (lf 12885426211))) (node (node (node (lf 9740205152083120300038) (lf 983107) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315267629) (lf 131955422757064) (lf 3473695)) (node (lf 12013707411) (lf 133603213615283) (lf 1810525) (lf 3309929)) (node (lf 12550643867) (lf 864792845361676440) (lf 1630362445917274154) (lf 15369175064)) (node (lf 1876137) (lf 56630687948871) (lf 991347) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 7852433429) (lf 3408175)) (node (lf 17044108140563) (lf 7852236853) (lf 1585320401323098192) (lf 3359091)) (node (lf 8117288054694580748428) (lf 1548349) (lf 110016824868412175078228012) (lf 10469769244)) (node (lf 127005875298439) (lf 14564335817) (lf 8120901689) (lf 133052584837166))) (node (node (node (lf 918828891648401546) (lf 16108003440) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 118211661586583) (lf 3408193)) (node (lf 963870385950048390) (lf 3691405351) (lf 958565) (lf 83572547584016)) (node (lf 35736342749209) (lf 139100906021045) (lf 1657386792527921200) (lf 639006)) (node (lf 15637881001) (lf 1679437) (lf 2072817) (lf 138550679928886)))) (node (node (node (node (lf 2617368583) (lf 131954281152576) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 1504245711217672206) (lf 3211543)) (node (lf 6493974569610265067656) (lf 132504104607913) (lf 119311374647496) (lf 3244381)) (node (lf 7969822190145161560200) (lf 35737953443865) (lf 66528037642281) (lf 10200793112)) (node (lf 811043) (lf 581699) (lf 2007157) (lf 1335374))) (node (node (node (lf 110512261243017) (lf 827470) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 14430150867) (lf 3195173)) (node (lf 14161207443) (lf 133602945163411) (lf 53332555702301) (lf 3457387)) (node (lf 1286173) (lf 1414163272303001626) (lf 130307900137643) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 127007083520135) (lf 942183) (lf 16912769148))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (lf 97318524477583) (lf 14295916693) (lf 3522863)) (node (lf 47832447000599) (lf 16443154611) (lf 1859683) (lf 3309943)) (node (lf 8117414157133615890572) (lf 68723839311931) (lf 132507057873069) (lf 128653330300956)) (node (lf 3825541159) (lf 14564270217) (lf 2072701) (lf 105565330604086))) (node (node (node (lf 43432789811215) (lf 1876088) (lf 43432789811215) (lf 43432789811215)) (lf 35737416572945) (lf 118761685827734) (lf 3522881)) (node (lf 84628054252200188107194376) (lf 101717107957911) (lf 2007269) (lf 95667175669776)) (node (lf 53330676293663) (lf 106115557073053) (lf 132507057856721) (lf 1875998)) (node (lf 32438747504683) (lf 6241787981) (lf 3162371) (lf 12483035194))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 15906480331) (lf 3293443)) (node (node (lf 96216999387271) (lf 15436021862) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 66526963769431) (lf 3293509)) (node (lf 119309428007063) (lf 101167352135830) (lf 128108608643271) (lf 9664315408)) (node (lf 53330676293657) (lf 1581121) (lf 7852679267) (lf 983070))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 8633913991695749628042) (lf 53331750412305) (lf 3244315)) (node (lf 7674638256168252833928) (lf 1466419) (lf 14161633435) (lf 3490145)) (node (lf 32437673615379) (lf 101717107974297) (lf 128108608430249) (lf 102264782405656)) (node (lf 434217) (lf 1679561) (lf 68727597867061) (lf 1876003))) (node (node (node (lf 1812062219) (lf 16241279054) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 133605092909203) (lf 3162407)) (node (lf 10182981059645284720658) (lf 8929061901273685835922) (lf 16980353229) (lf 3285391)) (node (lf 103914386186389) (lf 103916399583387) (lf 129207784521898) (lf 95667980976156)) (node (lf 127005338443943) (lf 4899528713) (lf 712759) (lf 11677581358))) (node (node (node (lf 86321394720907) (lf 16241279072) (lf 86321394720907) (lf 86321394720907)) (lf 96218677297294) (lf 14832803989) (lf 3391803)) (node (lf 100615582834823) (lf 16443220149) (lf 1053968771944571042) (lf 3219847)) (node (lf 1288046537603203086) (lf 68723839311917) (lf 8855504637150434525356) (lf 286750)) (node (lf 12416524455) (lf 12175202411205714526218) (lf 16980549869) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 14027432077) (lf 3514795)) (node (node (lf 95667109314694) (lf 138554169589866) (lf 95667109314694) (lf 95667109314694)) (lf 106114751783057) (lf 53332287332377) (lf 3342667)) (node (lf 119309428072601) (lf 1515577) (lf 127558852821158) (lf 126453501706256)) (node (lf 106113677893777) (lf 1441187618913386528) (lf 134706483716275) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 15704342595) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 62128917192721) (lf 3359007)) (node (lf 1812127763) (lf 100617462112403) (lf 14765605018) (lf 3228003)) (node (lf 10537361555) (lf 106115288703129) (lf 58830516477995) (lf 117657945423896)) (node (lf 1482915) (lf 125358554317000) (lf 134706483601589) (lf 15704809578))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 7852466261) (lf 3162411)) (node (lf 954862087250813074) (lf 3825639445) (lf 139103053652125) (lf 3482023)) (node (lf 121508719730837) (lf 103366643761306) (lf 68726792478765) (lf 10469531676)) (node (lf 100617059360903) (lf 14564270279) (lf 8121131065) (lf 126455514972206))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 5973401623) (lf 3277117)) (node (lf 118209782145159) (lf 3825655859) (lf 827491) (lf 3506557)) (node (lf 35736342749213) (lf 106115557187757) (lf 62129722695729) (lf 12482723870)) (node (lf 11879653513) (lf 129206375243915) (lf 16980484285) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 15369502784) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 1504246261309063238) (lf 3293453)) (node (node (lf 97316510998665) (lf 16241328242) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607917) (lf 103972048106303450790821912) (lf 3490127)) (node (lf 7969822190145161576596) (lf 35737953542169) (lf 1908841) (lf 9664659472)) (node (lf 319523) (lf 12953526449) (lf 134156727763122) (lf 12886237248))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 131955422757008) (lf 3490079)) (node (lf 14161191059) (lf 133602810945683) (lf 68725987057749) (lf 3342697)) (node (lf 12550627475) (lf 1531963) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 991335) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 14564368595) (lf 3440943)) (node (lf 17044108140551) (lf 12416622771) (lf 1585320401323098144) (lf 3309941)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 110016824881924623227781164) (lf 10469810204)) (node (lf 6715398561535624495238) (lf 15638077641) (lf 66528306077785) (lf 11677925422))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 118761685926086) (lf 3440961)) (node (lf 1253401) (lf 3691405335) (lf 1876195) (lf 85771570872336)) (node (lf 53328528793625) (lf 103916399599773) (lf 1657386792527724592) (lf 14362001438)) (node (lf 15637749897) (lf 5436448843) (lf 2072769) (lf 105565599039546)))) (node (node (node (node (lf 2617434119) (lf 133053792796736) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 1712209) (lf 3277079)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 119311240331416) (lf 3318163)) (node (lf 1269787) (lf 66524816023593) (lf 108807456308923179341512744) (lf 10200834072)) (node (lf 1368227) (lf 614467) (lf 68727597867123) (lf 14362001443))) (node (node (node (lf 900812294115631238) (lf 1876046) (lf 900812294115631238) (lf 900812294115631238)) (lf 11611234445) (lf 133605092925651) (lf 3227941)) (node (lf 12013756563) (lf 133603213598867) (lf 68725987057693) (lf 3506539)) (node (lf 51131384569877) (lf 1414163272302936090) (lf 129207851638955) (lf 10201530392)) (node (lf 1368103) (lf 127008023044231) (lf 942167) (lf 100067235512366))) (node (node (node (lf 13624500363) (lf 1876064) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 14832836821) (lf 3162419)) (node (lf 47832447049751) (lf 12685090997) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 18144022454287) (lf 68723570860085) (lf 139104127639757) (lf 131951865233436)) (node (lf 3825606697) (lf 15638012041) (lf 1711436585663037532) (lf 12214362166))) (node (node (node (lf 43433863553039) (lf 16913309820) (lf 43433863553039) (lf 43433863553039)) (lf 62125695639569) (lf 118211594469526) (lf 3547567)) (node (lf 84122774184073) (lf 101717107859607) (lf 1892455) (lf 100065222246416)) (node (lf 53328528777241) (lf 139100905906333) (lf 16175177905) (lf 15435874334)) (node (lf 58827026571307) (lf 5436448781) (lf 3187075) (lf 12483076154))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 13758980237) (lf 3326211)) (node (node (lf 79174434898054) (lf 138553901154406) (lf 79174434898054) (lf 79174434898054)) (lf 106114751783081) (lf 53332287348761) (lf 3342661)) (node (lf 101715094446217) (lf 828762948696850582) (lf 128108608413863) (lf 117657408552976)) (node (lf 53330676293649) (lf 35738222010417) (lf 7852679219) (lf 16912449566))) (node (node (node (lf 10134610055) (lf 786499) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 62127843434513) (lf 3293467)) (node (lf 1204243) (lf 63225878454323) (lf 14765670602) (lf 3514795)) (node (lf 32437673615371) (lf 106115288719529) (lf 1080992018976014504) (lf 105563317338136)) (node (lf 10773348927599370633250) (lf 1745097) (lf 112434528969722038816768052) (lf 1876131))) (node (node (node (lf 2885902347) (lf 983118) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 16309182611) (lf 3211559)) (node (lf 86321931657363) (lf 1482805) (lf 14832738461) (lf 3375473)) (node (lf 103914386186381) (lf 102816351084699) (lf 1941613) (lf 100066027552796)) (node (lf 100616656707719) (lf 5973352521) (lf 13798705061769037660214) (lf 117659421818926))) (node (node (node (lf 95117487743115) (lf 983136) (lf 95117487743115) (lf 95117487743115)) (lf 1450033) (lf 16443416725) (lf 3473723)) (node (lf 118207768879239) (lf 16443154581) (lf 1089997568963535010) (lf 3375485)) (node (lf 1318945) (lf 68723839311901) (lf 9298240007367613317292) (lf 1335326)) (node (lf 11342766217) (lf 12175328511995280900106) (lf 16980549853) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 12885540928) (lf 1335435) (lf 1335435)) (lf 102815948431499) (lf 15906611405) (lf 3547567)) (node (node (lf 1187857) (lf 133057014022256) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 66526963769417) (lf 3359055)) (node (lf 119309428007049) (lf 35737953558553) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 106113677861009) (lf 1441187618644951072) (lf 133605898215603) (lf 12482723875))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 132505178579089) (lf 3408159)) (node (lf 3422740499) (lf 133602945179827) (lf 120960373571738) (lf 3309923)) (node (lf 102814874558603) (lf 106115288604825) (lf 1630362445917470794) (lf 10201333784)) (node (lf 1417385) (lf 1630279) (lf 1135041812513980628) (lf 16107044899))) (node (node (node (lf 11476770955) (lf 15369683030) (lf 11476770955) (lf 11476770955)) (lf 26941189349391) (lf 5973385237) (lf 3391789)) (node (lf 954862087519248530) (lf 7852204085) (lf 1135028616360984732) (lf 3506545)) (node (lf 121508719730829) (lf 846779546229620890) (lf 68727060930637) (lf 10469621788)) (node (lf 127005875364007) (lf 15638012103) (lf 8121032793) (lf 128654538260526))) (node (node (node (lf 112710479126669) (lf 15705350250) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 5839052823) (lf 3350935)) (node (lf 819738705199775878) (lf 3825655847) (lf 860261) (lf 3539325)) (node (lf 53328528793629) (lf 106115557187741) (lf 62129454063665) (lf 12885426206)) (node (lf 15637815465) (lf 15772246155) (lf 139104664395965) (lf 133053121708086)))) (node (node (node (node (lf 1006706695) (lf 126456722931776) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 1504246261309063182) (lf 3293461)) (node (node (lf 114910844559501) (lf 138554706460786) (lf 114910844559501) (lf 114910844559501)) (lf 132503030833297) (lf 119311441764505) (lf 3539279)) (node (lf 7969822186296669536392) (lf 66524816023605) (lf 66528037642343) (lf 138548129792016)) (node (lf 352291) (lf 12953526433) (lf 1099011914909499570) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 14362001486) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307651596) (lf 131955422724240) (lf 3522847)) (node (lf 10403111059) (lf 102816619585683) (lf 53332555767837) (lf 3359083)) (node (lf 12550627467) (lf 33539064422427) (lf 130307900334283) (lf 128653061865496)) (node (lf 1876141) (lf 127008023060679) (lf 991319) (lf 983075))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 14832804051) (lf 3457327)) (node (lf 30238650343447) (lf 12685058227) (lf 1585320401323032608) (lf 3252619)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 139104396091627) (lf 15369207836)) (node (lf 8486285992611741450374) (lf 14027399305) (lf 66527500640313) (lf 138550143057966))) (node (node (node (lf 17043571204103) (lf 16242221170) (lf 17043571204103) (lf 17043571204103)) (lf 35737416605713) (lf 118761685926038) (lf 3473729)) (node (lf 84628054252200188107210772) (lf 3691307031) (lf 1908965) (lf 9663922192)) (node (lf 35736342749201) (lf 139100906021037) (lf 1657386792259289136) (lf 786462)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 1974465) (lf 12482887738)))) (node (node (node (node (lf 4764917767) (lf 12885884992) (lf 4764917767) (lf 4764917767)) (lf 8633913991695816810658) (lf 53331750412365) (lf 3293463)) (node (lf 7674638247921714299016) (lf 132504104607889) (lf 14832787659) (lf 3375457)) (node (lf 17044376608787) (lf 66524816023577) (lf 108807751456828358694338600) (lf 10939990040)) (node (lf 1400995) (lf 811075) (lf 68727329415253) (lf 14362632278))) (node (node (node (lf 900812294652502150) (lf 15435874382) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 16309199059) (lf 3260709)) (node (lf 14161240211) (lf 6863008549520194945170) (lf 12839492372788570325020) (lf 3539307)) (node (lf 85837127663781805736280084) (lf 1414162721943142426) (lf 129758144512202) (lf 138548666662936)) (node (lf 88859811120682653817520134) (lf 117661167575174) (lf 942135) (lf 102266258800686))) (node (node (node (lf 7453250302387237781643) (lf 15435874400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 16443449557) (lf 3309875)) (node (lf 84023517546404981246148614) (lf 12416622741) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 1288047087694594070) (lf 68723570860077) (lf 139104127639725) (lf 133051376877596)) (node (lf 3288670217) (lf 8560262142083443769480) (lf 1711436585663037500) (lf 12214452278))) (node (node (node (lf 25840603750411) (lf 128658296356966) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446929) (lf 1777753) (lf 3178821)) (node (lf 101715094462613) (lf 100617327796375) (lf 7047274567) (lf 102264245534736)) (node (lf 53328528777233) (lf 9298023808194401697964) (lf 16175145137) (lf 15704342558)) (node (lf 58827831877675) (lf 7315628109) (lf 3195139) (lf 15369453626))))) (node (node (node (node (node (lf 1204359) (lf 12483231802) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 14832771277) (lf 3350935)) (node (node (lf 95667176464522) (lf 131957099724906) (lf 95667176464522) (lf 95667176464522)) (lf 97318524493969) (lf 66526426882073) (lf 3342663)) (node (lf 119307280490633) (lf 101167352037526) (lf 127008828350631) (lf 9664462864)) (node (lf 88521223381137) (lf 1441187618913452080) (lf 7718330419) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 1876035) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 62128917192781) (lf 3391773)) (node (lf 1543675923) (lf 92487031301390908245950482) (lf 120960373571738) (lf 3539297)) (node (lf 10404224881745549475850) (lf 106115288719513) (lf 1925227) (lf 10201096216)) (node (lf 1384611) (lf 1876169) (lf 139104664576213) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 16912449614) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 1089988771796639890) (lf 3309863)) (node (lf 99516339658901) (lf 3825639475) (lf 16980353181) (lf 3408241)) (node (lf 103914386137229) (lf 103366643826858) (lf 68727060930667) (lf 102265050841116)) (node (lf 127005875314855) (lf 7047159881) (lf 8121131113) (lf 11677728814))) (node (node (node (lf 95118293049483) (lf 16912449632) (lf 95118293049483) (lf 95118293049483)) (lf 35737416622125) (lf 1761367) (lf 3506491)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 1089999767986790562) (lf 3391869)) (node (lf 18144022470681) (lf 95509714816837451367415836) (lf 1974385) (lf 11677319198)) (node (lf 15637749927) (lf 15772262603) (lf 16980549821) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 15906480269) (lf 3383707)) (node (node (lf 97316511015053) (lf 16107110512) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849681) (lf 53332287234073) (lf 3408207)) (node (lf 6789122479188201341064) (lf 66524816023607) (lf 127558852591782) (lf 131951059927056)) (node (lf 88521156264080) (lf 12953559225) (lf 134156727894226) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 16241279043) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 132505178546321) (lf 3440927)) (node (lf 3422773267) (lf 102816485367955) (lf 14094516378) (lf 3342691)) (node (lf 10537361547) (lf 833265998702641304) (lf 1630362445917470762) (lf 10201374744)) (node (lf 1482921) (lf 47834058006599) (lf 1135041811574325428) (lf 16107462768))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 6241820693) (lf 3359023)) (node (lf 1237015) (lf 4094074901) (lf 53332555800657) (lf 3539313)) (node (lf 6936696433977169445004) (lf 102816283967642) (lf 110016382146554406048989228) (lf 117658213859356)) (node (lf 127005338427527) (lf 13490512009) (lf 8121032761) (lf 131953073193006))) (node (node (node (lf 112711552966797) (lf 16107044965) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 119311441748119) (lf 3375425)) (node (lf 963853893275631750) (lf 3825655831) (lf 893029) (lf 3383707)) (node (lf 18144022437905) (lf 103916399665309) (lf 1657386792527921232) (lf 548894)) (node (lf 12416524425) (lf 128656552321162) (lf 1139544861982818492) (lf 12214796342)))) (node (node (node (node (lf 1543626759) (lf 128655746220096) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 1504246261309030414) (lf 3162391)) (node (node (lf 114910844690577) (lf 16912449656) (lf 114910844690577) (lf 114910844690577)) (lf 106114751733905) (lf 119311441666201) (lf 3293529)) (node (lf 7969822190145161576584) (lf 66524279119897) (lf 66528037642313) (lf 85772107743256)) (node (lf 417827) (lf 869298094524989600) (lf 133605831098546) (lf 639011))) (node (node (node (lf 110511187435657) (lf 786510) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 1728595) (lf 3178789)) (node (lf 12013723795) (lf 133603213631667) (lf 68725987057741) (lf 3391851)) (node (lf 837755303000948874) (lf 1414163272303001642) (lf 130307900334251) (lf 131951596797976)) (node (lf 1876149) (lf 118210990497927) (lf 991287) (lf 1335416))) (node (node (node (lf 11476885643) (lf 14362280022) (lf 11476885643) (lf 11476885643)) (lf 97318524510351) (lf 16443416787) (lf 3506479)) (node (lf 47830836387863) (lf 12148170901) (lf 1585320401054597152) (lf 3277175)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 132507057873101) (lf 126454307012636)) (node (lf 1384489) (lf 15638143177) (lf 13872496542763149099064) (lf 102266795671606))) (node (node (node (lf 25840603766799) (lf 983141) (lf 25840603766799) (lf 25840603766799)) (lf 62125695672337) (lf 972895731106496662) (lf 3506497)) (node (lf 84628054252200188107210760) (lf 101717107957927) (lf 1941733) (lf 10939924496)) (node (lf 53328528793617) (lf 106115557138589) (lf 16175177961) (lf 827422)) (node (lf 1400875) (lf 5167996941) (lf 16913400000) (lf 117660227125306)))) (node (node (node (node (lf 9597689991) (lf 138551351017536) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 53331750412361) (lf 3424537)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 14832787611) (lf 3408225)) (node (lf 17044376608779) (lf 94300641405253634983526424) (lf 132506789404873) (lf 95667712540696)) (node (lf 1466531) (lf 630857) (lf 68727329415221) (lf 786467))) (node (node (node (lf 1138699) (lf 15704342606) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 16309215443) (lf 3309861)) (node (lf 14161436819) (lf 8929043885775664726162) (lf 16980353237) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 103916399648939) (lf 129758144512170) (lf 10469228572)) (node (lf 100617059377319) (lf 126457260597382) (lf 843863) (lf 105564793733166))) (node (node (node (lf 9887797112474236461066) (lf 15704342624) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 96768768688270) (lf 14564368533) (lf 3211577)) (node (lf 100615582834835) (lf 16443187381) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 1288047087694594062) (lf 68723570860061) (lf 132507057627309) (lf 10469965852)) (node (lf 7046897705) (lf 1663051) (lf 1711436585662906428) (lf 117659958689846))) (node (node (node (lf 43433863667727) (lf 131956831289446) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783085) (lf 53332287348821) (lf 3227973)) (node (lf 119307280507029) (lf 828762948696850582) (lf 7047274535) (lf 105562780467216)) (node (lf 53330676293661) (lf 9298010295745849426076) (lf 1085497268139327664) (lf 16107044894)) (node (lf 58827831894059) (lf 14027432139) (lf 3227907) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226638382730f8d 0xeaa44dc4210825 0x1bbc315489d87a2 0x57444fc66f0c57) (w 0x228e24887329143 0xe2a452c6ef0cdd 0x124439b48a7913e 0x19e2454c88f10c2)) (q (w 0x228c42e46798c1a 0x182c33b48a39106 0x1b72455c633071a 0xf4424d46dd8dbe) (w 0x22be2708508915b 0x193a458c4970755 0x5e426b48b38dde 0x22de315869c916b))) (q (q (w 0x1bbc33048b982c2 0x21fc215870a8cc3 0x2296452864e9177 0x227245ec1e70a49) (w 0x1bbc36248bf87fe 0x37c15c83029183 0x165c28383089187 0x183431a48c58572)) (q (w 0x19fc36a86be8c6b 0x98a2a8c3a10aa2 0xadc18148c7842a 0x232e45986c49193) (w 0x18c2466c2710719 0x1d6a467c6550d96 0x39423c48d186ae 0x16cc2da884e91a7)))) (q (q (q (w 0x220c2df885691ab 0x16d43e248d791aa 0x170c3f748d98fa6 0x16dc3ef48db8b6a) (w 0x1f9a46ec8db10ae 0x220a46fc5b30b6e 0x237e46f87ef0b82 0xc02470c0510955)) (q (w 0x238e0e3850f03e2 0x1c1a472c1ff04a1 0x15d2473c17902ea 0x1b141c684d70baa) (w 0x143a2eac66f0d3a 0xaec00848e9839e 0x1b8432d48eb833e 0x69415386370cb7))) (q (q (w 0x11d422e858e91db 0xd641c348ef8876 0x23ce16f85ae91e3 0x23d62d1835b0bb9) (w 0x146613685190ae1 0x23de1e483d108f1 0x57a47cc0550a81 0x3540b048fb919e)) (q (w 0xb4c15e48fd82e6 0x2406330866e91ff 0x5e41ac8389066e 0x24160e6850a9207) (w 0x241e1c5889f02c1 0x242637386e90d3d 0x1a8a485c79d0021 0x243e33b890d8d4a))))) (q (q (q (q (w 0x1a4a348c6cb0d21 0x244632b86938d4a 0x22dc26a4913882e 0x1b9c3748670922b) (w 0x4ac0978010922f 0x246e37486629233 0x1e3c48c491d8c5a 0x1ee4008491f8262)) (q (w 0x1e4e3c980109243 0x423d0c7a10021 0x1254458478f8f1e 0x22c621f8472892b) (w 0x1952491c90f0715 0x19d412986558c12 0x249e45986e4924b 0x183e307864f04a5))) (q (q (w 0xce2327c7a50021 0x16d444b47a58546 0x16dc3ee492990b2 0x170c3b9492b908a) (w 0x42497c769125b 0x183432c478b8f16 0x24c6104825e8cb3 0x203c3ef830f10ad)) (q (w 0x24d62e187f09267 0xeaa49bc1cd0611 0x1ba437349398986 0x182e30586328dcf) (w 0x69432f86e30c71 0x21242da88648c67 0x21343ce81b89277 0x24f633e83a08f3b)))) (q (q (q (w 0x1ee643d87b90371 0x21ee3fb85b5100d 0x1dcc49fc5b50f05 0x250e2db87829283) (w 0x181c32049458ed2 0xb2c3428607834a 0x14413142cb8742 0xd1c05d82f70022)) (q (w 0x1642320c2070696 0x15c1a3494789f2 0x22cc34e49498692 0x67c184494b84a6) (w 0x85412d494d8336 0x254610a8540929f 0x254e40e85b11035 0x25563ec85b71039))) (q (q (w 0x255e3f085b710c9 0x14fa4acc0bb0021 0x24941c5495b89c2 0x257e377868c92bb) (w 0x258e20b89618d3a 0x143a4b2c6910c61 0x3324b3c1c30a42 0xb8617084630296)) (q (w 0x25a643c85b51099 0x98a4b5c1cd0a1d 0xd5c3b0496d839a 0xd5c3ab496f86b2) (w 0xd5c40249718ffe 0xd943ea49738eba 0x22ac0b049758e86 0x21dc319831e92ef)))))) (q (q (q (q (q (w 0x25e63c380108c67 0x424a6c94d0021 0xb5c06647998f32 0x25f6262815092f7) (w 0x25fe27984f90b1d 0x5824c0c21304bd 0x7524c1c253119e 0x4843ab41d58336)) (q (w 0xd1a4c2c7ff0ef6 0xc0a4c3c3690552 0x1b224c4c0df056a 0x120c3e9498b8c12) (w 0x9142a0498d8f8a 0x10242b2498f8472 0x1bbc35a499189ee 0xd7c0ff833a8d6b))) (q (q (w 0x2496492838c9327 0x2624cac8cb0ae1 0x1b424cbc04d00a6 0x245c1c446d18dde) (w 0x245e35a86e48ddf 0xd224ccc4390755 0xce24cdc2d305b6 0x17e24cec3891202)) (q (w 0xc31b899f8dc2 0x7ec10089a1834a 0x944452838a9347 0x17ec2fc8002934b) (w 0x17ee11b82208bf3 0x198c4d3c6e90ca1 0x26ae22a84cc9353 0x26b6186830f0e75)))) (q (q (q (w 0x1f4a480c9010675 0x19a24d7c80703fe 0x13cc272460d8c1a 0x198437244e58342) (w 0x15c02c85428cd3 0x7dc2a2853e9363 0x1542a149b38bba 0x155429f49b580a6)) (q (w 0x1a36460868c936f 0x182636486090ce9 0x1294364c4bf1271 0x24e609984a89183) (w 0x199435cc6cb0d71 0x8e411f825e8d97 0x14c4365833a9373 0x26ee37486b68d97))) (q (q (w 0x1ada4dec8cb04a1 0x1b8434446b7934e 0xf8e1d083e30cfa 0x2072344c5470bc1) (w 0x10fc25743118622 0x26fe2a38572934f 0x1d224cac99504a5 0xbc23d49c186be)) (q (w 0x116c1d549c38056 0x101c47b8475138b 0x27260d982a0938f 0x272e22e83d90755) (w 0xcc24e6c05907dd 0x1ba434749cf835a 0x26f42b946638cc6 0xc0c0f181d493a3))))) (q (q (q (q (w 0x424eac30913a7 0x267c33e471d8e3a 0x16ba33ec3a10006 0x53a2f6c5ed05c6) (w 0x424cfc06706f2 0xadc18441a7834e 0x276615b834e93af 0x138a4edc36b0695)) (q (w 0x248c26944e389e6 0x277621584d69247 0x11d2366c6a50d99 0xf9c25549df887e) (w 0x125446949e18986 0x278e230858e91a7 0x11d24f2c43d0952 0x134a4f3c47b0796))) (q (q (w 0x12c40ae89e9916e 0x10fc4d384a50236 0x12bc20084a893d7 0x27be15b859693db) (w 0x5d419c891d02bd 0x247419d49f186b2 0x12a44e684a493e7 0x27d61b28388939b)) (q (w 0xf2296c5470a59 0x7bc4fbc023079e 0xd2c02d83ee83df 0x27e609889ed095e) (w 0x70c00882090371 0xb8c1a349fb839e 0x22dc26b49fd85b2 0x108c500c15f13ff)))) (q (q (q (w 0x4840ae4a0380f2 0x27c00f803c940b 0x156c29e401f8146 0x1a8e36686a2940f) (w 0x1492366c2b70b21 0x28262d581b90ab2 0x104a505c3ed0a85 0x572506c4d712c2)) (q (w 0x10842b74a0f93fe 0x284e10c89d89423 0x71c50ac5210a15 0x286620f84d6942f) (w 0x75250dc5bf0f89 0x286c3e54a1d83c2 0x287e2d987d29437 0x7160e28329060d))) (q (q (w 0x43a342c6850741 0x72450a4a218066 0x142a0e4c1b90aca 0x6b45048509005e) (w 0x163c2d585a70392 0x23aa504c3a909c2 0xefc2394a158432 0xce433485e09447)) (q (w 0x4409a87bd06be 0x1d0c08d82a30176 0x1f542c987871232 0x129425884bf08c2) (w 0x12a248cc545095e 0x165c23083ed12b2 0x246429a87870b1e 0x1a9c33c89f49233))))))) (q (q (q (q (q (q (w 0x11cc0168474944b 0x289651284d2944f 0x129422d8a271435 0x289c46b4a1b9232) (w 0x286c29a858f08ba 0x1644ac45359232 0x165c23089e5094a 0x14d42708a090b1e)) (q (w 0x288a29ac7c90f0e 0xac0ea4919944e 0x12924acc3010606 0xeac504c40d0806) (w 0xc1a29ac7c90a6a 0xc941804a1b83d2 0x28a60e3850a9447 0xef233fc67f0741))) (q (q (w 0x1424515c50b005e 0x142445e8510945b 0x28be289856e917b 0x14d629a843f11b1) (w 0x11cc23d80e70935 0x1a0e34183a09463 0x28ce2cc84d90b1d 0x163c2cb82d90b5d)) (q (w 0x28de0bc8766946b 0x105451cc96109a9 0x135a51ec0791477 0x4d4257496392c6) (w 0x287e50f87ca947f 0xd22520c45d1231 0x8e410d4a4386da 0x2dc008433f867e)))) (q (q (q (w 0x1e1c46c8475144e 0x165c2c7845d00b6 0x14d4270853d12b6 0x19a42ef4787943e) (w 0x291e1f383aa948b 0x138429e87c90f0e 0x57a29ac535143e 0x2c44bd478780f2)) (q (w 0x138e0d084e292f7 0x74a160c19f0581 0x13e42d641d38336 0x139e0d084e68b5b) (w 0x86a15fc19f057d 0x67410e421b833a 0x8860ce8220843b 0xb0a10fc19d043d))) (q (q (w 0x67c15e42c3833e 0x23ce27c88f2857b 0x88a2d7c4f90b5d 0x13dc2b14223833a) (w 0x149627a85248ac7 0x15822b2c4f70ac9 0x67c47f456189ee 0x272e27c89ca91ff)) (q (w 0x17b22fdc19d0bf5 0x67c19f45ed88c2 0x146e276851a867f 0xf921d9c3990765) (w 0x65410243e58736 0x1476276851c840b 0xa9a278c4f10b49 0x13bc2a942a7832e))))) (q (q (q (q (w 0x153e277854e8aa7 0x13720dec1930379 0x66426d44dd8332 0x6660cc84de89b7) (w 0x23b20e2c0e30389 0x1ed43194197832e 0x16960ce89fa89bf 0x1902319c1951345)) (q (w 0x240e446418352 0x180e30180028393 0xa302c6050005 0x17fc00145fd8bfa) (w 0xe30080028bff 0x692300c6370349 0x18ec0d246378c72 0x18ee31e81a48c73))) (q (q (w 0x8d20d2c63f0349 0x1a041d042358c9a 0x18f636b85c48743 0x189a2e2c6d90b89) (w 0x1ba411a46278dd2 0x187e36f861e846b 0x1882314c6a50c51 0x1b8435446218cf6)) (q (w 0x185e37086168c7f 0x192a321c6e10c85 0x1b8c2fe464b8dc2 0x18de37186368bfb) (w 0x17fa326c6d50d55 0x1b5431c45ff8daa 0x19ee36a867e8c73 0x18ea001c6c30005)))) (q (q (q (w 0x1b0c1d0463b8d86 0x184e34d86128743 0x187230ac69b0c29 0x1a6c312461d8d36) (w 0x19fe34d86968c4b 0x1a0a301c69b0c05 0x19b432446818d36 0x181633686048c93)) (q (w 0x420cdc19b0021 0x68400841ab8356 0x6760ce80108343 0x420cfc19f0021) (w 0x1e5400841a98352 0x1a0e3b280108cdb 0x4234bc7a90021 0x1ebc008469b8f66))) (q (q (w 0x1aa63a080108d4b 0x42355c7b70021 0x1bdc00846c38f56 0x2600481b88023) (w 0x6e2006c00d0371 0xe7426e400f801e 0x136e1ce84da8373 0x6e20ccc39d0331)) (q (w 0x13ac26d41b989d6 0x666275819889b7 0x17b226ec4f309cd 0x5dc50144e789f2) (w 0x72627b81c88bdb 0x23fa36ac1d10579 0x19a42ee46d785f2 0x8601081d48db3)))))) (q (q (q (q (q (w 0x1b7e0068009033d 0x87a370c3570711 0x8e410f46e380ae 0x2f4374c34f0692) (w 0x18242b946f78016 0x1d9622a89e28e83 0x1e562c884570b2d 0x10643d4c96502bd)) (q (w 0x1ebe1b186068f57 0x10523a0c7410715 0xeec23d47a98f52 0x1ede1d684128f67) (w 0xe22476c6790711 0x8f42b2489f913e 0x11e24f1c5431347 0x9c0cd49fb819e))) (q (q (w 0x287e34086b09407 0x29262a786810d81 0x11d451380b512f1 0x2d402c89789497) (w 0x11d451384a50952 0x293e2a3856e949b 0x29461ef811b0955 0x294e1c686090ae9)) (q (w 0xeaa52ac02908f5 0x1a52264c4c90996 0x60c1c444cb8cf2 0x296635f854e94af) (w 0x296e1da851f0a11 0x28dc3df4a5d89c2 0x138451a4a378bea 0x29862d085da94bf)))) (q (q (q (w 0x163a531c4e10a79 0x1642532c5a70876 0x1a6425e4a678b52 0x297429a44bd8cf6) (w 0xf9c29e467b887e 0xddc00646998aae 0x29ae202809a94d3 0x26a536c0eb0f65)) (q (w 0xc14202810b021a 0x1be445f89cd0936 0x117427083cb0a0e 0x164c2cb847b0bda) (w 0x2ec07487670116 0x1645258a6d12f2 0x10fc25284a90236 0x16c43e587bb0fa2))) (q (q (w 0x1f4c3e485b30b6e 0x2932085c8d90962 0x16c43e8410d887e 0x2364085847d021a) (w 0x1aca085c7d30962 0x2424269410d8c0e 0x27e43de43058bbe 0x177c1a8835912ea)) (q (w 0x1efc269869f0dce 0x176421f85f5146e 0x243c269467b8cf6 0x23b435346b38712) (w 0x28dc3df84d306b2 0x164c15b87bd0bea 0x1f2c33d85990b96 0x10fc2db87bb0b66))))) (q (q (q (q (w 0x14d233dc5b10fa2 0x1be63e48a5f074a 0x151c2b785c70bb5 0x262c37386f90f9a) (w 0x108426886a10d3e 0x42c2ec867b0f9e 0x1f4421f85b30f96 0x19ee46c87d30b62)) (q (w 0xed445783d708e5 0x1edc51845358a6a 0x12941d183a907be 0x16c4ec46f9939a) (w 0x28144f5811b0f7a 0x1d9c4bc817302ba 0x125406780e90e3e 0xed43a1847308f6))) (q (q (w 0x1be436484c3098e 0x1a7431a895f0a6a 0x1f3c21084d10d4e 0x29b433d87d50be2) (w 0x1f2c3dd87d1087e 0x23642d985b70b62 0x42e08587d30f92 0x1f4429ac0e713bd)) (q (w 0x1c7c2db85b10f76 0x42c23e898d0922 0xfb4255410b8fa6 0xd40fa467b826a) (w 0x4d41f684ac8df3 0x1c7e4bd8114895b 0x14423a1c3df0829 0x142a3dbc1d10772)))) (q (q (q (w 0x16ba3dec511079a 0xeec23c47c985c6 0xd2c16a82be8f97 0x24540ae47cd869e) (w 0x1f56096834a8f9f 0x236628983ad0a11 0x164c3d2c11b0f49 0x2fc37b49758952)) (q (w 0xdac107834a8def 0x15362a6856e92f3 0x2f44c6c3ef0955 0x27ae4e684470016) (w 0x1f1a4fcc2b70601 0x13041d5410b8216 0x268a518c4c50f8f 0x268e29e8543081a))) (q (q (w 0x15ca50fca1f0a39 0x24242f04a378d1a 0x292e25d835f09aa 0x142c284802f03a5) (w 0xc1c16982c0949b 0xc2c1c64a6f8612 0x29ce07587ca94e3 0x29d6259847f09a1)) (q (w 0x227622d84071139 0xe222adc55b0755 0x4ac2544a7786b2 0x29ee1ac838a94f3) (w 0xafa503c3e7140d 0x29f61a3834b0176 0x45a53fc2b50611 0x1bbc2ef4a81806a)))))))) (q (q (q (q (q (q (q (w 0x2a0e22285968ddf 0x572542c3350a65 0x33c23d4a8781aa 0x38c0e883069513) (w 0x2a3648684d69517 0xd22203c4070755 0x10845274a8f856e 0x2a460358098949f)) (q (w 0x1802549c2b712b1 0x6660cc8a958c7e 0x86a54bc00501d9 0x2dc1a44a99847a) (w 0x2a7617183489537 0x12aa54fc6a30ae5 0x33c0b04aa19462 0x2a9608d815e9547))) (q (q (w 0x13c2553c2c7032d 0x2712278c6810da6 0x112c27846d38802 0x4d450942d185a2) (w 0x110c074847489e3 0x178416885da9553 0x111409984ae85a3 0x2ab621e858e9557)) (q (w 0x2abe1d183a90931 0xd3a24cc3d70931 0x120c26b4ab18576 0x29e62228a789567) (w 0x2774351c6a30ae9 0x23ac1a44ab58856 0x2ae61518300956f 0x2772085c10b0f85)))) (q (q (q (w 0x135a3e1c42b153e 0x7b429246a38d46 0x10140384a9f87ae 0x22f627088bc80e3) (w 0x178c2d781b30ac9 0xac05c819a9577 0x9840e784e2957b 0x84c1a54abf842a)) (q (w 0xfec22682ca9583 0x4fc09e81db045e 0xb2e0bc8768845f 0x1fba226c4bb1449) (w 0xeb44b14a25863a 0x2b0e23a847b08fa 0x672562c215069d 0x13842a14ac780ae))) (q (q (w 0x2b2e03f87dc9593 0x65a28dc51b0bad 0xc743594acd815e 0x22941284acf8922) (w 0x48c092860495a3 0x2b561b0838895a7 0xb342ef4ad7862a 0x1802166c3610712)) (q (w 0x29ea56cc26704d6 0x98a56dc3591202 0x2b760e785110a76 0x2b7e1a983130711) (w 0x2b86133826b0349 0x2b8e1a582d5069d 0x1f94007800d0f15 0x2b9e18d860695cb))))) (q (q (q (q (w 0x2b92574c1310695 0x114c2c74ae58012 0x20c1304aeb88ba 0x2bbe10a834a95db) (w 0x97a578c4e115d5 0x17ec1314af38506 0x70c28545fb84c2 0x2bde25884d295eb)) (q (w 0x2b9257cc9610829 0x5cc3f04ae58fca 0x7ac4fb4afb8ed2 0x2b920f5c09b013e) (w 0x7a57ec37906ee 0x7e05181f307b6 0x278a57fc4210fb9 0x2a0a4f1ca6309c2))) (q (q (w 0x176a580c78b11d6 0x70c12d45d38ba6 0xd2c05d83469607 0xcac1968ae4960b) (w 0x5f60be873e960f 0xd7c4c986690d11 0x2c2636484a88cd3 0x26f64df81ff1379)) (q (w 0x2c2e1d5845b0951 0x67a586c9010715 0x11542034b0f816e 0x882203c4af0956) (w 0x152c2ee4b11835a 0x2c561e583be9627 0x110458bc47b08ea 0x2c6e21f85969633)))) (q (q (q (w 0x10fc2c782d90b2d 0x8a611489a0963b 0x10fc58e82bd0b2d 0x2c8610987cc963f) (w 0xc1a585c9ed1615 0xd243fb4b23839a 0x98a592c35106b2 0x74a593c19d0336)) (q (w 0x74e284851103ce 0xafa594c1ff049d 0x2cae1a5834f06d2 0x14f24d4c9a9066d) (w 0x14c254cc5431532 0xf5c2874b2d8d6e 0x2cc61da83aa965f 0x14ca452c8a5049d))) (q (q (w 0xa458a4b3387be 0x159258ac47b08ea 0x26a412a4b35848a 0x88e0298222966f) (w 0x2ce601380290a21 0x11ec23a83b51615 0x2cee28985709617 0x11e259ec3b508f1)) (q (w 0xb42884b3f88fa 0xcdc0dd8ab89683 0x2ae632c860d049e 0x325a1c0b90b25) (w 0x100c2a14b458492 0x16fc43f44038a7e 0x1fc37a4b4790a6 0x1dc3814b4980f6)))))) (q (q (q (q (q (w 0x15d25a4cb490ee2 0x170443f4b4b884a 0x2be426b4b4d8fd6 0x5dc37f4af98842) (w 0x1dca5a7c8110eda 0x17043ef4b5180fe 0x170c3f345bf8b7e 0x17043ee4b53909e)) (q (w 0x16fe2df8b5296ab 0x1fd43b881210e99 0x1dfc090875a96a7 0x12ec2694b579006) (w 0x2d6e2ac853e96b3 0x10525aec43f0b1d 0x2cd41a54b5f8842 0x1db259ac4030a7e))) (q (q (w 0x226a5b0c80d00fe 0x14fc1ef8545146e 0x98a51bc4210a86 0x2434d4b63842e) (w 0x225b2c875001a 0x1b7a5b3c28504fe 0x1e3a5b4c28504fe 0x2dae3fe800d0012)) (q (w 0x240ce819b04b5 0x1de40064b6d801a 0x2dc63bc800896df 0x2dbe5b88b6f0d05) (w 0x280a5b8c0510109 0x280e12f825b00a2 0x280a5b5c00f16d5 0x3c5b64b73960a)))) (q (q (q (w 0x2dce5b9834a96db 0x2dd63bc8b6d040e 0x2dba5bbc1331405 0x1e4a5b7c779001e) (w 0x204c004800d001e 0x72c071830896f3 0x16443ca88f296f7 0x2dfe3de83bc96fb)) (q (w 0x203a5c0c4e10a21 0x142a5c1c8150762 0xb6c1a34b8589c2 0x7a40f1825a970f) (w 0x2e2e2ae853e9713 0x2e3610389b90695 0x21025c3c2d3170d 0x2c525c7c4230856))) (q (q (w 0x124438b4b9194da 0x1abc0dc4b938ebe 0x27b41f74b958c0e 0x72c1844b97895e) (w 0x2e6e21184d69733 0x1f0a5cec055134d 0x9823e1c4910302 0x2bb25cfcb39039e)) (q (w 0x6745b781c18382 0x66a5d0c2070426 0x97c12d80830102 0x15e42184ba19742) (w 0x9822bcc40907a6 0x2dba5d1c0250056 0x2dd25d2c2890506 0x91412081ad0366))))) (q (q (q (q (w 0x2ea61058b5a974f 0xfb45d5c12f0955 0x14fc02d853c975b 0x10cc1d18434975f) (w 0x10d602b83488867 0x8825d8c42109a9 0x6b45c4826100a6 0x2dba5d9c1e903c6)) (q (w 0x4425dac2950536 0x2ee60c68bb7806e 0xeaa5ddc059026d 0x4c4254442f885e) (w 0x2efe1eb8524977b 0x68c1534bc183e2 0x180c323865d037a 0xcdc19d8019015e))) (q (q (w 0x22cc330824f04a2 0x68e0ff83870cde 0x198412880430675 0x68c33786479166) (w 0x191a0d1c1ff070e 0x7fc297464783fe 0xf5c1e588ae9787 0xaf40058a98978b)) (q (w 0x148428581c70386 0x278c11e8a1516de 0x28562708a630a86 0x1ef454ccb0b0779) (w 0x1de45b7821b0386 0x2a625e3c05b09c2 0x6b41058a4d079a 0xae405d80b7178e)))) (q (q (q (w 0x1de400380bf0566 0x7c41834bc789c2 0x1a0c1dd89409793 0x24b25e3c05b178e) (w 0xadc47587690776 0x1a0a496c05b178e 0x1a0a5e3c3bb0886 0x1e5452383b9088a)) (q (w 0x1de402d892d0b2e 0xfb4341492d89c2 0x178c51a4a47888a 0xe941dc8a470b1e) (w 0x1384496853f0ef2 0x2ec05b8a989797 0x2d6c2924a99800e 0xeec0e48a2d035a))) (q (q (w 0x16ac2d38a990d06 0x14fc1f6843d0b1e 0x100c5e583ab0f2a 0x7262708779125a) (w 0x29942c785ab1429 0x13841d487950876 0x169c2ad8a348b4f 0x13843bc83bb178e)) (q (w 0x269c02b81c914c6 0x13840e485431282 0x7241da89408393 0x155c28f83aa8393) (w 0x14941d189e28ab7 0x1e542d3c5a90ab6 0x74c5b782ad0b22 0x16c10b821114c6))))))) (q (q (q (q (q (q (w 0x14440f38779000a 0x8460e488af09c2 0xac434181cf0435 0x24b62c78591017e) (w 0x2dbc49685ab0b4d 0x79c3bc823d0a72 0x72445784e10a22 0x128c1a445398422)) (q (w 0xb8c29c8a630436 0x16a43bc85ab146a 0x8440d9892d05b2 0xb6627081c90a22) (w 0x28d416c81cf148d 0x6cc49685ab0b52 0x72427085110ef2 0xb6629c8a630422))) (q (q (w 0x2fc251c6d50d05 0x16443ca85ae8a73 0x83c10885390b4f 0x79c16c8b6f0bb2) (w 0x72445784e10a22 0x1c15c81d28a73 0x2a0c251c5110946 0x2dbc10782110416)) (q (w 0x138428881e705b2 0x1dc236ac1c9115e 0x93c45986c51696 0x2ce404e86f504e6) (w 0x1b541e983db0d06 0x1e142f8877f0a4a 0x1d9c25185970a72 0x8dc11d820b041e)))) (q (q (q (w 0x7dc10882d916de 0x14440f381bb0a26 0x8460e488af09c2 0x16a42c882ad1289) (w 0x14440f3855d16de 0x84429f81c9115e 0x2e9c15e42d989c2 0x265229cc1b3039a)) (q (w 0x27437a8b4904e6 0x22bc28984a3136a 0x15140e485110376 0x1d9c27082110a7e) (w 0x128c15b89448947 0xf6c2d785910a72 0x79c29283a507a6 0x1dfc0e488af0a22))) (q (q (w 0x159412382410366 0x84429f82d90806 0x16ac55642d989c2 0xb645ad855b16de) (w 0x22bc28881e70ef2 0x1384108853f0392 0x2dbc159879485b3 0x79c3bc8b5b0ab6)) (q (w 0x14fc0e488af0a22 0x128e16c84e10422 0x157451a83a51179 0x1de405f82b316de) (w 0x724457851103ce 0xb6427082110a7e 0x15742d742b38946 0x16a42b242d996de))))) (q (q (q (q (w 0x16443ca82d90366 0x14fc20184a30566 0x22bc28881e70422 0x2c3a0e4c4e10392) (w 0x98418383010106 0xace1e985248423 0xb6624184870e59 0xb6439d848510c9)) (q (w 0x2124248872a85b3 0x128e2488718890f 0xb6616c848710ad 0x121e23983cd1231) (w 0xb0229cc05304b5 0x156e1838301016e 0x16a61bc837716dd 0x1e0229cc53904c1))) (q (q (w 0x1d9e3bd86d58392 0x982496c5b30b62 0x2a1a4cac1ed03ce 0x84c5874a1582ce) (w 0x12a2523c3490696 0xebc50f4a878962 0xea1d7c4ed0732 0x11e408b802f079e)) (q (w 0x1bd40c28774943f 0xf9c2a048e791ce 0x2bfc3f54a998aae 0xa4414b8ae4955b) (w 0x2bfe0bb87e095cb 0x135a5d3c0c70231 0x2bfc3b44bc78842 0x1c6027807095ff)))) (q (q (q (w 0x2d3a583c327160d 0x3c36f48e791ce 0x2d3e0758b988dbf 0x2e4251ac97f1469) (w 0x79c5e44b91804a 0xebe1d883ae83cf 0x21e04380050111 0x2b3a044c00b1641)) (q (w 0x8f42b143b18306 0x219c0b687608ac7 0x2c863fe8b6a959f 0x29ba52ac02514a9) (w 0x1c09b4b6b8396 0xd943774b99800a 0x22bc2708a2a9793 0x2f2e48684d29457))) (q (q (w 0x2db6192832116d9 0x1a225e6c025060d 0x2f4634f8bcf8dce 0xae45bc82090351) (w 0x1ef42924bd3855a 0xeb44b54bd58a16 0x10843b84bd78a26 0x2f6e210885c97b3)) (q (w 0x86a5eec58d09c9 0x2f7e29f853d00b6 0x20da086c10d0a39 0x2c3a5f0c707084a) (w 0x100c2b24be3805a 0x3c5934be58a7e 0x34007869697cf 0x2d9e142827f16ce)))))) (q (q (q (q (q (w 0x24006800f0d55 0x14425f5c87917d3 0x16342574b7f96fe 0x16ac2ca4bed89ba) (w 0x16ae05a80ec8b2b 0x6cc4c386e30691 0x39c18146e386d2 0x2fc615b8b7c97df)) (q (w 0x2fce2d381c709c5 0x12a25fac2b713f2 0xb40774bf7913a 0x2db62798b6c97f3) (w 0x24006800f0341 0xaa436f4bfb89e6 0x2ffe007819a97fb 0x1e43ee4c01801a))) (q (q (w 0x18ee31d866a9807 0x289a335c36d15d1 0x4743024ae9887e 0x34c302411d823e) (w 0x301e09884aa980b 0x28fa604c135069d 0xa3c12f4c0b87da 0xd2c1b98bfc981b)) (q (w 0x20c1314c0f869e 0x304e15b83469823 0xc0a60ac02d060d 0x305e15b89f90056) (w 0x11d423d83cb1389 0x30661e5849a938b 0x143a60dc351068d 0x2f3260ec4e30776)))) (q (q (q (w 0x1542554bcd804e 0x30861b58be4983f 0x308e5f282410a7d 0x2f52612c2730de9) (w 0x3a41814c2783da 0x30ae0e683009853 0xc0c18381c717f9 0x30be0e38b7e985b)) (q (w 0x30c63bd85b30f05 0xdac1b48b6f038e 0xda45b783250602 0x16c43c14c3386d6) (w 0xadc61bc781186b 0xa145814c339866 0x30ee2a285e09873 0x30f63c081c90ef9))) (q (q (w 0x2fea619cc331289 0xc0261fcb871712 0x14440f88c2d17c6 0x1b325f1c1c70a16) (w 0x16c4d34a9d953a 0x3c38e4c4180ae 0x1cc40048731001a 0x1cc623681608e3b)) (q (w 0x3c00680090d85 0x81c582486d90da 0x3c004819c9887 0x311e5fd85a6988b) (w 0x243cc4c49864a 0x312e41d800f001a 0x2cb60ff8b2d11c9 0x1caa365c1ff0d95))))) (q (q (q (q (w 0x1e82626c0db01aa 0x313e006800f0012 0x313439080d70fbd 0x5bc0b987068fbf) (w 0x313642d8c4e82df 0x3400780090d2d 0x3c5b24c4f90d6 0x944488841496cb)) (q (w 0x27b44e284a89223 0xf5c4584c51887e 0xf4445843cd879a 0x140c24343d78792) (w 0xeac36987651162 0x12a44f689a7079a 0x1fc45c4487887e 0x1fc20c4c539762))) (q (q (w 0x15042f484a498ab 0x17a621f8c4107da 0xd3a62bc16b0ee9 0x4d410c854317ba) (w 0xac45334bdd947e 0x2e2e1078b8a94cf 0x11141a7853b13dd 0x304a62cc1331556)) (q (w 0xc846248c5b841e 0x1fc41b4c5d871e 0xe2a630c77518bf 0x5c41c44c6384e2) (w 0x15ec6114c65861a 0x2c3c5a14c238a7e 0x103e20785649687 0x2d12633c07f1305)))) (q (q (q (w 0x2f0a5a2c0530092 0xbdc12d4c698a8e 0x8346094c6b868e 0xadc2c94c6d86d6) (w 0x2fc05b847498df 0x273e0d989ce98e3 0x16cc1a983150345 0x2f52639c5b10b6e)) (q (w 0x86c12781ad0376 0x298c4ad805b03ee 0x20d263ac24b09c2 0x31e62b98c778842) (w 0x7dc295854310a1 0x212263dc3df09b2 0x1dca63ec8350842 0x32064248c7f82f2))) (q (q (w 0x6662cd85a30331 0x320e2ef85e10462 0x295a642c4b30d01 0xd843d74a57863a) (w 0x321e63b85748f5f 0x2dca213c4270a99 0x14fc5f28c23048a 0x252455e454d842a)) (q (w 0xadc46489ef0bce 0xc2c49989f90d9a 0x13ec46b4c898be6 0x323663f8a7a9917) (w 0x26fa51bca371069 0x323e3628c7798ee 0x324625b84b30d09 0xc02649ca4f1069))))))))) (q (q (q (q (q (q (q (q (w 0x2ae43764c9596fa 0x8644fe4c978bba 0x23244fc85a7157a 0x2fc436682b713de) (w 0x28662468a189933 0x1e72642c4b71909 0x15145d74c9b855a 0x9840148b7e993b)) (q (w 0x24140e6857d0a22 0x13643e285f711ba 0x327e2ec8c8b109e 0x161c2c189b3066d) (w 0x1b9c337866109b2 0x75c3ce45838ce2 0x7dc0fc8b5b0332 0x164415182ad066e))) (q (q (w 0x13643cd884b0b32 0x89410d419990a2 0xff429f8baf0a9e 0x6642ee85df0a8a) (w 0x215c2fb88dd0ace 0x327c125858310aa 0x19bc33886610dce 0x1afc42885d909b2)) (q (w 0x1fdc64584db0c9a 0x160e4d4824e8333 0x1fdc1ac81991919 0x21520ccc8490706) (w 0x215c46e85b11932 0x176426c81990b0f 0x320456b419990a2 0x12dc2a749a995b2)))) (q (q (q (w 0x212442b8c8311ea 0x9c4135826715b2 0x1e6c4258359193e 0x193435f863f0706) (w 0x1b9c0cc8c8b09b6 0xae464a464d8ce2 0x14e413080291216 0x213c26c81cd0a22)) (q (w 0x26a43e249b39916 0x23742d888551366 0x161c3fb864d10ae 0x136c31f819904ca) (w 0x13643cd884b10a2 0x2e520ccc5d91916 0x2c4226dc59b0b46 0x166e5ea825b0a72))) (q (q (w 0xe241858c2b1265 0x2f8a326c38318fe 0x7345ea8539035a 0x2e8c29c890a9267) (w 0x309a4d4cb23039a 0x24ce4998905039a 0x93c12880190379 0x2c462908af48033)) (q (w 0xabe09482af0691 0x7345ea81ed0b35 0x135a2cdc8dd120a 0x2f8e214856f078e) (w 0x322c42784d90b35 0x325a613c1990a4e 0x16c40d1830b0b96 0x7fc42b88dd0b6e))))) (q (q (q (q (w 0xd6461387c504e2 0x322c3cd88230fee 0x309e0cc88530a8e 0x1364426893311b9) (w 0x24ce6138c8b109e 0x242c2d382e31291 0x2fc460b82b70dee 0x2154640c6cd13de)) (q (w 0x24cc42b88dd0b62 0x149c2ec84d9184e 0x15f44d949338332 0x322c42784d9120a) (w 0x181c3768b12984f 0xc2c2e5831b1572 0x16c42db8c730346 0x1dca55cc1ff06b2))) (q (q (w 0x169c589c2a31206 0x2ae456c82c5062a 0x1e6c425882303fe 0x1abc424819909b2) (w 0x1f1464581b90c7e 0x215c2d88855184e 0x2ae62ec893311ba 0x309c55c8c810fed)) (q (w 0x215c46e85b110aa 0x17640cc85271266 0x2dc180419989b2 0x7b40f889a91646) (w 0x136448281cd17aa 0x24ce2f88c8b109e 0x6ec55cc1d717a9 0x7dc1d68a36984f)))) (q (q (q (w 0x75c0e380190a22 0x178c2c882ad0f3a 0x13644598c750aba 0x21542db8849109e) (w 0x237449987c504e2 0x1abc32485f110a6 0x216442b85b10372 0x2b9a2aecc8b0332)) (q (w 0xe2c466835506a6 0x309c00c435384e2 0x157442881ff049e 0x1fdc1a9866f1166) (w 0x213c26c879b1096 0x237449987c504e2 0x1abc32485f110a6 0x31fc64585b10372))) (q (q (w 0x216442488570b6e 0x74455c43538332 0x7dc48588b30032 0xd1c4a4866f017a) (w 0xadc1c685e70692 0xd4c64486cd13de 0x1abc138864918fe 0x24cc42a81b90f8a)) (q (w 0x215c46e85b70b62 0x21642f8884910a6 0x322c42784d90332 0x142c4ca8bd48333) (w 0x32142e984d086a7 0x2c3c64e85708abb 0xc1c180802d0a26 0x20d22e9c5110a16)))))) (q (q (q (q (q (w 0x643e245e396a2 0x7b45f289b303ee 0x142c5ea81ad03ae 0x17d42f9884f09b2) (w 0x192442a85b711ba 0x215c2d881b90d5e 0x24ce6458199101e 0x7343e285e304a5)) (q (w 0x322c42789330376 0x7c42e9493391ba 0x175a2e9c50b17aa 0x10a434084890b42) (w 0x176a2d0c575084e 0x171c64284d10ad2 0x1b142d085170b9a 0x22cc37386dd121a))) (q (q (w 0x24cc32886530cae 0x2164424884b1046 0x1ab42fa88530be6 0x203c42b85b10372) (w 0x62268cc8b0332 0x26cc3fb87c503fe 0x75c0f681f117ea 0x13642858bd5035e)) (q (w 0x23742fa85f3109e 0x1abc32488550b6e 0x203c42b85b10372 0x75e4288c8b0332) (w 0x27bc4c384570b5d 0x7dc0ff87f70d9a 0x6ec0e687c5049e 0x322c42784d903ae)))) (q (q (q (w 0x16c442a88dd0be6 0x21440cc880f10ae 0x115e64285da83af 0x26fc2b884290b8e) (w 0x194445986e70d8a 0x208c428854703ae 0x17cc42c88491096 0x6e435685f510a6)) (q (w 0x66440788570b62 0x1b1464341d79916 0x24cc26888b30b9e 0x17d4429884903ae) (w 0x75e0cc880f10ae 0x31ec1268b5f1069 0xadc3fb835b066e 0x181c16285a70546))) (q (q (w 0x1abc3e2826d04d2 0x16c442a81b91366 0x13643cd884b11ba 0x17cc42c88491916) (w 0x203c42b85f510a6 0x19840eb82650332 0x1234642424d92be 0xd6c2b585df0bae)) (q (w 0x169c15b87f711ea 0x9a426d8607058a 0x1ab435787c504da 0x16c442a81b91366) (w 0x1e6c425882311ba 0x21644248c8b09b2 0x215c2fa88530be6 0x75c1328199101e))))) (q (q (q (q (w 0xd6e12686e50db6 0xcfa268cc931091 0x21441cb853f175e 0x1cac2a28547031a) (w 0xb2418b85a70bba 0x9cc3038705058a 0x26cc35787c504d2 0x16c42e588550372)) (q (w 0xd6c18581db11ba 0x75c132824d0dca 0x17d442c885310ae 0x212c0cc880f0be6) (w 0x66664584d90f36 0x12dc259842107c5 0xc040148b0e83af 0x7c44ca85391646))) (q (q (w 0x7342888bd503da 0xc5e46b824d920a 0x1a244df8be303ad 0x19dc373898b121a) (w 0x151c1c586710cea 0xd642f189a483af 0xd6e22584d2867f 0x31e21f1c1310e9d)) (q (w 0x190c00c444b8a8a 0x33c0ae40198c02 0x15ae06f83088ad3 0x2c922b8c47d1169) (w 0x6821f1c36507c6 0x16c442b45a189e2 0x138442a45d790aa 0x178e42b88d70b62)))) (q (q (q (w 0x135a329c4451271 0x262c48685750b9a 0x1a8a357c6750cee 0x1abc1c685cf0ba2) (w 0x31f4424885718fe 0x1b6e0fb8b328d5f 0x242a357c6af101d 0x22d629c82610106)) (q (w 0x97a2a8c3fd0aa1 0x24ce4da8905842e 0x12c425d8a790e9d 0x235c2f1824c9367) (w 0x1f142b3885111ba 0x28de40786af04e2 0x242a4c0c0811301 0x2b9e45a8ab9839e))) (q (q (w 0x9c43e285670b35 0x28dc293880f0d5e 0x8422cdc8d70666 0x20449842118a72) (w 0xae42b589ce9263 0x14e445a82110442 0x15ae46e81cd04b6 0x138a45ac1cd0421)) (q (w 0xccc2cd84dd0ad6 0x1c1413887c504ca 0x149c40786af04fa 0xc5c46e456b946e) (w 0xef41d288f2862f 0xcc41a488e30bce 0x2d0c06f80b505be 0x23740e688b514fe))))))) (q (q (q (q (q (q (w 0x138c57380070576 0x1fdc4c0831709ba 0x1c1451b85270ad6 0x994138827d0f8a) (w 0xc5e2b3880f0d5e 0x7dc29786b5191d 0x15ae2a3819904b6 0xa1413f8c9b0601)) (q (w 0x178c428856b0726 0x16c40e6824d10aa 0x21242b388dd11ae 0xc5c42b85f310b2) (w 0x166e3028c908ad7 0x105a357c6870765 0x20d42108a4f17ae 0x1aec35a86930d8a))) (q (q (w 0x1cc42885470a5e 0x96c13085e303ee 0x66446e81cd049a 0x17cc42c88490ace) (w 0x235c2b58265062e 0x21245a88b5e8ad7 0x1d3a471c3df116b 0xd441b686890976)) (q (w 0xae40d985a6946f 0x256c5d7890b0436 0x174c0e8844b15cf 0x7c460a444b8ace) (w 0x142c5ea851116fe 0x7dc47185428ba7 0x20d42e981bb049e 0x1b3c362865912be)))) (q (q (q (w 0x1f1442485670896 0x215446b88dd0ad6 0x178c2c388570b62 0x28a225c3170be6) (w 0xf7c1238a0d02ca 0xf241e789e30aca 0x22bc51583ad0746 0x28b2471c5130b9a)) (q (w 0x278c1d18a2b8a4a 0x1b144af88b507be 0x2b9c2a288e31422 0x174c21081d1038e) (w 0x9941398705106a 0x159c2f185870896 0x15ac3e288490be6 0x16c442a88d711ba))) (q (q (w 0x2982225c31710ae 0x109c2148681190a 0x109e37286c50ade 0x109c2b685170ab9) (w 0x31dc42444278dca 0x17cc42c844b10a2 0x28dc609455d862e 0x31a429787f703ee)) (q (w 0x1b1436386b50dce 0x21642a388490332 0x23d40d2456d8be6 0x1ad448686e5084e) (w 0x9a42a38c690d76 0x17cc2688858884f 0x13463e288510ada 0xd244a480b51215))))) (q (q (q (q (w 0x275c287838f005a 0x176a2e9c2b713f2 0x7dc4d9852f122e 0xdac6368c131216) (w 0x174c0e881c70f3a 0x1b8c26885130b8e 0x157421387f7056e 0x21442a3856d0a32)) (q (w 0x235c2d888550896 0x215c2b587c511ba 0xc5c2f9884910b2 0x6643cd884b1046) (w 0x2b741dc83aa862f 0x26cc48586991672 0x1e542c885990bbe 0x2ebc0fb83370546))) (q (q (w 0x2124426895b0a7a 0x21642fa880f06b2 0xee618b88530be2 0x24cc28589b31571) (w 0x15142bd85770bc2 0x203c1ac88490772 0x214c2f888590bea 0xfb45ee43b9862e)) (q (w 0x13460e582608897 0x19c433086e70771 0x13421dcc4e10cde 0x17242ef44d1979a) (w 0x2d6c006455d9246 0x1edc0fb8c2f1216 0xa8c15683ab066e 0x21344ba8591087a)))) (q (q (q (w 0x19bc33088d711ba 0x16c442a89b30962 0x19c4373855d0d32 0x31fc2c387f714f6) (w 0x21242fa880f10ae 0x214c2f185f110b2 0x7e419f456b862e 0x15ac2cc85dd0a9e)) (q (w 0x157425b8c850d82 0x1b9c48687c51432 0x19c433b83b9106a 0x2164425882314f6) (w 0x203c4248c7f11ae 0x215c2d888550bea 0x21442f185870fee 0x7e618b88530be2))) (q (q (w 0xf0419fc5771459 0x2b840fb8c850a7e 0x24343e2833709a6 0x19bc33b83b90cc2) (w 0x17242c883890546 0x208c2cc85cb0b46 0x235c42c879b1096 0x17d4407884918fe)) (q (w 0x1fdc42b85b110aa 0x17c442885e30b0e 0x14fe0fc831710a6 0xee43ce82ad0c99) (w 0x203c4248ba91622 0x215446b88dd0bea 0x161c3fb88570b62 0xc5c42985f10bc6)))))) (q (q (q (q (q (w 0x1bac2e88bca8773 0x29222a7c5df0dde 0x1b9c48685dd1432 0x2b9a2b5c6710cee) (w 0x321454583c1067e 0xe243958ae10616 0x12cc2b58a5715ae 0x1f14133854f096e)) (q (w 0x7e429f88350772 0x208c42885e30b0e 0x17c442c879b1096 0x212463f88d711ba) (w 0x16c442a85f5101e 0x7e618b885310ae 0x1cc3b98ad302bd 0x208c48585fb0026))) (q (q (w 0x203c4248c7f0f36 0x235c0e687f70bea 0x4e18b885311ba 0xf7c1d684230825) (w 0xa3c255850f0e0a 0x4c29c812f0afa 0x73441a8a191922 0x235c46e884b1046)) (q (w 0x149c2fa880f18fe 0x16c442a89b30962 0x212425d874f10ae 0xc5c42985f110b2) (w 0xcdc18d8acc8027 0x7fc0d1854b15b6 0x4c3e28bc318e6 0x1e6c42588230fee)))) (q (q (q (w 0x7e42d885b30332 0x1ad44af86610c56 0x157433b890d0cde 0x31fc1c586710dce) (w 0x17d440788570b6e 0x214c42485f110b2 0x1b6c2554013862e 0x4c15b8131069e)) (q (w 0x157425884bb0e9e 0x19bc33886b50dce 0x17c442c81990716 0x203c4248c7f11ba) (w 0x215c2d888550bea 0x4e0fc831710a6 0x153c2e585c90d65 0xcfe15189028347))) (q (q (w 0x242c4e78b1316f5 0x14e418581f70442 0x23740e689a904b6 0x9940fc852711ae) (w 0x31fc0d189b30026 0x16c442a85f5101e 0x21242f8885910ae 0xee63fb831710a6)) (q (w 0x1ad419d8a510a65 0x286441a44138cc2 0x1a7456b81a5190a 0x99c0ff84130cde) (w 0x1fdc1dc87c504d6 0x6643cd884b1046 0x68c258801303f2 0x17d4407885718fe))))) (q (q (q (q (w 0x214c2f888591092 0xa44b34199862e 0x16943ce890b04c2 0x8e41b7805b043e) (w 0x4c41a4834f0956 0x26cc3a78199056e 0x9940d184b10976 0x21340fc85270026)) (q (w 0x235c46e85f110b2 0x17d4407884918fe 0x214c42b85b110aa 0xadc1f14013862e) (w 0x215400983590fee 0x203c42b88dd0b62 0x214c2f885f510b2 0x4942fc4013862e))) (q (q (w 0x7e631c8a588333 0x29c00b83c50cf9 0x177c1fd804108a2 0x57c0ae84d309aa) (w 0x2434372813f027a 0x199c33086290c16 0xd7c09084bb0672 0xe241758338802f)) (q (w 0x93c17883368083 0x160a053c8b30cc2 0x19bc47882eb05da 0x662053c359014e) (w 0x151459d413d8246 0x1f7c3b9413f8a16 0xbae46782508333 0x18f2178cc8515c1)))) (q (q (q (w 0x75c29843178742 0x1ad40ff85470c8e 0xd64138838b0cde 0xee6216842e83af) (w 0x2a9a1f1c1ff066d 0x2be19d8337015e 0x2c3a1fdc06b013d 0x2c8c18085391746)) (q (w 0x7342714413839a 0x11460f88a28885f 0x14fe16a82db0601 0x224a2a5c1bf0ab5) (w 0x135a2a7c5b50b76 0x1e4422455d9172 0x15b610987d48ad7 0x105a2bbc5b51039))) (q (q (w 0xeb4287457b88d2 0x161e2da87128b07 0x49a2d2c131181d 0x21122e9c5ff0c46) (w 0x233c12a45e380fe 0x16e444145ff82c2 0x18a6130810a8c47 0x18d44af8731082d)) (q (w 0xd9a323c6a70d3a 0x2e3408543678c76 0x193610a8c108c77 0x6ec33ec04504a9) (w 0x1b0609a89208d67 0x2e3c38184210e1d 0x1b6e140825e8d8f 0x1c823cdcacb0ed1)))))))) (q (q (q (q (q (q (q (w 0x1c923dbc9ad144a 0x160a188c9ad0622 0x36438c45838376 0x58206cc4670fbe) (w 0x1f5606b87c580fe 0x1cec424c5b10e71 0x21360068c449097 0x22d614a829b0dbd)) (q (w 0x269245cc87516c9 0xc02467c26f00f6 0x11944bd48e38336 0x12e425a868491e3) (w 0x12e625884d4896b 0x156a481c4bb0345 0x16d43af490b838e 0x6ec1858306922f))) (q (q (w 0x1d7a499c253071a 0x2fba4b3c7450b6e 0x71c4fc49758546 0xfee14a83fa9353) (w 0x26ce41a85c30fb9 0x2624f1c06b02a9 0x106c0514a25806a 0x4d409987989453)) (q (w 0x29262d88712946f 0x1ebc6484a518e22 0x298625d875c94b3 0x278a553c265013d) (w 0x2f340d4437b86f6 0x1304064815093c7 0x2b2e063810e9573 0x2b36097812b0f31)))) (q (q (q (w 0xc1a471c19f11c5 0x26bc4444add83ca 0x2b9e5698c90935f 0x1ace18386b30c05) (w 0xbb617682ef18cd 0xbd633782f50c1d 0x2a02307c5b11085 0x186406e4a818652)) (q (w 0x246c33780409623 0x2fba020c62d0c56 0x44a589c323055a 0x2a045f48323018e) (w 0x18c04d4b2590f2 0x2cee2708c2e9667 0x1ac10785590491 0x175e2a785d696a3))) (q (q (w 0x2d9607180df0d05 0x1d9e2e085bd0ecd 0x2dba5bdc2b10691 0x21025c7c37306de) (w 0x21625e5c83f0a8e 0x16cc3bd4935926a 0x2400786a497af 0x7940104bdd801a)) (q (w 0xdf412181508043 0x2b7656e811697d3 0x303e3ec85c11029 0x1d22608c3a31179) (w 0xf841d74c2782da 0x2d7c20b8a75149e 0x1ad4349890d0d8a 0x26f4634826d0d76))))) (q (q (q (q (w 0x185c49e43af8842 0x185e2da880e87c3 0x8dc4264a75903a 0x16f42dc87e6988b) (w 0x31d603f825498e7 0x5b463bc12102bd 0x20fc3be875900fe 0x16dc5f54c799002)) (q (w 0x31ee195832d160e 0x31f60b681770de5 0x264a612cc250efd 0x225c3af87830242) (w 0x2b3c3c24c7f900e 0x200c0ff8886959f 0x1fc42db8896910f 0x2f8403d89bc9903))) (q (q (w 0x2fba03dc8370e0e 0xa7a38fc0e70e3e 0x1bd2641c1af0366 0x1daa0becc7d02fa) (w 0x1dfa643c7f500fe 0x32263b58785137a 0x213259bc1ff166d 0x2812645cbe509ee)) (q (w 0x1d9c3b44c8d82da 0x323e27b8bde8ecf 0x324e3eb85b7100d 0x2641ff80370861) (w 0x15144e84c95813e 0x5a43a849d183ee 0x1bf409086f282d3 0x1d3264bcb5704e6)))) (q (q (q (w 0x208441c8847002e 0x32761f681a69937 0x327e0bc81730e49 0x60e0bc81830e31) (w 0x32863f585b7111d 0x328e39085c10e65 0x32960b9816d0e2d 0x329438c817b0e7d)) (q (w 0x2fe605b8bf882f7 0x27fa5eec87117b9 0x223a653c7d50842 0x12444224ca98b6a) (w 0x16c43c04cab8e52 0x21142da8834995b 0x215c653888e906b 0x1e72653c2d90e76))) (q (q (w 0x201a3cecbeb0b6a 0x8f45314caf8922 0x124444b4a639592 0x32bc3914cb18e7a) (w 0x32ce25d875e995f 0x32d63a684bb108d 0x22a2659ccb3112d 0x134c26a8cab0842)) (q (w 0x5dc0c08718996f 0x1bd40b986f09973 0x16d43a74cbb9972 0xbdc5ea4cbd8ebe) (w 0x33062d888b8997f 0x20f2654cca910a5 0x32a661c8450b66 0x32e0a7815508c6)))))) (q (q (q (q (q (w 0x16d43c185f5194d 0x3ba653c467106a 0x2564180830303a2 0x329e0798ca6998b) (w 0x331e0c58291072d 0x329e6538173127d 0x7240dd8b290ef9 0x92c15689590602)) (q (w 0x2d24363855c9653 0x332e2708c989993 0x275a666c36b18b5 0x2fe42884ccf804a) (w 0x71c27083070602 0x12bc2c689a297f3 0xbf458d4cd18956 0x13845ea8a5f11de))) (q (q (w 0x2c5a477c43f12fe 0x297e183847b005e 0x12c40ae88b7196d 0x334445bc4a50236) (w 0x33441f68b0e99a3 0x256452f80cf01d6 0x17d4009843f11de 0x92c0798173194e)) (q (w 0x22de45b84ae99a3 0x33240c5845b0999 0x3324456809b08fa 0x11f422e89cd1396) (w 0x22c41f48055009e 0x33c283819b116e 0x30a418085970b26 0x22b621f8a6d0606)))) (q (q (q (w 0x5840ae807f16a5 0xed43538a310c6a 0x12c417e850f196e 0x1644e68c51090e) (w 0x67c4bf88b707d2 0x272e15c843f14da 0x141c669caeb1469 0x33c18389df08f6)) (q (w 0x22b621f88ad1396 0x28d44e5c3a51481 0x290645684e316ba 0x17d46688013087e) (w 0x33460798173194e 0x330a4e5c9cb11e5 0x1ac5a486c71586 0x126c518845f02b2))) (q (q (w 0x11ec58b8b99076e 0x2fec17c89df18a2 0x25fc4e5858f0b26 0x11844e6445f887e) (w 0x2712479c8f30752 0x12c2528249081a 0x67c6288c4100b2 0x164c5fd82b905f2)) (q (w 0x29b447788f30b1e 0xe3c21f897f08be 0xc8400983950726 0x5cc07985f519a2) (w 0x329c009404b994e 0x2c3c6208be488bf 0x29b42708a23060e 0x10fc19281ad038e))))) (q (q (q (q (w 0x3a464e88b691e7 0x23cc52f80cf01d6 0x2904479c43f064a 0xc942fa845f087e) (w 0x12e0b980f30096 0x1dc21582731379 0xc8436f8c4888bf 0x11c46088aba9397)) (q (w 0x138421d83030b22 0xde46634a4189ee 0x3046283847a9577 0x11c42884cc7860e) (w 0x264447c4cd18b1a 0x22ec2d9888e99ab 0x201a66bc4d713ba 0x11e266cc7ff0b66))) (q (q (w 0x7be01e81ef07b2 0x288a1ecc3a90935 0x3122511c1af17e6 0x30a42d04bf38642) (w 0x2fcc60b80131932 0x6822d0c2b7199a 0x2532624c0e901d6 0x141c0e8847b0886)) (q (w 0x2fec6368c4913ae 0x4c2d384e3199b 0x336e15b85a10dc6 0x1b8c66d832517e9) (w 0x92c02582b70b42 0x484334404b994e 0x1b0c35485a18976 0x1b0e3c789210d4a)))) (q (q (q (w 0x22023c7ccc117d5 0x29a2440c5b10b66 0x31fc4444a6986f2 0x225c00b875e97eb) (w 0x201c41887b510ee 0x33062d8888c98ff 0x134c26b84211969 0x321c0ca8c9a996b)) (q (w 0x326e129824f00fe 0x223a66ec07f15f1 0x225c389888908be 0x2eac6594cdf900e) (w 0x2112670c3ed0962 0x223c3558ce118a6 0x3304210860e99c3 0x1fc3074ce389ae))) (q (q (w 0x3396353863502c2 0x339e672849119c5 0x17fa670c17319c2 0x178e12589af0bc6) (w 0x178a671cce519c5 0x13745ea81bb19ce 0x178e067817319c2 0x339c311c6231125)) (q (w 0x33c07480eb0bc6 0x4c2fa804b02e6 0xf041d945e3994e 0x12ac3af86871462) (w 0x34c08d812115a6 0x257c0b0815f082e 0xf7c353869d0c6a 0x1fc2108cdd09ae))))))) (q (q (q (q (q (q (w 0x1ed443c883102e6 0x338627d8ad3908a 0x57c65b80d315cd 0x257c31a869d02c2) (w 0x1fc21084170d2a 0x123c23c83ad1956 0x225c4478ce108fa 0x201c41887b510ee)) (q (w 0x24f2573c17301e6 0x210425985f9083e 0x224441687ad10de 0x166c42343f987f2) (w 0x10a441c87971042 0x134c26b83f90842 0x10a62d8889487f3 0x1a2c1d9839f07c9))) (q (q (w 0x108466e84170d0e 0x1ec4421860500fe 0x257c66085b1105e 0x25321cfc3f90d3a) (w 0x2821d9ca6f03a2 0xf961ca839303de 0xc0c05f80bb150d 0x135c20d86c707ca)) (q (w 0x1c1f2c5f509a6 0x11c57c87f48967 0x18d4660815f024a 0x1c04584b30d4e) (w 0xe7c01f807d0766 0x92c67180d101a6 0x149c27d817301e6 0x4c2f18ae70922)))) (q (q (q (w 0x12ce653804b0bea 0x166e4038ad3111d 0x201442181ff18e9 0xe7c35386590b62) (w 0x1140af439f87f2 0x1a9c32c863504aa 0x1f41d9808b07ca 0x344069839f007e)) (q (w 0x5cc079859b19c6 0x13ec65380130bc6 0x2f540e881bb0496 0x17d402584b309ba) (w 0xeb4489825480fb 0x11e44d7807f0842 0x11f424888a91956 0x13745ea81bb00fa))) (q (q (w 0x12c079824b0966 0x178c65380130bea 0xe7e440862280fb 0x1f603e83e58096) (w 0xe7c1fcc1af1215 0x1f6025807d064a 0x1fc259c4210ab9 0x166e15486e28abb)) (q (w 0xeec3e58bc10a19 0xad417b820d129a 0x211217bc3490696 0x10d40d545e38c1e) (w 0x10d6154898706d2 0x31245fd813512f1 0x252410c8c208c1f 0x183c5ea82fd0336))))) (q (q (q (q (w 0x10d607480eb086a 0x1e3c1b589490335 0x13742cd8bd505fa 0x3a4075824b086a) (w 0x83409a89da886b 0x7440cd878f0c1f 0xc0c18382a9056a 0x1a1e660888e8c47)) (q (w 0x46c4bc84dd05ed 0x135c353863502be 0x178c03f86870842 0x188c190838f0f1e) (w 0x1f42fa8013086a 0xf940b98ca70096 0xf962d9886a85ef 0x1f1221ac5b1111d))) (q (q (w 0x32d435385e30c6a 0x16e443f46238d0e 0x134a454c88d0d17 0xe5a485c4bb17a2) (w 0xa5c311836d0316 0x6b461680cf1992 0x17d41cf83250362 0x12c0b9807d05ee)) (q (w 0x1a443a184aa85ef 0x12c46598631123e 0x1fc1998c5302c2 0x11044a646238842) (w 0x32dc25d85d3007e 0x257c31a869d02be 0x11e41d684170d2a 0x33c06880d308ea)))) (q (q (q (w 0x29cc03f84210c46 0x20c43da888f1956 0x5cc0798cb105b2 0x124423e807d0666) (w 0x12c1cf85f505ee 0x1f61f286de8097 0x2cda17bc4f916b9 0x222442283e580fe)) (q (w 0xf9441e45d3900e 0x2ffa311c7ff10fa 0x12a3a1c00d0012 0x306423d404b8be6) (w 0x9a454a493d88ea 0x26fc47a85190372 0x24b43be854718d2 0x1b9c3c185b30b62))) (q (q (w 0x1a8434f86b51316 0x1dfc21084d70d3a 0x1e143bb87630bea 0x261e02587710ed6) (w 0x99459488cb137d 0x16a62d48b6f072e 0x1b9452785c70bb9 0xf8c33286611316)) (q (w 0x288c1cb82a306a2 0x1df42a385a9052e 0x1dfc21087850392 0x1dec55d87830bea) (w 0x12c3b587830b66 0x232e65f8b7c8b53 0x1b144df8519084d 0x232c26c8bc30d6a)))))) (q (q (q (q (q (w 0x1df42a385a9064a 0x1ddc3b1876f0392 0x1e0c2d9877b0842 0x1e143b585f50efe) (w 0x1bd43c18cad0096 0x261c0b2817b1972 0x16a6025877101e6 0x12c2d484910f05)) (q (w 0x176c1ae84da8b53 0x1b9c63485190d12 0x1a8434f86b51316 0x136e2a384d30d3a) (w 0x1dfa2d4c5f30b51 0x2d4563498797b2 0x30cc1a483470606 0x16a461b82b7182e))) (q (q (w 0x31244a04a958096 0x24345ec84d6958f 0x7dc2a3852f0d76 0x332c60984d90efa) (w 0x1dfc2d8878117e2 0xc845b7836b0bea 0x1e0c24885a9064a 0x1aee0258785152a)) (q (w 0x1a0c0e88ac713ad 0x2fc463683490252 0x5ec2d88781056e 0x2dbc1b580f30d76) (w 0x1e0c2d483250642 0x2fc2079c04b152a 0x1e0435dcc5b09c6 0x1e0c1b580f30b62)))) (q (q (q (w 0x2a54190832516de 0x12e2f985a90096 0x3ce38e837702f5 0x1dc4ee82731295) (w 0x2c52080ee84e7 0xab410d83030b2e 0x74438e8be517be 0x5a2d4c4e117aa)) (q (w 0x169c38b894b8546 0x1bc42d481b31576 0x13845ea81bb04e6 0x1c9c38d872f0496) (w 0x17d439b873d0e46 0xab44568cc48367 0x12c455d871d14f2 0x168426d86f10e2e))) (q (q (w 0x92c0d9873508be 0x1c8c38d872f09f6 0x17d439b873b0e7a 0x23cc5fc41b38096) (w 0x16d4456872a89b7 0x17d439d81b309b6 0x108439441b38096 0x93c45986c5137e)) (q (w 0x99418081ff0376 0x16a41cb82ad0e6a 0x1cf412580f30e3a 0x12c2fa87370e46) (w 0x3ce0bd8abb02ca 0x86c0268579003d 0x13845f2850b17be 0x3344519401f838e))))) (q (q (q (w 0x1b943958c690bba 0x199433085b50d72 0x7c39a854707c6 0xc041cb82a306a2) (w 0x3cc0e38297060e 0x5dc0bd86f11576 0x1cec39b81b302ca 0x12c12587230e7a)) (q (w 0x29a41cb41b38bea 0x2c4c515421b8312 0x13842b2800d0746 0xfb4531457989ee) (w 0x2f540cd8baf0af2 0x2a2c46185f509c2 0x1b7c22f87088e57 0x2c843dc85a710da))) (w 0x479cbfb17ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1753174),(11,20771215915279992755492794126762762269),(12,411078048925814595148352666896638757109794),(15,188590986487508708840194269074702919275394365140435089),(16,126455515504777),(32,86742825904327642453377050),(37,869295339906392089),(56,111611974123661),(61,356564514415498574931662602287),(62,8486313020257155219577),(67,11678122127),(68,8929066404873044705419),(83,37781330205429361757511722),(87,52174511276858908223245567086349860904),(101,465519862336850895076083253388),(108,819738700904062999),(121,23021360642956320865748987568866282748054237208609),(133,1425454),(134,2434149150677748454006948261855266),(142,123615100178952994481725446),(158,117570471193471488694116358),(159,111229920201692592277954608),(180,702614320642777105),(183,79167052046361),(189,85772108308513),(190,85771571437601),(193,83569393803297),(203,282280554095039643588122443794),(204,963870386016665623),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,37783396411922745173442592),(210,14905419600110310195234),(211,92918531571846),(212,95117554827398),(213,99515601338502),(217,2810224687860879011932249459018034571335032863),(220,194621209362531),(222,10847144912192706764806),(224,792729753027223687),(226,100616656593031),(228,133606435250206),(233,8523413684433464967302),(234,1035923583082487942),(235,20771479611373918284407259527203119136),(243,128105386942614),(245,62871485144761566481203340),(247,64986588856281901023961222),(252,2271899778577775211286597128749090),(258,10994736881380184383498),(264,6789226074625692450961),(269,564558995374124356240726499467),(270,1053944579064430763),(271,1053937981860438154),(272,1053944578930204810),(273,1053944579064422543),(276,16616688737389691836617105506075492358),(279,212523165492200682788326650029407069528578917757329434),(282,126034501461787381667807244),(294,1080990919330029743),(313,279803768576460243932924862481),(339,11289920813158069854226),(343,846779546430840979),(345,131957033410728),(350,837769598330101906),(351,1089971177462849682),(352,1089973376486105234),(353,1089973376620322962),(357,819708462857895969),(358,114859759342597481028821024),(360,517249969341432039186687935647780430217282),(364,14362542169),(368,121508719665298),(373,1292559484488859662),(374,23878388113937700028153887),(376,170157800778040553344717729201773397532706),(378,11843057419692470886414),(379,133606032556247),(386,37783211944482009621430304),(392,105563317280823),(395,19940732384038548716911702532657004598),(415,443220316574990212290379595807),(425,8855477611151066710158),(429,12987034802380415344672),(435,2515266397298923014271456770277404),(445,76472675437228434505547921),(463,1982694),(464,14794739153262386675778),(471,170161124172583239473088330871972802453518),(472,4464548965583463874585),(473,73148535320217264954949770),(476,1085492868750647441),(486,133606300901577),(491,133605092892873),(492,119310770569368),(496,10293733599277256081474),(497,11585037196439035723823),(498,264943046905883796468719206431),(508,8929264565456276480169),(509,72845455256526777952116878),(513,129207784546474),(515,1026935627563204762),(519,1135039063398908045),(521,1040432681274704047),(531,11419330890557600452357785333550205835935274565666),(532,138554706460793),(535,1053967119656804519),(537,16107839632),(538,16107069552),(549,129208052834443),(550,37782510927659966457446429),(552,1040455771153162409),(555,8215316761691995404733564278341698),(559,309519165923789295375412879377),(579,1094502817858248858),(586,1026940026482163865),(588,128107669012692),(593,684613670324084766),(598,1058466872805515403),(601,279803768576604355822398652430),(602,123314123386407213708361757),(604,1585388571379499040),(606,307039356319737415769300418588),(612,1139536064882999453),(613,2744641),(616,828762948562706567),(621,23021360655213465434611358449697753316149392834591),(622,16242262243),(623,36269877760486248263516184),(625,15705358563),(626,16242229475),(627,16443482301),(632,1094503914618151051),(652,13577348635934796931113),(653,62481017768964913116192491671568973864),(654,13282196222757367775272),(658,131957033337000),(662,13356005721448725102666),(666,1094493471136735385),(668,96768768655499),(671,103916131229862),(677,73146875104243433854066857),(678,9298240006267967332527),(679,1982551),(680,2515288693821595332952751874785324),(681,13429788193594314162220),(685,8929061902373466046630),(686,279803768576604364068803043350),(688,1135039063399416012),(689,1080994218401956011),(690,1135039063399170220),(692,1288112508703596570),(693,65972778180623),(694,846779546028187787),(696,12987485162342346924063),(699,12885614656),(700,343045006025043097478658351803139777306763),(701,12322825909438941618190),(705,127558851551271),(707,9664389136),(714,8966135550450710519986),(717,8633945524040772264110),(720,309519165923789295375412879389),(722,8412557571358597644445),(723,1135040711928217778),(724,23021360655213465434594027289147780521298823938072),(725,819740354534367366),(726,138554908754132),(727,138554908508340),(735,15436791990),(738,14905509706191610757174),(745,579412157863658870068293713951),(746,1020099166546597742856454406176),(747,1982678),(753,1982542),(756,1139544312159854731),(758,3579064710499651502097),(764,14351864145614343323654),(765,8633913992245169733770),(766,14499438098204019736582),(767,14206428078128464511811598),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,3023169),(773,3514655),(774,3547451),(775,106115422855307),(777,3318029),(778,3318037),(779,117660630065216),(782,3318039),(783,3449113),(784,3547417),(785,4746653355891376172244872357789727),(786,3318043),(787,3416349),(788,96768164479022),(789,3383583),(793,2170465435547780508135207559380998),(794,3547423),(795,14499591230488700059682),(796,14647165183078376472610),(797,842268248410013742),(798,14757935753601934344246),(799,3187043),(800,56826413437437686706446470),(801,3186983),(803,106690913674791253176475662),(804,3350823),(805,3186987),(806,8670811983992216232071),(807,125903880405126),(809,133605428256915),(810,3481903),(812,3547439),(813,3186995),(816,3383611),(817,2744635),(820,309519165923766777377276010522),(821,106115422830749),(822,80273610948675),(828,3547457),(829,129207381745803),(830,11142045110595588571147),(831,3318105),(832,14942313105852063088706),(833,80273610948638),(834,15052993570294320398402),(835,16242311280),(836,14020088508102268911676),(837,131956831314032),(838,3023183),(840,3481935),(841,3514703),(843,1035908187906162790),(844,132506923581645),(845,1089951383434608754),(849,34155991763778153507848224),(850,1080944184179867760),(852,702641815480746012),(853,80273610948728),(855,15053002578592818323462),(857,4516311994377647635237340834997019526157156358),(858,3383659),(859,2973999),(860,3481963),(861,623995230529722300724615241901),(864,9298001271501882441852),(865,343044507442723926749867794979433411371039),(867,131951059804241),(868,139103523545288),(869,32644945066126123295170586),(870,1099011914909311159),(872,3383667),(873,1026942225639629000),(874,129208119345182),(875,837771247530205330),(876,1418702609883955260),(877,788225053955334286),(878,3449209),(879,1026919683100868776),(880,11806208973589243494429),(881,70729281732942006387622062),(883,3416445),(884,8633918497494601515146),(887,37783211921949166198521888),(891,1053958323832209555),(892,70124486732194071539032209),(910,810742502202212376),(911,534855084556336815274632355976),(917,5111768930012228809065721559842969),(920,10551929462364255281166),(928,34156139261156903793066016),(929,1026919682631073959),(946,133605831188693),(947,15772074014),(963,10551893412126692425745),(965,819735405792378934),(967,133052987965608),(969,864771402066083904),(970,133605831123122),(972,80273610948686),(973,100059182391311),(974,117659825176744),(976,80273610948704),(978,1414228699687387195),(980,24181431311140196295327758),(981,23879015370781403396653070),(983,123617277192009961460531234),(985,1040449725516660871),(987,100065759207481),(988,1135006073687965820),(990,127008761258150),(993,36574175493945280184918033),(994,10551893420373096783894),(995,1026942224767189149),(996,138554908508349),(997,1040450275608019079),(998,8929066404872709161106),(999,29319845686869884500394006),(1002,86441406191725022686732313),(1007,963870386016215063),(1050,1753166),(1060,133051108499480),(1061,16241590296),(1062,1026919682631098536),(1078,1053941280395296874),(1085,14362820666),(1088,16242229369),(1091,8855491099955487432747),(1100,783705507583754289),(1101,12322934001327489499206),(1102,125359158403281),(1103,1292568831210225696),(1104,1445673074652561430),(1105,126454038577241),(1106,1445681871819456550),(1107,1292568831210160160),(1108,133057014972528),(1109,1292568830941724704),(1110,1544937361305660192451090841281973726906883270972920823839),(1111,1094503917638443206),(1112,133605160050886),(1113,3383599),(1114,8892357563211104788625),(1115,594274694915681506233732554774),(1116,1089970077414260850),(1117,8855473062466563088465),(1118,73451099037217024275710150),(1119,1026940026280878283),(1120,1139536064144818376),(1121,1094475876802961555),(1122,73450766883216111613165715),(1123,1058448728514674830),(1124,1094477526137757846),(1125,623995230898850858423259947176),(1126,11806425149669892284448),(1127,23878683284360327426474001),(1128,8855139778499468304443),(1129,8412683683694915035271),(1130,15436791929),(1131,1884374),(1132,127008760471623),(1133,1491031),(1134,1753270),(1135,1884342),(1136,120959836217483),(1137,828762946549137542),(1138,11142315338119512449038),(1139,12886081569),(1140,1044962120431952007),(1141,1094477525801844870),(1142,1950094376806318112),(1143,623995230898868875572561764520),(1144,134702188167317),(1145,2810224689357092085982820202946298533833465887),(1146,14020088512500382261301),(1147,118211527385238),(1148,1062978716085379211),(1149,1364608281359892494),(1150,10551974489564368805902),(1151,837771247731761298),(1152,1445688469694529562),(1153,37783396411907901430693917),(1154,1058442681200525451),(1155,19647258394216945615552526),(1156,3121505),(1157,309519165923789311319203905565),(1158,3514721),(1159,2892097),(1160,24181431311148993462222862),(1161,1364634672860545038),(1162,1292586425543950368),(1163,10469695516),(1164,1035946675981140168),(1165,3416379),(1166,2580767),(1167,86322065752122),(1168,1134987379708313724),(1169,29319845722916825407553568),(1170,19647110820272602746191886),(1171,3121455),(1172,16913186940),(1173,1491022),(1174,15771574302),(1175,14362787870),(1176,792729753295659147),(1177,6491118844266153468700924303376398),(1178,138552827887740),(1179,1040432131183337622),(1180,120960373448851),(1181,1753184),(1182,968390482211307670),(1183,712734),(1184,1753118),(1185,450590),(1186,1490974),(1187,133606032556210),(1188,103366643826827),(1189,29744011954505275858463334919016013853),(1190,824241204979908742),(1191,1058448728581857446),(1192,1062978718233223343),(1193,16241918016),(1194,12886392896),(1195,1491040),(1196,8486331036855090659496),(1197,1094504467595583658),(1198,19647258394225192422604814),(1199,3383631),(1200,2892111),(1201,29319698112943135964528654),(1202,2744607),(1203,12215091228),(1204,1876182),(1205,1044962120432017583),(1206,1040432130981970062),(1207,1134992872366907451),(1208,8486340029205837258813),(1209,8929061886975671803965),(1210,968375087236587571),(1211,19647110820264355939139598),(1212,1058452027854921882),(1213,116560246309013),(1214,7563885732483294199948),(1215,16309330130),(1216,842269899086766219),(1217,14508844000472858901004302),(1218,1035930179346415643),(1219,131947905556510),(1220,842274297670213779),(1221,3481969),(1222,1053963272775221386),(1223,129206173802669),(1224,1135039063399211180),(1225,94905289007684416478355482),(1226,128104850071694),(1227,6494024117452704669832),(1228,1026938926702100680),(1229,102816753819802),(1230,19647258443769736931311642),(1231,58337054090517623562469515),(1232,2028404384168011861222355525255174),(1233,9298240006267967611082),(1234,19647258394225192691040270),(1235,133605092835482),(1236,8966158054153451397289),(1237,1135028616293875868),(1238,83567246254135),(1239,1053944579064004651),(1240,129207784136843),(1241,14362787918),(1242,129207784038539),(1243,1139543212648317098),(1244,103915594293390),(1245,3416427),(1246,309519165923712734181814820878),(1248,7084252354570109820987),(1249,118211594215559),(1250,8412710711340798935190),(1251,8412710711340798976150),(1252,8855301946026721869968),(1253,623995230455957841328267952296),(1254,128657626120396),(1255,105565532823704),(1256,71635164107590728847581198),(1257,69519986937908557633470598),(1258,8486326530506415587462),(1259,1094477526070509718),(1260,1094477526070542490),(1261,869297544030929050),(1262,12987016787981636993041),(1263,133605160050838),(1264,139103993176218),(1265,6789226072974478663818),(1266,133605831123098),(1267,118211594494102),(1268,1292586425544015904),(1269,8929278094948869767372),(1270,14094540954),(1271,1094498968359362743),(1272,309504657042854804172140847118),(1273,1292566082363932698),(1274,11806479192865420607517),(1275,109412682498185),(1276,1094477526137757862),(1277,118761685827607),(1278,134702725243050),(1279,1292586425275514912),(1280,29319698112917294823981070),(1281,792729753094414482),(1282,10551803340134145040406),(1283,139103993348301),(1284,15906521293),(1285,129207784259723),(1286,29319698112943136233275424),(1287,29319698112917294823981078),(1288,13577312604388730871887),(1289,8966176068551893532811),(1290,10551785325185745502233),(1291,1085494518957400233),(1292,12987052816778052313120),(1293,824256049930616982),(1294,1035925232752582790),(1295,4381532844222440085561630317002896),(1296,55616491349509745386070151),(1297,76171292807289888807731369),(1298,53198971783200660266270860),(1299,118761685926023),(1300,6493974569610130817105),(1302,1044962122311319752),(1303,1657452763561164880),(1304,125359158263965),(1306,1135040711928479954),(1307,102814740168782),(1308,1508759207657734176),(1309,29319845686895725909377038),(1310,240188175867049786649616834577),(1311,115462278439051),(1313,869297544366366874),(1314,1418702609883824188),(1315,6936818041062713122950),(1316,9664618512),(1317,37782916796570231252451357),(1318,8560329705972183711912),(1319,111225787599529900205940815),(1320,16241524752),(1321,34155991687204313848217632),(1322,118211594018951),(1323,11806461196059701379097),(1324,20771215915288153484462613428554760226),(1325,1085494518957662409),(1326,8966203116541158547657),(1327,8486470663287348846742),(1328,8928926761944420720733),(1330,1139544311555875029),(1331,1139544311555645621),(1332,8412584596254762442891),(1333,62871706699349633019265160),(1334,1040449725516931207),(1335,8929061901822569136274),(1336,1441253589946597408),(1337,1040450275608289415),(1338,14362869824),(1339,11806479192865622130720),(1340,133605428011155),(1341,11806479192865622065184),(1342,8929070911221921120426),(1343,842273746773524627),(1344,65288746528717261354746001),(1345,133605830836371),(1346,109411734719749163661615131),(1347,14094123101),(1348,118211594469399),(1349,1040432681274515591),(1350,1932097572362125344),(1351,1094478076094898330),(1352,53199119357155448965939336),(1353,73450729886136926427529384),(1355,819738705199775883),(1356,132506923409578),(1357,846779544618852499),(1358,73450582312183786861117594),(1359,131957033476273),(1360,1026931779137937562),(1361,1288112508703596558),(1362,1288114707726852110),(1363,7674566190327676370993),(1364,1094493471136735379),(1365,133604220297363),(1366,1080963972637270070),(1367,14564376781),(1368,1094477525197996179),(1369,12987052816778589241376),(1370,34155991763778151360233489),(1371,8965964399367460831366),(1372,7859033637662647066764),(1373,869295894763380881),(1374,116009685147786),(1375,68613440138143526198296711),(1376,846779546028163211),(1377,532377691032703401500782886926),(1378,1058448728716075162),(1380,1094503917571096746),(1381,55617266144289887205113992),(1382,86322065752142),(1383,138548935098401),(1384,1445681871819456526),(1386,11806479192865420779552),(1387,11806479223652350337056),(1388,117269494144196338226946082),(1389,37781330205425513064038426),(1390,65288783485260751829147798),(1391,11806208973589042167833),(1392,122105197422654854925770786),(1393,102816485294234),(1394,7121262966551994310710),(1396,133605160050823),(1397,133605831155925),(1398,792729752825897095),(1399,1058449279075868826),(1400,1094503917571219669),(1401,1085463729074946190),(1402,1044962122311000233),(1403,1585388571379564576),(1405,100059182276633),(1406,7121294492848293650486),(1407,100059182276625),(1408,73450582312183234219262006),(1409,1040428282691272873),(1410,103366643761299),(1411,869296444452053046),(1412,1139536064144801946),(1413,8523422700980447428758),(1414,19647258443765338347929626),(1415,98416425255046),(1416,118477903405421912725274630),(1417,1094492919233421465),(1418,1035946125889290383),(1419,1035946125889290374),(1420,1035946121862733958),(1421,133605831139506),(1422,133605831139509),(1423,8966135551548611543186),(1424,837768498281513018),(1425,1040432681274695830),(1426,4381453612432853169435125130338424),(1427,788210208669253766),(1429,73147133372170714242826386),(1430,32644945066125572801159182),(1431,1040450824424702118),(1432,8523422700980582056135),(1433,62870046285209169762017416),(1434,76171182131347188388020378),(1436,127008760782983),(1437,73450914551752539801723014),(1438,1040450275608436886),(1439,118210788769881),(1440,1040455769877831815),(1441,9003105565702706249862),(1442,584376614251204040031361687691),(1443,131956832125040),(1444,9664061455),(1445,13577312602188029493265),(1446,131956831862896),(1447,968374537145409671),(1448,596758130264273693579135918225),(1449,102265051004955),(1450,12214657102),(1451,1080966175620202523),(1452,12987070831177165439005),(1453,1085496717980573866),(1454,134156727894231),(1455,12322934001327489499150),(1456,105557411618831),(1457,1058442130840731787),(1458,824242854582894622),(1459,69521647212432485109850214),(1460,68915892971992665942253714),(1461,73146875099735434166681735),(1462,68613661539609205741576364),(1463,98967590600734),(1464,85221816000646),(1465,846779546095444138),(1466,56826413414915840278855710),(1467,842269899086971035),(1468,864790096045736000),(1469,1094478076094881946),(1470,1135040711928258738),(1471,1040455773099180166),(1472,1094503917571063974),(1473,8486466149785069477952),(1474,1094503917638443174),(1475,102816753819818),(1476,101716571013289),(1477,1139539913509134509),(1478,842269349196808334),(1479,851283145185796126),(1480,968389380887666823),(1481,702645111263797276),(1482,282281160255261575416230772770),(1483,128656954572938),(1484,102265051635847),(1485,12986944725439192760337),(1486,1094492917286953099),(1487,1040455770549117063),(1488,56523923687580200839815198),(1489,96768768532615),(1490,1085466478122491934),(1491,65288783476248604570755208),(1492,1085496717980590253),(1493,120959836332171),(1494,129207381500043),(1495,129758144512139),(1496,12987016787981905813536),(1497,1053944579802652841),(1498,1085466478122246174),(1499,65289410570967669760229521),(1500,65289410719586457463455889),(1501,914332989407846546),(1502,120960373448861),(1503,131957033476264),(1504,131957033476281),(1505,13355929156955920621615),(1506,1094503917571219657),(1507,12987016787981637378080),(1508,37783211921949165929889821),(1509,1080992561818869838),(1510,101167351849095),(1511,15385147569556775731260),(1513,4929100957977402469016370397888576),(1514,1080990919329906854),(1515,15436029982),(1517,1035890043547951183),(1518,1080962878159519856),(1519,8707921672960638042284),(1520,79172421288017),(1521,111234162421339913628229664),(1523,564555066033151200969620537478),(1524,41875144472763757057525538908229812372),(1525,98967590600824),(1526,1053967120931905690),(1527,968375087236792473),(1528,9298253512116429856951),(1529,76171292622637906039029932),(1530,94909975052706117684494383),(1531,1026940026146660506),(1533,124806650757288),(1534,8412557571359201657000),(1536,8412526040113757872262),(1537,819684821075894287),(1538,1012654900665982928595003260938),(1539,120959836577949),(1540,102816283967627),(1541,129206710657163),(1542,1085463728873414798),(1543,126456723587136),(1544,8523418197380820164758),(1545,1094478076094898346),(1546,896317493198766215),(1547,1094477526137757831),(1549,102816283967549),(1550,8634121186418619629703),(1551,120956614992011),(1553,1135036313881682090),(1554,1080943078694838302),(1555,7084252339176946802719),(1556,968375087236792467),(1557,1040432681274720431),(1558,69823878640316744065187990),(1559,8523413693229625057414),(1560,1884190),(1561,106115557187614),(1562,942110),(1563,1982494),(1564,1040437628540108969),(1565,1711498158918041660),(1566,127001244287006),(1567,8375664084311025746090),(1568,133605092581515),(1569,846779546028318867),(1570,1026919682966642856),(1571,9298253486827058331816),(1572,1022435325195247754),(1573,98967590600782),(1574,98967590600800),(1575,1035926881885814886),(1576,1094500068206264470),(1577,279803768724178316658479456278),(1578,12322780866295170981919),(1579,52780920479773),(1580,8966176068551893729427),(1581,8966176069101918019757),(1582,623995230714212259459847610546),(1583,52779712503823),(1584,6442835983),(1585,11806425149670160719904),(1586,11806208974138932191257),(1587,23878056036510077672480790),(1588,109412398870107956040917039),(1589,56826413437437686773571754),(1590,8965986917367544127627),(1591,1099011913835569335),(1592,118761685672083),(1593,15436529779),(1595,10551803340134145040398),(1596,86446830016427781773860911),(1597,106115288629401),(1598,702640713216827423),(1599,623978000606368375088116662303),(1600,16912924796),(1601,1080963428250927248),(1602,122408351372412926619615298),(1603,102258474082319),(1604,5111761487558076504993050994655246),(1605,623994324093823697407295455400),(1606,10551974491763392094230),(1607,8671001163215454716076),(1608,123315045737123898500644930),(1609,12483739706),(1610,594272578336302548390708887692),(1611,594267439663627308493114171419),(1612,9298253517066849444023),(1613,411102973695275341603516749460683725471775),(1614,1058457524204880006),(1615,864774697848676383),(1616,16107618416),(1617,126456052252696),(1618,702645111263338527),(1620,16107880560),(1622,16241336350),(1623,837753100084912186),(1625,1134992876058189917),(1626,106394769987724187775205408),(1627,12987588775371487281184),(1629,83572548182049),(1630,14362574876),(1633,1884238),(1635,69823841872943679930818710),(1636,594254743765553351509401657366),(1637,9298253517067184988343),(1638,4929197530599978991085630931763368),(1639,8965959893569615552647),(1641,1135040711928520914),(1642,623994324019919597834660339851),(1643,871582331692235436864420708369),(1644,15436562490),(1645,623995229164658733470719475798),(1646,279803768576604378913216659487),(1647,5111761502068101214202209126178847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab418180cf1991 0x16d400949bf8bea 0x4a519c0e71457 0x28cc2da812f18a2) (w 0x5c3ad4a41836a 0x298e41687ad10de 0x6ec13988911006 0x28cc18183070546)) (q (w 0x1bf42d0870e952b 0x2a5438686f30e2a 0x26fc47981a91482 0x17d454588c319be) (w 0x53a379c1b30e56 0xddc479c063025e 0x26fe0c681ab018e 0x13d42848b5d0779))) (q (q (w 0x169c36f83a709f2 0x1d7a4dfc9bf17f6 0x290644788890b42 0x4c2da887b1252) (w 0x1d5254ac5f51626 0x1ee4436800d0b42 0x1b0c54a8bdd1642 0x2a2c46185f5137e)) (q (w 0x1b0e37981b30e56 0x18d430683e318f1 0xa8c5318cb50d4e 0x29042da801317de) (w 0xd4455d872b0bea 0x6343618291072e 0x1d1a436c1b30de6 0x21b440188011216)))) (q (q (q (w 0xd4455d872b0bea 0x6343618291072e 0x32d2400c1b30de6 0x48419d8667121a) (w 0x222c448876103fe 0xe5c1a888011012 0x6343618abb0522 0x6cc2fa872b0de6)) (q (w 0x91412083968d87 0x2f540cd8baf0af2 0x2a2c46185f509c2 0x1b1c5a489bc8483) (w 0x1c24008821b04ca 0x1c3438a86fd0e1e 0x5dc54588c318fa 0x460b282410bea))) (q (q (w 0x12c412789270bb5 0xb9c0ac81bb0b32 0xddc03182650602 0x86c2a382ad018e) (w 0x223c4448beb0d56 0x2aec1258879135e 0x15e65898a2a8437 0x2c4c36f8bfb05ed)) (q (w 0x86c2da801317de 0x90455d85f51186 0x2c4c49442f79516 0xbde55d82f70f72) (w 0xa8c3a681bb07c9 0x4c0738bef060e 0xa441cb83510b6a 0x1d1c3aa8579001a))))) (q (q (q (q (w 0x4417b87590ebe 0x1b0c0b2816d0482 0x6cc4618a8b11c6 0x28cc32388448023) (w 0x26420d807309ae 0x4c0c480630146 0xdfc1cb42f781ce 0xa5c17b818d07cb)) (q (w 0x6b40d78cc9006a 0x337a17bc5f5019e 0x2fb461745798b6a 0x191e04c805500a2) (w 0xe5c323806306fd 0x5942bc8035052e 0x39c0098b3b05ee 0x6b40e383070602))) (q (q (w 0x2a2c4718011035e 0x462fa81b31186 0x1d720d9c3790f1d 0x1ec443988051296) (w 0x175c2d88bef105e 0x16c43ae42f78852 0x10a60b6875f06ff 0x15e644782730e25)) (q (w 0x16c434382730e21 0x320c2ad81bb0af2 0x10342a0455b8496 0x53c0ac83eb00ae) (w 0xaac24a80930766 0x39c5f78b25021e 0x2fac06388790bae 0x4ac35543b387f2)))) (q (q (q (w 0x268c24f8cc68c8f 0x24c1f5814f02b2 0x44c087869b092a 0x21d445c82d70556) (w 0x175c2d880e717de 0x156c55d83b30557 0x2a2c2fa83f9072e 0x322c5ef43eb8312)) (q (w 0x156e1bb837917f6 0x212c12583f907d6 0xfae02580110bea 0x17d42ad83b3072d) (w 0xaac55d818907f2 0x5dc5288abb1516 0x92c2ad839707d6 0x17d4025884b0312))) (q (q (w 0x31fa155c01107f2 0x175c17b8bef0546 0x44425842905ef 0x15d2155c2ab0096) (w 0x1a4c362841711b2 0x108412986571166 0x99434385e300fe 0x13745ea81bb072e)) (q (w 0x6ca1d9c18907f2 0x212c1fc83b306ee 0x17d4155804b0022 0x4442582f70367) (w 0x440d984290096 0x6ce0738a1e8023 0xaae316891b1325 0x23ba17bc17d05ed)))))) (q (q (q (q (q (w 0x17d4378817709b6 0xece00882d90096 0x62c2d48297003d 0x12c12583b31576) (w 0x7e025884b0bea 0xc0c0678c530e51 0x1c5c25d80170546 0x1cf439b801f194a)) (q (w 0x1cbc38d87270e46 0xc1a00fc5f50096 0xece0e38b3b01ce 0xb02120ca8b0482) (w 0x2fbc0898c71018e 0x9041f5c5d701ce 0x1caa214c47d0312 0xece00f8a8b0766))) (q (q (w 0xb0401d82d70229 0x7c21482f68583 0x25ea17bc3b30022 0x2fbc23a811308b2) (w 0x6342eb845981ce 0x7c21483b305ee 0x1fda00fc01108fa 0x1bc217bc85908be)) (q (w 0x1cf439b873508be 0xbdc42943b38e46 0x1c7a17bc8510e0a 0x6cc1da81890076) (w 0xc1c23c843b038e 0xbdc0738a7308ea 0x11f466f84830766 0xb6407988ac8367)))) (q (q (q (w 0x17d400f80110366 0x172436c40f38096 0xe5c151835107c6 0x62c07982971446) (w 0x1cec2d085471726 0x1c8c39e87370e6a 0x442fa801f0366 0x86c44b40f38096)) (q (w 0x14d4009421b831a 0x230c23e821b0906 0x13641d7421b9516 0x225c403888f1112) (w 0x1cc2418c2f108a 0xa5c07380990026 0x18c10d8a81006a 0x11f44618a8b11c6))) (q (q (w 0x2904403421b831a 0x16843fb43af912e 0x2144429874f10b2 0x10a622c83af0906) (w 0x6cc079818d0436 0x17d4008847d0096 0x2fc16040f3803e 0x29cc23c8475076a)) (q (w 0x120c17b80e717de 0xfe423e8cdf0766 0x63423e83ea8367 0x6cc425818d0852) (w 0x11f42fa801f01e6 0x105a008c04b0022 0x19644af82530a02 0x326a00fc6cf0d8a))))) (q (q (q (q (w 0x57c15181bb192e 0x196431a8303060e 0x135c66486a7019e 0x6ce2d9873281e7) (w 0x235a10dc04b0e76 0x39c52f42c181ce 0x8dc611858d11ae 0x25642ad8397053e)) (q (w 0x1c2a17bc1890496 0x15e42d9887f04e6 0x235c07383070376 0x1c2c2d9871284e7) (w 0x86c2fa827302ee 0xb0456e42738022 0x624139847d05ee 0x9ce00885f50436))) (q (q (w 0x5f45a486c701e5 0x752079c2730bea 0x39c23c8307005e 0xa8c63f84830026) (w 0x1c7a0eac47d12b2 0x11d4183843b03ca 0x11f40ea88d701ce 0x92c139817d01e6)) (q (w 0x308a079c0110436 0x156c1cb829f046e 0x44079839e83ab 0x86e008821a81e7) (w 0xab45fd8c8f0dbd 0x335404c427392b2 0x238c4cb80630146 0x9cc0e28035052e)))) (q (q (q (w 0x17d455d818d1186 0xa5c1f2429f8496 0x325217bc1af035a 0x90c4c783ed13c6) (w 0xbdc1398291072e 0x92c2fa829f1186 0x3cc10d818d0022 0x1c2a079c011073e)) (q (w 0x1ffc442887d08be 0x17d466f85b310fe 0xab403e8bea8487 0x174a03ec24b12b2) (w 0xc1c0dd86230b66 0xa8c1a888d701ce 0x1f414b8a23072e 0x440c482431576))) (q (q (w 0x1d5a03ec21b01e6 0x1e9c4148869002e 0x1d5210dc7ff110a 0x13a43d18827002e) (w 0xa8c36f8b210f72 0x21f42d087568487 0x16cc43f87ff110a 0x4403e85f5075e)) (q (w 0x441cf407d81e6 0x2d24644401180fa 0x1dfc61286f50856 0xc1c0e386de80fb) (w 0x25040738bef1626 0x1de42fa807d1576 0x7243be804b0e32 0x25d44a0407d8022))))))) (q (q (q (q (q (q (w 0x1a24376860d07c6 0x12ec1af85f50efe 0x7243be807d0e7e 0x1dac3c2804b0e32) (w 0x30c40088c370022 0x109c00c40118022 0x1b14372851911ea 0x31a435e86b50cb2)) (q (w 0x138439a81ff0a8e 0xba427d88cb09b2 0x1cec393871b0e5e 0xc94190871d044a) (w 0x17d439b87230e7a 0x6cc0258011064e 0x12c00883270e76 0x44193873b1092))) (q (q (w 0x1cea008c5f30096 0x31b400640198096 0x332c43c86ab0b36 0x1f64fc8c17038e) (w 0x3ce073860f1859 0x262454586ab10f2 0x175c0088019064e 0x44125898900fa)) (q (w 0x288a03ec019064e 0x305c549819b09e2 0xc9c4c482b713f2 0x6403e81c9873e) (w 0x336a00cc0110496 0x16c42da87391352 0x12c00c80110496 0x1f602580190366)))) (q (q (q (w 0x92c42485b519b5 0x4403e83250032 0x31b45fd404b8096 0x288c371819b0b4e) (w 0x1f615b8ccb13f2 0x6ce106812d13b5 0x175c43a80f30d35 0x2624545807d0b62)) (q (w 0x64025824b064e 0x23ec12840198022 0xdb40c4839680fb 0x440e4804a81e7) (w 0x462f980190496 0x272a00cc4e11195 0x12e32783250352 0x26404f83d50079))) (q (q (w 0x726123840e807b 0xaba112c4f5090d 0xa04498424786de 0x36617480d884e7) (w 0x2a7214fc86b16cd 0xaec62c42af8552 0xdbe0038b4285ef 0x4321d7c29516a1)) (q (w 0xadc62e410d89da 0x7e627781f88767 0x5a1eac4ef0aa1 0x12841a5401782da) (w 0xebe1b983ae87c7 0x11321d9c5f30765 0xea44c643e582fe 0xfae5cb844708aa))))) (q (q (q (q (w 0x1c1211ec23d1099 0x4c4521440f8b0e 0x129415c8bba884f 0x24ea214c5970952) (w 0x35c50244478022 0xaae155815e889b 0x217a0b3c1671409 0x13ac5ca445580f6)) (q (w 0x151c634851911ea 0x1166432879f10be 0x253a22fc0b9172d 0x7345ea4487837e) (w 0x2fac2d9829e89b7 0x1c1c0b48774853f 0x11343bd416982fa 0x213c3ff87330eae))) (q (q (w 0x1d7c226878289d3 0x113642b873b100e 0x13ae3fc89dd0df9 0xadc271859b0b4d) (w 0x14d61d689fa8a33 0x2d722a8c2b7073d 0x156e1af85dd0b32 0x1ccc38587c310b9)) (q (w 0x21fa2bcc1890316 0x24245ac45878b66 0x115c0d2455b8ab6 0x15bc47a85c70a2e) (w 0x1a8434f898b0dce 0x22ec66b827704f6 0x1d5c2bc818b0e16 0x1e9c42e88a30ab6)))) (q (q (q (w 0x5942d988691052 0x9ee63f886484ef 0x219222bcb1d17d5 0x217228bc10b0022) (w 0x42c008855b8b66 0x42c00888668af3 0x152e0d7854a8b43 0x42c00885b110c5)) (q (w 0x171e21f84a48b53 0x19a436584b107be 0x217c1af81210a8e 0x21843a887f90eea) (w 0x11543fc45d390ce 0x317c0b0445590c2 0x145e2d485168c1f 0x10fc21487651469))) (q (q (w 0x442bc88648b53 0x16cc43245798216 0x13ac401462390ba 0x193e2c3888e89d7) (w 0x30a2334c4470215 0x16c44324689856a 0x252405a819c8d27 0x5dc4ee46c38692)) (q (w 0x23242258c488d97 0x17cc28c83b31932 0x169a1d9c6690a2e 0x332c511859b199a) (w 0x145c15b86690766 0x13842d443b38be6 0x15e42f985f50ba6 0x42c00884470a2e)))))) (q (q (q (q (q (w 0x262c09f444b8766 0x238c31881bb175e 0x3ac07481611306 0x71c477413f819e) (w 0x1154270813f060e 0x62c383889900ee 0x5941ca87750896 0x218422385f30b42)) (q (w 0xecc08580110bea 0x115228cc5790a2e 0x17a22ac8611132 0x8d435683f70c26) (w 0x11640dc835d04d2 0x1b9c4c58c690a62 0x151c31686311376 0x58a02fc85f03fe))) (q (q (w 0xf5c553416398be 0xf7c02a8a31165a 0x56c21f89a70952 0x17c30781630236) (w 0xfc22a808d00c6 0x33c07580e911c6 0x16043fc885b0216 0x217c2a3813909f6)) (q (w 0x226403d403f90c2 0x71c15686df1576 0x217c01f83070606 0x1fe442d88610216) (w 0x5bc03b813e807f 0x22f202fc7071132 0x15944c883a303d6 0x2ebc0e4805f1576)))) (q (q (q (w 0x3ac07488e3136a 0x216c2fa88610be6 0x17e008872d09c2 0xab436f8abb03a9) (w 0x17c1838303038e 0x112c01f84e10482 0x14643ba885b0b42 0x111c2fa85790a2e)) (q (w 0xecc08580110be6 0xf402880ca807f 0xc8407580e90096 0x158202fc325064e) (w 0x28c11182490812 0x143a01ec1ef007a 0x29cc0e883bb1782 0x1154035805f007a))) (q (q (w 0x272c00c838f0ba6 0xfc1c98327064a 0x216c28b85790a32 0xecc0858011088e) (w 0x662fa85f30b42 0xf607780b5148d 0x238a01fc2071099 0x17e1a48949016a)) (q (w 0x17c1b4836b188d 0x23244fc8c17037e 0x2fca02fc5f3056e 0xadc02f838f0d76) (w 0x17e00c839f0be6 0x104c15a82a916d1 0x31aa03dc1cd0602 0xe4c1c78b6d040e))))) (q (q (q (q (w 0x17c12684f300f6 0xa7a02fc0190bea 0x235c58e828504fe 0x1ee1cf801909c6) (w 0xa1413f82ad053d 0x10fc1f688b6811b 0x66c0678cbb1862 0xc0c5f78c290602)) (q (w 0x1ec46b808d169e 0x642fa828b073e 0x15bc2a28b4480f7 0x1a84104898b04be) (w 0x13ac59085150856 0x1ff440187ff0dfa 0x10ec1e7871e811b 0x11e423a8189077e))) (q (q (w 0x594046847d195e 0x6fc2fa88d705fa 0x134415c819f0a72 0x1ec1cb839f055a) (w 0x97a046c01900be 0x62413b40cb80b6 0x151458a821b0b1a 0x82412f8b451862)) (q (w 0x2214435887f189e 0xa8c0b2808d0b66 0x14e40df88d705fa 0x67c02f8397055a) (w 0x17cc1cf84d10572 0x2362fa801900f6 0x2fac1048a0318a1 0xbf446b808d10f2)))) (q (q (q (w 0xab40cf8539037e 0x1ec00c84d10572 0xfb44d3408d873e 0x238c58d812f09c6) (w 0x235c5f78c29031e 0xe5c00c84d1011a 0x2dba046c39f00f6 0xab40cf82730486)) (q (w 0x16cc226413f8572 0x134c353863509d2 0x3bc05c80b5150e 0x4fc181818d05b2) (w 0x2340c58211037e 0x13441cb8165073e 0x17cc00c805f00f6 0x204620825e82b7))) (q (q (w 0x4fc0ad8c2911c6 0x2340c58211037e 0xe5c2688165073e 0x17c00c85f300f6) (w 0x2360df853880f7 0x2e7209fc2b91851 0x56e620825f1406 0x13441cf813f11c6)) (q (w 0x1ec46b80190722 0x58e040890480f7 0x12aa03dc07b0c45 0x1542a08565081a) (w 0x238c5b1821700a2 0xab426e827f0be6 0x2c8c05b84f316d2 0x73412683010826)))))))) (q (q (q (q (q (q (q (w 0x5be03d85f50032 0xab40b780eb0bad 0x2c8c05b84f316d2 0x73412683010826) (w 0x1ee03d85f50032 0x642f9815b0095 0xe7c46b807b0726 0x164c22e893c82df)) (q (w 0x110c55482b901d2 0x235c1cf816f0317 0x2c620b7c07b064e 0x10fc5c8418f81d2) (w 0x1c5d18a6f11ae 0x641c981cb04c2 0x17e03d805f02de 0x1374193818b1455))) (q (q (w 0x73412d8b6d0416 0x6402f84db0726 0x5be2fa807b064a 0xc242c68a6d1455) (w 0x17cc0b7804b1746 0x2db410584dd0a72 0x136c1c981cd04b6 0x1ec192801900be)) (q (w 0x5cc0b0416f8bea 0x62c1848941019e 0x28bc4b541c98572 0x12c04180290d8e) (w 0x1ad431a86c50392 0x22242a3852f0d7a 0x5bc44b888f0e76 0x1cc0fb820b09ba)))) (q (q (q (w 0x98412d84d916da 0x17c0e684db0a72 0xe4c00c85f50be6 0x5be03d8325064e) (w 0x12c184858d14d9 0x137449d818b1892 0x136c29c825b0416 0x5bc626805f039a)) (q (w 0xc841c98327064a 0x17cc2fa801900f6 0x12e2d986968033 0x17e64f81830ed9) (w 0x169a03dc5b31029 0xadc50984e3055e 0xadc4e989d682df 0xad407489d48393))) (q (q (w 0x12c09a816e83ab 0x12e46b839f0316 0x19dc41e890d178d 0x21fc399835914ae) (w 0x33642d98885102a 0x6402f804b0032 0x7ae2d988a28097 0x2e0c406404b8096)) (q (w 0x8260bc8bd683df 0x8460d08bf111c5 0x29ba10dc3591009 0x2c5a111c309017e) (w 0xe7c46a80e7087e 0x1084406404b8096 0x9061098c08846b 0x90e15b8c41069d))))) (q (q (q (q (w 0x582134c01900f5 0x108403f85d50c56 0x16cc3bd883d04e2 0x108441e4273819e) (w 0xa7e0e4839e84ef 0x9a6134810b04e6 0x9a20eac1d511ad 0xa7c160801900be)) (q (w 0xd2415a819c84d3 0x9a42c342738696 0xa7e452838a84d3 0x4d4160c1330d49) (w 0x20345b084b2864f 0x173c33c88cc86bb 0x9c426b86a30d4e 0x15d430488cc871f))) (q (q (w 0xece13885cd0ba2 0x12c426389711245 0xf7c66e883c877f 0xfde13883bf0956) (w 0x102641e84210765 0x1ec2d9877b07ee 0x9a4085804b0032 0x826104807a87ef)) (q (w 0x43a1fbc01907ee 0x1db2223c0c5030e 0x10fc440444b984e 0xefc25288d5089b) (w 0x1ec2d9805904e2 0x42c00c826907ee 0x42c2d984090096 0x4a134c01900f6)))) (q (q (q (w 0xefe23e848308ea 0x2d405e8b1711a9 0xfdc204c5b30d2e 0x4bc39f426984d2) (w 0x1ec134817902fe 0x1cfa22ac01907ee 0x5fc22a86830256 0xfdc03d826902f2)) (q (w 0x1fc42042698032 0x9a6134858687ef 0x84c22ac551069d 0x1ccc4b883b088b3) (w 0x12a407384b1098e 0x16cc435843f18a2 0x6403d88d51102 0x85c50544b388b2))) (q (q (w 0x9a4259804a89a3 0xe342e785748097 0x13a61328a028967 0x1a8433c898b0966) (w 0x11d2275c4d70d4e 0x228c00980e7089a 0x9dc275847d0906 0x9a400c807b0b66)) (q (w 0x12e02580570016 0x302134c0e914fd 0x2aa409f818b0212 0x3a444082b90886) (w 0x61c0a7413f91ae 0x16cc09f86968317 0xad41a7413f8096 0x2c5c46b4277842a)))))) (q (q (q (q (q (w 0x1022226c0b5017a 0x1cfa025c13f0096 0x4fe225817f02f2 0x12a2204c1790d05) (w 0x10243c9444b898e 0x12c00c82088813 0x90c1cf404b8b0e 0x754355424391ae)) (q (w 0x26bc19d41d58486 0x108403f89108487 0xfb442289af0f06 0x235c1cf89a707be) (w 0x75444787d304e2 0x7560258019103a 0xe7c275c0e918a1 0x21e40ea86ab11ae))) (q (q (w 0x116622c81d58096 0x266c10381bf001d 0x3a43448ab113ae 0x116435588d7073e) (w 0x7560ea804b10f2 0x16bc09084c70ebd 0x2c745ae89e50f9e 0x12c442284e30842)) (q (w 0x269c25480cf07da 0xe7c3c1843f18a2 0x201c447887911ae 0x2a0a0eac04b03aa) (w 0x63c46b44598572 0x75602581d50d56 0x243465b4517826a 0xce44e2866701ce)))) (q (q (q (w 0x10a415184b10986 0xe7c21f8b1b0b52 0x1d7c1ab887909c6 0x10a600c881d100e) (w 0x150c27285e90bed 0x145c46b812f0852 0x64025805900ae 0x1aaa214c1d50236)) (q (w 0x7540258429089a 0x10a60bc878283ab 0x64025881d03aa 0x8540cf834e8097) (w 0xd640d141d584ee 0x236144808c84ef 0x6ac0cf89b70b4d 0x96a28bc1a1033a))) (q (q (w 0x9ca28cc289037e 0x2b5c17842739582 0x5be0b7821085e3 0xe7c254843f11ad) (w 0x11142738c6e8a63 0x5be15b816f0692 0x16cc40a82771109 0x14c4258816f19b2)) (q (w 0x12a0b7c39f0032 0x165a0b7c16f0be2 0x30c2298c0bb017a 0x134c353863502ba) (w 0x271406780e703d6 0x12942d484b10986 0x25fc0cf8059025e 0x235c21f8b1b13de))))) (q (q (q (q (w 0xe7c27185310236 0x116c48c41eb82de 0x10fc25284cd074a 0x15042aa855711ae) (w 0x145c02c8057025e 0xe7c0f5804b02de 0x64104816f089a 0x7ae5f88c1682df)) (q (w 0xfa104c1710e51 0xfe130826303d2 0x1652226c2650a71 0x11c42574551855a) (w 0x15561f484a488e3 0x27322abc4411271 0xfb425245558aaa 0x11441fc4561939a))) (q (q (w 0x36606c819887f3 0x6660fb8c1b0bb9 0xea61d4843d1399 0x15960cd81a717a9) (w 0x1fa22b7cb311161 0xc443ec45798b6e 0xa401284788623 0x20340c287028b0f)) (q (w 0x160c1294595906e 0x15e62bc88888b07 0x166e63280d51141 0x168621189150f0d) (w 0x20f203dc07b1039 0x2dc36b45a996aa 0x5cc06a8c528b9f 0x17562c683088ba7)))) (q (q (q (w 0x1fc22eec01912ad 0xedc46945e98b82 0x204462b87508c13 0xa3c130413f827e) (w 0x31407081108c1f 0x19a62e087e08c47 0xaf615e88ff174d 0x1b7a34bc8d11031)) (q (w 0x28f2350c2b1040e 0x15b455b46a38846 0xd2c35083488d77 0x1a860e78aec8693) (w 0x1b5e0e880eb13ad 0x2a3c02b81290339 0x19a442e46d99826 0x1b8e1dd88e88cd3))) (q (q (w 0x211c41f8bcb0a5d 0xeec0e785108a5f 0x4a40ce83468de3 0x15b62b686bb11d6) (w 0x1aee09681290f31 0x1a8a379c0e50935 0x84c0ce46a382ee 0x9941a88b728dfb)) (q (w 0x5d43c347038712 0x1c1e10b8c488e0b 0x2182381c7030719 0x2192384c75b02fe) (w 0xb2c3f044298852 0x2a3c02b8c128597 0x1c361ba8c5a8e17 0x1c6e2db85bd1125))))))) (q (q (q (q (q (q (w 0x1c6c3f685b10fdd 0x2d3c074819c8e3b 0x9ec3c1471f8612 0xc2c151899c84f7) (w 0x1c8e0e68b230612 0xbf40cf802504c5 0x7a445c4727856a 0x1cbe12f810a8e57)) (q (w 0x3663ef80d90ed1 0x582399c02f1829 0xbd44bb473580f2 0x9c41768271119a) (w 0xbbc4ce474f80fe 0xbd41c642f385e6 0x14d420b42f592ee 0x1d5603181508a6b))) (q (q (w 0x1d66245848f0d09 0x42a3bec3ad082d 0xe2418582650826 0x13723c7c38b18c6) (w 0x2ff40f48451090e 0x7345918309139e 0x1e8e29a81608f3f 0x210a3d3c62b12be)) (q (w 0x9c440d47c380fe 0x218c38d87ed0022 0x6c05580dc8fa7 0x1f7e0b0825302be) (w 0xf823fbc4211085 0x10643ef87a707e6 0x257c1d6884300fe 0x19bc23c862b1166)))) (q (q (q (w 0x174439c838d01ce 0x20bc43988930922 0x5e42a7885508fa 0x1c6c3f680111036) (w 0x105a008c8630f02 0x6440d43e180fe 0x1a6a1f9c71b0fda 0xffc21847df81d2)) (q (w 0x1f7e07587de8ffb 0x152a3ffc0d10c09 0xc744bb454b83d2 0x39c3c0805f0e72) (w 0xe0c4318b23019e 0x1cc44985d707e6 0x73412d826512da 0x200638d87ed073e))) (q (q (w 0x39c3c0805f12ed 0x218c38d87ed019e 0x2a3240dc3f30706 0xe3452986770b9a) (w 0x223438881850856 0xb4c45c82830502 0xc2c40d830903d2 0x96c03982651002)) (q (w 0x175c1f9886312da 0x1fb41cf81cd1126 0x8dc39541858e36 0x55c26488948857) (w 0x1ef44b9835902af 0x137419b80b10176 0x8ec11c880514de 0xfcc43a82070416))))) (q (q (q (q (w 0xc24151818503ee 0x1c6c3f6839f039a 0x10842bf888c866f 0x14dc26b88430836) (w 0x7c439c84dd0922 0xcdc45c832908a2 0x19bc33b8661121a 0xb4c215889310c6)) (q (w 0xe7c0e683070612 0xcde0c2871b0fda 0x17c444684211585 0x88c53b8843112a) (w 0x21d4194879f100a 0x1cc2eb838310c6 0xc24169842b04c2 0xc1c1858337030a))) (q (q (w 0x1c6c3f6839f039a 0x1ef40ab442b87e6 0x137453b80b10176 0x8ec4028a6f12e6) (w 0x10ac45c82070416 0x21d419b838906a2 0xb4c185818507e6 0xe7c0e683070612)) (q (w 0x1e02058c71b0fda 0x218c058815782f2 0xa3c38840b187e6 0x25dc26d884300f2) (w 0x152c26e8265063a 0x14e43c0873900be 0x1f7c0738213042e 0x7340c280b1019e)))) (q (q (q (w 0x1fb41cf85d71126 0xfcc1c188630e36 0x61617581608163 0x1e0405887c30fa1) (w 0x1400580ee8477 0xfcc0ab886281df 0xcde2a7885485d7 0x123c18bc48b062d)) (q (w 0x135c26a83f50922 0x124418b43f5882a 0x3d41678ae0862f 0x171418e8a571036) (w 0x2c43e883f30f62 0xc5c337862f0c3e 0x1a741fa841f083a 0x58431886910c56))) (q (q (w 0xbac11d8781019e 0x39c39c84fb1086 0x218c19b84670fda 0x10ae439882f0e36) (w 0x113c07a831d1125 0xc5c269842b0d02 0x210c1fa841f083a 0x218c417887309f6)) (q (w 0x39c39c846707e6 0x187c38d87ed066e 0x1a7431886910c5e 0x33c11d81610c56) (w 0x8ee1cf878105d6 0x11400d81d90451 0x57c12982510156 0xb2431a865902c2)))))) (q (q (q (q (q (w 0xe341c587c30453 0xfcc3d8882f10e6 0x1a9c33c80b10fa2 0xc2175c86309ae) (w 0xe2416780f90786 0x2b6430d80dd0626 0x11c2fc80030c22 0x57c0558731003a)) (q (w 0x1fc3e283e1082a 0xbac137826b1086 0x19e431a862112be 0x21cc26b86a70d3a) (w 0x218c38d87b1105e 0xe05887d107e6 0xd84018c5f11129 0x258420c40f987e6))) (q (q (w 0x6f4648850109a6 0x47c023825506ce 0x1fc09e8603008a 0x18d43e280ab0cb2) (w 0x2012023c6430c0e 0x9540fb83350696 0x2b8456c80470036 0x21cc1c4835101f2)) (q (w 0x1fc38d87b1105e 0x9ac4318003083e 0x196408d83f304ce 0x2c43e886350f8a) (w 0x32440d140479086 0x20bc439803101f3 0x1aca08fc3f310c6 0x197c08f831f01a6)))) (q (q (q (w 0x21cc57086070c6e 0x1c6c3f687b1105e 0x1f44133826b0476 0xe1418580ab0162) (w 0xc54449411f87e6 0x18d43e28047023e 0x1f4403f83f30cb2 0xc421841f0162)) (q (w 0xbc4018404790c6 0x11c35384d31126 0xfcc3d8882f10e6 0x210c20f80b10fa2) (w 0x146a023c8630006 0x181c35883150b46 0x17c444a8c91190a 0x21cc1cf889309f6))) (q (q (w 0x159c43187b1105e 0x2c43e8826704d6 0x243408fc4d307e6 0x11c33986770dba) (w 0x218c0018843083e 0x1b7434e811e808f 0x11c0af862f0c56 0x107c05887d100fe)) (q (w 0x11e43180031086 0x2ac00d80450c09 0x1f140af825304a2 0x11603f862b1166) (w 0x21cc3d7831b1125 0xfcc1c6838b0f62 0x21cc2f888951922 0xc208fc863105e))))) (q (q (q (q (w 0x47c33780451922 0x1f443d8882f10e6 0xc421841f0162 0xe32001c04710c6) (w 0x248c35386790452 0x1fc023800309a6 0x1ec441788731086 0x2c43e883f310c6)) (q (w 0x122400840038f02 0x1f444318893091a 0x157c4cc40118162 0x11611d847510ea) (w 0x181c616821b01f1 0x21d445c82c50646 0x1fb43d8882f10e6 0x8ec1f988630e36))) (q (q (w 0xdcc53086ee808f 0x834032824906a2 0xc241118c710d36 0x1fb4022857f0a0a) (w 0x1f4413787110e36 0x11d42e485d107e6 0x224c23c83b50f96 0x2c4431801104ca)) (q (w 0x21541cf847d0476 0x1be2022c0030a9e 0x1960e385210652 0x99c13580470061) (w 0x124439c8065091a 0x9bc38888631126 0x9941f980b10fa2 0x1fb41cf80030022)))) (q (q (q (w 0x11401840118e36 0x8a434a40118022 0x19bc1f0838d0716 0x21cc23c87a7075a) (w 0x8ec1f987b1105e 0x1fc2a7885508fa 0xc63c080b10fa2 0x11f411d843908e9)) (q (w 0x1c441dc854f10aa 0x210c20d803104de 0xfcc05887d10006 0xe3a001c8750022) (w 0x77c08640118766 0x224c3fb838e808b 0xc44683f310c6 0xc2023c0b10fa2))) (q (q (w 0x22343e988630842 0x11c05887d10006 0x8a41c540039086 0x572018c679071a) (w 0x11e06880f50152 0x2a633c86591265 0x218c1f981570005 0x54444e81188007)) (q (w 0x44444e80a28163 0x43604a815881f3 0x41e0a881070145 0x258a08fc07f0f55) (w 0x1244269413d8842 0xad405a834e82af 0x8a6099845e8437 0x144211dc055147d))))))))) (q (q (q (q (q (q (q (q (w 0x245f342eb839a 0x2e1c53e42f1801a 0x8cc115833a862f 0x8ce3db83108457) (w 0x1eaa188c0b50f25 0x129458483df0236 0x17c0b88810866f 0xe160b8859a86cf)) (q (w 0x14221c7c27114a5 0x1b6a1d9ca2d0792 0x66429743c38416 0x211c5e586bd0dda) (w 0x1b421680a28333 0x21442e187e887e7 0x10561b6834a87eb 0xbb603f82ed05e9))) (q (q (w 0x81c1b5827f16e5 0x233403f8ad085eb 0x1df4287441984e2 0x98c0f680730857) (w 0xafa216c1c31606 0x120434242bf817e 0xb3c4d0444f88fe 0x3d40ee8015045a)) (q (w 0x58407b838d008e 0x12945dd84a8802b 0x3de0b586e0808f 0x2c140eec1350d49) (w 0xb02116c1cb04e6 0x72c139822d0426 0xdc41ba8bdc845b 0xc0a116c1bf045a)))) (q (q (q (w 0x21c45fe8bdd05b6 0x1cc4dc4273837e 0x27d4337862b02be 0x1dfc0b583030616) (w 0x8b4448811b0682 0xdcc3ad836b1032 0x2764454422d84e6 0x7341398239045a)) (q (w 0x73454788a8845b 0x8b60e58327045a 0x96c5c4823f17b9 0x275c343427385b6) (w 0xca45ee422d845a 0x541c442c18646 0xb3e0f48538802b 0x5841a0c351113d))) (q (q (w 0x2e8c039871f007a 0x33c438803f1712 0x7a43bf81710616 0xb3c19288190e6e) (w 0x2f7411682fb05f2 0x204150403d8582 0x6bc109853904c6 0x2e1c38f8ca8807f)) (q (w 0xbec01e8321007e 0xe2201ec22d05f2 0x9cc1a3403f9142 0xbec17c803d040e) (w 0x5c6180803d845a 0xd3c0b881cb03b9 0x1a1a0b8c22d0436 0x241a0b8c171056e))))) (q (q (q (q (w 0x14439341dd82ea 0x2182139c2fd04c6 0x138c4f742c182f2 0x8544fc81cd157a) (w 0xf434382cf8426 0x1a9201ec171045a 0x241a0b8c0e901d6 0x9c4127422d86a2)) (q (w 0xbe61448b02849f 0x2e5a180c3ff14d5 0xc8600581330dee 0x2eda192c0b51535) (w 0x784463445f830e 0xf7212fc21504be 0x4a40a744818a46 0x25e04b810c8253))) (q (q (w 0x43619182a90605 0x122613282710c51 0x122e25589ab095d 0x96c246c2830dbd) (w 0x1dd2247c2a90a32 0x17e02f872d06ce 0x31521b3c213091d 0x2182264c7c512ca)) (q (w 0x1ff2280c6c717c2 0x47c08543d387a6 0x14162128416823f 0x14260f1899b1099) (w 0x1b6228dc0bb0339 0xf945fd874d06e6 0x64406830b0652 0xc2421f89c286e7)))) (q (q (q (w 0x148641a82b701d6 0xec4258843f1779 0xf943a686d906a2 0x644068491063a) (w 0xdcc2838b3e8763 0x2fbc07385a70612 0x5bc1d887291626 0x211c42288350a42)) (q (w 0xdce2f882b7106e 0xbe017802d13ad 0x20da1d8c027199d 0x148e1b985210096) (w 0xb6c60083750bed 0x138437b87990e16 0x78c41d86cd18de 0x6417d82b7126e))) (q (q (w 0x19e426c81988a6f 0x9144ad838717e2 0x1c2c10683510bce 0xc2c00c880d056e) (w 0x24dc19041998b32 0xe1e2908799056e 0x83c62d824512b5 0xb7c6008199070e)) (q (w 0x24dc08582710a6e 0xadc17d81e30a46 0xdcc420883b0a42 0xc920ccc019101a) (w 0xd3a122c21b0472 0xe1e10682fb946e 0xc0c29082450f32 0x27f2122c2b70332)))))) (q (q (q (q (q (w 0x91462582e30d86 0xadc0cc83030a42 0x1adc2974245838e 0xbea171c841049e) (w 0x312c1b882e303ee 0x138455e870b070e 0xadc3668c6f09b2 0x71c0dd8019101a)) (q (w 0xdcc12281cd0216 0xadc0cc83030a42 0xe2c274810a848b 0x574315866f18c6) (w 0x1aec3a6877102d6 0xadc10d834f0236 0x5ae0678019101a 0xb8e0b289970b29))) (q (q (w 0x1e6446182090ee1 0x2874138829f05c6 0x7dc167810b0042 0x2104290835102d6) (w 0xc0c0dd8019101a 0xdcc12282b70332 0x252419287988043 0x66418180210413)) (q (w 0x20d2010c521056e 0x3ba0ccc79901d2 0x312c19481991882 0xd4416d816b0472) (w 0x844eb89f90412 0x14841b982b71082 0x14245fd89468043 0x78c15b89d90472)))) (q (q (q (w 0xc940ce416b85b6 0x5ac54741999826 0x5ae15b83030612 0x27c04e80330321) (w 0x82627b823c8323 0x2c6c21f8c1109c5 0x8f6225813e8473 0x91614b832d072d)) (q (w 0xa7e40f817910cd 0x2d6a171c00b06dd 0x63412242fb841e 0xc96003818e848b) (w 0x662032c29b00c9 0xe8c30441998e16 0x8a600582288537 0x9ca1b7c1770b41))) (q (q (w 0x23e45794273868a 0xa6a105c20b0ab2 0x2c0ad429b874e 0x9bc453815e82b7) (w 0xcac004434580ee 0x1fc0854373865a 0xdd41b88bfa870f 0x31dc09089f286e3)) (q (w 0x13a62a38a4a874f 0x55e3ba81570f05 0x2c0a27bcbe902a5 0x165a284caf503da) (w 0x286a290c4430576 0x2c042452383c2 0x17a4442452f800e 0x152e18e872c8a6f))))) (q (q (q (q (w 0x223a214c4291039 0xc3e3f58819061e 0x188a2a7c0e1088d 0x7a44fc4559892a) (w 0x1dfa0dfc1bf090e 0x38406043f787ee 0x1d1c1b288088183 0xa24246448792de)) (q (w 0x72c52a8260891b 0x34105842e8abf 0x157c0cf8539011a 0xab415c85f7091a) (w 0x162c4bf85930b1e 0x150a105c5f10032 0x27da104c53d0412 0x27e04f809d030e))) (q (q (w 0x165a11ac2351031 0x12a458780b50342 0x10fc51383ed08ea 0x107c648442f8b8e) (w 0x15fa2afc4d309ae 0x12a425885e10a8a 0x1e0a2cac43f044a 0x2fbc2cdc719063a)) (q (w 0xf1411745a18616 0x1c2c10f8c12845f 0x72660b81c8843f 0xf16140828716dd) (w 0x25122d1cc330489 0x2d9449743298652 0xd419484470a9e 0x2e842d1813f0016)))) (q (q (q (w 0x15b43c04329878a 0x5ec3c181c10b62 0x70619483c50eea 0x1dd402f836d02f5) (w 0x7060d781c0878b 0x641cb8247065d 0x1a844c0868300be 0xf140e081651862)) (q (w 0x704145805e8383 0x7040bd87748383 0xe5c1958b7482f7 0xda41b58b6e8383) (w 0x70614585a30382 0xca60bd81af0651 0x5940bd81c1027d 0x4a6062812882f7))) (q (q (w 0x1e0c09883491959 0xca40bd8b8f0ef2 0x45c16e811082f7 0x1d341ab880c8383) (w 0x237450b88d685bb 0xcbe01783bc8653 0x71c4fc81f10a1d 0xdae13885728693)) (q (w 0xe2426a822f09a5 0x189c337869d0716 0xf161ab862d0c56 0x111e15c80b5126d) (w 0x2f522b6c4e10a61 0x79c5ea445188a2 0x744288802d170a 0x13844d886ab11ba))))))) (q (q (q (q (q (q (w 0x79e46b85d70ada 0x7dc62a86630679 0x2ea45ad83df0216 0x154415186df0412) (w 0x1a641d5843d0f2a 0x20d44a081e70652 0x14441d6802f10f6 0x15b435581d10f7a)) (q (w 0x235c46e84e11362 0x79e08d89690bae 0xca61ab890101ed 0xcea19ec1ff014d) (w 0x10fc52a4551948a 0xda61b48b7a8b47 0x14f629e89d10a85 0x150e5788bc50755))) (q (q (w 0xc22e4c0791019 0x2ff22f4c26f00ee 0x13d4183830903e2 0xb06160877e89eb) (w 0x2b2a2fcc00716d5 0x10340aa46058646 0x2a1a037c06f0492 0x6bc4e44249887e)) (q (w 0x32f44d3875c881b 0x25b402880550b62 0x143af896702de 0x269c65e46098ea2) (w 0x259c0b7824d09ba 0x1d7c02b805b042e 0x18243a88567000a 0x17ac02c834a842f)))) (q (q (q (w 0x42304c95b1592 0x1d441c1875f027e 0x1d4421082170216 0x18461c1813e842f) (w 0x85c3a4801912cd 0x1c2c24342178e9a 0x1642e3461b86a2 0x186c0d184b10492)) (q (w 0x259c65e875d0c22 0x1d843a8875f0b62 0x1d6c2fa87490be2 0xd2c2434217842e) (w 0x15f4285424986a2 0x18460e78b3904c2 0x163c25485e51469 0x1796298844513ca))) (q (q (w 0x10fc30dccd3144d 0x1aa42f889170026 0x2d02311c2170bca 0x16cc3af46298056) (w 0x2ce40e783528cc7 0x744228830686a7 0x142c0f88bd488a3 0x18a422889668ce7)) (q (w 0x1aa431186630eae 0x1492311c2170bca 0x11ea0f9c3db03e6 0x17521edc443118a) (w 0x1d5c6248a6d03a2 0x85c3af85b3197a 0x312465e45d58c46 0x32f2311c623042e))))) (q (q (q (q (w 0x1aa40b7862307b6 0x85c3a8875f0baa 0x243c5e3421792ce 0x85c1bf45d5919a) (w 0x34c18f42178ebe 0x65c301865f0b62 0x2b416381a50c6e 0x65c60189f0832f)) (q (w 0x1f6c3c487e30406 0x1f7213ac27504f2 0x199c305831f8f0e 0x9d61ac82750676) (w 0x186415385bb01b9 0x180c2fe83190cba 0x1d405682c7032e 0x18ac330815f0672))) (q (q (w 0x2b6c337820303fa 0x1f8c1ac82750716 0xc7a03ac7db0f12 0xe22056c66f0c56) (w 0x1d61ac80ad00ea 0x972056c5810e39 0x15543c581cf14aa 0x172c2ef84b1087e)) (q (w 0x2943f788dd11be 0x196c0568003054e 0xb1c13282790c02 0x29ec1c481f703fa) (w 0x1b9c337833b0672 0x574316862b1236 0x149c3f1878900ea 0x1d61ac83450216)))) (q (q (q (w 0x1d402082f302b9 0x134c4ab404186b2 0x46c48684a90962 0xba453d80410cee) (w 0x320203ac17508fa 0x1c4c40e80750be2 0x1e0c174828f051a 0x255203ac2650b6e)) (q (w 0x17c4640833d0bea 0x42c444826505d2 0x16dc2de800309c2 0x29421f8074814b) (w 0x138444485c30026 0x1d62db85bd0006 0x27b425483b50f8d 0x4843af843f1162))) (q (q (w 0x20740ba80410236 0x4c147828d0e26 0x222443c87830b86 0x16dc2de800309c2) (w 0xba42f88c8100ea 0xe8c1d2856e8083 0xc2e180131462 0x246c5fa88790b7a)) (q (w 0x1e0c03b88e50ca2 0x171c19985b71112 0x19444dd853307be 0xa74389807711ca) (w 0x42c4d7833d12aa 0x1d42f88c810082 0x4c26c84e11112 0x16f400182e90b86)))))) (q (q (q (q (q (w 0x9942db87830666 0x7dc61189ae8083 0xa64149845680eb 0x320403a80a712aa) (w 0xba42e180130be2 0x16dc19985bd0006 0x1d6085804104ca 0x1d4144828308ad)) (q (w 0xc2e180130082 0x12a2020c5b70b7a 0x4c21f8b1f0a62 0x16f400182e90b86) (w 0x28242bf40758666 0xea44e68503117e 0x138405a89df08f6 0x1de21f84a50952))) (q (q (w 0xf3407283a90935 0x2ba44e1850f08f6 0x155403b86ab0776 0x21e42e18013087e) (w 0x16f400184e10b6e 0x165203ac04100ea 0x183437385930f4a 0xc14353869f0b32)) (q (w 0x255c640835909a6 0x11f42fa85f1103a 0x1d421f84b10082 0xba42e180130b6e) (w 0x3232020c5bd0006 0x255c40e8121078a 0xed451885f512ce 0x1044ef88b1019e)))) (q (q (q (w 0x1ed441888770f06 0x16dc43c80750962 0xc17485c30026 0x4843e740418b7a) (w 0x28c44ab80cf12ce 0x10420d83d7138e 0x1d421f84b10f06 0x170c00985b710f2)) (q (w 0x1062de800305d2 0x16dc02085f50851 0x237a020c2e911be 0x964215407585d2) (w 0x1a345a5407780e6 0x29e2638c06814b 0x28ea083c187020d 0x12bc25483df0962))) (q (q (w 0x1a7425c84a4832f 0x57c3d4862b07be 0x231a0fec1970236 0x24da101c02b004a) (w 0x1ffc3ac425985a6 0x72c0e6816e84bb 0xd1c11f8c3e84eb 0x9e60e6825b1856)) (q (w 0x1da146c0510621 0x29d203bcb4b0a26 0x7c45e942938e3e 0x64209825b173e) (w 0x2f0423b4299839a 0x37c4e7429d8a06 0x37e00c82210352 0x1412110c01912a5))))) (q (q (q (q (w 0x89407740a5814a 0x14e4141800d0646 0x941468813010a 0x82c30b42a78032) (w 0xb4c24682990b1a 0x204c0f882a7126e 0x20743df81cd0442 0x269c07741f18032)) (q (w 0x341568323126e 0x14e402a80510506 0x25ac0148085011a 0x734110881303e2) (w 0x1232046c0190f7e 0x7c66158413055a 0x8843df8813011a 0xa7453a408d8032))) (q (q (w 0xa449b896b0b1a 0x14e43c98ba3173e 0x6411087bf039a 0x203c47387308417) (w 0x1b3c1d686351162 0x144c5e08b4b014a 0xa6637f88190eda 0x20742e686cb1021)) (q (w 0x294282895f0d3a 0x99414c896b075a 0x20643df82210eda 0x6437f880d011a) (w 0x82e046852f0416 0x14143658469101d 0x18ac348869d134e 0x204447387350c62)))) (q (q (q (w 0x238c067828d00aa 0x20641058b23179a 0x20343b6852f011a 0x6437f82210f7e) (w 0x16d44d3880e811b 0x2c3c02b805b103a 0x7a44b58c2b0e66 0x884150852303da)) (q (w 0x234130896d046e 0x82e00c87bf039a 0x1a9c31a81610ed9 0x108c248818109ae) (w 0x1bfc40688110032 0x7c41918725103a 0xab449b80cf1026 0x8dc105828916f2))) (q (q (w 0x734046826112da 0x23600c87bf0442 0x1bfc00c85c90ed9 0x25b2046c019011a) (w 0x24dc62480811882 0xab461581cd0ce6 0xa041438b790442 0x23400c87bf051e)) (q (w 0x60600c881d0c2e 0x1a843c982b90525 0x2340c0825b0a72 0x643df81cd0442) (w 0x6061858412811b 0x82e03c85350e69 0x1cb2110cb810005 0x2c6c00141838306)))))))) (q (q (q (q (q (q (w 0xa362a1842e8513 0x6439085b70e75 0x1bea0c1c1830e4a 0x15ac38942939806) (w 0xa7623e8a008533 0x1e0c389817710c9 0xa9e2cb80028543 0xbce4ec896d073d)) (q (w 0xadc5a7818f0d55 0x63e46f839f11ae 0xc4622383b10d55 0x223c280817514a5) (w 0xc2c24787130a26 0x2d3c041850f0f06 0x9a43558029179a 0x96c13283110bae))) (q (q (w 0x21e44b681cd011a 0xc4609a818f0496 0x15f40f68bbf0b0d 0x280c0e786e304c6) (w 0x11743e4431f8d56 0x2c1423a85930bce 0xc7c22180b50176 0x63c188871d11ba)) (q (w 0x9423d4311826a 0x1bc41dd82630b1a 0x2ac41a786ab039e 0x63c188871d11ba) (w 0x2ff411f8aee863f 0x3ac5a784dd0a46 0x96c13486ab0de2 0xc7c4ec81cd0bae)))) (q (q (q (w 0x63e1888879031e 0x2c8c5f5823f0c81 0x1a4403b42698a46 0x33c0b086311316) (w 0xaa4447842504d2 0x734002887906ce 0x1c4c0ba826500e6 0x92c04687830102)) (q (w 0xbcc0e6825b069e 0x1de0c78311108a 0xe4438981dd1039 0x96c039808104ca) (w 0x56a0eec35104c6 0x1c0a134cbeb047e 0xbbc0ba842d0996 0x77440e8713084a))) (q (q (w 0x70c1428287111e 0xd2c1348b0305f2 0x1c7446e894315c6 0xc4442280770fde) (w 0x115446f4077831e 0x85403bc31100ee 0x110422285d682eb 0x5d40058133172e)) (q (w 0x20c04086aa831f 0x10fc11d80848387 0x95c5cf41dd8b46 0x1dc1cf8213033a) (w 0x70c0ee817509ba 0x70e2eb8175831e 0x236c10983b10339 0x5d442b81c300ee))))) (q (q (q (q (w 0x2ac40014077831e 0x63e2f387c882eb 0x70e21189150e69 0x1e0a0eec16d09d1) (w 0x10fc001423b8946 0x9a6156800284af 0xa154c2b10005 0x163c00142ad8b22)) (q (w 0xbce2c980028563 0x16b2188c4e10005 0x23ac001431f8b02 0xd9e2c084dc867b) (w 0xa1bfc58b0005 0x10ec00144258b1a 0x10b621e80028857 0xb0a217c4450005))) (q (q (w 0xadc00142c38b02 0xaee15d8002856f 0x254a15cc2b90005 0x269c001443b8b02) (w 0x10fe2c084e4887b 0xa221c9e50005 0x275c0014445946a 0x115e532800288ab)) (q (w 0xa234ca5d0005 0x1d940014477915e 0x12963ca80028947 0x27aa25cc8b10005) (w 0x2aa400144cb8b02 0x1386549800289bb 0xa272caab0005 0x29e4001450395d6)))) (q (q (q (w 0x14d658f80028a0b 0x29ba2b5cb1d0005 0x1604595458b8b02 0x2262c080888b1b) (w 0xa2c7cb010005 0x2fc4001459196fa 0x16562d380028b27 0xa2cbcae90005)) (q (w 0x305c00145a796ba 0x172636680028b5b 0xa2e5cc130005 0x310400145cd93f2) (w 0x185e46480028c03 0xa157c2af0005 0xf5c0014225844a 0x1866628800287af))) (q (q (w 0xa311ca670005 0xb8c00142f785ee 0xf361e6800285c7 0xa31bcac90005) (w 0x16042eb46418ca6 0xe7e2c0839e8baf 0xa2f1c5810bc5 0x1604111445988b2)) (q (w 0x145e28b80028447 0xa0f5c1eb0005 0x56c00142118422 0x13ae275800282b7) (w 0xa1fcc58107f1 0x1b5c00145318a62 0xea61d480028ca7 0xa2e3c5c70005)))))) (q (q (q (q (q (w 0x1c34001465b8e16 0x15be2b780028cbb 0xfaa32fc9d90005 0x160418b43eb8b02) (w 0xb3e1678002862f 0xa331cb850005 0x840014673951e 0x5ae0b580028043)) (q (w 0x1f320ccc1990005 0x8e400146838b02 0xec61d880028473 0xa017c02f0005) (w 0x87c00143498692 0x14862908002843f 0xa0e4c1c90005 0x6fc001432f865e))) (q (q (w 0x18263048002837f 0xa1b4c3690005 0xf6c001456d8ada 0x150e2a1800287b7) (w 0xa2fcc5810bf1 0x277c00144f189e2 0x111e22380028d0b 0xa15fc581057d)) (q (w 0x179400145818c36 0x168e2d180028bcb 0xa0f8c1f10005 0x1a5c4014003851a) (w 0xdc42f382ac851b 0x186e12b8b968bcf 0x1a1e14382810019 0x27fa1ecc3a307b1)))) (q (q (q (w 0x10c2242c7d5090a 0x171c1eb83ff0be2 0x1a3657d87208863 0x1d143b4816d0fc1) (w 0x1a6e57f86fa8d2f 0x1f9408c849511b9 0xb2c3ec46a982ca 0x31c35bcae50d67)) (q (w 0x28403686a90d77 0x1aa634b81650136 0x5940a383970d65 0x5145fb46c38d2e) (w 0xb2c22987d9072e 0x1b0c08c83d10756 0x1a5c20581650fca 0xddc5724095812a))) (q (q (w 0x227404b86b3028b 0x1a5c0b287e50232 0x1aa404a80990d76 0x171a04bc69702ca) (w 0x45c1e98499015a 0x2bf4013802503ea 0xb2c3ec83970d2e 0x307c3c5402782ca)) (q (w 0xe5c0a58143004e 0x3141dc82cb0fb2 0x1a5c04b80910192 0x1e2a013c7e502ca) (w 0x24602880b5004a 0x25401380b1021e 0x25c34b81650fca 0x28c0a2818a804f))))) (q (q (q (w 0x12a204ac69702ca 0x2540478397029a 0x2e405a82cb0fb2 0x9401386970f16) (w 0x23e04b8165021e 0x14407880ad0879 0x94047800b00aa 0x9604b8165021e)) (q (w 0x9c0b286c30145 0x9406386b7004a 0x3e40ac40258d2e 0xcac1968ae515fa) (w 0x40c34b81650fca 0x1acc583806b0212 0x1aca013c0250d2e 0x9434b806b160e))) (q (q (w 0x25611f837c811f 0x2bf404c8091029d 0x594195832d15ca 0x23c35980fd0d2e) (w 0x161c46e4091804a 0x1f645728099012f 0x24404781c10596 0x28aa058c02702ca)) (q (w 0x14403783ab11ee 0x264058878b00a6 0x2b943f78afd0146 0xb2c3ec832d160e) (w 0x4440e080c9018a 0x94013808f0122 0x9634b81650fca 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,71032915325063193576439922),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,36574175444396339576037408),(9,1753174),(10,239478555724302879372056982676053456799775627191435274),(11,2535548817783202240660741470543901),(12,1581239),(15,111527207249060129654824974),(16,102816619053134),(18,6715303973296984735777),(23,896319142465953906),(24,71946493676246668789299004826024402958),(30,1080966727188471920),(31,19647258430245742634549270),(32,16173719607),(34,297137347494716231541116469282),(35,990907379225952402),(37,1080990366688133217),(47,12886147105),(50,8892371075658583056529),(56,111611974123661),(58,1884215),(59,102816082419832),(61,15436611648),(62,14508844018487257410519054),(67,11678122127),(68,6899902034917157068915),(70,127005874454574),(74,9298023808194401697969),(75,118759470784647),(79,515043206896254627164032450700),(82,34155991682703462462791694),(83,139101778436253),(84,1072111387911702669827462397966),(86,1491059),(87,52174511276858908223245567086349860904),(96,64987511238522682488291475),(101,914327493124669579),(108,117659959230487),(111,579412160262289608932135616646),(119,117657945956491),(121,7121285486749087408281),(123,11806208973589243486237),(131,4462667441651053929332178511077516),(133,1425454),(134,842273747780182166),(142,123615100178952994481725446),(143,52591188072104872689000474),(148,56826413324833400894414988),(158,34155733468823776454246414),(159,12886179873),(171,1585317648517021721),(173,968370688653090930),(177,1058442681200550027),(179,10551803339584254976022),(180,10470162465),(181,842273745968218226),(183,1035928528602734689),(184,8855405529915917942896),(186,842266599142613106),(189,842269347316768798),(190,85771571437601),(192,1040432131049119801),(193,10200817688),(194,14508844018487257410486286),(199,16443408573),(200,515041091276016251770177159303),(203,63474287563835883835883534),(204,6936818045460558168178),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,37783396411922745173442592),(210,14905419600110310195234),(211,92918531571846),(212,95117554827398),(213,99515601338502),(217,869297544030822539),(220,194621209362531),(222,10847144912192706764806),(223,8670811988390866919538),(224,7969808679346279465096),(225,29319845682366284872990737),(226,100616656593031),(228,69520134538887693346193522),(233,8523413684433464967302),(234,71031291808897980798419078),(235,20771479611373918284407259527203119136),(238,309519165923789306921090277405),(243,129206978830456),(245,9298176929482018971762),(247,1035945574924869696),(248,72846304054465343981478002),(249,16108036233),(252,277331515939561726010775109666),(254,63472184558449734371762190),(257,1058448728514551943),(258,10994736881380184383498),(260,1058470170803470504),(261,6775032974612055878588697816588305),(264,76169226542244210798542962),(267,1277980),(269,842273747041968275),(270,1053944579064430763),(271,70729097265501268822294642),(272,1058472919313989746),(273,7785363769252576936051),(274,128107534303346),(276,128655411044499),(277,1414190210337841178),(278,57124143269711187126960142),(279,25942769225122153660669548427196984680334556897306),(281,105565331324985),(282,1080969470195408960),(284,8634044598283698094194),(285,83569393999902),(286,1139526167331815457),(288,102816284008587),(289,777497073694638756173210673178),(290,869298093518168209),(291,102816485187731),(292,9297924710858509262909),(294,1080990919330029743),(295,11142342363015744405542),(299,14430134386),(300,8523229028602338467990),(302,136129065463146919049809389030130734678022),(303,1058448728514699406),(308,100617462112370),(313,6899906540717217112215),(314,824254950284402785),(315,37783396411922745173434400),(316,69823841746828046554751146),(317,9297996768450265366560),(324,124259243802738),(326,8855301948774091194429),(329,819734300642762767),(332,79172890517519),(333,118210990121095),(334,65587804742749496837095438),(335,1135012667535400991),(336,9664659489),(339,124258908258418),(340,102816485367922),(341,2535566137458255851763176300560398),(342,134155586650226),(343,8338770595064497520754),(344,134155586912370),(345,131957033410728),(347,102816619585650),(348,100617327632498),(349,102816350888050),(350,4381461043096104420541146531512456),(351,950359589014364275),(352,131948912058401),(353,837769598262722675),(357,100059920646177),(358,114859759342597481028821024),(359,56524071293057989585592434),(360,517249969341432039186687935647780430217282),(364,14362542169),(366,864776895597092923),(368,121508719665298),(369,134150553231474),(373,1040455772025577647),(374,23878683261842879380979743),(376,8412526041763293757582),(377,134154512908402),(378,106115422871725),(379,1058448729051390066),(380,1085494515534741673),(381,1085496717980688557),(384,7564079388915934544008),(386,37783211944482009621430304),(391,1080969475899916345),(392,129208120270962),(395,6936818046562150465651),(399,138554908508275),(400,128655411232915),(402,126458267099283),(403,1080966725309087856),(404,19647221536763092773609498),(407,7896107292887120011378),(411,42041460300844690331590099581383467022),(414,842271545871089778),(415,443220316574990212290379595807),(416,1292637001266692128),(418,19647258389713345988214801),(420,8523287577596651708530),(425,1080990919329964167),(429,12987034802380415344672),(430,3894502447669697258207946639400982),(435,15705333875),(436,869297544567668850),(437,13577312604387119996975),(439,3579082724898160984081),(440,1139535512979595432),(441,8412584594056007590023),(445,76472675437228434505547921),(447,134705409581170),(450,2398346975798534291481),(451,95662813470735),(455,34155991687204313848209440),(463,1884275),(464,14794739153262386675778),(467,18136064199188913963900942),(468,128657626144882),(471,8892389092256384262289),(472,842273745229897842),(473,1044962122311319761),(476,1085492868750647441),(479,945838393240854617),(481,1058442131310518414),(482,390660774542806199975480254115423709274138),(486,128107534688370),(490,307042076882487431396084695084),(491,118211527385202),(492,14564303000),(493,8523364136589078978674),(496,12322785372643577421855),(497,995407130697097386),(498,4612122915974116999197),(501,8634040081488521805939),(505,72845344589573134576918664),(506,128657223237738),(507,131948911910927),(508,8523413677836462268531),(509,72845455256526777952116878),(513,129207784546474),(515,1026935627563204762),(516,7084207325725359611937),(518,1080969475833340048),(519,14362476560),(521,1040432681274704047),(522,869297543829495962),(524,279798327561762288056119066655),(530,124808731189362),(531,106115422896285),(532,12885884961),(533,118211795902578),(534,14295916658),(535,14161174642),(536,1139531666433908850),(537,16107839632),(538,16107069552),(541,12885844032),(542,118211057238130),(543,15436898419),(545,124259109388402),(546,1135031365140103282),(547,8523220017003292156018),(549,139102315061402),(550,96218408640561),(551,123314123386405015691821122),(552,8855477611151603449991),(554,842273746773524594),(555,1139534964968824946),(556,124257096065138),(559,65289410557456870878118033),(564,8892389116448459006066),(568,968384983914987671),(571,1058473471284658290),(576,69823436013043914066174088),(578,240186664709775253519741476889),(579,1135009371148263485),(580,747675611052908593),(581,1135019269840666778),(582,8892357563211104788655),(583,596756014607177867081553363110),(586,1026940026482163865),(593,124259646742642),(594,124259109585010),(598,1058466872805515403),(601,911220587444230069240163860512),(602,123314123386407213708361757),(604,118761685827698),(606,307039356319737415769300418588),(612,23879015370789649801011222),(613,8634067136076064587891),(616,129207784300683),(621,8855477611151603654824),(622,972895729294139506),(623,36269877760486248263516184),(624,69520134538887693346340978),(625,15705358563),(626,111063224967282),(627,16443482301),(628,309519165923789306921090285597),(629,8412683672147090104434),(632,1058448729051324530),(634,8597025012095827361942),(635,5111711971772808855189187672096916),(640,16107307089),(641,124259378307186),(642,120956816351346),(644,1040455770481967273),(651,8892389069714046894194),(652,1085468127255675049),(653,806238351946498182),(654,13282196222757367775272),(656,1017931725836279922),(657,100617193595030),(658,131957033337000),(662,13356005721448725102666),(663,9866182799),(664,124255217016946),(666,8338896697503398379634),(667,138553901629564),(668,96768768655499),(670,581900130225930512271197724686),(671,103916131229862),(673,8671010171516301705330),(677,684613670256779321),(678,9298240006267967332527),(679,64986551913254707258335368),(680,37783211921946417352228890),(681,13429788193594314162220),(682,128657626120331),(683,120960708993171),(684,564565645203929936007949082760),(685,15436030048),(686,279803768576604364068803043350),(687,8276094665860160089353458796740640),(688,120960373588107),(689,1080994218401956011),(690,8855477611149120323718),(692,1288112508703596570),(693,124259243827314),(694,1058472916428152946),(695,69823878770938177635582066),(696,12987485162342346924063),(699,12885614656),(700,15704965226),(701,12322825909438941618190),(704,9298176944876993699954),(705,91282459710525253729247246),(707,118761685377159),(709,6863013045421294633075),(710,58337570698438026057629811),(711,68311208710241123220471862),(712,1135031363327901810),(713,9298176929482153582706),(714,1135031362992357490),(715,118761685311602),(717,83567246254110),(720,7932924208287813410846),(721,118207097659506),(722,8412557571358597644445),(723,134155586953330),(724,15436529742),(725,819740354534367366),(726,842274297670066290),(727,138554908508340),(735,15436791990),(738,14905509706191610757174),(739,120960709116018),(740,1099002566443196530),(741,846779546565165170),(742,842274297670320242),(743,102266997989527),(745,279803768724178321057532600345),(746,279803768576604373966018437152),(747,1753203),(750,1581152),(753,942158),(754,15167807602),(755,9334903784442890092658),(756,8782530966338704681682979587874833),(758,3579064710499651502097),(764,6863013050369096867955),(765,8633913992245169733770),(766,14499438098204019736582),(767,14206428078128464511811598),(768,118208976740466),(769,14942159955973048975366),(770,55315034689386229911437448),(771,15089887040847405711394),(772,76473229100774268458852466),(773,3514655),(774,3547451),(775,1085463728604979342),(776,1085494518957334663),(777,3318029),(778,3318037),(779,842274297670189170),(780,1026938922876452978),(781,1053960520640577650),(782,3318039),(783,3449113),(784,3547417),(785,1139534963089514610),(786,3318043),(787,3416349),(788,127008760848519),(789,3383583),(793,2170465435547780508135207559380998),(794,3547423),(795,1058472919582457970),(796,14647165183078376472610),(797,842268248410013742),(798,14757935753601934344246),(799,3187043),(800,120958829617266),(801,3186983),(803,707150362910441592),(804,3350823),(805,3186987),(806,8670811983992216232071),(807,16108011632),(809,8523364138790316728434),(810,3481903),(812,3547439),(813,846779546564911218),(814,9335110950026084720754),(815,842273747041992818),(816,3383611),(817,1058473471284396146),(820,15436529760),(821,106115422830749),(822,80273610948675),(825,846779546565034098),(828,3547457),(829,129207381745803),(830,11142045110595588571147),(831,3318105),(832,14942313105852063088706),(833,6899902032168378056819),(834,118761685434482),(835,8412526042863006523531),(836,968376736571383955),(837,131956831314032),(838,100065759117345),(840,3481935),(841,942176),(843,100066027552801),(844,132506923581645),(845,100065222246433),(848,1040428282691068039),(849,3579082724901046706193),(850,1080944184179867760),(853,80273610948728),(855,15053002578592818323462),(857,105565330522145),(858,3383659),(860,3481963),(864,9298001271501882441852),(868,139103523545288),(872,3383667),(873,1026942225639629000),(874,129208119345182),(879,1026919683100868776),(880,11806208973589243494429),(881,1044962121572802695),(883,3416445),(884,8633918497494601515146),(887,37783211921949166198521888),(888,1040455773166362759),(889,8006855318471485612167),(894,842269349062525062),(898,10551893430268634284049),(899,71032767692543465094471831),(900,1080949679992610849),(911,64986515114354248252702858),(913,4685689757393953241241532473016346),(919,96768432914478),(922,10551893412126692392977),(928,34156139261156903793066016),(929,1026919682631073959),(935,34155069282441135797829663),(938,66496823744058005491163275),(940,123314123386405014953541657),(947,15772074014),(965,819735405792378934),(967,96722588789153246367678496),(973,100059182391311),(974,117659825176744),(976,80273610948704),(977,6775032974612055878588697816588302),(980,24181431311140196295327758),(981,23879015370781403396653070),(983,123617277192009961460531234),(985,1040449725516660871),(987,100065759207481),(988,1135006073687965820),(990,127008761258150),(994,10551893420373096783894),(996,138554908508349),(999,29319845686869884500394006),(1002,86441406191725022686732313),(1050,1753166),(1062,1026919682631098536),(1085,14362820666),(1091,8855491099955487432747),(1101,12322934001327489499206),(1109,1292568830941724704),(1113,3383599),(1114,8892357563211104788625),(1119,1026940026280878283),(1120,1139536064144818376),(1123,1058448728514674830),(1126,11806425149669892284448),(1127,23878683284360327426474001),(1129,8412683683694915035271),(1130,15436791929),(1131,1884374),(1134,1753270),(1135,1884342),(1136,120959836217483),(1137,828762946549137542),(1139,12886081569),(1140,1044962120431952007),(1142,1950094376806318112),(1144,134702188167317),(1145,6936696433976766767243),(1147,118211527385238),(1150,10551974489564368805902),(1153,37783396411907901430693917),(1155,19647258394216945615552526),(1158,3514721),(1161,1364634672860545038),(1165,3416379),(1166,2580767),(1167,86322065752122),(1168,1134987379708313724),(1170,19647110820272602746191886),(1172,16913186940),(1173,1491022),(1174,15771574302),(1178,138552827887740),(1179,1040432131183337622),(1181,1753184),(1183,712734),(1184,1753118),(1185,450590),(1186,1490974),(1188,103366643826827),(1190,824241204979908742),(1192,1062978718233223343),(1194,12886392896),(1195,1491040),(1198,19647258394225192422604814),(1199,3383631),(1201,29319698112943135964528654),(1203,12215091228),(1205,1044962120432017583),(1206,1040432130981970062),(1211,19647110820264355939139598),(1212,1058452027854921882),(1213,116560246309013),(1214,7563885732483294199948),(1218,1035930179346415643),(1219,131947905556510),(1221,3481969),(1226,128104850071694),(1228,1026938926702100680),(1229,102816753819802),(1231,58337054090517623562469515),(1234,19647258394225192691040270),(1238,83567246254135),(1239,1053944579064004651),(1240,129207784136843),(1241,14362787918),(1242,129207784038539),(1243,1139543212648317098),(1245,3416427),(1248,7084252354570109820987),(1249,118211594215559),(1250,8412710711340798935190),(1254,128657626120396),(1258,8486326530506415587462),(1261,869297544030929050),(1264,139103993176218),(1267,118211594494102),(1268,1292586425544015904),(1270,14094540954),(1273,1292566082363932698),(1274,11806479192865420607517),(1278,134702725243050),(1280,29319698112917294823981070),(1281,792729753094414482),(1282,10551803340134145040406),(1283,139103993348301),(1286,29319698112943136233275424),(1287,29319698112917294823981078),(1288,13577312604388730871887),(1290,10551785325185745502233),(1291,1085494518957400233),(1292,12987052816778052313120),(1296,55616491349509745386070151),(1298,53198971783200660266270860),(1299,118761685926023),(1300,6493974569610130817105),(1301,1753209),(1304,125359158263965),(1308,1508759207657734176),(1311,115462278439051),(1316,9664618512),(1318,8560329705972183711912),(1319,111225787599529900205940815),(1321,34155991687204313848217632),(1322,118211594018951),(1324,20771215915288153484462613428554760226),(1325,1085494518957662409),(1332,8412584596254762442891),(1334,1040449725516931207),(1336,1441253589946597408),(1337,1040450275608289415),(1338,14362869824),(1339,11806479192865622130720),(1341,11806479192865622065184),(1343,842273746773524627),(1346,109411734719749163661615131),(1348,118211594469399),(1352,53199119357155448965939336),(1355,819738705199775883),(1356,132506923409578),(1359,131957033476273),(1360,1026931779137937562),(1361,1288112508703596558),(1362,1288114707726852110),(1366,1080963972637270070),(1367,14564376781),(1369,12987052816778589241376),(1370,34155991763778151360233489),(1372,7859033637662647066764),(1373,869295894763380881),(1375,68613440138143526198296711),(1377,532377691032703401500782886926),(1378,1058448728716075162),(1382,86322065752142),(1383,138548935098401),(1386,11806479192865420779552),(1388,117269494144196338226946082),(1391,11806208973589042167833),(1392,122105197422654854925770786),(1393,102816485294234),(1394,7121262966551994310710),(1403,1585388571379564576),(1406,7121294492848293650486),(1409,1040428282691272873),(1411,869296444452053046),(1413,8523422700980447428758),(1414,19647258443765338347929626),(1415,98416425255046),(1416,118477903405421912725274630),(1418,1035946125889290383),(1419,1035946125889290374),(1425,1040432681274695830),(1427,788210208669253766),(1431,1040450824424702118),(1432,8523422700980582056135),(1433,62870046285209169762017416),(1434,76171182131347188388020378),(1436,127008760782983),(1438,1040450275608436886),(1443,131956832125040),(1444,9664061455),(1446,131956831862896),(1447,968374537145409671),(1449,102265051004955),(1451,1080966175620202523),(1452,12987070831177165439005),(1455,12322934001327489499150),(1456,105557411618831),(1463,98967590600734),(1464,85221816000646),(1467,842269899086971035),(1471,1040455773099180166),(1475,102816753819818),(1477,1139539913509134509),(1478,842269349196808334),(1483,128656954572938),(1484,102265051635847),(1485,12986944725439192760337),(1489,96768768532615),(1490,1085466478122491934),(1493,120959836332171),(1494,129207381500043),(1496,12987016787981905813536),(1497,1053944579802652841),(1498,1085466478122246174),(1500,65289410719586457463455889),(1503,131957033476264),(1505,13355929156955920621615),(1507,12987016787981637378080),(1508,37783211921949165929889821),(1510,101167351849095),(1511,15385147569556775731260),(1514,1080990919329906854),(1517,1035890043547951183),(1518,1080962878159519856),(1521,111234162421339913628229664),(1525,98967590600824),(1526,1053967120931905690),(1533,124806650757288),(1534,8412557571359201657000),(1538,1012654900665982928595003260938),(1539,120959836577949),(1541,129206710657163),(1542,1085463728873414798),(1543,126456723587136),(1550,8634121186418619629703),(1551,120956614992011),(1558,69823878640316744065187990),(1560,1884190),(1562,942110),(1564,1040437628540108969),(1565,1711498158918041660),(1566,127001244287006),(1567,8375664084311025746090),(1569,846779546028318867),(1570,1026919682966642856),(1572,1022435325195247754),(1578,12322780866295170981919),(1584,6442835983),(1587,23878056036510077672480790),(1593,15436529779),(1595,10551803340134145040398),(1597,106115288629401),(1600,16912924796),(1602,122408351372412926619615298),(1603,102258474082319),(1609,12483739706),(1614,1058457524204880006),(1616,16107618416),(1617,126456052252696),(1620,16107880560),(1623,837753100084912186),(1625,1134992876058189917),(1633,1884238),(1644,15436562490),(1646,279803768576604378913216659487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd434b8afd0d65 0x28c434b4027804a 0x1be01280370fca 0x31c0828ae5072d) (w 0xe5a047c69702ca 0x5640358093160e 0xb2c3ec808f00de 0x1a5c0b28025004e)) (q (w 0xa8c17940258d36 0x96012868c804f 0x1be3ec82330029 0x943ec823314ed) (w 0x18ac4af820a811f 0x24e188854c8123 0x28a058c0411925 0x3205cc29500d6))) (q (q (w 0x74a07cc32b065a 0x2cba081c0051662 0x2cc15341118796 0x119417288f1019a) (w 0x15bc2d987e68167 0x150c46f40cd8fca 0x12fc26180cd028b 0x1862066c7ef0fca)) (q (w 0x14d41448531016e 0x1bec45a809c816f 0x1f9421084230fd6 0x62e28688de829b) (w 0x12e4281849b079a 0x4d42c780e50056 0x11ec3f280b70952 0x95c22241d384ae)))) (q (q (q (w 0x18d42b441f58946 0x134c26186a7138a 0x165c23e87e103ea 0x9409a858f0ed2) (w 0x12c43f280b704ae 0x270c016818a83eb 0x95c3f28619044a 0x1e2c30083e28317)) (q (w 0x169c21e84e70316 0x1f9405b82890576 0x62c08d81f48317 0x10140a68a0c8317) (w 0x22fc1d587dd0fc2 0xedc011847d0a06 0xeb42c785a30b2e 0x12a40e983df026a))) (q (q (w 0x15ac05b818b0b8e 0x95c3f280250512 0x62e18889cc829b 0x95c23d83bb11bd) (w 0x270c11088de83a7 0x7d612b81d3005a 0x7d427183d90315 0x5342cb81d301ca)) (q (w 0x17ec3dd418b84ae 0x8e43d580730f36 0x11741d583e70fba 0x1a1417983ad0796) (w 0x2d405d876908f6 0x1640c5878b0c82 0x171c25483df0236 0x62e12b87e5004a))))) (q (q (q (q (w 0xc1419c8599004d 0x1fc401287d706be 0x1eec32684e2804f 0x4f43cd83bb0526) (w 0x1da43ee8025075a 0x1da44e187cf1512 0x9c27281350342 0x1b4c3a2843d0236)) (q (w 0x53412b8a310d92 0x1a9c30684210962 0x1f940c587e1178e 0x74e012847d0fba) (w 0x4d40d089c31839 0x82c54b861a8417 0x4e426680cd0452 0x125c1e6845b029a))) (q (q (w 0x62c0e983a3138a 0x1fa2066c7e504ae 0x10f41ef852d028a 0x1d1426381310fe2) (w 0x1ad40a684d9019a 0x1f743f08bc70d3a 0x62c1d1802508fa 0x1fa2066c1d30fca)) (q (w 0x1fc429688df0622 0x1da209cc7eb09b2 0x4e4263874502ce 0x1ad43538635029a) (w 0x1f743f08bc70d3a 0x125c390802508fa 0x74c1d189c5019e 0x1f5c3f282570316)))) (q (q (q (w 0x1da2066c7eb019a 0xf7c21e811b0f9e 0xe8c4e280cf019a 0x943f5842103a6) (w 0x62c3f084b104ae 0x1d12066c7dd0fca 0x271426284c3004e 0x46c3b4815d019e)) (q (w 0x1a9c306863504ae 0x943f287e109a6 0x9e0c584b108fa 0x131c2fa808f0fe1) (w 0x1da40128a050e8a 0x18644f680cf092a 0x19e412b87d7004e 0x1f8426986a70c6a))) (q (q (w 0x12c423e80250fca 0x1ba013c0cd0316 0x5740b080430bea 0x186424a80cf0e42) (w 0x1e243f184a10802 0x188431a86790fb6 0x1f943f084d30d4e 0x62c258847d004a)) (q (w 0x1eea037c0cd0ed2 0x270c37d879b0c1e 0x6841b7815f0b46 0x10f42728a3f0236) (w 0x334013876900de 0x18d40a682570fba 0x943f084d30d4e 0x9e0c584b108fa)))))) (q (q (q (q (q (w 0x1be0a6831111bd 0x1bb431a8a050ed1 0x33c25880250bbe 0x28c43a2835f0d0a) (w 0x138c1da86c90fe2 0x1f9401384b9029a 0x5c3b4408f8316 0x23c2cc82f30546)) (q (w 0x1f6c3c487e30fae 0x1f84518874504ae 0x138c1da86c90fe2 0x1f9401384b9029a) (w 0x1eea00bc06f0316 0xf7c02a84c904c6 0x1da43c58a3f0c02 0x138c28380170452))) (q (q (w 0x53412b802500de 0x33c25c83ad0b2e 0x5e3ee80270d0a 0x9e4af8583082d) (w 0xe5a037ca711645 0x207a047c019062e 0x1e72066c4871382 0x6c427c85b10b4e)) (q (w 0x13cc43c81b7036a 0x51607585f88273 0x5420a6c4090f41 0x1d520a8c04f00b2) (w 0x90c43d4167830e 0x33424387f28317 0x5940a8813e819b 0x16bc15e82f282a3)))) (q (q (q (w 0x53c23180fb018e 0x6244be41b182aa 0x4e424a806980d2 0x3b407880ff025e) (w 0x158207fc019000a 0xe41d584391462 0x1407680f100d2 0x29a201cc1390032)) (q (w 0xc7c17340698272 0x163425c82c3098e 0xf3c038843d0032 0x54c0a7803b074a) (w 0x13400680630312 0xe4034814f00ce 0x3b40c480f10202 0x4e407f8019000a))) (q (q (w 0x4644cf80f88073 0x1407681890072 0xe609c80ff0032 0x4e41b3810318e5) (w 0x14d42b784e28077 0x10041f684150076 0x2aec043815500ba 0x6413f8067046e)) (q (w 0x13609c8189072e 0x1054225804f0361 0x6412b843d0c02 0x327401d40678312) (w 0xee00c800507d2 0xf72038c1490955 0x554518843308e2 0x3ec033803b00e2))))) (q (q (q (q (w 0xa140f682450192 0x3f41cb80c7001a 0x3c402681390312 0xe406480fd01fe) (w 0xee00c800501da 0x1202026c01911bd 0x10cc034804d076a 0xfa410e805c809b)) (q (w 0x21c02683ab175a 0x13609c836d06f2 0xa1425580550195 0x3ec07f80f1009a) (w 0x6400280ed0192 0xec0a3814b00d2 0x307c04c404d8072 0x52c0a3804d052e))) (q (q (w 0xe407d803b00d2 0x6400280ed0312 0xeaa002c5f5025e 0x4e424a40398272) (w 0x13609c86c88077 0x266202ec13911a5 0x4e400740678272 0x3609c800c801f)) (q (w 0x28c2004c1390011 0x4e420340698272 0x21e09c86de80e3 0x2c2a065c1391181) (w 0x4e45fe40f18272 0x3ee09c89c481f3 0x186207ec1391859 0x4e442640ff8272)))) (q (q (q (w 0x40e09c8aa08203 0x22d208cc13909d5 0x4e42b741498272 0x6c609c83b88297) (w 0xbc20dac139066d 0x4e42d241b78272 0x82e09c8c4483a7 0x123a10ec1390e85)) (q (w 0x4e41b942298272 0x8de09c848c8467 0xa121c1390a85 0x4e40f840038272) (w 0x9fe09c868683e3 0x2da142c1390ab1 0x31c0a740b78272 0xa4e12b80128273))) (q (q (w 0xbca14ac5b71061 0x4ac0a942a389ce 0x118400142bb80d2 0x11a434c85a70072) (w 0x5fc51c40038622 0x20943a5889b0842 0xe6c1cc84b1098e 0x142410e8bd482ff)) (q (w 0x24c10a86231716 0x24e18880b70622 0xaf641185b51061 0x19b43b7857109b9) (w 0x14b4419817f0aaa 0x108400c880b1056 0x257c34e868f1376 0x20c42d9882914da))))))) (q (q (q (q (q (q (w 0xe641cd88251136 0xa543ed839d105a 0x18da0bfc2bd04ae 0x1164336860107da) (w 0x20a4536817f0622 0xa543ed88310b66 0x5fe41082bd04ae 0x1fc161cc0d0f81)) (q (w 0x1441b787010f56 0x5fc1cd83990236 0x64405876f02f2 0xb2e41282950fb6) (w 0x70c38084c90585 0x3fc21e80cf00aa 0xe643b781790596 0x1f6c00c880b0736))) (q (q (w 0x18040bf8825052a 0x12b402341c39042 0x70c2588555175a 0x20c20e1c2570016) (w 0x5fc00188290b66 0x1c040a4809c8587 0x17b401183ff080a 0x20841f782890ad6)) (q (w 0x3ac271847d08f6 0x1f6c2d18a6d0b2e 0x1dbc0e18825052a 0x12a408d85c702fe) (w 0xc92011c2c304ae 0x19b404ec0e907b6 0x70c14a87db0046 0xa5404e87da8047)))) (q (q (q (w 0x3ec2628136813b 0x270c07580ff08aa 0x95c14a87db0cda 0xaf404e80230386) (w 0x8c2d888308047 0x754099819a8047 0x301204ec1cb09a2 0x57a068c02301a2)) (q (w 0x122403741379156 0x1a9c03980cf0cf2 0x2345e38a01141e 0x1be21081cd0496) (w 0xe20a4c17310cd 0x44421c810307ce 0x5fe5398a6d03a2 0x97c5c68ae3036d))) (q (q (w 0x55c38c419b842a 0x70e4f9815c82af 0x2cf20a4c1490f09 0x11ea0eac0390486) (w 0x11d212fc3bb04ae 0x75612181d50856 0x180407f851b0511 0xc4412f81d50806)) (q (w 0x1a542bd84d683ab 0xac1dd8220852b 0x16459a402b84be 0x16610c86370622) (w 0x31da110c9370215 0xcec333860b07ee 0x1dfc08d856d110e 0x4cc146875b1006))))) (q (q (q (q (w 0x42c09588190e12 0x92c4ea425f886a 0xa3605d80b5000e 0xf0c38787051081) (w 0x19bc3158c7700e6 0xb7c0f1821d01ee 0x206418183090616 0xa3408540f78032)) (q (w 0x116427182f301ee 0x2f405d80b50236 0x1d6c09988030efe 0x4ac00c88190e12) (w 0x3de5a6887f0b72 0x3282146c0191941 0x2d4146825f126e 0xfba05ac0f70176))) (q (q (w 0x27b425780bb8622 0x2d4005842f08b2 0x11040b880f081ef 0x3dc2dd80f190a6) (w 0x3de05a800b0fd6 0x2dc21e89ed0175 0x170c2de8853085e 0x2d400580f705d2)) (q (w 0x2d3434581188177 0x2ba07bc0b5168e 0x18341c5838903b6 0x3c43f540af8cf2) (w 0x3da078c5bd0b76 0x2c07840bb8176 0x1ba2078c0f7016a 0x186c4294171807a)))) (q (q (q (w 0xc440b887eb0b86 0x3c419e842f054e 0x3dc05a800b000e 0x38407d40b58176) (w 0x3c601186328177 0x12f207bc0230c05 0x8c1d040fb8046 0x97e011868082e3)) (q (w 0xb42153c0230bf9 0x8c08e42bd8046 0xb0e0118c84823b 0xf520ebc02303ad) (w 0x8c25a42cb8046 0xc6011803085a3 0x52172c0230eb1 0x8c22740158046))) (q (q (w 0x8be011822e85cf 0xf12178c0230abd 0x8c2f443178046 0xc960118a58863f) (w 0x197a011c02304b9 0xd043e2425d8262 0xcde06780eb0332 0x5721a0c32701fd)) (q (w 0x188400a88fd0086 0x26b435386790c6a 0x12c43f5873709a6 0x12a406780eb01ca) (w 0x95c3d6886f01fe 0x560bc859708fa 0x1a7407a813b09a5 0x2854317862b0c3e)))))) (q (q (q (q (q (w 0x5e418680d5070a 0xadc07583088087 0xa1c2b58bdc81eb 0x644271810b0502) (w 0x6d420283e707ee 0x130c21880cb0e1e 0xeb41dd88910bda 0xc3c23d83e51082)) (q (w 0x1cdc14d80e50076 0x46c098875b0086 0xa3440c8179002a 0x165c23e85a310c2) (w 0x95c4e180f50fd6 0x9fc0ad40158efe 0xeb4264810b15c6 0x1a8c01d870f08e6))) (q (q (w 0x21043bf82c101da 0x18041ef84b10cbe 0x12bc25489ed019e 0x5419383410d4a) (w 0x95c146881910c2 0x2c0024015816a 0x10e17480b0800b 0x1822058c0e907b5)) (q (w 0x5cc24240cb8432 0xe2c19a825081eb 0x64612b84a88277 0x2b3a0dac521016d) (w 0x14452a89210256 0xc02028c25701fe 0x171c490828d8066 0x5dc034812b0e2a)))) (q (q (q (w 0x279c01d8867159e 0x95c02880ff0d0a 0x52439e878502ca 0x1442d8889680a3) (w 0x138c2128a6c80a3 0x13f448982528293 0x7e00f857509fe 0x6440f83371251)) (q (w 0x115411c892882ef 0x16cc442831102ee 0xadc1858593112e 0x1b020bbc8090042) (w 0x17fc0fb865f0436 0x17342d680cf0376 0x8403f81770c2e 0x6414f41779012))) (q (q (w 0x5de0bb810a853f 0xadc0bb820704f1 0x20243c2859309c6 0x73438f89288583) (w 0x138c15b82790426 0x115419b80208603 0xb6c3dc892903c6 0xb04180810b043e)) (q (w 0xc2c00c881f0f0a 0x225a0f1c8090b26 0xc4410fc8850b66 0x78e40481e30b26) (w 0xc0a0bbc33302ed 0x66615b85ad0332 0xb3c10d82411241 0x5dc15b85ad0606))))) (q (q (q (q (w 0x5de3c2833303c6 0x5de0bb829f0f09 0x78e28e825f0d61 0x86e3c28179103d) (w 0x11214fc42103f9 0xe345e382c9078e 0x116337869d0716 0x8b212cc2591645)) (q (w 0x8c42f0422d819e 0xb343d781a5120e 0x18b4373862b0cde 0xa9c58841a582c2) (w 0x7441dd85108463 0x940b989428583 0x16f401241738032 0xb7c16982f2859f))) (q (q (w 0x17740b9818285a7 0x53c16b894882e7 0x29320c1c37700c6 0x140d342d78622) (w 0xffc03841a781ca 0x51c08384970076 0x43c0a1811705c2 0xd4196854f034e)) (q (w 0x5940b98297048a 0x5640848586806b 0x2da038c06b0352 0x94083cbfb0b7a) (w 0xde408341098032 0xd400c802506ee 0x41c63d8396820f 0x1c2087c17302ca)))) (q (q (q (w 0xcc14d8a9100d2 0x23dc05140718352 0x5540a78069020a 0x1ac0388005025e) (w 0x41c1cb8173021e 0x125c5dc400582ca 0x1407080c50576 0x160b28173020e)) (q (w 0x1642051c1ff0215 0x2fec0808087011e 0x6cc0948070811f 0xdb4195808f00d6) (w 0x5cc00280f30be6 0x2882002c03502ca 0x4b40c1407181ca 0xcac06380710356))) (q (q (w 0x23c0438426811f 0x14148803502ca 0x91c007408f82e6 0x141488035011e) (w 0x153c01b82ba811f 0x23cc0d540f3818e 0xcac063807101e6 0x5940b9808f0212)) (q (w 0x1c60028291006a 0x1c41b683770211 0x1601a80050522 0xed4070804d008d) (w 0xd612b84b90d0a 0x1c600c89430049 0x142ee816d042d 0x16dc150400580e2)))))))) (q (q (q (q (q (q (q (w 0x160028019004a 0x40a038c3b50071 0xec342408f87d2 0x6840cf859481e7) (w 0x41e2718444820b 0x17c473828d0075 0x165c00281650b8e 0x125c02f41098b46)) (q (w 0x4fc2cb810900d2 0x16c42144109800a 0x4260028109021f 0x98413181e90415) (w 0x110409584a68253 0x4b45d5814c825b 0x4b6002813f0212 0x534097810f0879))) (q (q (w 0x50e002813f0212 0x314034803b08bd 0x4b4262814301c2 0x14473813f00be) (w 0x4ac11e8050825b 0x17c00580e10882 0x219a005c005027e 0x39c16740518436)) (q (w 0xdc04c81e9022e 0xdec01d8039001a 0xfa40c880c70192 0x18c0a8812f00aa) (w 0x2c028814d098e 0x4fc02f810902ca 0x2e096800511ce 0x59c0aa80c70129)))) (q (q (q (w 0x1274239400d80c6 0x26c04c83c9001a 0x2ae401d8039006e 0x594031805507d2) (w 0x14473813f00be 0xdc142400d8bb2 0x13da028c4c500d2 0x304028815305aa)) (q (w 0x340a680c50882 0x4fc02f810902ca 0x362ec800511ce 0x34097812b0299) (w 0x1409f812d0016 0xa3c085400b8212 0xf5c02a8b32801b 0x2ec034814d006e))) (q (q (w 0x95c0c8843d13da 0x17c08481650262 0x2c00288e7027e 0x412002c005021e) (w 0x7b4287400b8356 0x642bc405183c2 0x2660da80ec812b 0x42a04dc2830215)) (q (w 0x81c08540bb85ea 0x18d43e2810a8183 0x3261aa838a818b 0xbc2070c3530215) (w 0x19bc34e8adf0c0e 0x241c315826704d6 0xd6406b807f0faa 0x4260cd810a81af))))) (q (q (q (q (w 0x20e04080830341 0x136a095c4530071 0x64c12a412d87f2 0x4a45914143832a) (w 0x37c15c8936828f 0x135401b8a2881bf 0x5360c384b100d2 0x18ac31a869d0529)) (q (w 0x1e6211873500f2 0x108c235846d12c5 0x962e18024829f 0x51e0e68259028d) (w 0x546039860f0531 0xc440ea85cf0b21 0x54c30883bc82a7 0x7340f882eb0f7a))) (q (q (w 0x113435541538622 0x33c07580e9120e 0x5460e6872302a2 0x162a0aac0cf0e45) (w 0x37c0ce41598a5e 0x14e4350825b02a6 0xa3c0e681f10be2 0x51c383896c81bf)) (q (w 0x31241118ac282cb 0x9340b280730102 0xd9c21085d7039a 0x1142ba4081825a) (w 0x51c08540458842 0x59e188824c82cb 0x1cc0678147135d 0x3bc29f813882e7)))) (q (q (q (w 0x51c13f805700c6 0x73413085fb12da 0x5441a2810a80af 0x42a077c12106ae) (w 0xed4353896b063e 0x12c403484d50a3e 0x11f408d85ec8273 0x2eb43558a7302fe)) (q (w 0x1104077875f0272 0x219414c842303fa 0x292443b87b5100e 0x3be2d885d70bc6) (w 0x4e60e68159028d 0xc2c0fb833f0e3d 0x104c0b1825b112e 0x51e14781cd0be2))) (q (q (w 0x12c40accc3b0a81 0x22c0298bad07da 0x107425b84d480a7 0x60e17282f082c7) (w 0x66e0b183130c0e 0x1ac1fd8ab90361 0xb145f5806b830e 0x66c39d84df00ca)) (q (w 0x225c1ac8a7700a6 0x4ec2f8826b04ce 0x1b9c32a866f0d3a 0xba431686310c56) (w 0x46c08587b510ee 0x6f4570895c8277 0xbc20d3c3190626 0x19dc48681630046)))))) (q (q (q (q (q (w 0x3dc32281a714ee 0xd6406980d1054e 0x1bac486814c8047 0x22c0248053175a) (w 0x40c1f3803a8093 0xc8c06380370226 0x1240358beb0c0a 0x61c00d895d04ca)) (q (w 0x8c39d823100ca 0x33c2f8889706b2 0x1d7c0bf813b02c2 0x46c09081250246) (w 0x16ec2f182e909f6 0x51c08587b510ee 0x137a011c5b10bae 0x99c15280378336))) (q (q (w 0x29ec53b833904d6 0x1a742f8889706b2 0x18b4315891b0cde 0x178c174802302be) (w 0x51c08587b510ee 0x42c03f85b10bae 0x178c4038865028e 0x8e07785b10bae)) (q (w 0x19bc13281810711 0x1cd41ac862b120e 0x21143898299112e 0x8e01180ac8093) (w 0x112029c5b1100d 0x110435540458d8a 0x2eb4254817f018f 0x1fc040810a81df)))) (q (q (q (w 0x46c382815f1492 0x11431585d701de 0xd541ab875f098e 0x3be44787b509f6) (w 0xb2c07d81210455 0x2f1c1e3844907fa 0x262c48685751762 0x19bc33a86770cc2)) (q (w 0x149c077878f0e82 0x223c21088770bb2 0x42c040871281df 0x223c077827104fa) (w 0x2b402980230b62 0x8c2fb40818bc6 0x19f2011c6930102 0xc43d4081837a))) (q (q (w 0x1a545af40ef8046 0x9c429e803107be 0x1e343fd8c8701f7 0x24c46e41138842) (w 0x44c091c10b02ce 0xc443fc80ef1006 0x18c04f40ef8046 0xfb44da87130916)) (q (w 0x257428b826504de 0x11dc1d981bb03a2 0x110c01c851f0f7a 0xc4450b84590d32) (w 0x1fc0f385f10006 0x54c44b810b06b2 0x3bc2da80030be2 0x237401180030026))))) (q (q (q (q (w 0x3ea001c0230006 0x21dc3da888f0842 0x115c0a5406380fe 0xc4450382431456) (w 0x59c08580630bee 0x18e00180230622 0x11633780c90089 0xc4403180b711b9)) (q (w 0x152c4bb40638046 0x24ec0ea80cf01ce 0x59c085807f04e2 0xc4ab886110ca) (w 0x892001c02300c6 0xbf458786631362 0xc440ea802b0512 0x8c001883500c7))) (q (q (w 0x10ec001c0031256 0xc0318a748047 0xe00189550046 0x8e0bc80051275) (w 0x1451540638006 0xc031881d013f 0x18e52d85d68007 0x154205bc367009a)) (q (w 0x4842c28151135e 0x175c44b875f04f6 0x2dc06680c98b62 0x2de258800300a6) (w 0xc5c63b82eb070d 0x21943af83b50242 0x175c2f188770f6a 0x13a444b40ef8b62)))) (q (q (q (w 0x22243af8421009a 0x178c21a80ef10ca 0xd9c05b80530b62 0x2de05684b10006) (w 0x18e001836700c5 0x75c077c2eb0215 0x21944448897076a 0x16c42eb843510ee)) (q (w 0x18c056805306ce 0xc05b84c700d2 0x32cc4324063821e 0x17c406685b10192) (w 0x132a029c00300a6 0x19a05bc3a514b6 0x19e09784a9011e 0x32653686470951))) (q (q (w 0x175c1608067018e 0x18c02983670b62 0xe8c05b40538006 0x18c001836700a6) (w 0x5cc19d4053815a 0x18ac3308c77140a 0x4841ab878f0cde 0x22cc1284063900e)) (q (w 0x26bc03f8271008a 0x21144038865111e 0x16c4022c10b0f6a 0xc1b384fb025a) (w 0x13bc508405380a6 0x14c056406789da 0x2de00285d680a7 0x7f2029c43b00a6))))))) (q (q (q (q (q (q (w 0x211438982990846 0x177c1ad8170818f 0x1bb431e85c50586 0x107413380af0d4e) (w 0x1fc0fe89a5083e 0x31c06f810b135e 0x95c2f8889706b2 0x201c43b84fb0026)) (q (w 0x3ee42282e910ca 0xd5c63b891d0315 0x122087c8070242 0x37c3898299029e) (w 0x1042024c845100e 0x1a41d4803900da 0x15141ef857f0a3e 0xa545e185330836))) (q (q (w 0x99c05786a70d7a 0x2694207875f04ca 0x26bc03f88cf021e 0x225c1ac80490216) (w 0x219440388770be2 0x119c42282e91112 0x14c21484d901f6 0x97c0d240398006)) (q (w 0x11ac23f84cf05ce 0xcc470808a80db 0x14cc05c83fb07be 0x1ab416281b90f3a) (w 0x12c41618607030e 0x35c26982f10e76 0x58c20d841f00da 0x2bc35386bd052a)))) (q (q (q (w 0x26943af826704d6 0x233c03f840f021e 0x1241ac810b135e 0x21dc27d85f1112e) (w 0xba444488070f6a 0xe450b8467108a 0x2194214805301f6 0x155406440398006)) (q (w 0x20c02b404984ae 0xb6403c840f030e 0x2a1202bc01308d6 0x1ad4255878f07be) (w 0x1a9c34e811b0cf2 0x12402b8bc700de 0x93426384d90a0a 0x114031875f0bee))) (q (q (w 0x13ec4228039111e 0x2194403842900a6 0x1fba01cc0031112 0x23b2021c0390086) (w 0x2f1c50786a705de 0x320439d803508fa 0x4841ab84e9070a 0x10843f788070ebe)) (q (w 0x1bcc23d403591ba 0x1aac1d183bb144e 0xea428289cd0aaa 0xd645e7404584ae) (w 0x131c5d888970d3e 0x237401a80450962 0x21144448865100e 0x10a40298043111e))))) (q (q (q (q (w 0x240a01ac0390006 0x17c43a38809019a 0x1a9a01cc7f9006a 0x32bc269896d018a) (w 0x39c258860100aa 0x3fc0c8861b019e 0x95c536891f087a 0x14c01c887b0fea)) (q (w 0x17ea01cc0030ff2 0x42c0e6896d0c02 0x95c0fe8073190e 0x200c210887b0fea) (w 0xc3fa87f90072 0x48401f403980a6 0x10e0f8830b042e 0x134c25880b1008d))) (q (q (w 0x19bc34e83890ba2 0x10c08587c50c56 0xe401a85f1019a 0x28a022c05304ae) (w 0x2d4c16e81c30086 0x14c0018045107e 0x2bdc2e340458072 0x1eac31583df0d3a)) (q (w 0x1c8c085807f02be 0xefc01c85f1019a 0xeb407f811b006a 0x95c02280cf08f6) (w 0x154c5e1404980a6 0x1afc5ac81b907e2 0x1ae4486863f0076 0x99c56c87290c72)))) (q (q (q (w 0xc7418a86650cce 0xca419d8b0d0636 0xb74391810b03fe 0x20e43cb883f0e9a) (w 0x3fc1df811b0092 0x13ec02280cf0d0a 0x159c01c80350006 0x3fa022c05304ae)) (q (w 0x2c40738105025e 0x17c45d982d30662 0x12612b8a6d03e2 0x14142aa81a10889) (w 0x27a43e240578752 0x279c0a580cf08fa 0x12c403484c1098a 0x95c53685f100ae))) (q (q (w 0x12c413b884680c7 0x18c56681910896 0xc02280490216 0x95c5368039006a) (w 0x554021404580a6 0x42c63082aa8087 0xd643a881210086 0x33c0dd85fe8087)) (q (w 0x147c1da89e70a1e 0x42c0348c6103fe 0x219c021804900ae 0x29b4022885f0be2) (w 0xe4029800304ae 0x11606f810a8087 0x10e01a80431455 0x13425f81110295)))))) (q (q (q (q (q (w 0x29b40d085550986 0x28ac024c2570162 0xc5a026c1cd049a 0x2d5c0238c770962) (w 0x1eb443780b50eb6 0x11e03f81fd0842 0x21040ff82711619 0x11c41f8b5305ba)) (q (w 0x67c0d08288808f 0x95c26385050aaa 0x28ac12b8a6d008e 0x17dc001804d0216) (w 0x10c01c803500a6 0x934024893a808f 0x46c07f404d839a 0x1f449d80cf00df))) (q (q (w 0x31840ff8271030a 0x42c02685f680f3 0x11c42f886100f2 0x14c00180390086) (w 0x16dc00b40238046 0xe401188dc8073 0x8e011803500a6 0x1eb201ac03911b9)) (q (w 0x1d2201cc193049e 0x17c403180cd074e 0x1fcc0ff881100a6 0x2d844068003102e) (w 0x20745158023011a 0xa4c0fe40038046 0x14c00182350aee 0x2345b0880d1022)))) (q (q (q (w 0x8c40e809f0046 0x5ba001c02312aa 0xe7a011c10b028a 0xc66c40438006) (w 0x131c0c888d6808f 0x48408d88970ebe 0x22142258984809b 0x46c46a85b304ae)) (q (w 0x10c0018047009a 0x14e075816e809b 0x2ab4559406381fe 0x1cc14e858680f3) (w 0xc1c134812880fb 0x20e07581cb169e 0x223c138807f003d 0x20c085401f908a))) (q (q (w 0x12c210807d003e 0x7e422888f1106 0x5bc210807d0105 0x2f6c259407d90ba) (w 0x27e32785b304e2 0x27c03ec07d0215 0x19bc2d9864f1986 0x27e318862b1316)) (q (w 0x193c661807f00f9 0x7c432407d8b66 0x1f404f815e803f 0x87c2f888d7003e) (w 0x237c02680430006 0xf7c3d5401f8006 0x11ec03483ad0b8e 0x18c0298b9913ce))))) (q (q (q (q (w 0x2192026c25702de 0x41a03ec88f053e 0x1d7c35584c107da 0x27c031855a813f) (w 0x3fc21e819101d6 0x235c08d82570232 0x10c00185d90242 0xda031c01f008e)) (q (w 0x29ec16381db044e 0x246c337869d0672 0xfc0e1862d0c56 0x1ed443b835902ba) (w 0x20c1ef811e813f 0x2e6403483ad0b8e 0x2c5c4f38b1508f6 0xba404f80cf01fe))) (q (q (w 0x1a6432884504ae 0x330c0268083070d 0x16cc42e816f0b46 0x11c03188d700d2) (w 0x237c00f80430006 0x7e001807b0006 0xc00f800511ad 0x19640a180308007)) (q (w 0x1a9c31a87a2803f 0x23a018c69d12be 0x1b42694043825e 0x1360ad810a808f) (w 0x1c2031c0170b7d 0x1a623a84790872 0x1a844b386470c35 0x25414581dd02b6)))) (q (q (q (w 0x95c0498421018e 0xd446e8ca11902 0x17742fa85f30032 0x1f2036c0191926) (w 0x324c02088dd04ae 0x1b4085807f006a 0x6449585bd0032 0x1b600c80ac8083)) (q (w 0x1b4038c01711b9 0x1a2020c0190082 0x2abc121403b8076 0x4c00c802480d3) (w 0x1060208025800a 0x1b6020801918e5 0x18a03ac04100e9 0x10400c807500da))) (q (q (w 0x18e54c80f28083 0x643b480411285 0x6842b240418082 0x1d610a810a80db) (w 0x42a03ec1cb0215 0x23a40854083839e 0x24e12d810a811f 0x42a04fc2630215)) (q (w 0x73408540a38426 0x22e125808a815f 0x42a05ac2870215 0x92c52640b98502) (w 0x31e12584e0818b 0x42a064c9510215 0x2c9c08540cd957e 0x226044810a81af))))))))) (q (q (q (q (q (q (q (q (w 0x42a06fcb030215 0x280c08540eb974a 0x3ee463810a81e7 0x42a083c5390215) (w 0x25b4085410f9746 0x4664ca810a8227 0x42a08fcc430215 0x2ddc0854121987e)) (q (w 0x4be126810a824b 0x42a09dc64d0215 0x92c37441458a32 0x52e378810a828f) (w 0x42a0a6c6e30215 0x6dc085414f8e3e 0x54e562810a82a3 0xc8201ec03d0215))) (q (q (w 0x9cc08541558496 0x57617c810a82b7 0x42a0b3c2410215 0x5ec08541718452) (w 0x5e611b810a82e7 0x42a0bdc24b0391 0x6fc08541818a12 0x64e223810a8317)) (q (w 0x42a0d2c6110215 0x9e408541a78406 0x1de03b810a8353 0x42a0d8c1f10215) (w 0x1bf408541b384ea 0x27604e810a836f 0x42a094c1290215 0x96408541b99872)))) (q (q (q (w 0x70e12582d6837f 0x42a09cc1390215 0x14009410b825a 0x198c0f280c4825b) (w 0x250a062c31103e6 0x134a0e4c0410006 0x67c15641cb857a 0x24b43c141cd8342)) (q (w 0x1da20e7c0410006 0x75e0e480410006 0x76e02080030ed9 0x10840eec0110f05) (w 0x7963b8877f0eea 0x4a0f3c257053d 0x1e0c49f810b0046 0x73c001877506ce))) (q (q (w 0x10840ee81d70082 0xc3b8877f0eea 0xa011c04103b6 0x124097410b8082) (w 0x16d40098c310366 0x8c0eb87750f06 0x1042fb810b039e 0x42c0f2876c8047)) (q (w 0x30c2011c0410046 0x2502024c0410006 0xc011810b800a 0xc61a40238082) (w 0x95c02b41cf8082 0xd644a081a30962 0x1db43b587830f0a 0x15e02080030eea))))) (q (q (q (q (w 0x1b5402b85f10045 0x1040018049039e 0xa402e8a2a80af 0x2ed45b783f31522) (w 0x15c07180330c0a 0x1e0c011804900ca 0x10400181c90ed2 0x1162d880448067)) (q (w 0x7441ec81110255 0x250402b8a7314da 0x1da401980578092 0xce02080030392) (w 0x1da4019818700ad 0xce02080030392 0x41c0cf81490295 0x4e4075852f0daa))) (q (q (w 0x39c0df81650442 0x7243b480af0046 0xcc3c180579456 0x17602480410006) (w 0x29dc075c5f10f09 0x8c020876d0ed6 0x1dd411d8b9a820f 0x41c33b890d0223)) (q (w 0x1dc43b6805d0b36 0x10400180330dea 0x233c1ac80ea80bb 0x8c2d88c3d03fe) (w 0x1dc4024876b0f06 0xcc37a876d00ba 0x8a019c0410006 0x1e0c02b8023808a)))) (q (q (q (w 0xc02481c90ed2 0x44437a40458082 0x7243b487830046 0x19dc48680490ee2) (w 0x1db4022859b0dc2 0xc019873f0ed6 0x181c16840238082 0xe242e8831509a6)) (q (w 0x9ac486866f1432 0x2c34333866104ce 0x7fc3ba806f0676 0x16c44a08c3d01ce) (w 0x1d8c0e487690f06 0x1cfc1ab87710eee 0x104001876b0eda 0x6442588156808b))) (q (q (w 0x30f40ff833b0236 0x16c44a08661121a 0x166c370866f0cee 0xd5c0118049008a) (w 0x1dac3c180330e7e 0x42c02080030eda 0x60a001c0410006 0x5bc3d0402382c6)) (q (w 0x10619980028067 0x1b140f7847d0121 0x9942ba80a5156a 0x8d447386ff00e6) (w 0x4ec07d8093101a 0x205428a804b0366 0xf43b6881d1022 0xc03a88df0032)))))) (q (q (q (q (q (w 0xadc2f385f6808b 0x237c1cf85cb0316 0xc03a80450706 0x5f40b68172808b) (w 0x12e33580028093 0x2e5a024c0490005 0x2b8c1a78089057e 0xaa400140578006)) (q (w 0x1be107800280bb 0xa039c2190005 0xcf4001407580ea 0x24609a80028113) (w 0xa052c1330005 0xd1c00140eb8262 0x42e1a58002820f 0xa088c34d0005))) (q (q (w 0x104102412b869e 0x10602081268263 0xa093c2b70005 0x28c00140c18182) (w 0x4ce15a80028147 0xa09ac20d0005 0xd0c001413986ea 0x52622a80028277)) (q (w 0xa0abc9fd0005 0x31c00141658cf6 0x5b64bc8002818f 0xa064c0c90005) (w 0x5d400140cd819a 0x5d651f800282e7 0xa0bec9db0005 0x18ec00140fb81f6)))) (q (q (q (w 0x61e53f80028307 0xa0c5c99b0005 0x164c001419f970e 0x3e607c80028347) (w 0xa0d9cc0b0005 0x173400141bf8b92 0x3f607e80028393 0xa0e7c2af0005)) (q (w 0x484001411f823e 0x74617b80028243 0xa092c1250005 0xebc00141d78c82) (w 0x796344800283b7 0xa0f4c1eb0005 0x194c00141eb8422 0x7be32d800283db))) (q (q (w 0xa0a3c1470005 0x197c00141f1980e 0x54e0a9800283e7 0xa0e9c1d30005) (w 0x19cc001403d807a 0x5560aa800283ff 0xa05dc0bb0005 0x155c001415b82b6)) (q (w 0x8601080028407 0xa0b3c1670005 0x5c4001420586e2 0x5ae0b5800282e3) (w 0xa103c6830005 0x434001420b85f6 0x8361d88002821b 0xa017c02f0005))))) (q (q (q (q (w 0x1484001420f8692 0x5ee0bd80028423 0xa109c32f0005 0xda400140cb8196) (w 0x86627a8002842b 0xa10dc4f10005 0x6a400141a7834e 0x87e57180028353)) (q (w 0xa03bc0770005 0x16b400142218cba 0x6de0db80028447 0xa04ec09d0005) (w 0x29c001422784ba 0x4260848002814f 0xa02cc0590005 0x54001417782ee))) (q (q (w 0xe0cc8002802b 0x6d42b585810209 0x128c2aa410584ae 0x169c12b81050b5e) (w 0xa2446b41058ad6 0x237c271839f024e 0x2fc5cb4045808a 0x66610289b6817f)) (q (w 0x7cc0b8843f0139 0xbfa04ec07502a6 0x67c0d581a700fa 0x3e408381990702) (w 0x24405281250136 0x1d40a281d3013a 0x73c2ca407d8032 0x138c1cf85f1024e)))) (q (q (q (w 0x27646f804500fa 0x7a2019c0330d55 0x294019839f0be2 0x1f4271809d0122) (w 0x20e2022c04511be 0x4e408f406780ce 0x7840a8407d801e 0x87c0c1872f013e)) (q (w 0x2d405c80f8813b 0x41e30d88dc8173 0x4ac05680a302a6 0x6dc0a583ea823f) (w 0x1d41b380450146 0x47c0518075017e 0x3842128b96817f 0x1d402280bf0112))) (q (q (w 0x3a05fc11f0146 0x6e410f82070176 0x14ba007c0bf008a 0x11403e80df016a) (w 0x2fc103821f0212 0x15a007c00f0bee 0x17da007c00f017e 0x2fc085817d0272)) (q (w 0x73402a8bec80af 0x604028837f0052 0x48c02b808701be 0x27408f805d02e6) (w 0x3e02280bf001e 0x14621782a303ad 0x2b403a80a3020d 0x2240268a2a80af))))))) (q (q (q (q (q (q (w 0x5e403b80930106 0x15c10f812b013a 0x3e022800f015a 0x168c0a68119177d) (w 0x11405281b70b2e 0x13646e80ad001e 0x168c0a6857d0199 0x2940db88dd034a)) (q (w 0x114056804d001e 0x85c02485dc809b 0x112024c0eb027e 0x3c04880a500da) (w 0x1f604280d680af 0x25a042c57d011d 0x27c014850f153e 0x15c003808301e6))) (q (q (w 0x15e022804d001e 0x23e007804d0249 0xbcc05e816700f9 0x2dc40a8805d02ae) (w 0x574047800d0136 0x134056804500ae 0xa4042400d801e 0x1c04180f3013e)) (q (w 0x13402b800d008a 0x17ac2fb4007801e 0x2f3458780550192 0x8fc5fd81210a46) (w 0x24c05c840d0216 0x3ec03a81a90032 0x1c057812f06ce 0x144c529400d808a)))) (q (q (q (w 0xc2c47385010a1e 0x56c5b883070052 0x6a413280b9001a 0xd9c03a80fb0126) (w 0xf4057808d0032 0x360228007025e 0x6741d2818f05c5 0x4a4107820d0426)) (q (w 0x5240ff818b0202 0x49c0a780c10392 0x2502007c0a3015e 0x5dc10b8365007e) (w 0x158c2f780eb0092 0xb7c292849f0746 0x4a4107850f05a6 0x4ec0ce820d005e))) (q (q (w 0x53c007811b0326 0x6a4067830b0146 0xc4409381490392 0x2bc046812f001a) (w 0x2dfa006c045000e 0x3e410c802d029e 0xd9c50b850b01de 0x2bc03a80c10146)) (q (w 0xa60228007001a 0xa408985b100ed 0x43a014c045000e 0x64c0ce802f010a) (w 0x68c0d480a3001e 0xa409381b10292 0x1c057800d0be2 0xe43c84007808a))))) (q (q (q (q (w 0x22cc013400d832a 0x23341c7866f0a26 0x278401d400f84e2 0xa60788254804f) (w 0x1b45d884b102c9 0x11042108a730062 0xf04357402d853e 0x3410b849b023a)) (q (w 0x46c32c80a7004e 0x2804353801d07be 0x15745e3813d19ba 0x10e4016847d08de) (w 0x640038421053e 0x1c03f801309f6 0x16ec21a85e310ca 0x642fb80ad0b62))) (q (q (w 0x1bc10e400d815a 0xc24095818b038e 0xc2c492401d8606 0x3a40c381e50376) (w 0x1dd44c381dc804f 0x643b68007005b 0xe7c006877f015a 0xc600c843a801b)) (q (w 0x78a01cc01f0d4d 0x11242a481df078e 0x135c26a836b0aea 0x108435386cf001e) (w 0x222443b8865003e 0x13ec138807f0b62 0x2b4018839f0bc6 0x3621a800d000e)))) (q (q (q (w 0x3e31a8aa30151 0x2b400c802d0ed9 0x36003800d0efe 0xe2200fc0550115) (w 0x99c135819b0f5e 0x19bc34e802d8046 0x6f410082548063 0xf6069864901a2)) (q (w 0x2b6432181bd0051 0xc4c56a402984d6 0x8c35386790052 0x2ac069826b007a) (w 0xc4315815f0f8a 0x8e01888b300fe 0x2b6407b86430101 0xa60a1826b15c2))) (q (q (w 0x1d7c16684df13e9 0x2fac0ed803d9966 0x1cec03280e7021a 0x9bc13580311492) (w 0x10ec2eb82e904ce 0x225c43b87b50032 0x18b437385f10b62 0xda01fc62b0cde)) (q (w 0xde164836303b2 0xfc1c6838b04a6 0x18ac32a866f0d3a 0x6421d82e90c62) (w 0x16c444b88770f6a 0x4c412a403f8be2 0xa432580010036 0x6e13380ab15b2)))))) (q (q (q (q (q (w 0x32cc0b2817f0d55 0x82a014c8650962 0x11e407e83070a0e 0xc14377847d0616) (w 0x124a022c59f06c2 0x7e420f85db0b3a 0xc40b184d509a6 0x195c45986e7121a)) (q (w 0x2b8400d867f0ca2 0x56200dc26704d6 0x315408583df06a2 0x11e44a683ad00e6) (w 0x1bb4269847d14e6 0x6c00786950d4e 0x740998029008a 0x1f140af80cf0236))) (q (q (w 0x159c1748527007e 0x16ec003807f09f6 0x1ed400c843b0bae 0x16c444b886510ee) (w 0xf7c081401b8be2 0x1d7c23c83ad0992 0x137c17889f508fa 0x19bc43b87b50c0e)) (q (w 0x1fc0b0862b0d3a 0x1ac00f84aa803b 0xb345f584b11966 0x225c432801d058a) (w 0x18ac337862d0dce 0x1cec003807f02c2 0x554048894c803b 0x292439d80e7003a)))) (q (q (q (w 0x99c137826b0046 0x6421d84fb05d2 0x225c43288770f6a 0x285c2d888890be2) (w 0x6c1b382c114b6 0x1c05685d7001a 0x241c01b8976803b 0x18ac34e801d18ce)) (q (w 0x1c03f82e902c2 0x21dc3da80190876 0x17c42d8889710ca 0x10200ec0ad001a) (w 0x30c0a0401f8976 0x184338859d0c4e 0xfc412489f51792 0x46c01d81d30082))) (q (q (w 0x43409a81008053 0x7c0aa80290d56 0x187431280dd0002 0x2b8426f86130c2a) (w 0x99c06783670582 0x8c39d826b04de 0x21dc3da889709f6 0x2ac00382e91112)) (q (w 0x74c02d86aa8003 0x12c465982030956 0x14ac62a401f90ca 0x10dc1d682550b12) (w 0xc1c23a84790376 0x11f432c895f0da2 0x1bb4372830b058e 0x7c2ef86ef060a))))) (q (q (q (q (w 0x46c000859f06c2 0x225c432800700fe 0x33c1b382c11112 0x1aac021803c8003) (w 0x1b9c33781550076 0x40af862d0c56 0x99c13580230e76 0x1c03f84fb05d2)) (q (w 0x225c43288770f6a 0x33c1b382c11112 0x269429485e08003 0xf7c081875f06ca) (w 0x11f423c83ad18aa 0x225c432801f09a6 0x3c37686a70d2a 0x9c355809100fe))) (q (q (w 0xb0400e80cf0002 0xd9c4448a1714b6 0x16ec2eb843b0036 0x342f880190b62) (w 0x178c003807f015a 0x4aa000cc35073e 0x365cb84af00b6 0x442000c0b70001)) (q (w 0x2c3c10880510a76 0x10f407f81b301da 0x752007c00104ae 0x3a00dc3110132) (w 0x2c5a007c00103ea 0x400d85ab04ae 0x237400081f5001e 0x6e015801a801f)))) (q (q (q (w 0x1794036862908a1 0x42f883110196 0x1dd411d85d4803b 0x7dc08d81f2803f) (w 0x7c03f8419026e 0x1c13880010042 0xc03f822c804f 0x9c185859b02f6)) (q (w 0x4010800704e2 0x9e02f807b0c9e 0x57c067811b02d5 0x401080070f8a) (w 0x4010800700fe 0x17c400e80268053 0x8d407a400f801e 0x9e408880d0e4a))) (q (q (w 0x6e000801b11b9 0x1fc201bc0eb0321 0x1f8c3f08721005a 0x328c4348030805b) (w 0xb42e085370cd2 0x1954337869d0286 0x25dc3e286310c56 0xf9438b402d80fe)) (q (w 0x1a1407f847d01d6 0x406a872d0e7a 0xb40008017019e 0x1edc3b385a9000e) (w 0x3c00d8c0f00be 0xa016c01b0b7e 0x6fc0d184a50f92 0xee00081270622)))))))) (q (q (q (q (q (q (w 0x1ea017c02f08f5 0xf6007802d0076 0x1d4438b87530061 0xe341a881ff01d6) (w 0x18ac33789f50712 0xa431886550286 0x1c000802100fe 0x9540fb8226807f)) (q (w 0x6bc0d681bb0702 0x406381c90006 0xc2c01f4003800e 0xa431886550006) (w 0x4010817700fe 0xba01fc03b000e 0x1e0c12b816f00a6 0x1dcc3ba803b0002))) (q (q (w 0x17c01e803f127e 0x12e2007c00f005a 0xf8426b83ad08fa 0x4c2f88026805b) (w 0x40168006804f 0x1fbc5568010805b 0x54003874f12ae 0x23742f8892b0002)) (q (w 0x23f2008c95500be 0x1cec3da80310c56 0x1fc2db82ed10ee 0x44ab8c81002e) (w 0x255402f892b000e 0x7ec0cd402f8022 0x25dc0c2869d0632 0x1f840b080230c56)))) (q (q (q (w 0x1f8c3cd87dd0e42 0x24d41fa85c30f12 0x44017801301b2 0x17c003800f09f6) (w 0xbc2df401192aa 0x8d2008c9450022 0x4010802d0be2 0x18ac34e86310d22)) (q (w 0x204401380238052 0x9e02f8011000e 0x94c18581bb0391 0x40038271119a) (w 0x42f88014805b 0xbc2f88ca8805f 0x19bc013802d005f 0x1fc318862b0caa))) (q (q (w 0x4401080070052 0x1dfa013c05f0002 0x1c2d0801f0be2 0x40088021024e) (w 0x2504013876d00be 0x12c401b401f804e 0x12445ac84d30e92 0x5dc4088725103a)) (q (w 0x18ac34e8001003e 0x9e008805f0052 0x9540fb809103e5 0xc2c0e481bb0063) (w 0x7ac0f783510712 0x18ac33781ed0162 0x1fc01486310caa 0x17c0008021000e))))) (q (q (q (q (w 0x138c2c88002806f 0x49c0078027006e 0x84003807f003e 0xa431886550002) (w 0x51a001c01100be 0x89c07581f100b6 0x2d6426982170962 0x1a7400182d91276)) (q (w 0x1c00780290c56 0x7c0bb805f024e 0x89a001c0010022 0x2c439f81eb0c02) (w 0x30c411d81ed07ca 0x40bb81270b42 0xc3b689410eea 0xb2001c011003e))) (q (q (w 0x18c431586550cde 0x84003802900fe 0x1fc14f400f8002 0x1dec41e885d0023) (w 0x17cc001401f800e 0xc00c801a804f 0x542e0801e8037 0x95c001801b0bea)) (q (w 0xc00c80170002 0xc00c85bf0002 0x9b428e401b8036 0x2f8c16185730d62) (w 0x174c0338421149e 0x18ac34e86311316 0x7e2a380d50f8a 0x1c03f800103cd)))) (q (q (q (w 0x3d400b8012805b 0x1f8400080070842 0xde3ee87210fd6 0x177464085b7003d) (w 0xb4396401f8032 0x17d427d8015003e 0x1c00180950002 0x6c013801911ba)) (q (w 0xc00c892b0006 0xc2fa8019006e 0x237c0018019128a 0xc01280030032) (w 0xac0d980888007 0x418882570512 0x6e46f88dd002b 0x88c0e283230011))) (q (q (w 0x17dc110801d0066 0x235a004c0030002 0xc8c5fd806f00c6 0x88c07181c503d2) (w 0x242f885170076 0x400d81d10436 0x3fc00940098006 0x1a00dc0cf01b6)) (q (w 0x412b880d0022 0x36c241835c8023 0x207400380110026 0x24aa008c8111032) (w 0x1c0088ca10e9e 0x1e6c01c80788023 0x4c3f582710fc6 0x1f640038001002e)))))) (q (q (q (q (w 0x4600887ef0fc2 0x2a9400d40178be2 0x12c42a281ca8037 0x1b9c11281910afe) (w 0x76315869d0c5a 0xd945ac822f13e9 0x46c07589671966 0x189c337869d003a)) (q (w 0x21dc640862d0c56 0x106c13280350f6a 0x7400d87c4803b 0x1fc0fe841d083e) (w 0x25544ab892b05da 0x95c0088017000e 0x403888dd0002 0x8c4074011928a))) (q (q (w 0x5e408881d0b6a 0x4400b800f005d 0x39c11c8148801f 0x5e00081270006) (w 0xe241358325008d 0xc4471401b871a 0xc2c0e482230376 0xa5443b841f0036)) (q (w 0x58c53a80130b6a 0x18d40aa80171276 0x50c315869d0cde 0x1fc01486310caa) (w 0x5dc00380010042 0x40088009001e 0x3c00b8940801f 0x10a2004c0090022)))) (w 0x26004812d0b6a 0xf8be6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,152),(2,1761313),(3,46),(4,192),(5,1134987379708313714),(6,128656954769562),(7,253),(10,15772475607),(12,1581239),(37,12953403549),(44,9298240006268302483570),(52,1058472920589451378),(55,15772000427),(67,98968060395688),(72,1269899),(89,1103506163989913714),(98,72544220187023972647190575),(130,9298212979721662546034),(133,12617859226),(170,15704678447),(180,10470162465),(182,129205569691802),(186,14094516363),(190,106114483306650),(203,63474287563835883835883534),(208,124804368777350),(224,7969808679346279465096),(225,71032952232041246001872943),(260,1058470170803470504),(266,106115020046450),(281,869296444452053127),(299,14430134386),(342,134155586650226),(344,134155586912370),(345,131957033410728),(392,129208120270962),(534,14295916658),(640,16107307089),(750,1581152),(754,15167807602),(768,118208976740466),(788,127008760848519),(874,129208119345182),(980,24181431311140196295327758),(985,1040449725516660871),(1134,1753270),(1135,1884342),(1173,1491022),(1213,116560246309013),(1241,14362787918),(1298,53198971783200660266270860),(1436,127008760782983),(1444,9664061455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x282008c0e50f65 0xcb41c981c30566 0x314001818d022e 0x6400380010bea) (w 0x1ea44d940138012 0x8240b683df0236 0x45c0e0832d0466 0x17d406286d50006)) (q (w 0x2ce40098b490032 0x2400083110c52 0x10b44bd4017800e 0x45405982ad0562) (w 0xc0008189072a 0x1bc025401b8012 0x45c00b823302d2 0x2ce400985010036))) (q (q (w 0x2c03480c50c52 0xc4402c80150bca 0x3c00c8003000e 0x2e00080090bea) (w 0x13c04383911449 0x34085817d00aa 0x2443008175042a 0x95c08280110342)) (q (w 0x554000800f0032 0xc004818d000e 0x24005801911ba 0x17740cb892a801b) (w 0x41400881a10122 0x64001800504ae 0x2d240058155001e 0x17d40068501000e)))) (w 0x6446e80010012 0x2400c88df0012 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  intro h59 h79 h95 h97 h103 h109 h112 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4060,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1039,(R u98 Z1936 98),Z3323⟩,⟨⟨Z329,Z4155,Z329,Z329⟩,Z1211,Z2228,Z3637⟩,⟨Z599,(R (R Z1389 u95 95) u123 123),(R u59 Z2614 59),Z3904⟩,⟨Z795,Z1552,Z2912,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4079 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,Z2019,Z3439⟩,⟨Z404,Z1234,(R u109 Z2311 109),Z3761⟩,⟨Z621,Z1421,Z2680,Z3923⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2977,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4110 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),(R u109 Z2103 109),Z3496⟩,⟨Z455,Z1286,(R u109 Z2362 109),Z3816⟩,⟨Z697,Z1479,(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨Z949,Z1799,(R u63 (R u59 Z3036 59) 63),Z4020⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4137 u112 112),(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3589⟩,⟨Z542,(R u82 Z1331 82),Z2525,Z3866⟩,⟨(R (R Z749 u31 31) u47 47),Z1513,Z2800,Z3960⟩,⟨(R u82 Z997 82),Z1855,(R (R Z3201 u61 61) u64 64),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u98 Z1943 98),Z3335⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4160 u124 124),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1215,Z2235,Z3661⟩,⟨Z607,(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨Z815,(R (R Z1629 u31 31) u64 64),(R Z2937 u61 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4091,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),Z2028,Z3456⟩,⟨(R u1 Z411 1),Z1262,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3765⟩,⟨Z650,Z1428,Z2710,(R Z3928 u103 103)⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2998,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4115 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1126,(R u34 Z2128 34),Z3506⟩,⟨Z498,(R u18 Z1299 18),Z2374,Z3829⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),Z2756,Z3946⟩,⟨Z953,(R u98 Z1826 98),(R u59 Z3074 59),Z4027⟩⟩,⟨⟨⟨Z282,Z4141,Z282,Z282⟩,Z1186,(R u59 Z2178 59),Z3596⟩,⟨Z554,Z1341,Z2541,Z3875⟩,⟨Z779,Z1527,Z2871,(R Z3964 u79 79)⟩,⟨(R u82 Z1007 82),(R u109 Z1887 109),(R u128 Z3217 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4070 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1059,Z1955,Z3351⟩,⟨⟨Z389,Z4164,Z389,Z389⟩,Z1222,Z2242,Z3684⟩,⟨Z613,Z1404,(R (R Z2646 u119 119) u123 123),Z3915⟩,⟨(R (R Z826 u79 79) u112 112),(R u128 Z1647 128),(R (R Z2960 u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4099 u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1089 18),(R (R Z2058 u103 103) u112 112),Z3464⟩,⟨(R u65 Z440 65),Z1268,Z2329,Z3799⟩,⟨(R u109 Z654 109),(R Z1446 u124 124),(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨(R u82 Z909 82),Z1763,(R u63 (R u59 Z3019 59) 63),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),Z3538⟩,⟨Z513,(R u18 Z1306 18),(R (R Z2456 u47 47) u64 64),Z3833⟩,⟨Z719,Z1500,Z2778,(R Z3952 u112 112)⟩,⟨Z963,(R u98 Z1836 98),(R u59 Z3081 59),Z4031⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4146,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,Z2211,Z3615⟩,⟨(R Z564 u79 79),(R u59 Z1356 59),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z783,Z1533,(R (R Z2881 u55 55) u64 64),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z1011 82),Z1905,(R u128 (R u127 Z3292 127) 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4075,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,(R (R Z1984 u47 47) u55 55),Z3424⟩,⟨Z400,Z1226,(R (R Z2270 u112 112) u124 124),Z3745⟩,⟨Z617,Z1411,Z2665,(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z2965,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z187,(R Z4106 u103 103),Z187,Z187⟩,(R u82 Z1107 82),(R u109 Z2091 109),Z3489⟩,⟨(R u65 Z447 65),Z1277,Z2344,Z3806⟩,⟨Z671,(R (R Z1470 u31 31) u61 61),Z2736,Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),Z1782,(R u63 (R u59 Z3029 59) 63),Z4016⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4123,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1161,(R u98 Z2152 98),Z3543⟩,⟨Z522,(R u82 Z1323 82),Z2488,Z3856⟩,⟨Z723,Z1504,Z2783,Z3956⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),Z3177,Z4035⟩⟩,⟨⟨⟨Z309,(R Z4150 u124 124),Z309,Z309⟩,Z1199,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z591,Z1370,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z787,Z1540,Z2897,(R Z3974 u79 79)⟩,⟨Z1025,(R u34 Z1916 34),Z3317,(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R u98 Z1937 98),Z3325⟩,⟨⟨Z332,(R Z4156 u124 124),Z332,Z332⟩,Z1212,Z2229,Z3639⟩,⟨Z601,(R (R Z1390 u95 95) u123 123),Z2623,(R Z3906 u103 103)⟩,⟨Z796,Z1606,(R u59 Z2914 59),(R (R Z3979 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1075,Z2020,Z3445⟩,⟨Z405,Z1235,(R u109 Z2320 109),Z3762⟩,⟨Z630,Z1423,Z2683,Z3924⟩,⟨(R u18 Z891 18),(R u98 Z1735 98),Z2978,Z4002⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4111 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z2106,Z3498⟩,⟨(R Z483 u2 2),Z1287,(R u109 Z2363 109),Z3823⟩,⟨Z703,Z1481,(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨Z950,(R u34 Z1803 34),(R u63 (R u59 Z3037 59) 63),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z275,(R Z4138 u112 112),Z275,Z275⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3591⟩,⟨Z546,(R u82 Z1332 82),(R Z2537 u97 97),Z3868⟩,⟨(R (R Z750 u31 31) u47 47),Z1515,Z2802,(R Z3961 u79 79)⟩,⟨(R u82 Z998 82),(R Z1874 u45 45),(R u128 Z3214 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4065,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,(R u98 Z1944 98),Z3337⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4161,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1216,Z2236,Z3670⟩,⟨Z610,Z1394,(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z817,(R (R Z1630 u31 31) u64 64),Z2947,Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4093,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),Z2031,Z3460⟩,⟨(R u1 Z417 1),Z1264,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3769⟩,⟨(R u109 Z651 109),Z1432,Z2719,Z3929⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3001,Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R u34 Z2131 34),Z3517⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),Z2375,Z3830⟩,⟨Z716,(R (R Z1497 u95 95) u125 125),Z2762,Z3947⟩,⟨Z960,(R u98 Z1827 98),(R u59 Z3075 59),Z4028⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,Z1187,(R u59 Z2180 59),Z3602⟩,⟨Z558,(R u59 Z1345 59),(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨Z780,Z1528,Z2872,(R Z3965 u79 79)⟩,⟨(R u82 Z1008 82),Z1888,(R u128 Z3218 128),Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,Z4072,Z88,Z88⟩,Z1063,(R (R Z1979 u47 47) u55 55),Z3378⟩,⟨⟨Z391,(R Z4165 u124 124),Z391,Z391⟩,Z1223,Z2247,Z3686⟩,⟨Z614,Z1406,Z2647,(R Z3916 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u128 Z1650 128),(R (R Z2961 u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨Z172,Z4101,Z172,Z172⟩,(R u18 Z1094 18),(R (R Z2061 u103 103) u112 112),Z3465⟩,⟨(R u65 Z441 65),Z1271,Z2341,Z3800⟩,⟨(R u109 Z663 109),Z1447,(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u82 Z910 82),Z1770,(R u63 (R u59 Z3023 59) 63),Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3539⟩,⟨Z517,(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨Z720,Z1501,Z2779,Z3953⟩,⟨Z964,(R u98 Z1837 98),Z3085,(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3616⟩,⟨Z565,(R u59 Z1357 59),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨Z784,Z1534,(R (R Z2883 u55 55) u64 64),(R Z3970 u79 79)⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R u128 (R u127 Z3294 127) 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,Z2011,Z3427⟩,⟨Z401,Z1227,(R (R Z2275 u112 112) u124 124),Z3756⟩,⟨Z618,Z1412,Z2670,Z3920⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z2966,Z3995⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4107 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1108 82),Z2093,Z3491⟩,⟨(R u65 Z449 65),Z1280,Z2345,Z3808⟩,⟨Z690,(R (R Z1471 u31 31) u61 61),Z2745,(R Z3938 u124 124)⟩,⟨Z917,Z1792,(R u63 (R u59 Z3030 59) 63),Z4017⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4134 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3553⟩,⟨Z531,(R u82 Z1325 82),Z2511,Z3858⟩,⟨Z726,Z1507,Z2787,Z3957⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),(R (R Z3198 u61 61) u64 64),Z4036⟩⟩,⟨⟨⟨Z310,Z4152,Z310,Z310⟩,Z1201,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z593,Z1375,Z2594,Z3901⟩,⟨Z790,Z1546,(R u128 Z2900 128),(R Z3975 u79 79)⟩,⟨Z1027,(R u34 Z1918 34),Z3318,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,(R u98 Z1938 98),Z3327⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4157,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1213,Z2230,Z3641⟩,⟨Z605,(R Z1391 u123 123),Z2630,Z3907⟩,⟨Z797,Z1617,(R u59 Z2916 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4085 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2021,Z3447⟩,⟨Z406,Z1242,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3763⟩,⟨Z632,Z1425,(R Z2699 u124 124),Z3925⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),Z2989,Z4004⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4112 u103 103) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u109 Z2109 109),Z3500⟩,⟨Z486,Z1288,(R u109 Z2364 109),Z3826⟩,⟨Z705,Z1490,Z2753,Z3944⟩,⟨Z951,(R u34 Z1810 34),(R u59 Z3042 59),Z4023⟩⟩,⟨⟨⟨Z276,(R (R Z4139 u112 112) u124 124),Z276,Z276⟩,Z1182,(R u98 Z2163 98),Z3594⟩,⟨Z547,(R u82 Z1334 82),(R Z2538 u97 97),Z3873⟩,⟨Z777,Z1516,Z2805,(R Z3962 u79 79)⟩,⟨(R u82 Z999 82),(R Z1877 u45 45),(R u128 Z3215 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4067 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1057,(R u98 Z1948 98),Z3339⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,Z1217,Z2240,Z3680⟩,⟨Z611,Z1400,(R Z2644 u123 123),Z3913⟩,⟨Z820,(R (R Z1631 u31 31) u64 64),Z2958,Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z2053,Z3462⟩,⟨(R u1 Z420 1),Z1265,(R (R u109 Z2327 109) u125 125),Z3773⟩,⟨Z652,Z1437,(R (R Z2721 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨(R u82 Z906 82),Z1746,(R Z3012 u124 124),Z4009⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4117,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1132,(R u34 Z2132 34),Z3528⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),(R Z2381 u112 112),Z3831⟩,⟨Z717,(R Z1498 u125 125),Z2767,(R Z3949 u103 103)⟩,⟨Z961,(R u98 Z1828 98),(R u59 Z3079 59),Z4029⟩⟩,⟨⟨⟨Z288,Z4144,Z288,Z288⟩,Z1189,(R u59 Z2190 59),Z3613⟩,⟨(R Z559 u79 79),(R u59 Z1350 59),(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨Z781,Z1529,Z2878,(R Z3966 u79 79)⟩,⟨(R u82 Z1009 82),(R u109 Z1898 109),Z3222,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4073,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,(R (R Z1982 u47 47) u55 55),Z3418⟩,⟨⟨Z395,Z4166,Z395,Z395⟩,Z1224,Z2253,Z3688⟩,⟨Z615,Z1407,Z2652,Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),(R u128 Z1651 128),(R Z2962 u123 123),Z3991⟩⟩,⟨⟨⟨Z184,(R Z4103 u103 103),Z184,Z184⟩,Z1100,(R (R Z2062 u103 103) u112 112),Z3467⟩,⟨(R u65 Z443 65),Z1273,Z2342,Z3801⟩,⟨(R u109 Z664 109),Z1455,Z2732,Z3935⟩,⟨(R u82 Z912 82),Z1780,(R u63 (R u59 Z3024 59) 63),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3540⟩,⟨Z518,(R u82 Z1319 82),(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨Z721,Z1502,Z2781,Z3954⟩,⟨Z966,(R u98 Z1838 98),Z3091,Z4033⟩⟩,⟨⟨⟨Z305,Z4148,Z305,Z305⟩,Z1196,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z588,(R u59 Z1361 59),(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79)⟩,⟨Z785,Z1535,(R (R Z2884 u55 55) u64 64),(R (R Z3972 u79 79) u112 112)⟩,⟨Z1021,(R u34 Z1910 34),(R u128 (R u127 Z3299 127) 128),(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4077 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1071,Z2013,Z3428⟩,⟨Z402,Z1228,(R u109 Z2307 109),Z3758⟩,⟨Z619,Z1413,Z2671,Z3921⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),Z2971,Z3996⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4108 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R u109 Z2096 109),Z3493⟩,⟨(R u65 Z450 65),Z1282,(R Z2354 u45 45),Z3809⟩,⟨Z694,(R (R Z1473 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3939⟩,⟨Z941,(R (R Z1794 u97 97) u103 103),(R u63 (R u59 Z3031 59) 63),Z4018⟩⟩,⟨⟨⟨Z244,(R Z4135 u112 112),Z244,Z244⟩,(R Z1178 u119 119),(R u98 Z2157 98),Z3560⟩,⟨Z536,(R u82 Z1328 82),Z2512,Z3860⟩,⟨(R (R Z747 u31 31) u47 47),Z1509,Z2788,Z3958⟩,⟨(R u18 Z982 18),Z1850,(R (R Z3199 u61 61) u64 64),(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z314,Z4153,Z314,Z314⟩,Z1202,Z2223,Z3632⟩,⟨Z594,Z1381,(R u59 Z2602 59),Z3902⟩,⟨Z792,Z1548,(R u128 Z2903 128),(R Z3976 u79 79)⟩,⟨Z1032,(R u34 Z1922 34),Z3319,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4063 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u98 Z1942 98),Z3328⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4158,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1214,Z2233,Z3651⟩,⟨Z606,(R (R Z1392 u95 95) u123 123),Z2636,(R Z3909 u112 112)⟩,⟨Z814,(R (R Z1628 u31 31) u64 64),(R u59 Z2927 59),Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2025,Z3452⟩,⟨(R u1 Z408 1),Z1259,(R (R u109 Z2324 109) u111 111),Z3764⟩,⟨(R Z643 u45 45),Z1426,Z2700,Z3926⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),Z2997,Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4113 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R Z2114 u97 97),Z3505⟩,⟨Z497,(R u18 Z1290 18),(R u109 Z2365 109),Z3827⟩,⟨Z714,(R (R Z1495 u95 95) u125 125),Z2755,Z3945⟩,⟨Z952,(R u34 Z1813 34),(R u59 Z3073 59),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z281,(R Z4140 u112 112),Z281,Z281⟩,Z1184,Z2170,Z3595⟩,⟨Z548,Z1337,(R Z2539 u97 97),Z3874⟩,⟨Z778,Z1525,Z2859,(R Z3963 u79 79)⟩,⟨(R u82 Z1000 82),(R u109 Z1886 109),(R u128 Z3216 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R u98 Z1950 98),Z3341⟩,⟨⟨Z382,(R Z4163 u124 124),Z382,Z382⟩,Z1218,Z2241,Z3682⟩,⟨Z612,Z1401,(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨(R (R Z825 u79 79) u112 112),(R u128 Z1645 128),(R (R Z2959 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),Z2056,Z3463⟩,⟨(R u1 Z423 1),Z1267,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3774⟩,⟨(R u109 Z653 109),(R Z1444 u124 124),(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨(R u82 Z907 82),Z1751,(R Z3017 u124 124),Z4010⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2135 34),Z3536⟩,⟨Z512,(R u18 Z1305 18),Z2446,Z3832⟩,⟨Z718,(R (R Z1499 u95 95) u125 125),Z2776,Z3950⟩,⟨Z962,(R u98 Z1829 98),(R u59 Z3080 59),Z4030⟩⟩,⟨⟨⟨Z293,Z4145,Z293,Z293⟩,Z1190,Z2200,Z3614⟩,⟨(R Z560 u79 79),(R u59 Z1351 59),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z782,Z1532,(R (R Z2880 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨(R u82 Z1010 82),(R (R Z1901 u97 97) u103 103),(R Z3228 u125 125),(R Z4048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R (R Z1983 u47 47) u55 55),Z3422⟩,⟨⟨Z399,(R Z4167 u124 124),Z399,Z399⟩,Z1225,Z2258,Z3730⟩,⟨Z616,Z1410,Z2664,Z3918⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1653 u95 95),(R (R Z2964 u123 123) u125 125),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z185,(R (R Z4105 u103 103) u112 112),Z185,Z185⟩,(R u82 Z1103 82),Z2064,Z3488⟩,⟨(R u65 Z446 65),Z1274,Z2343,Z3803⟩,⟨(R Z665 u79 79),(R (R Z1469 u31 31) u61 61),Z2733,Z3936⟩,⟨(R u82 Z914 82),Z1781,(R u63 (R u59 Z3025 59) 63),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4122 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1158,(R u98 Z2151 98),Z3542⟩,⟨Z519,(R u82 Z1322 82),(R (R Z2460 u47 47) u64 64),Z3855⟩,⟨Z722,Z1503,Z2782,Z3955⟩,⟨Z970,(R u98 Z1839 98),(R Z3097 u64 64),Z4034⟩⟩,⟨⟨⟨Z308,(R Z4149 u124 124),Z308,Z308⟩,Z1198,(R Z2220 u123 123),Z3618⟩,⟨Z590,Z1369,(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z786,Z1538,(R u128 Z2896 128),(R Z3973 u79 79)⟩,⟨Z1023,(R u34 Z1912 34),(R u128 (R (R Z3316 u112 112) u124 124) 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4078,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,Z2016,Z3434⟩,⟨Z403,Z1231,(R u109 Z2309 109),Z3759⟩,⟨Z620,Z1418,Z2679,Z3922⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1719 34),Z2972,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4109 u103 103),Z194,Z194⟩,(R u82 Z1113 82),(R u109 Z2102 109),Z3495⟩,⟨(R u65 Z452 65),Z1285,(R u109 Z2361 109),Z3813⟩,⟨Z695,Z1478,(R (R Z2748 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z948,(R (R Z1795 u97 97) u103 103),(R u63 (R u59 Z3035 59) 63),Z4019⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4136 u112 112),(R Z269 u2 2),(R Z269 u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3582⟩,⟨Z541,(R u82 Z1329 82),Z2513,Z3861⟩,⟨(R (R Z748 u31 31) u47 47),Z1510,Z2795,(R Z3959 u124 124)⟩,⟨(R u18 Z985 18),Z1852,(R (R Z3200 u61 61) u64 64),Z4039⟩⟩,⟨⟨⟨Z320,Z4154,Z320,Z320⟩,Z1210,Z2224,Z3635⟩,⟨Z595,(R Z1388 u95 95),(R u59 Z2603 59),Z3903⟩,⟨Z793,Z1551,(R Z2908 u119 119),(R Z3977 u79 79)⟩,⟨Z1038,(R u98 Z1932 98),Z3321,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
