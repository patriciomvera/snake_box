import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2095307 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (lf 12550791339) (lf 44535523123217) (lf 109412288176133265261412394)) (node (node (lf 43433863553039) (lf 119857237147676) (lf 43433863553039) (lf 43433863553039)) (lf 93696104730989123407855654) (lf 47834326425623) (lf 2023607)) (node (node (lf 3691175943) (lf 1982531) (lf 3691175943) (lf 3691175943)) (lf 516143) (lf 122610379350171) (lf 3285391)) (node (lf 121506840682651) (lf 58829979639883) (lf 14967070935) (lf 3277117))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 14027432081) (lf 139104127639757)) (node (node (lf 927837190347636870) (lf 16643981347) (lf 927837190347636870) (lf 927837190347636870)) (lf 66524279136297) (lf 9076770979996205891734) (lf 8389615723)) (node (node (lf 48930482233367) (lf 14362124374) (lf 48930482233367) (lf 48930482233367)) (lf 630857) (lf 68725718605909) (lf 3522833)) (node (lf 2214830105) (lf 8634058123378647646346) (lf 123710025179345) (lf 3490127))) (node (node (node (lf 109961364447366) (lf 117657408552976) (lf 109961364447366) (lf 109961364447366)) (lf 11745411214) (lf 133605092909203) (lf 134706483716307)) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (lf 94902964506261946789871642) (lf 136903762043093) (lf 139104664527069)) (node (node (lf 1269787) (lf 15704342629) (lf 1269787) (lf 1269787)) (lf 118211393167559) (lf 139103053766869) (lf 3490079)) (node (lf 123705863905425) (lf 15906611405) (lf 860261) (lf 3473755))) (node (node (node (lf 13624369291) (lf 117657945423896) (lf 13624369291) (lf 13624369291)) (lf 3825639475) (lf 16443416787) (lf 139104933028053)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 1423205656064065564) (lf 8265118743802991411352) (lf 974911)) (node (lf 102814874558611) (lf 5436416009) (lf 9298154428528259072156) (lf 3244337)) (node (lf 12282355879) (lf 100949364644899552838074382) (lf 135255501095078) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 15772115115) (lf 12396644407632502292552) (lf 130307900137643)) (node (node (lf 3154239495) (lf 16241623068) (lf 3154239495) (lf 3154239495)) (lf 101717107957927) (lf 103367511432038939215151126) (lf 66528305946681)) (node (node (lf 118207768879251) (lf 16912449603) (lf 118207768879251) (lf 118207768879251)) (lf 1540256) (lf 122610245066907) (lf 3449251)) (node (lf 8117414157133615890572) (lf 99740291179273090748661770) (lf 1843297) (lf 3195205))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 15101206673) (lf 1941709)) (node (node (lf 82209907356971112272592904) (lf 11677491246) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12416639129) (lf 53332287348821) (lf 8255266875)) (node (node (lf 84628054252200188107210760) (lf 138552827412566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1646787) (lf 68725987057749) (lf 3424537)) (node (lf 6509830169) (lf 7315497035) (lf 123709890961569) (lf 3162451))) (node (node (node (lf 5033271307) (lf 128652524994576) (lf 5033271307) (lf 5033271307)) (lf 1466419) (lf 1744981) (lf 1108019665061036242)) (node (node (lf 5570256915) (lf 119858981978166) (lf 5570256915) (lf 5570256915)) (lf 94905178124557991190806554) (lf 123709622509721) (lf 139104597278908)) (node (node (lf 6107144219) (lf 16242262122) (lf 6107144219) (lf 6107144219)) (lf 14430101703) (lf 139103053766813) (lf 3227941)) (node (lf 319523) (lf 61028331806795) (lf 15638225095) (lf 3318163))) (node (node (node (lf 1207006482650996746) (lf 128653061865496) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 4094107701) (lf 14564368533) (lf 138555110105300)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 12685107357) (lf 67626206978131) (lf 115457138689183988937637950)) (node (lf 120409073885339) (lf 15638012103) (lf 6510338135) (lf 3326259)) (node (lf 3288670247) (lf 114912858267791) (lf 2040041) (lf 3457387)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 129204361715851) (lf 114912858316945) (lf 129207784521898)) (node (node (lf 81605370723237347941498886) (lf 12214255651) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1107986675685277846) (lf 119311441748167) (lf 113643749955258445145505848)) (node (node (lf 118209782145171) (lf 123159127523406) (lf 118209782145171) (lf 118209782145171)) (lf 581699) (lf 999920078253801626) (lf 3383707)) (node (lf 6375563279) (lf 129207314784459) (lf 106390194929471084095537232) (lf 3342661))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 91276186993368266130636814) (lf 47834460741651) (lf 7449731119)) (node (node (lf 114909770817679) (lf 119858445107246) (lf 114909770817679) (lf 114909770817679)) (lf 136351858475160) (lf 53332287348761) (lf 68727732084829)) (node (node (lf 119309428007063) (lf 16242131034) (lf 119309428007063) (lf 119309428007063)) (lf 1745097) (lf 68725987057693) (lf 3326235)) (node (lf 53328528777233) (lf 7315628109) (lf 1013431976714698912) (lf 3359063))) (node (node (node (lf 2885902347) (lf 85772107743256) (lf 2885902347) (lf 2885902347)) (lf 11289668610479358230546) (lf 5704933397) (lf 2007157)) (node (node (lf 14161191059) (lf 16241836086) (lf 14161191059) (lf 14161191059)) (lf 103366643826858) (lf 136904298930389) (lf 1056879)) (node (node (lf 3959644179) (lf 16913416316) (lf 3959644179) (lf 3959644179)) (lf 7896134315035445444742) (lf 123709890863261) (lf 3211559)) (node (lf 434217) (lf 61028331806735) (lf 15637995687) (lf 3490145))) (node (node (node (lf 1171471) (lf 10469269532) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 1761367) (lf 7986667575)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 2072765) (lf 67626072694811) (lf 8658067553)) (node (lf 981886983818403986) (lf 15638143177) (lf 6376087631) (lf 3506487)) (node (lf 7046897705) (lf 999913480378728646) (lf 1925227) (lf 3309933)))) (node (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 1548429) (lf 123709085573265) (lf 1639378441399468108)) (node (node (lf 113811198697611) (lf 14630469667) (lf 113811198697611) (lf 113811198697611)) (lf 1515577) (lf 118211661586583) (lf 1121531563521933528)) (node (node (lf 963870386017198214) (lf 136353267253326) (lf 963870386017198214) (lf 963870386017198214)) (lf 1630403) (lf 53332555817045) (lf 3244301)) (node (lf 10551960982613844508686) (lf 129206509461643) (lf 106390194929471083827036192) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 102264245534736) (lf 22541666230281) (lf 22541666230281)) (lf 91277957943849737030778894) (lf 133605092925651) (lf 1933544)) (node (node (lf 936836693155217544) (lf 16241770542) (lf 936836693155217544) (lf 936836693155217544)) (lf 33539064422427) (lf 66526963769417) (lf 114852675792889672658419804)) (node (node (lf 119309428072601) (lf 128657893703776) (lf 119309428072601) (lf 119309428072601)) (lf 47834058006599) (lf 123709890978005) (lf 3359007)) (node (lf 10805813393) (lf 15906480331) (lf 1594329250314862626) (lf 3539287))) (node (node (node (lf 10403045515) (lf 102264782405656) (lf 10403045515) (lf 10403045515)) (lf 133603213598867) (lf 6241820693) (lf 13724936101521842143284)) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 123709622395033) (lf 1007727)) (node (lf 6107389979) (lf 7047028807) (lf 9298167940976811344076) (lf 3440943)) (node (lf 30239724199943) (lf 61028197523471) (lf 16577519783) (lf 3309923))) (node (node (node (lf 25839664226311) (lf 10469531676) (lf 25839664226311) (lf 25839664226311)) (lf 65424633258023) (lf 65426915254343) (lf 2023667)) (node (node (lf 5838675991) (lf 15033172035) (lf 5838675991) (lf 5838675991)) (lf 4228341807) (lf 104576584825608357357895706) (lf 3187075)) (node (lf 51129237069845) (lf 1663051) (lf 778319) (lf 3440955)) (node (lf 58827831894059) (lf 1712209) (lf 61030076604459) (lf 3309935))))) (node (node (node (node (node (lf 155659) (lf 3342709) (lf 155659) (lf 155659)) (lf 11745452171) (lf 53331750412305) (lf 109412288176132714901618730)) (node (node (lf 3154239499) (lf 123155772080156) (lf 3154239499) (lf 3154239499)) (lf 93696104730989123407855638) (lf 65426781003799) (lf 16577650871)) (node (node (lf 5838659591) (lf 1982659) (lf 5838659591) (lf 5838659591)) (lf 12685090977) (lf 121510733439179) (lf 3293443)) (node (lf 121508719763613) (lf 50033081278475) (lf 14967070927) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (lf 26941189349415) (lf 15101206729) (lf 16980484331)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 66524279136281) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 48932092911641) (lf 128657222615126) (lf 48932092911641) (lf 48932092911641)) (lf 696393) (lf 51133398294557) (lf 3178773)) (node (lf 2214830097) (lf 1679437) (lf 123710025179297) (lf 3539279))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (lf 96218677297294) (lf 133605361344659) (lf 134706483716275)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665770) (lf 119311441764505) (lf 139104664395965)) (node (node (lf 1946378259) (lf 1982565) (lf 1946378259) (lf 1946378259)) (lf 13893181639) (lf 121510733455517) (lf 3522847)) (node (lf 15100813465) (lf 14832738445) (lf 893029) (lf 3490139))) (node (node (node (lf 13624500363) (lf 119856968712216) (lf 13624500363) (lf 13624500363)) (lf 4094074931) (lf 14295916693) (lf 138555110105330)) (node (node (lf 29139004497941) (lf 12483076154) (lf 29139004497941) (lf 29139004497941)) (lf 1548475) (lf 9150562459341049888920) (lf 909407)) (node (lf 120407060603027) (lf 7047028745) (lf 9298167940976408625308) (lf 3162419)) (node (lf 11745419399) (lf 122609573945547) (lf 135255098441894) (lf 3359083)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 15771984011) (lf 12396644407632368042000) (lf 129758144512202)) (node (node (lf 5301723143) (lf 136349911810076) (lf 5301723143) (lf 5301723143)) (lf 101717107957911) (lf 103367511432038939215052822) (lf 113643749955258445950943320)) (node (node (lf 100615582834823) (lf 16913031292) (lf 100615582834823) (lf 100615582834823)) (lf 1507488) (lf 122610245001371) (lf 3482023)) (node (lf 2214813711) (lf 120410416455883) (lf 53332555800657) (lf 3227973))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (lf 61026049810471) (lf 8265082710607389065360) (lf 16980484301)) (node (node (lf 82209907429036952849072140) (lf 13087653934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16711622839) (lf 48934106603545) (lf 8255135803)) (node (node (lf 84628054252200188107194376) (lf 123159932829786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1679555) (lf 53332555767837) (lf 3490073)) (node (lf 6509830161) (lf 6241787981) (lf 123709890896033) (lf 3277139))) (node (node (node (lf 1812062219) (lf 16241524752) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 5973385299) (lf 1108019665061036210)) (node (node (lf 5570453523) (lf 123157516910646) (lf 5570453523) (lf 5570453523)) (lf 103916399648923) (lf 136903762043081) (lf 139104060407996)) (node (node (lf 32437539397651) (lf 136355146301546) (lf 32437539397651) (lf 32437539397651)) (lf 118211393151111) (lf 139103322218709) (lf 3260709)) (node (lf 352291) (lf 44535523139599) (lf 15638225063) (lf 3375457))) (node (node (node (lf 1207006483456303114) (lf 16241590296) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 7852204085) (lf 16443482325) (lf 2023543)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 16980091067) (lf 51133398278171) (lf 2023647)) (node (lf 120409073868947) (lf 14564335817) (lf 6510338127) (lf 3359031)) (node (lf 2751782921) (lf 122609573945487) (lf 1908937) (lf 3506539)))) (node (node (node (node (lf 106662426919046) (lf 3219847) (lf 106662426919046) (lf 106662426919046)) (lf 1548459) (lf 123709085573321) (lf 1941613)) (node (node (lf 96216999387275) (lf 12482723875) (lf 96216999387275) (lf 96216999387275)) (lf 9076626847213796245654) (lf 119311441748119) (lf 113643749955257345633878072)) (node (node (lf 118209782145159) (lf 13825253454) (lf 118209782145159) (lf 118209782145159)) (lf 614467) (lf 990912328639266970) (lf 3391755)) (node (lf 6375530511) (lf 129206375243915) (lf 106389051217826615441096736) (lf 3162439))) (node (node (node (lf 13355901063) (lf 9663963152) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122169894) (lf 50033618214931) (lf 1648378493627121710)) (node (node (lf 7674566190327676371080) (lf 123156980039726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1531963) (lf 66526426882073) (lf 68727329366109)) (node (node (lf 101715631349909) (lf 136354072559706) (lf 101715631349909) (lf 101715631349909)) (lf 1745101) (lf 68725718491165) (lf 3391773)) (node (lf 88521223381137) (lf 7315496973) (lf 1013431976446263456) (lf 3408215))) (node (node (node (lf 5033385995) (lf 10200834072) (lf 5033385995) (lf 5033385995)) (lf 102816619585683) (lf 7852466261) (lf 68727597867093)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 103366643826842) (lf 123709622493337) (lf 1056863)) (node (node (lf 6107127827) (lf 138555109113976) (lf 6107127827) (lf 6107127827)) (lf 1646665) (lf 139103322218653) (lf 3309863)) (node (lf 1315106070263562274) (lf 61028197556295) (lf 16577749191) (lf 3514795))) (node (node (node (lf 1140973579) (lf 95667980976156) (lf 1140973579) (lf 1140973579)) (lf 31339772796967) (lf 48934106587207) (lf 16712130803)) (node (node (lf 1677910035) (lf 14362894422) (lf 1677910035) (lf 1677910035)) (lf 16980091037) (lf 104576584825608357357961290) (lf 8658034785)) (node (lf 981886983818403978) (lf 14564270217) (lf 778331) (lf 3522871)) (node (lf 7046766601) (lf 999913480378728590) (lf 61030211084363) (lf 3342701)))) (node (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 1941693) (lf 14027448465) (lf 16980484331)) (node (node (lf 113811198697607) (lf 15033172003) (lf 113811198697607) (lf 113811198697607)) (lf 31339772813337) (lf 135804116164759) (lf 1121531563521933496)) (node (node (lf 963870385950048390) (lf 138552290541646) (lf 963870385950048390) (lf 963870385950048390)) (lf 1663171) (lf 53332555817037) (lf 3326221)) (node (lf 10551960982613844475918) (lf 129207314768011) (lf 123710025212121) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 9664225296) (lf 40133852274697) (lf 40133852274697)) (lf 96218744414351) (lf 133605361361107) (lf 1933520)) (node (node (lf 1204243) (lf 136351119769646) (lf 1204243) (lf 1204243)) (lf 67624059232299) (lf 53332287234073) (lf 114852675792889672658419772)) (node (node (lf 119309428007049) (lf 16242180192) (lf 119309428007049) (lf 119309428007049)) (lf 47834057990151) (lf 123709890977997) (lf 3408159)) (node (lf 123705863938193) (lf 13758980237) (lf 16309379299) (lf 3359067))) (node (node (node (lf 11476787339) (lf 10201096216) (lf 11476787339) (lf 11476787339)) (lf 102266796662930) (lf 7852433429) (lf 139104933028083)) (node (node (lf 14161240211) (lf 113262180548666) (lf 14161240211) (lf 14161240211)) (lf 33539064504349) (lf 136904298930329) (lf 1007711)) (node (lf 50031738707987) (lf 4899528713) (lf 8265136760400524181660) (lf 3457327)) (node (lf 10846892702916925472774) (lf 100949364644900102929465414) (lf 135255501324486) (lf 3342691))) (node (node (node (lf 43431850270727) (lf 13087506460) (lf 43431850270727) (lf 43431850270727)) (lf 65424633258007) (lf 48934106488855) (lf 16577880279)) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (lf 516155) (lf 104576584825607806998102042) (lf 3195139)) (node (lf 85837127537679366701088780) (lf 50033081294923) (lf 15101321435) (lf 3473723)) (node (lf 58827026554891) (lf 53331750412365) (lf 67627146371115) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3252619) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15772016811) (lf 53331750395921) (lf 130307900334283)) (node (node (lf 5301723147) (lf 10469810204) (lf 5301723147) (lf 5301723147)) (lf 93696104730989123407757334) (lf 65426780905495) (lf 2039929)) (node (node (lf 5838921751) (lf 16643981379) (lf 5838921751) (lf 5838921751)) (lf 1540280) (lf 121510733439131) (lf 3326211)) (node (lf 8117414157133615939732) (lf 58829174300683) (lf 14967038159) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (lf 61026184060971) (lf 123709085524113) (lf 16980484301)) (node (node (lf 44531361882121) (lf 100067235512366) (lf 44531361882121) (lf 44531361882121)) (lf 66524279119897) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 84628054144109948558278664) (lf 16242098262) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 696397) (lf 51133398229021) (lf 3293461)) (node (lf 6509830173) (lf 5436448843) (lf 123710025113761) (lf 3244369))) (node (node (node (lf 1006739467) (lf 123154966773776) (lf 1006739467) (lf 1006739467)) (lf 26941189333009) (lf 8043744303020015894674) (lf 134706483585203)) (node (node (lf 5570224147) (lf 113261912113206) (lf 5570224147) (lf 5570224147)) (lf 94905178124558541550665754) (lf 123709622509769) (lf 139104597410012)) (node (node (lf 1946378251) (lf 16643981413) (lf 1946378251) (lf 1946378251)) (lf 14430052551) (lf 139103053766861) (lf 3178789)) (node (lf 15100813457) (lf 1695823) (lf 958565) (lf 3539291))) (node (node (node (lf 15944059559947) (lf 123155503644696) (lf 15944059559947) (lf 15944059559947)) (lf 3557187605) (lf 14832836821) (lf 136355885498580)) (node (node (lf 46731190542357) (lf 128655343566906) (lf 46731190542357) (lf 46731190542357)) (lf 12685107357) (lf 9150593986187708924056) (lf 909375)) (node (lf 102814874558603) (lf 14027399367) (lf 1826911) (lf 3277107)) (node (lf 12282290311) (lf 114912858300559) (lf 1908841) (lf 3391851)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 123709085573325) (lf 129758144512170)) (node (node (lf 43433863536647) (lf 138548935098396) (lf 43433863536647) (lf 43433863536647)) (lf 101717107859607) (lf 103367511432038389123694614) (lf 113643749955258445950943288)) (node (node (lf 118207768879239) (lf 117661569302606) (lf 118207768879239) (lf 118207768879239)) (lf 12617973920) (lf 999920078253867210) (lf 3514795)) (node (lf 2214780943) (lf 129206509478091) (lf 53332555800609) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3309953) (lf 11208351879) (lf 11208351879)) (lf 61026049810447) (lf 1728595) (lf 7449960527)) (node (node (lf 88520417992841) (lf 113261375242286) (lf 88520417992841) (lf 88520417992841)) (lf 136901614297241) (lf 53332287348809) (lf 13946297033705294348346)) (node (node (lf 101715631349911) (lf 14630559834) (lf 101715631349911) (lf 101715631349911)) (lf 1745091) (lf 68725987057741) (lf 3522841)) (node (lf 18143888220177) (lf 7315529805) (lf 1013431976714764496) (lf 3293523))) (node (node (node (lf 2885804043) (lf 136349106503696) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 6241820755) (lf 1108019665060905138)) (node (node (lf 10134659219) (lf 12214640694) (lf 10134659219) (lf 10134659219)) (lf 103916399583387) (lf 119311441666201) (lf 1056891)) (node (node (lf 32437539397643) (lf 138554169589866) (lf 32437539397643) (lf 32437539397643)) (lf 13893165191) (lf 123709890928797) (lf 3309861)) (node (lf 417827) (lf 61028331806791) (lf 16577798343) (lf 3408225))) (node (node (node (lf 10537279629) (lf 136349643374616) (lf 10537279629) (lf 10537279629)) (lf 7852236853) (lf 16443416725) (lf 8121147479)) (node (node (lf 116558434312338) (lf 13825065027) (lf 116558434312338) (lf 116558434312338)) (lf 139100906021021) (lf 67626206978075) (lf 2015454)) (node (lf 120409073868939) (lf 15638077641) (lf 794719) (lf 3408183)) (node (lf 3825606697) (lf 122609439694991) (lf 16712016073) (lf 3539307)))) (node (node (node (node (lf 1105927) (lf 3309947) (lf 1105927) (lf 1105927)) (lf 1400973) (lf 14027448521) (lf 68726792478797)) (node (node (lf 96216999387271) (lf 13825064995) (lf 96216999387271) (lf 96216999387271)) (lf 1107986675685179542) (lf 122609976631495) (lf 136905641238745)) (node (node (lf 819738705199775878) (lf 128656685744206) (lf 819738705199775878) (lf 819738705199775878)) (lf 680003) (lf 999919527894007962) (lf 3457291)) (node (lf 10551960966120767406094) (lf 129207314800843) (lf 106390194929471084095537184) (lf 3211591))) (node (node (node (lf 13356032135) (lf 95667175669776) (lf 13356032135) (lf 13356032135)) (lf 91277957943850287122169870) (lf 12470386349580669698066) (lf 15906709713)) (node (node (lf 936828446616682632) (lf 11677769774) (lf 936828446616682632) (lf 936828446616682632)) (lf 33539064487979) (lf 66526963769429) (lf 68727329235005)) (node (node (lf 119309428007061) (lf 138553095848026) (lf 119309428007061) (lf 119309428007061)) (lf 116561924391106) (lf 105181121517887267174711324) (lf 3490077)) (node (lf 10805813401) (lf 14027432139) (lf 1013430876934635680) (lf 3424599))) (node (node (node (lf 80396297311661228071944203) (lf 95667712540696) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 133603213631667) (lf 5973385237) (lf 68727597867061)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (lf 103366643761306) (lf 136903762026649) (lf 1056831)) (node (lf 3959644171) (lf 5436416071) (lf 139103053717661) (lf 3326251)) (node (lf 1368103) (lf 43435743043599) (lf 16577749159) (lf 3539297))) (node (node (node (lf 43431850270731) (lf 100066027552796) (lf 43431850270731) (lf 43431850270731)) (lf 31339772796951) (lf 65426915254355) (lf 2040055)) (node (node (lf 1677910023) (lf 14630469699) (lf 1677910023) (lf 1677910023)) (lf 16980091037) (lf 104575551798932480008470554) (lf 1729453183732744288)) (node (lf 981886983751221386) (lf 15638012041) (lf 6376054863) (lf 3359035)) (node (lf 1400875) (lf 999913480378695822) (lf 61030211084331) (lf 3211631)))) (node (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (lf 1941645) (lf 15101206733) (lf 15906726093)) (node (node (lf 783705509597364358) (lf 15704342563) (lf 783705509597364358) (lf 783705509597364358)) (lf 66524279136309) (lf 9076798002144061571270) (lf 1121531563521802424)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 1728707) (lf 68725987057755) (lf 3244303)) (node (lf 10551960982613441822734) (lf 8043708269824413548682) (lf 123710025212113) (lf 3408207))) (node (node (node (lf 83572548509830) (lf 13087408144) (lf 83572548509830) (lf 83572548509830)) (lf 11745444006) (lf 133605361377491) (lf 1900752)) (node (node (lf 1543675923) (lf 138550143057966) (lf 1543675923) (lf 1543675923)) (lf 67624059232283) (lf 66526963769369) (lf 114852675792889672658288700)) (node (node (lf 7969714099905612644488) (lf 136354475212896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12027628456416746422278) (lf 139103322218715) (lf 3440927)) (node (lf 15100813469) (lf 14832771277) (lf 133056612294850) (lf 3391835))) (node (node (node (lf 13624270987) (lf 13087473688) (lf 13624270987) (lf 13624270987)) (lf 133053390700723) (lf 14564368595) (lf 136905641320661)) (node (node (lf 14161436819) (lf 117660227125306) (lf 14161436819) (lf 14161436819)) (lf 68723570860085) (lf 136903761928345) (lf 1007679)) (node (lf 50031738707979) (lf 5973352521) (lf 9298167940976811344028) (lf 3506479)) (node (lf 10846928731713944436742) (lf 100949364644900102929465358) (lf 135255501324454) (lf 3211625))) (node (node (node (lf 3154255887) (lf 113260167282716) (lf 3154255887) (lf 3154255887)) (lf 65424633159703) (lf 65426915254295) (lf 16577880247)) (node (node (lf 3691175955) (lf 15704342595) (lf 3691175955) (lf 3691175955)) (lf 4228309039) (lf 122610379350227) (lf 3227907)) (node (lf 85837127663781805736280084) (lf 58829174317131) (lf 15101321431) (lf 3506491)) (node (lf 58827831861259) (lf 44535523155985) (lf 109412288176133265261609034) (lf 3178869))))) (node (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (lf 12550758539) (lf 53331750363153) (lf 130307900334251)) (node (node (lf 43433863536651) (lf 128653330300956) (lf 43433863536651) (lf 43433863536651)) (lf 93696104730988573316399126) (lf 103367511432038939215151174) (lf 66528440393817)) (node (node (lf 100615582834835) (lf 16644595832) (lf 100615582834835) (lf 100615582834835)) (lf 12617973920) (lf 122610245066955) (lf 3350935)) (node (lf 8117414155484147122316) (lf 58829979607051) (lf 1008928926708973774) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (lf 61026184060967) (lf 14027399313) (lf 2072813)) (node (node (lf 82208726765350394861289480) (lf 102266258800686) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 66524279021593) (lf 1777753) (lf 8255266907)) (node (node (lf 84628054252200188107210772) (lf 136353804124246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11953940565911115726914) (lf 68725718605853) (lf 3375385)) (node (lf 2214797329) (lf 6241755211) (lf 123709890961617) (lf 3293521))) (node (node (node (lf 2885787659) (lf 9664503824) (lf 2885787659) (lf 2885787659)) (lf 167129056083984) (lf 8929188018558074372242) (lf 133605898215603)) (node (node (lf 3422773267) (lf 117659958689846) (lf 3422773267) (lf 3422773267)) (lf 94905178124558541550600218) (lf 136904298930391) (lf 139104597409980)) (node (node (lf 3959660571) (lf 16912449637) (lf 3959660571) (lf 3959660571)) (lf 13490512007) (lf 121510733389981) (lf 3195173)) (node (lf 1008894837687255184) (lf 44535523139655) (lf 16577798371) (lf 3244381))) (node (node (node (lf 42333143965709) (lf 10201374744) (lf 42333143965709) (lf 42333143965709)) (lf 7852171315) (lf 16443449557) (lf 138554908754132)) (node (node (lf 10182981059645553156114) (lf 16241868858) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16980091067) (lf 1794139) (lf 778303)) (node (lf 120407060603019) (lf 14564270279) (lf 6510338139) (lf 3309875)) (node (lf 100067236438150) (lf 122609573945543) (lf 1621353596925313064) (lf 3441003)))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (lf 129205167055019) (lf 14027448525) (lf 129758144315562)) (node (node (lf 5301985295) (lf 11677319203) (lf 5301985295) (lf 5301985295)) (lf 1107986675685277862) (lf 122610110882003) (lf 113643749955258445950812216)) (node (node (lf 118209782161559) (lf 119860592590926) (lf 118209782161559) (lf 118209782161559)) (lf 1597507) (lf 999920078253867162) (lf 3547567)) (node (lf 1812127759) (lf 113813212455051) (lf 53332555735073) (lf 3293509))) (node (node (node (lf 13355835527) (lf 83572547584016) (lf 13355835527) (lf 13355835527)) (lf 61026049777679) (lf 50033618231379) (lf 7449960495)) (node (node (lf 114908697059465) (lf 117659421818926) (lf 114908697059465) (lf 114908697059465)) (lf 16711622809) (lf 66526963769431) (lf 2072701)) (node (node (lf 119307817394327) (lf 128657491050586) (lf 119307817394327) (lf 119307817394327)) (lf 1679561) (lf 53332555702301) (lf 3244315)) (node (lf 53328528777241) (lf 5436448781) (lf 1013431976714764448) (lf 3342675))) (node (node (node (lf 5033287691) (lf 138548129792016) (lf 5033287691) (lf 5033287691)) (lf 11289650596080848748562) (lf 7852433491) (lf 1108019114164240562)) (node (node (lf 12013707411) (lf 128655075131446) (lf 12013707411) (lf 12013707411)) (lf 846779546229620890) (lf 136903762043033) (lf 1056887)) (node (node (lf 50031738724379) (lf 16644980856) (lf 50031738724379) (lf 50031738724379)) (lf 14430036103) (lf 139103322218701) (lf 3326245)) (node (lf 811043) (lf 44535523106831) (lf 16577798311) (lf 3440993))) (node (node (node (lf 13758603405) (lf 138548666662936) (lf 13758603405) (lf 13758603405)) (lf 7852171285) (lf 9003002018649834406036) (lf 8121147447)) (node (node (lf 116558702747794) (lf 13826023502) (lf 116558702747794) (lf 116558702747794)) (lf 1548445) (lf 50033349713947) (lf 8658067577)) (node (lf 981870491076804746) (lf 14027399305) (lf 6376087639) (lf 3424567)) (node (lf 7046832169) (lf 122609439662223) (lf 16712016073) (lf 3244397)))) (node (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (lf 1941675) (lf 15101206735) (lf 1639370194860933196)) (node (node (lf 113811198713999) (lf 14362001443) (lf 113811198713999) (lf 113811198713999)) (lf 1107986125593821334) (lf 122609976631447) (lf 136905641238713)) (node (node (lf 963870386017198226) (lf 16242032718) (lf 963870386017198226) (lf 963870386017198226)) (lf 811075) (lf 1810525) (lf 3178765)) (node (lf 10551960982613844508694) (lf 120410416439435) (lf 106390194929471084095471648) (lf 3342663))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (lf 91277957943850287122137102) (lf 12470404363979179180050) (lf 15839592656)) (node (node (lf 936836693155233932) (lf 128654538260526) (lf 936836693155233932) (lf 936836693155233932)) (lf 33539064487963) (lf 53332287332377) (lf 68726792364093)) (node (node (lf 101715631349897) (lf 15033213024) (lf 101715631349897) (lf 101715631349897)) (lf 1630279) (lf 105181121531399715324264476) (lf 3522845)) (node (lf 123705863938201) (lf 14832738507) (lf 1859683) (lf 3490135))) (node (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (lf 133602945163411) (lf 7852499029) (lf 13724918087123332661300)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 102816283967642) (lf 136904298930377) (lf 1007735)) (node (lf 6107127819) (lf 5973286983) (lf 139103053652125) (lf 3408175)) (node (lf 30239724216359) (lf 61028197556239) (lf 15235342503) (lf 3162467))) (node (node (node (lf 1140973575) (lf 102265050841116) (lf 1140973575) (lf 1140973575)) (lf 30239992635415) (lf 48934106587159) (lf 16712130743)) (node (node (lf 3691192343) (lf 14631329882) (lf 3691192343) (lf 3691192343)) (lf 4228341815) (lf 104576584825608357357961242) (lf 3162371)) (node (lf 1286173) (lf 8560262142083443769480) (lf 778327) (lf 3391803)) (node (lf 32438747488267) (lf 999912930287337614) (lf 59930564976683) (lf 3285391)))) (node (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (lf 129754989936780) (lf 123709085556881) (lf 1941739)) (node (node (lf 927820697673220230) (lf 1982499) (lf 927820697673220230) (lf 927820697673220230)) (lf 31339772715033) (lf 9076798002144061571222) (lf 1121531562716496056)) (node (node (lf 48929945346069) (lf 123159664394326) (lf 48929945346069) (lf 48929945346069)) (lf 1859779) (lf 53332555816989) (lf 3457297)) (node (lf 1318945) (lf 8634004080183119200394) (lf 123710025212065) (lf 3457359))) (node (node (node (lf 109960827576454) (lf 113259361976336) (lf 109960827576454) (lf 109960827576454)) (lf 11745443982) (lf 120410953375891) (lf 15839592656)) (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 67623924949019) (lf 123709622509781) (lf 114852675792889672121417788)) (node (node (lf 7969822186296669536392) (lf 138553498501216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12027664485213765386246) (lf 123709890977949) (lf 3473695)) (node (lf 10805780625) (lf 15906513101) (lf 827491) (lf 3440987))) (node (node (node (lf 11476885643) (lf 113259898847256) (lf 11476885643) (lf 11476885643)) (lf 133053122240658) (lf 14832804051) (lf 139104664576213)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 9150593986187843240136) (lf 974959)) (node (lf 85232590957988797898440714) (lf 7047094345) (lf 9298167940976811278492) (lf 3522863)) (node (lf 100617059360903) (lf 100949364644900102929432590) (lf 127558517047462) (lf 3309929))) (node (node (node (lf 5301739535) (lf 117658213859356) (lf 5301739535) (lf 5301739535)) (lf 93694038668630720082395158) (lf 65426781003847) (lf 2023639)) (node (node (lf 5838659603) (lf 15705071722) (lf 5838659603) (lf 5838659603)) (lf 516151) (lf 122610379350219) (lf 3260675)) (node (lf 85837127663781805736280076) (lf 43435877294091) (lf 15101321423) (lf 3522875)) (node (lf 10994736874783047434250) (lf 53331750412361) (lf 109412288176133265261609002) (lf 3277173))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12724aac36b0669 0x208439c4957866e 0x256640587588e73 0xfca4adc05b0139) (w 0x202c40444118822 0x257e2dd85da92bb 0x1f3a4b0c4cd0669 0x16644b1c8091016)) (q (w 0x1f2a4b3c68f12cb 0x207c37449698e72 0x208440347118e22 0x25b641087ca92d7) (w 0x1f2c40fc821103d 0x16644b8c6e912df 0x1dd6410877492e7 0x1daa40fc81f100d))) (q (q (w 0xe54286496b92d6 0x25de01583f492eb 0xcd24bcc3b512a9 0x1c3c3a1438f871e) (w 0x42c0ef829492f7 0x25fe12a82d092fb 0x20aa4c0c8290dd1 0x1d0e3a186e90e1e)) (q (w 0x260e3ad87fb0e7d 0x261618d831f0c15 0x261e35386a911bd 0x22ba4c4c1590331) (w 0x234a4c5c8bb0cda 0x231a4c6c66d0ce2 0x263e4c689270cde 0x4a4c8c1f90469)))) (q (q (q (w 0x20443b1499384b2 0x74c12787450ec7 0x195416e86ba932b 0xefc31c49978dde) (w 0x17430749998c7a 0x81430f899b847e 0x267e4c18198933b 0xaee15d82bd0472)) (q (w 0xbfc0d480f70335 0x84c10b86c6857b 0x268e30d86369343 0x18e24d2c1c30b5d) (w 0x11744bc49a78bd2 0x144428785af0b62 0x196c32649a98af6 0xbcc17288ea9357))) (q (q (w 0x206440d87cc935b 0x26c620b85b2935f 0x4a4d9c67f0dd9 0x1f4c3e849b591e6) (w 0x1e7e3fd879e936f 0x1e824dcc4230b65 0x1c243b747a18fa6 0x26ee4b485968e13)) (q (w 0x1eea4dec56d032a 0x26fe3e587bb9042 0x270646f86a311d5 0x1dda4e1c70d0ef9) (w 0x271e39d89c59036 0x4a4e1c9c30f85 0x1eec40b49c991ee 0x273648580129397))))) (q (q (q (q (w 0x4a4e7c8fb0025 0x1c1c3c849d191b2 0xcd24e9c74f064e 0x16cc2a7854b0826) (w 0xd241f849d58b5e 0x209641286e893af 0xcd42a7840d0b61 0x15fc4ea84d909a6)) (q (w 0x153c2a5833493b3 0x2776178830893b7 0x8f24b0c4c312c1 0x19ec24e49df83c2) (w 0x1c2c3ad49e1887a 0x5cc00681708e17 0x5ce206833482e3 0x1d6e2bc85771219))) (q (q (w 0x278e18d831d0a19 0xa424f2c8210ed5 0x92416249e78d06 0x16fc2e185fc93d3) (w 0x27b6386877093d7 0x1ed24f7c741050a 0x27c639e87b59016 0x20843d849f38916)) (q (w 0x254a4fac8070f63 0x1cf24fbc9290cda 0x19bc46249f98e12 0x4a4fec91913f7) (w 0x1c3c3af49ff9186 0x2806101823e8ebf 0xa5a501c67111a9 0x151419a4a0583c2)))) (q (q (q (w 0x231c25788d2940f 0x1ec43e54a099196 0x206640d88189417 0x24f2506c70d0e81) (w 0x165a507c91f0cda 0x1d92386c70d0fa2 0x1c063a582510e02 0x23a23e8c787064d)) (q (w 0x263a508c8dd0cda 0x1d3a509c4c909b6 0x1bb2383c1d30e0e 0x164121474f8cfa) (w 0x285e32d869c942b 0xb4a50cc2e30609 0x17c1684a1b85ce 0xc742524a1d85a6))) (q (q (w 0x83c3074a1f8632 0x232c337893c9443 0x28964e2876c9447 0x16ec3064a27858a) (w 0x28ae2bf86ec9453 0x165a516c1e10481 0x20843cd4a2f8ad2 0x276a518c7cb0f37)) (q (w 0x206c3de4a338846 0x193a51bc7b3146b 0x105c48d4a398b76 0x230c51988d49477) (w 0x28f63cf873e9467 0x1bbc49e4a3f87be 0x1bcc4694a418de2 0x277449f4a439196)))))) (q (q (q (q (q (w 0x1dbe4ac876e948b 0x22ba4acca3f0335 0x17404e4a478aee 0xcd2524c3f507e2) (w 0x16c41f8831b076e 0x29364f9819a9497 0x261c47286ab125d 0x293e17d88a6930f)) (q (w 0x15e44564a518602 0x15dc2b9891c94a7 0x295e1cb850c94ab 0x23ca52cc1e10bc1) (w 0xc7c2f14a5b8aee 0x85c11e4a5d8632 0xb52530c63b14bf 0x4a50ac20d142a))) (q (q (w 0x23bc0094a639156 0x220c0a4892a94cb 0x264106823e94cf 0x29ae314863694d3) (w 0x1d04414c7d31051 0x29b63a1819a8e83 0x29be08382530521 0x29c61b583710c79)) (q (w 0x29ce45784af1175 0x29d6459862f1271 0x220c49f85271255 0x84c10d860e94ef) (w 0x1f8e41087e294f3 0x24ea1a6c34d07e9 0x29ee2b488218cf2 0x29f616f81f9058d)))) (q (q (q (w 0x1a423b6c81b0ed9 0xfe431d4a7f900e 0x19fc33c89249503 0x249a53dca7b1507) (w 0x1dbc1404a858cfe 0x2a1e40886f68edf 0x2a260e980050e8a 0x1a3a545c5e50d19)) (q (w 0xb641694a8d897a 0x19fc34088c6951f 0x2a1633a8a849523 0x1bde37c86f70009) (w 0x1aea37cc03307e9 0xc41204a938ca2 0xb0c5128286952b 0xa144b58690952f))) (q (q (w 0x23a40fc88ba92d7 0x2a6e20a83349533 0x1af2387c70f0efd 0xa8c347477f85be) (w 0x2a361518a8c953b 0x184254fc5310d71 0xfda550c05f00c2 0xdb42154aa3872a)) (q (w 0x1a42552c6390c76 0x186c3064aa792c6 0x2aae51282809553 0x281a556c61b0d89) (w 0x19443644a078a82 0x5ac2874aaf8a2e 0x2ace3fd87e89563 0x8fa55ac217047d))))) (q (q (q (q (w 0x7e43004ab78426 0x1f9640d87e49573 0x1b2a55dc461088d 0x1c3c1614abd8c26) (w 0x2b062f58636957f 0x1b2a561c6130c6d 0xc7428a4ac588d6 0x20443d44ac78636)) (q (w 0x1a3a564c7870f53 0x20443cc4acb8ca2 0x2b3620b85ac8f33 0x2e2567c5e50d21) (w 0xb9c364437386e6 0x2b4e0ea828495a3 0x145256ac3430bb5 0xd241fb4ad7887a))) (q (q (w 0x2b6e29d833495b3 0xcd256ec34107e1 0xcd256fc4bf098a 0x1db43de4ae189ae) (w 0x2b8e33386988edb 0x1a3a56dc53915b5 0x206c3ce4ae58966 0x2acc30047778eee)) (q (w 0x5ce209817295cf 0x1e1a574c41707e1 0x1e1e1938005150e 0x394070803b006e) (w 0x3860d681270252 0x2a1e125824d1511 0xcd2575c6c30cd1 0x16dc3254aed8846)))) (q (q (q (w 0x2bc612a829695df 0x74a579c25505ad 0x119c36249d393a6 0x2bde38782c495eb) (w 0x2be6456856b1165 0x15762ae83330abd 0x285a2afc46b0c91 0xb9c16a4a178ce6)) (q (w 0x2bf61ca83f095f7 0x1b6c36684b10b29 0x229403e883695ff 0x2c0e36488bc9603) (w 0x1c06133870103a5 0x2c161de83c30169 0x1b5c0cb89f10911 0x25a42ca4b078db6))) (q (q (w 0x143a585c1971613 0x2a32586c515076e 0x3e40cb4a8d8cde 0xb7c1634b0f8aee) (w 0x2c4e12a864e9623 0x66258ac81b0e75 0x107c2d84b17938e 0x207c3474b19838a)) (q (w 0x25c42ca481f8dd2 0x2c7651a88229637 0x147458fc6e909e6 0x4a2590c5670de2) (w 0x1e1a591c039054e 0x1782592c37b0706 0x1922593c36d06ca 0x271c1634b298b76))))))) (q (q (q (q (q (q (w 0x1b12595c147161e 0x1841cf4b2d8436 0x66a597c50f0a1a 0x1a2a598c28313f2) (w 0x176c32485e50ca2 0x2ba62bf8ae89667 0x166259ac5e90c79 0x65a59bc48b1416)) (q (w 0xc1a59cc15905f6 0x2c543de4b3b836a 0x56427c8b390f7b 0x10cc2178786962b) (w 0x2cfe33a869a967b 0x2d0626c84d30669 0x2bb2570c4d115c1 0x52427c4b43883a))) (q (q (w 0x1f025a2c6a70702 0x4a3f4c7e90ff6 0xcd2101c1e30406 0x2d1e53886390c52) (w 0x6645a4c9690b31 0x65a5a5c07f0806 0x1a425a6c2fb028e 0x27ca4b2c4bd12ca)) (q (w 0x2d3e58780f90962 0x2d4641781a310a1 0x2e405b80250081 0x16141a484a496a7) (w 0x1a8c28e84f896ab 0x13dc4df859496af 0x1ba43a0819896b3 0x9544534741811e)))) (q (q (q (w 0x1886310860a96b7 0x18325aec2e505a9 0x9243264b5f8c3e 0x27b64f687b696c3) (w 0x229a5b0c65116c1 0x27e41414b6385a6 0x1bbc30d88bc96cb 0x12244f8819a96cf)) (q (w 0x2d265a4819696d3 0x65a5b5c51f1635 0xbfc08289f393e6 0x2dbe1ff859896db) (w 0x21525b8c1a510e5 0x20a43db4b738352 0x1ba2414c48b0dd2 0xbb443948239046))) (q (q (w 0x147428f88bd16eb 0x2c6a581c51d1606 0x145c5814b778a3a 0x2de61728b3a9607) (w 0x65a3c8c791064d 0x2dc60a0816916e2 0x22925bdc2f31675 0xd42ee4b7d85fe)) (q (w 0x2dde3518b7696ff 0xa0c2ca896d0ed5 0x1dae17f80f70352 0x1ae24b6c1c313b1) (w 0x1f4c3db49d9935e 0x41417f88288f6f 0x2e0629388729053 0x20aa5c1c3f907b5))))) (q (q (q (q (w 0x1ba41648b858e1e 0x2e264b48196970f 0x20ac3b9c7850ee5 0xa8c5c5c6e90506) (w 0xcc24f4b8d81f6 0xbc1f84b8f893a 0xa643464b9187e6 0x2bde0ac8af69727)) (q (w 0xc2a5cac2df0589 0x105c5c84b978532 0x2e6e0e183069733 0xb6416f82d1114d) (w 0x2ca632e8b28973b 0x2e7e2cb89690331 0x22925d0c4c70b59 0x2e8e52882ff04aa))) (q (q (w 0x65a4dfc9bf0b2d 0x67c1844ba5820a 0x1e3c3e48800974f 0x29425d4c3270cb2) (w 0x1ed42444bab85ce 0x2cb43644bad8f9e 0x1e2e3c58326965b 0x176c2ee803506a1)) (q (w 0x2ec62f48698975f 0x1b125d9c2ab0529 0x4245b94bb58cb6 0x183a5dbc8ab0026) (w 0x5641644bb986f2 0xe4429d850c9777 0x2efe32886bc977b 0xc9a5e0c15909f1)))) (q (q (q (w 0x15cc374478f8f1e 0x16dc3244bc38d46 0x2f1e3348648978b 0x16525b5c6ab16d5) (w 0x42442a4bc9834a 0x2f2e25384bd093e 0x1fc1ee8a310b2d 0x5245ba88a6979b)) (q (w 0x2b241934b7582b2 0x1f0a5e7c4371593 0x2e1437447c38fa6 0x2f460828282970b) (w 0x1b125e9c0eb08dd 0x18c1ce4bd58a82 0xb125ebc60d0c16 0x152c3624b85970a))) (q (q (w 0x22f25edc65f17b3 0x2f7628b851d0d8a 0x14745e1896f0b2d 0x1ba458e84f692df) (w 0x16c423285b2963b 0x2f7e17282d29787 0x1b125f0c5e50c71 0x15ec3764be393b6)) (q (w 0x18c455839d17cb 0x2b362bf8acc97cf 0xccc233846b17ce 0x2eba5f3c6790c92) (w 0x2fa65d085ad0d2a 0x2ebc5f5c6970609 0x1b2c5e38be90afa 0xcd41db838d076a)))))) (q (q (q (q (q (w 0x84c32488ab17ce 0x28a433c85bb0c16 0x17943454be98c3e 0x22ac4c58baf14e6) (w 0x19e43764bed9176 0x18ec1fc859897df 0x202440587cf174e 0x2fbc2c08a7317da)) (q (w 0x84c4558af9073a 0x22cc199865d00c6 0x202633c86490ca2 0x18ea57cc3490939) (w 0x2fce5f78bf187c6 0x16ec3058a291012 0x79a404cbe90c3e 0x177401a801304ae))) (q (q (w 0x1b2c5e38beb0bb6 0x193c03182130c92 0xcd41db8a290cf2 0x16ec30588ab1012) (w 0x17a431b48098c3e 0xed43658bc717d3 0x22ac5f38335076e 0x22f25f3c6790426)) (q (w 0x1bcc37888bb0cb6 0x182c4048be71166 0x16ec33c8a290c92 0x50416b48098c3e) (w 0x2fae03f819897cf 0x6625fac33707bd 0x20d251fc07f147e 0xaac34e4bf780fe)))) (q (q (q (w 0x3be06780ee97f3 0xd42222c31d0889 0xc6c1ce43518632 0x111e18e8446873b) (w 0xe7a1d0c31b0741 0xc6c4bc439f8636 0x29663408a5892f3 0x275a56bc58115ad)) (q (w 0xc7455d49d78b0a 0x2c4e33e8b129577 0x2ec2575c46b15d5 0x19fc5aa4bfb8cea) (w 0x2bc633e8af096ab 0x7fa5d0c57d1741 0x17042f341cb8396 0x179e2e2865883ff))) (q (q (w 0xcfa32cc6a5132d 0xc4c1c4433f8622 0x195e2e286568713 0x93a128c1cd04a1) (w 0x170c30c424f839a 0x185e2e186168c33 0x10d221bc315086d 0x7240ee4435862a)) (q (w 0x7260e481da83bb 0x16e20edc3110679 0x15b415e41cf839e 0xcf62c18a56857b) (w 0x2ce22dcc6f31519 0x15fc5cc49978ae6 0x2a362b38b5694af 0x27524bac58312e9))))) (q (q (q (q (w 0xbfc5d249d58afe 0x26560e689949673 0x2c8253ec6a514f9 0x17143804b218d46) (w 0x2c563558b148e03 0x2cda598c2ff1661 0xc4c5924b378ad2 0x2cae17d8b2a964b)) (q (w 0x2dda5a5c5791695 0x15b45a74b578ace 0x2cf618a8b3c969f 0x2d625a4c56d1691) (w 0x19c44144b598ace 0x28fe2bc8a3e9053 0x292a15dc2fb0575 0x15b44b74a4b8afe))) (q (q (w 0x1dae2b6876a92df 0x2dc25bbc6711719 0x69c4cb4b718ada 0x1c0e3818004971b) (w 0x12382c7050009 0x1bf400246fb8df6 0x1637f80048dfb 0x15237fc71500a9)) (q (w 0x1d140e940558e26 0x1c563a381d28e27 0x74a3a2c74903a5 0x1d340e947478e96) (w 0x1d263c4832683a7 0x18ca193c78d064d 0x1fe4319474b8fea 0x1ab640a86ac8c67)))) (q (q (q (w 0x1ba23a6c82b0dd1 0x20b437a46e9904e 0x1cce40d87328deb 0x1ca202ac81b00a9) (w 0x1fec38f47299016 0x1bfe3fd86fe8e3f 0x1cd2395c7d30e55 0x1e1439047358fa6)) (q (w 0x1cb63c2872c8e43 0x1f5a39bc7850e6d 0x20443c947859022 0x1bee40986fa8f13) (w 0x1d2238ac8130e29 0x201437e47499026 0x1d1640287448dfb 0x123c5c8050f15))) (q (q (w 0x1fdc3a340058fee 0xc9e3fb83268e8f 0x1e9a392c7c90e49 0x1f243d6478d8f92) (w 0x1c0e3e487028f27 0x1c6a3c7c7c90f1d 0x1e0c398471b8f06 0x1d563c187548e63)) (q (w 0x1c123b4c7830ed1 0xc5c0e747058f06 0xc7c00941cf8b7e 0x1e9e48180128f07) (w 0x4a3d6c8ff0025 0x15dc59c47c9907a 0xbe617c8a7c8fa7 0x2c52380c1cd0e01)))))))) (q (q (q (q (q (q (q (w 0x68459547d78ae6 0x1fde0d58b4a8feb 0x2d3a3fcc6f116ad 0x15dc41447fb8352) (w 0xaee36c82ba900b 0xf82405c6f112dd 0x1e7c27d848d031e 0x20943748a350f6a)) (q (w 0xd3c22248119046 0x1b2a409c0dd0026 0xa4434b86690426 0xd4432585e303ce) (w 0x111400480d701ba 0x2ebc1ce8333076e 0x2fbc2be857f0af6 0x28a433c860b00c6))) (q (q (w 0x22ac30f88090b76 0x206e4e282c4902b 0x96a413c14f1729 0x6f443948298516) (w 0x20b61e0863a9057 0x5ba4b7c9db0cd1 0xb4a53ec2d300be 0x36c58ac2d70426)) (q (w 0x2ce638187669657 0x1f4a40dc81b0e75 0x2d3e4398b4b8292 0x193a2afc45f0abd) (w 0x21ca5abc64b08c2 0x159428b8551168a 0x15ec458857f115a 0x193c5958444972b)))) (q (q (q (w 0x22ea595cba314a2 0x197c32e88bd0dde 0x2e9651e81989733 0x1741d04bfd87c2) (w 0x30061fa83f117ff 0x1c12601c66f1149 0x66c0818c0581fe 0x1afc4e584f8980f)) (q (w 0x302616f8527029e 0x1e1a605c65d17f5 0x208a606c33b0672 0x2d145d18c0f946a) (w 0x117c23588730c9a 0x1a9c31685170a9a 0xb945c084f89823 0x7d416b82d10282))) (q (q (w 0x1a9c51a87e50c06 0x2fde5fb83dc9703 0x652609c3f90852 0x3c460ac14900fe) (w 0x71414b8873106a 0x16d42e5819f037a 0x1cec3ce8c130c7a 0x2d5c45285b71702)) (q (w 0x19e45288ba305fe 0x1e7645b83810c5a 0x20ac60bc5271689 0x28d43d08c130b6a) (w 0x30443ce88231302 0xcd433c8c0b1316 0x18b42be85651156 0x1a9c2bf88ad0702))))) (q (q (q (q (w 0x22dc5f7857b1162 0x10b45e2479d902a 0x28d43f284fb0bfa 0x302c309898b1046) (w 0x1b245ec8bab16ea 0x1e7445e89db0cbe 0x159445583350cf2 0x22b41c0862d0afa)) (q (w 0x15ec45886a70afe 0x1e7640a88b717de 0xb1445e86b709f1 0x184c4538bd902b2) (w 0x1f9445285fd04aa 0x208c5bb89c5146a 0x262c2db82491746 0x192432688551176))) (q (q (w 0x11742698ae108ce 0x18b41c086a70f3a 0x15ec45788ad1162 0x2fbc2b2857d0afe) (w 0x205445b88ab066a 0x16dc2fe479d8cf2 0x229412a8b9c96ef 0x180433886bf03ea)) (q (w 0x2acc4118817114e 0x1f0451a87bb1812 0x18b43538527168a 0x35c2224b9d8702) (w 0x172c4b782970c9a 0x25be33c863d0bd2 0x21cc41a80f91829 0x70c0de81c510aa)))) (q (q (q (w 0x1cec4b785b5033e 0xbfc2db88a51702 0x22ac5d18b2b14a2 0x18b445784e70cf2) (w 0x25be40a88b70702 0x28d42f4898b1045 0x18b42be8b950c7a 0x107445b857f115a)) (q (w 0x18dc2f4898a9657 0x2e7451a86131046 0x22bc3538527168a 0x16d44158b818c5a) (w 0x22b420e896f1656 0xccc5f7857d0afe 0x205445b86a70f3a 0x25be06e84449057))) (q (q (w 0x1f6a595c6690c99 0x1afa5cac1cf0e0a 0x11145954b9d85b2 0x2cd427182a914de) (w 0x2e8c52882ff114a 0x2f1633c86ed0afa 0x9245ecc42d0c99 0x19a40ac82c509f6)) (q (w 0xc2416c82e5114e 0x262c41189c5146a 0x168c3538679166a 0x2e0443983810c5a) (w 0x20ac5e2857f115a 0x107419984e70d5e 0x22dc5f7857d0f3a 0x7542f0482b902a)))))) (q (q (q (q (q (w 0x2f163128bb49703 0x153c604c62b0d95 0x1fc5d283dc9823 0x2eac6084ba596ea) (w 0xfe420f8bf69757 0x30460a48b0e97ef 0x1e845fb86250c75 0x15f4353898b1302)) (q (w 0x15fc45683810c5a 0x22f45f78bab116e 0x2eae40a879d1056 0xb142fe824915dd) (w 0x2c3c39d89c50fca 0xbcc45388730342 0x2eaa577c2d905ce 0x22f43ce854f178a))) (q (q (w 0x794531454f9056 0x19e412a816d051e 0x2eae17386ca9057 0x153c458857b17dd) (w 0x2fde32886488a9f 0x3e45878b070e85 0x30662b988b0982b 0x294a60dc34f0949)) (q (w 0x291c21e850d0716 0x153c2b28c190a76 0x302c45d454f8f3a 0x11942a588bd0dde) (w 0x291e2688c0a8f3b 0x2e92529c6ef1176 0xfe421488350346 0x21545a081c30b6a)))) (q (q (q (w 0x22b41c08b7515de 0x2fbc2be857f115e 0x1b443668679116e 0x2f8c30986d50da6) (w 0x1b2440a82f310e6 0x294c45e8b990f3a 0x1e762a788ab066a 0x19e43ce8be51161)) (q (w 0x205659a88ba8f3b 0x22ac4ed88bd0dde 0x294e2a7879d083a 0x1894577c2f10d95) (w 0x1e7437788bd1733 0x107440a8a530a9e 0x28340cb454f8f3a 0x205c35e479d9302))) (q (q (w 0x294e14c8306902b 0x13da5d2c54f1171 0x187c31d4be38f7a 0x21cc23681849833) (w 0x5045ba81490d92 0x307e23086c8983b 0x4a610c0fb0911 0xce45924c23805a)) (q (w 0x3e40d38b68984b 0x1a043764b698966 0x185c3c787f0984f 0x30ae3ee81fe9853) (w 0x34c5314c2d8e2a 0x298a617c49f171e 0x143428780d300c2 0x2faa618c49f171e))))) (q (q (q (q (w 0x10a441a8c13147a 0x30ce0d38b0e9827 0x2ab261ac2e30611 0x5040cb4c378cc2) (w 0x52429384f69873 0x1a2c2f286369877 0x13cc3df895d187b 0xbcc1548306987f)) (q (w 0x13e2620c1a910aa 0xedc3054c4396ea 0x311e1798872988b 0x312628b851f0d96) (w 0x18da625c6251162 0x313e2c88c4d87f2 0x26044db86251896 0x312e45688b70c5a))) (q (q (w 0x145c28f8c470d91 0x30ae3a48c2a98a3 0x31442c8835f07f6 0x312c19a84490cbe) (w 0x26dc34585e503e2 0x20944c0881f12ba 0x22d445588b70c5a 0x22e445888ad1152)) (q (w 0xde41da8c3e9897 0x16ec5eb860b1892 0x312c30f8809085a 0x22e445888bb1156) (w 0x56c6064c3f9316 0x92421682c5090e 0x7f42db8b570c92 0xb6430085fd066a)))) (q (q (q (w 0x1b243098625114e 0x146c22b8bdd1606 0x22a445a88ab0a2e 0xe043168651111e) (w 0x1fbc30c85fc9607 0xfec324878b0b6e 0x1644216842f07fe 0x1f944db8b0309e6)) (q (w 0x260438787b5146a 0xe043a688251046 0x22f445488b50c5a 0x31145eb4b038ca2) (w 0x22dc30f85bb155a 0x262c61f86511606 0x22c445688ab115e 0x1b2a581c8b9117a))) (q (q (w 0x145c3128bdd85e6 0x1b22606c51f10e6 0x30fe19a865f05e6 0x145c28f8873181a) (w 0xef431d4c459156 0x314e31286c51897 0x16443e587bb1885 0x312c3654c439502)) (q (w 0x312e1c086251886 0x10d262acc430d8d 0xffc1fd8c579592 0x13cc27c85910192) (w 0x17f43f587c3136e 0x19242db8c550c26 0xcd4224865f0872 0x18b41c08c451896))))))) (q (q (q (q (q (q (w 0x22e445488b51156 0x310c3654c4588e2 0x16ec3058379076e 0x202421c83351892) (w 0x22ac62288b70c3e 0x22c44568b031172 0x8243064b03917a 0x16ec622c61f1887)) (q (w 0x1a9c45388b71893 0x22c45818c4b8d56 0x2c0e45c86791172 0x2c7e3168381163d) (w 0x121c27983c70b21 0x26043da8a35136e 0x164262ac8251046 0x1ed43e68487079a))) (q (q (w 0x121a3dfc7bf146a 0xf241e985911416 0xf4e62a87bf09e6 0x7fa3dfc021067d) (w 0x207c3458a0b83e2 0x2c0e58188b298ab 0x31662aa85570669 0x21cc1798c5b8d96)) (q (w 0x21ca62ec8ab034a 0x15565a28c1d0aaa 0x21ca62fca810b2d 0x22ac0a48b7518b6) (w 0x165a630c4f918b7 0x26dc27c83dd0316 0x208c4c08a350f42 0xde4279418b8702)))) (q (q (q (w 0x20242dd842d0c16 0x22dc1c08c6098c7 0x155427c4c6598c6 0x16dc2fe87eb0f86) (w 0xe0432f84390c92 0x187c31288b7066a 0x155633d88ab0c26 0x28d43e68c5d18bd)) (q (w 0x22c4456855518ca 0x22e453988b11896 0xed431d4555917a 0x31765eb87eb8c16) (w 0x18b445b85bb0c3e 0x2f4a62fc8ad1156 0xf6a5e9c65f0872 0xcd23dfc3dd0f7e))) (q (q (w 0x147c4398bd3181a 0x22e462f85550a2e 0x2c0c53984bd10aa 0x22c445d88b31156) (w 0x1c1c3f94555917a 0x2bd62328af49607 0x2294457833b1009 0x1e4433e867b0e0a)) (q (w 0x16dc1ff83fb0c92 0x18042c880c900a2 0x1f944db84f90bfa 0x208c4c08b1f146a) (w 0x1a9c44788a9116a 0x123c3764bd38702 0x1eec6304c5f8cf6 0xe0454085910f96))))) (q (q (q (q (w 0x129c62f8809116e 0x2bd426f8c4b0c4e 0x22b445988b90c4e 0x15564588555117a) (w 0x22e44558625187d 0x147c4398bdd117a 0x22c445985550a2e 0xbcc1844555917a)) (q (w 0xc342f28b92987f 0x1fbc30b4b938c72 0x312e2f585da8fdf 0x21ca62fc3450cfe) (w 0x6be0cf81af187e 0x21ca630c3450bb5 0x31060cf81a51882 0x1554632819f137d))) (q (q (w 0x22f42738589078a 0xcbc5eb49bf9172 0x54c3d5843498cb 0x28d41fd84f9064e) (w 0xe0458f88230316 0x62e45488b50c5a 0x10d2633c5bb18bd 0x187c45b4c698192)) (q (w 0x12bc25a818b18d7 0xd9431b4c6d8972 0xdb431c4c6f86d2 0x16ec62e4c718c76) (w 0x22ac0c588b718da 0x12bc25c84e7078a 0x62e45d88b9096a 0x73c21a87930fb1)))) (q (q (q (w 0x2a3427985fd0192 0x1ae440b87bb0fc6 0x31b631388bc98bb 0x187c45b838118ba) (w 0x7942f14c738c26 0xe4c2208a63069e 0x319c3058bd71012 0x31d633d88ab0b76)) (q (w 0x1a1c6398a81137d 0x12bc25a818b0dbe 0x31a427949bf9176 0x2a043df4c69951a) (w 0x1eac63487c10f3e 0x18543a483270f2a 0xe0445488b518ba 0x191c15489e698d3))) (q (q (w 0x26fc6378c5f0942 0x31cc63a88b718d2 0x19bc34388a5021e 0x139c1e2818b0dbe) (w 0x12d425784b9094e 0x215445c8a730cf6 0x318a0c5c8bb097a 0x139c45585bb18ca)) (q (w 0x1ae431288bc937f 0x22ac224844f066a 0x315c62f8c658c26 0x3242db83ff07f6) (w 0x26dc27c85fd0b22 0x260451a87e51032 0x18b41c08b1f1046 0x22d4309861f116e)))))) (q (q (q (q (q (w 0x2ca639c4711152 0x178c41a802d004e 0x16541a78403033e 0xed43e68a630b22) (w 0x182c51a83930776 0x110419a85bb18c6 0x19ec45588090872 0x319c45c818b18e6)) (q (w 0x113c61e43939172 0xfe41ff83fb18ae 0x26dc27c85910192 0x208c4c0895d146a) (w 0x18b41c08b1f104a 0x11c46398393116e 0x62c45d88a9116a 0x19e42dd8bc68727))) (q (q (w 0x122c00e83e0987b 0xfec59e8c738676 0x18042c8805107fe 0x1f943d089b709f2) (w 0x208c4c087b5146a 0x22dc3168381104a 0x223c45a86130c3e 0x62c1c988af07a6)) (q (w 0x31e62dd8bd698ef 0xf144558809065e 0xf4c21688b909ce 0x31f60e7860298f7) (w 0x1f6463986f700a2 0xffc1fd878f0fa2 0x1e844db84f90b22 0x26043da8a350fca)))) (q (q (q (w 0x18b41c088251046 0x10bc63b8c7b116e 0xe4c45783d30866 0x62c44788a9116a) (w 0x31d630f8c748727 0x12c01080c91729 0xf7427c84f30bfa 0x1e6c3dd87e307b6)) (q (w 0x31de1c085910f96 0x1f8c2fe85b7178d 0x319419a88170c4a 0x3242168c570892) (w 0x22d445584f909e6 0x31ee30988b91152 0x15543c786530d71 0x16540e7819f0fb2))) (q (q (w 0x2acc3e688170bfa 0x31ec3e08a350f76 0x162445d88a9116a 0x139c45c8c75116e) (w 0x17ac31e45558c26 0xffc1fd85550f83 0x22a43098c7707f2 0x1b7c335818b111e)) (q (w 0x31d445b83810cda 0x262c45d866f114a 0xf1427388b90726 0x10d419187be8aab) (w 0x1437d87ab0f2a 0x13cc02580210192 0x1eec1ed83dd09f2 0x1efe2c887cb0f36))))) (q (q (q (q (w 0x22dc1c085551502 0x262c33688a518ea 0x62c1c986df0cde 0x22ec1e2888f1152) (w 0x182a0c5c8b909ce 0x9ac2f343938b76 0x10e4324426b8d22 0x1a2a2aac67b0cbe)) (q (w 0x1474636426b84d6 0x21cc28b8bdd0316 0x62c28e88bd0a3e 0xeac1d383da8317) (w 0x19445f0868a98db 0x1c1263bc8bb0d8a 0xf7c1ed804f003a 0x7c42f3881e98f7))) (q (q (w 0x200413581ff03a2 0x25743a4878f0fba 0x2ddc2ed41d1904a 0x121c2f58337078e) (w 0x744224844d066a 0x22d445588b90cf2 0x1f9441287b51152 0x186c31288b71046)) (q (w 0x10da5bbc6130d5e 0x31fe243848b018a 0x187c45b85fd078e 0x1ea43098c81839e) (w 0x14a43c787d10fb2 0xffc1fd8b77117a 0x62c45d88a9116a 0x20943da8a73115e)))) (q (q (q (w 0x2dde4c588230fca 0x176c3fe85e504d5 0x22e40e786790f0a 0x31ec3d747fd8b6e) (w 0x121c24580c5086e 0x17f41ea819c98f7 0x2ccc06485bb116e 0x25ec2168481086e)) (q (w 0x1f94412895d0e9a 0xcdc45c86791046 0x22dc1c285fc9907 0x122407f87050c3e) (w 0x1f643d481cf1906 0xcec3c787910fa2 0x22a445a8c7b0672 0x1f9441287b5111e))) (q (q (w 0x184c4c087a11046 0x189c45e852d0a52 0x22bc0c588bb16ee 0x32025bbc98b14e6) (w 0x1e3c3e887d90f52 0x184c45488b507fe 0x32161dc839e9903 0x31ee1ff833918f5)) (q (w 0x3156412895d18a9 0xe4c45b83851809 0x12240c683dd06f2 0x166462a86b31906) (w 0x73c63f833b1502 0x7443ee87d90f52 0x1d243c787910fa2 0x31ec45c89b7116a))))))))) (q (q (q (q (q (q (q (q (w 0x20943da89810f42 0x1f7a0e8c8a9111e 0x122462a8c830f26 0x1b140c687fd0ca2) (w 0x22f42cc83dd066e 0xec41d583a718da 0x22a463d81d10a5a 0x25743da8517111e)) (q (w 0x26044db87a1104a 0x29cc457818b1176 0x22f20c6cb771316 0x2ddc0c6852918ee) (w 0x262c28b882512ba 0x84c514418d94e6 0x31aa0e8c61b0d96 0x2b2463f43a78c5a))) (q (q (w 0xc9a1d8c3cd07fe 0x10b43d5880906a6 0x22a445a848718fe 0x10ec40446b39172) (w 0x298a3fec8ab066a 0x257c2218ac9868e 0x1ff419885eb178e 0x28a41c980630722)) (q (w 0x19e42dd81d1074e 0xe9e31688b70a2e 0x282e3458a0b0d1d 0x22e25bbc7490fba) (w 0x62c458818d074e 0x19e419b895e831b 0x1e2c3e38534874f 0x10f463388088a6b)))) (q (q (q (w 0x18741c8860a980b 0x22dc60288b898d7 0x6340c588b10c5a 0x31de08684a498db) (w 0x6cc4b083bb0165 0x1294079802910aa 0x1c404280f10e0a 0x163c3c88199032e)) (q (w 0x22d445583f907fe 0x14a4296888f1152 0x31ee00a853110e6 0x6a419b8c7710a9) (w 0x20d463d859907b6 0x58c5318c2f0fee 0x143c1bc814100c2 0x145c21e867b0a1a))) (q (q (w 0x31de29888730b02 0x6340c588b11172 0x26dc3d0874d12f6 0x18fa63dcc6d1302) (w 0x17944d18b2f0c4a 0x22ac3c7880104d6 0x22c428b88a9116a 0x6cc0594c83917a)) (q (w 0xeec25284e50052 0x2cbc03880f1065e 0x298c4d18199032e 0x21cc34581630bca) (w 0x320c224852b08ae 0xfec201858f106a 0xf1445583f907fe 0x30bc0a085891176))))) (q (q (q (q (w 0x143c33d850d00c2 0x10f42c088bd0a2e 0x2dca014c8b11172 0xcdc2528bb7021a) (w 0x184014859907b6 0x19ec286850f06f2 0x26dc63d88b9087a 0x26044bd895d0f42)) (q (w 0x145c636874d104a 0x62c458818d0b02 0x58e0898c1a8053 0xeec09c813b0165) (w 0x25e459784e50526 0x16ec1b385d7106a 0x193c25287f708ce 0x36408880a10c9a))) (q (q (w 0x184617816314c6 0x10f4286850f0282 0x19ac33788a51172 0x22ec1e288ab0052) (w 0x6342c085170b12 0x65a014c18b1162 0x19ec61840a181e2 0x22e4059c581087a)) (q (w 0x145c0c68029094e 0xec2014c18b1162 0xfec1ff8b7713ea 0x7c438387e082c7) (w 0x1a3c505818d84d2 0x206440386bd0d16 0x10b424387b30f62 0xf340b18449187a)))) (q (q (q (w 0x187c1c9416387fe 0x22c437685070367 0x19e431688b70316 0x22d40b186510c92) (w 0x22bc45d888f1152 0x74445e85bb0cf2 0xa44c5862d116e 0x30b20b1c18b1172)) (q (w 0x2fb413481f106a6 0x22d435e868b0d1e 0xa4e4c588bb111e 0xd4e1c983910ff9) (w 0x19e44af861f0bd6 0xa4c2168bf68763 0x1ec440c895d090e 0x16443e587cd0f9e))) (q (q (w 0xf140e88163117a 0xcdc2dd8679115e 0x22e431688b70762 0x62c45880291316) (w 0xa4e28181b282c7 0x30f4404861b18dd 0xec40b1855f0526 0x18b445b86790b76)) (q (w 0x58e0c588b11172 0x315435e818d0d15 0x2064412895d103e 0x320431d418d9046) (w 0x223c45a818d0ca6 0x1ed4457818b1176 0xfe441187e5104a 0x26dc2c883fb07fe)))))) (q (q (q (q (q (w 0xa44c581631302 0xeee2f2863c831b 0x6343d9c9dd1179 0x262c0b18b1b033e) (w 0x160437641638052 0x158a3f0c67b031b 0x22e20b3cad702ce 0x186c31d49f58fc2)) (q (w 0x22c44fa816296e7 0x26bc2ca41638316 0xcc440449af8d7a 0x50c4394bb7987a) (w 0x22c19a86f70a86 0xf84021850f161a 0x28419b8a630282 0x2f2c24f849d171e))) (q (q (w 0x129c44788a91156 0xcc40b340438b02 0x10f4404839b065e 0x66c1e580428143) (w 0x160424f80f10b2e 0x67c5c94043894e 0x185416c87d10086 0x22d435c86bd0c26)) (q (w 0x25ec25a84b91152 0x2064412895d0e9a 0x26044db87a11046 0x160424e83450c5a) (w 0x9245c54043894e 0x10c32886890c9a 0x229405088b70c5a 0x2e3c078810f14c6)))) (q (q (q (w 0x19ec0598bcb093e 0x162435788b9087a 0x29cc2c084a70052 0x12f442a818b1162) (w 0x281a014c8bb02c6 0x19ec059849d068a 0xa445e88b9087a 0x29cc2c084a71156)) (q (w 0xa60b1818b1162 0x22e4087843d093d 0xa4335866f114a 0x29cc25e858110aa) (w 0x62c4588163094e 0x79414b40299176 0x5b41cd85128087 0x59e30385da82c7))) (q (q (w 0x722077c0ef027d 0x2b243fe413f8ea6 0x110c0d983910736 0x22e41d881d1176e) (w 0x7461498bb68317 0xda62f183690bb9 0x1b041c984ff0dd9 0xec633c85bb0c92)) (q (w 0x22e40c581d10526 0xe7c1dc8baa8317 0x3c44bd819683a3 0x7943478af1101e) (w 0x5ac4158a630532 0x19440e885130282 0x19e412a8c410c9a 0x193416586c88527))))) (q (q (q (q (w 0xfec2268b770ca2 0x2c1c5a4859507fe 0x1ce40d2895d0f96 0x5a45b888730e7a) (w 0x4140e885130282 0x22a445a8293114a 0x22f433c86d7078a 0x22dc35488a70d42)) (q (w 0x22bc53988b90316 0x2bea149c8bb0052 0x5b4289860780c6 0x229c35088bd0526) (w 0xa40c588b70d52 0x229412a80428527 0x69458380f1020a 0x14440a0816910e6))) (q (q (w 0x22f433c8a6303a2 0x22dc35488a70d42 0x1442021c443085a 0x22bc021816d0c0e) (w 0x229c35088bd14e6 0x62c1e288b70d52 0x10e45c82930052 0xb9c364864505a5)) (q (w 0x22e414980430a12 0x1aa445386a1117a 0x10e014818b116e 0xb4a0e8cbef1171) (w 0x4fa149c64d0d86 0x50c150808b0e06 0xa0c0cd8287028a 0x95445281050fa6)))) (q (q (q (w 0x25ec3b982930492 0x14040d285950faa 0x22ec44788a903a2 0x19e453988af0dae) (w 0x145c35488a71172 0x22f4021854910e6 0xa40c588b70d42 0x62e12a8a1a827f)) (q (w 0x1bb2149cbad0b29 0x19e4021813f09fa 0x14c45e440439172 0x31e209fc16910e6) (w 0xcbc30d83c51156 0x190462146079012 0x229c303861b155a 0x1a8c45e88b90d56))) (q (q (w 0x10c45886a7116e 0xedc5eb46078052 0x186c344c5bb0726 0x22f445c83c51156) (w 0x22c435388b70d46 0x10e30380290086 0x181e1b583711345 0x1aa445e88b71012)) (q (w 0x1f2c09f47fd8d4a 0x268c0cb88bd0e72 0xdac1b884a501e2 0x129c33d880906ce) (w 0x21cc0d281410166 0x160421e850f02d2 0x13940868c1a827f 0x4fc597832f0666))))))) (q (q (q (q (q (q (w 0x1ff4453816b14c6 0x2cc287850d00c2 0x22ac45c843d0cf6 0x16040148589078a) (w 0x26ec0cb410d8086 0x22dc21e83b0827f 0x1a9435488b9117a 0xdac1b886368763)) (q (w 0x2b5c3028c6f093a 0xcc45e3856302d2 0x1a8445b8809065e 0x10f42c08589117a) (w 0xa8c14145638cf6 0x1ff61248255114a 0x1ff432686c10c6d 0x6bc2ca87d50ee6))) (q (q (w 0xdac1b880f110aa 0x145c24e84a5099a 0xd1424e84a70cf6 0x22ec4558563140e) (w 0x19ec21e85810dae 0x4341d888a71172 0x229a021c0430052 0x22dc45c86ab1892)) (q (w 0xa402188b10d4e 0x10e0b282d48053 0x43628880db088d 0x1f021d8cb430b61) (w 0x22e42a784238846 0x1af2014c0291166 0x19e44af444785b2 0xb8c10482d4894b)))) (q (q (q (w 0xec425f85ae899b 0x181c4dc44bf8afa 0x20ae328881e8ac7 0xa3a50dc5eb1345) (w 0x2eaa564c67d04aa 0x28f41ee4b718c36 0x2e4e5f1819696ef 0x150e2a385430669)) (q (w 0x26022a3c651167d 0xaac1824bad8e1a 0x176c01a81e6976f 0x129c34e4bc98bba) (w 0x2f5e33a86ec9797 0x182a4bcc45d12f1 0x17bc19a4be38c3a 0x132c260833497db))) (q (q (w 0x30b62f685da97ef 0x30c633a85ed18c1 0x31062ed8367175d 0x310e26e84d50669) (w 0xabc1854c5590aa 0x2fec2358ae298c3 0x2552636c5e90cea 0x2b8a4aac465077a)) (q (w 0x18da571c3310bde 0x4342864c798c3a 0x188c53c86ca821b 0x320e157869e98f7) (w 0x97a310c3910c41 0xb44643c2d501b2 0x6a407c8b369913 0x32360a98b249917))))) (q (q (q (q (w 0x2f72647c253052d 0xcc45d24bdd8c46 0x324e5a189a29923 0x31e264ac3f90c79) (w 0x12444044c799686 0x257c2dd83671882 0xf142f48c979156 0xa445c8c998ce6)) (q (w 0x32762f480289937 0x1a7c15585bb1791 0x26fa650c673193f 0x32746504ca38c3e) (w 0x328664d88b90052 0x141c531820b0c21 0x1bb4144864f0886 0x2ed2105c6730d3e))) (q (q (w 0x298e455861f0d12 0x22ac30f8a071769 0xd9c1b884a4994b 0x22a464a87be994f) (w 0x1efe36b86df111e 0x129c45b838108e2 0x1a6a654cc9d0a3a 0x161c6134cab8556)) (q (w 0x22bc33888a509ce 0x22cc65088bd1952 0x30343df4ca9878a 0x22ac2388bf70bd2) (w 0xa425388b70702 0x196c2f48caa981b 0x229401488b90ce6 0x32a460688af0ce2)))) (q (q (q (w 0x1b22606c8b31942 0xe043df4ca98436 0x1efe45e851d116e 0x12dc62e861318d1) (w 0x317628e83810976 0x3174634c2af10a9 0x11c436b86df0f7e 0x327434c86510d3e)) (q (w 0x22e433988b7117a 0xaac34f47bf8052 0x17a401488b90ce6 0x1efc4578671114a) (w 0x196c5d847bf8052 0x19cc60687bf1763 0x328445980291172 0x303607b81968f7f))) (q (q (w 0x31761e083b90a19 0xa2650c5451769 0x19745a34cab8556 0x22e44558cab167e) (w 0x22bc2f48671114a 0xa43df88b113ea 0x42c0f2829493eb 0x160462e8bf68217)) (q (w 0xef419a4c5d887a 0x19741a28b35195b 0x160424e85e90d32 0x19cc45580b3087a) (w 0x32c612a82d2995f 0x229464e8cab0d3d 0x19cc65788af0ce2 0x2ed2655c0291172)))))) (q (q (q (q (q (w 0x27d46554ca99952 0x325a3dfc7bf1162 0x1fe24fac673078a 0x326445b862d0352) (w 0x22e401484cf10aa 0x326625387bf1166 0x27d601489f51171 0x1e3c02887d918f9)) (q (w 0x2a341ff83fb167a 0x1f0c3f2859118e6 0x208c3e587a10f6e 0x18b41c087111302) (w 0x10bc64e89f5116e 0x147464c88af07a6 0x223c45488b50d46 0x14625387bf1166))) (q (q (w 0x1e8463b85e9189d 0x1c444c087cb141a 0x202445b86a10c5a 0x22ac21e84cb18ba) (w 0x129c3df88b30052 0xf4e45c80511162 0xd4e458861f06a5 0x21cc265c2ef174d)) (q (w 0x16442cc853113eb 0x31942434c4f894e 0x32042fe8529078e 0xfe41fd86370c26) (w 0x29c462085b7189e 0x129c33983c51156 0x18b445e86a1115e 0x205c3db87e5116e)))) (q (q (q (w 0x1c444c088230f96 0x326c45b86a10c5a 0x22f402883d3193a 0x1efc45980291172) (w 0xa41e28a6280a3 0xf1e27388b900a2 0x22c46528371192d 0xa433983c5078e)) (q (w 0x314a1e3c8b900a2 0x22e402880290cb6 0xa44558bf707a7 0xfe45618bd294c7) (w 0x2c7c2c8842d085e 0xa432d84a71166 0x1c443e588b900a2 0xf1c45b862d0d4e))) (q (q (w 0x327453188af0f7e 0xa432d88b318a2 0x3282531c8b900a2 0x31525e9cbf718ba) (w 0x22ac1e98b1b035e 0x14425387bf1166 0xf1c45b862d0052 0x9545e888a4835f)) (q (w 0xcd21e9c2990492 0x2f164558a07178a 0x2f1426e80f910a9 0x1934216845d0912) (w 0x1f2c3b987b107a6 0x196c25386730faa 0xf4e4558bd3115e 0x229c1e98c950b21))))) (q (q (q (q (w 0x17a434d81af0d52 0x129c3df88b30ce6 0xa445c80510cb6 0x298c45883c7116e) (w 0x6bc28b8ca8835f 0xa445c80510cb6 0x1ae41fc8ac280a3 0x1a8c3e588170b22)) (q (w 0x328c45b41af8a3a 0x6bc3dd87110c5a 0xf142f48bfb0ca2 0x1443df88b90052) (w 0xf1e459851d0d46 0x315c1ff835707b5 0x1854546844b0192 0x26fc45b8381163e))) (q (q (w 0x1a6432886b90c26 0x260440b87a10f86 0xf1445488b50e22 0x1efc01488b90ce6) (w 0x22cc28e86a300a2 0x2f221e3cc9d078e 0x18b445b85bb18ea 0x19cc1e28c9d078e)) (q (w 0x22bc27380291172 0x19cc34c43c7917a 0xf4e02880291172 0x1f0c45c83c5137d) (w 0x194435c86131302 0x1c4440b8c9d07a6 0x22cc28e87bf0d46 0x18dc2398b8289bb)))) (q (q (q (w 0x1a8c35c8613035e 0xe0458f851d102e 0xf4c32884dd116e 0x1efc38889810f42) (w 0x3274459851d0d46 0x18b464f88b6835f 0x19cc1e38c9d035e 0x22f402880291172)) (q (w 0x1446578028835f 0xf1e45c81af1162 0x16441e9c4b118d1 0x194435c8613189a) (w 0x22bc64e86990d3e 0x1c443e58817078e 0x22cc01488b90ce6 0xf1e45e80510f7e))) (q (q (w 0x17745e483470415 0x257c2dd8c05175e 0x22ac31685e9116e 0x1662105c673078a) (w 0x1f2c1e983478996 0x1a7c29888730e22 0x2cc4578c9d0ce6 0x82c1e388bd0a2e)) (q (w 0x6bc01480511162 0xf4e45c88b30f7e 0xfe42c58c810c6d 0x2cc4578c9d07a6) (w 0x1f9428b85290a5a 0x260441183c70f6e 0x82c45e87bf1166 0x22e402881af1162)))))))) (q (q (q (q (q (q (q (w 0x17bc1a943c78052 0xd4e45e86a1116e 0x2b5c327860518dd 0x202424e8c2f1326) (w 0x10f42c080a1171e 0x2ee2050c8ab0166 0x1e6c1ed861f0412 0x21521e9c5910f96)) (q (w 0xf4c1edc4b11906 0x22bc1d3863d07f2 0x22c410586730142 0x1a9445386a1116e) (w 0x6bc1e38353117a 0xa445c88b300a2 0x1ed43e783468143 0x18f41fc83db0d66))) (q (q (w 0x2cc43988af074e 0x145c29885290a5a 0x1a8445b83530142 0x22f40d788b1078e) (w 0x22cc01488b90ce6 0x1b1a050c0510f7e 0x2ec405040b38c4e 0xa445c867300a2)) (q (w 0x19244b7864a80a3 0x6be2f7863c8143 0x3244455820b9686 0xa402888b90a9e) (w 0x25d422e810c8053 0xd1e1a485da80a3 0x128a086c38b0219 0x30da1a5c34b12ee)))) (q (q (q (w 0x1e641c4435388be 0x198419a43898fa2 0xf4e2588c20878f 0xf6e34f82ad1791) (w 0x11ce0cc8145180d 0xfca26ecb3b169d 0xe345f1460580b6 0x1ace4b185948cc3)) (q (w 0x66a3ccc3310ab5 0x187c63147bf820a 0x258e0dc830692bf 0x25be3c788010cad) (w 0x13c624484f1032d 0x25de4cb8b5b0c99 0x26fe32680d90a1d 0x265a531c2e70611))) (q (q (w 0x114c4b74ac392f6 0x1974324426d84da 0x9b435c4b4f8872 0xe34208426d8d7e) (w 0xa6456985e08823 0x19742458b3f066e 0x22bc42a84e101f6 0x111e328844695a7)) (q (w 0x2a6a5c1c41b0c79 0x10540d74a9b881e 0x2b725d8c335035f 0x103c5354add882a) (w 0x29ae2f48c0b1762 0x10ec3244bb99156 0x275c5ff83f4978b 0x300c3fe4bd38692))))) (q (q (q (q (w 0xccc26f4bff84aa 0x4144cb4c03865e 0xb2432c824e980b 0x142fc85f30eca) (w 0x564081807309f2 0x86c18446599312 0x2d62610c63b0ecb 0x5644cb8659018a)) (q (w 0x193232cc6a1180a 0x2d6c4524c2f8ca2 0x16ec2f58ad496b7 0x30de12c82d695ab) (w 0x313630882170c15 0x1f2c3dd84f306f2 0x17a41ed4c4f8d46 0x6944fa43db8dd6))) (q (q (w 0x2ee4653895e93eb 0x22f43518029115a 0x257e56a895e98a3 0x31420d7c1af1011) (w 0x2b562ca87cb0f76 0x229c16983a91739 0x55c0ac86470712 0x13cc27b8c4f0282)) (q (w 0x6bc3dd8819085a 0x22a445a87cb0f9a 0x6be2f886a3115a 0x197432086610669) (w 0x17bc40482af0d3a 0x6bc2cb83f90c7a 0x12b425484b110aa 0x22b44558ad5094e)))) (q (q (q (w 0x180a0d7c8bd0052 0x2c4c16b85b703ea 0x229c0a084ef04aa 0x10b42418997032e) (w 0x1f2c3f187d512f6 0x13be33888a50dbe 0x21cc453825517bd 0x2d6461d814102b2)) (q (w 0x1a8c33888a509de 0x22d62ca87cb0f76 0x3e432e89771149 0x22bc42a84e115a6) (w 0xabc2a386b892ef 0x2ec420786370c26 0x22f435188ab09aa 0x25da2a3c5831162))) (q (q (w 0x29c42a384e108ba 0x1ec43ea877312f6 0x16543e688190f96 0x22dc45e88b50bd2) (w 0x160c45888b9035e 0xa44568585115e 0x29ac45981d10dd6 0xa445688b91156)) (q (w 0x6bc2538bb8835f 0x6be45c8029115a 0x1a8c014895f1159 0x151e2ca87cb0f76) (w 0xa0c14c82e509b9 0x21cc12a88a5020a 0x9240ac8149114e 0xb4c223864c89bb)))))) (q (q (q (q (q (w 0x215407c87fc888f 0x564453844709ba 0x229a223c6a30282 0x193404882550cb2) (w 0x1ae437e86510e3a 0xe1c2f988a50206 0x13e43e98199032e 0x22a42168433088e)) (q (w 0x1a8c58d8029111e 0x1f54387877312f6 0x1f3440c87cb0f76 0x95454740918b2a) (w 0x17cc45388a50d7e 0x13cc0a08159020a 0x22dc0488b590912 0x1ec43dd88190a8e))) (q (q (w 0x2c6c2ca87cb0f9a 0x6bc45d898b14e6 0x161445786eb1166 0x160c45888bd0d46) (w 0x22e401488ad03a2 0x2002048c8b313ea 0xd4c05041af8f1e 0x262c32d85bb0c92)) (q (w 0x56465888a686a7 0x2d64452814116ea 0x165458d84ef0ce2 0x92432544478d4e) (w 0x95c222880889df 0x1a74148860715ea 0x229442a80f1055a 0x2dd43e98b0f032e)))) (q (q (q (w 0x22c4457865b0d8e 0xbd42ad45478c36 0x1a2c3288aad0d8e 0xcc420a89a30bca) (w 0xe4a32cc61b065e 0x316c21684f506f2 0x151c45d86591012 0x1f3c4bd87bb12ba)) (q (w 0x22c42ca87d50f96 0x22cc45c83530c36 0x22b42c285830122 0xd4e0e886eb0052) (w 0x196c42a82af0d39 0xd4c2538a730962 0x22b42c288af0dd6 0x74404888b90052))) (q (q (w 0x265c5ad43539166 0x13d612480f90ed6 0x3e427a8bd90911 0x314c14c8c4310aa) (w 0x25ec3d88699167e 0x1f543e586df0bd2 0x22dc4558595088e 0x129c5fd44f58cb6)) (q (w 0x229a27ac65b09ea 0x151e07c8bff132e 0x17e412a82c9114d 0x13743e984f9114a) (w 0x1a9c124854710aa 0x2dd40ac8b6289bb 0xa6456545478282 0x3c421682910c9a))))) (q (q (q (q (w 0x1f4c0cb84f7114a 0x1eec4ae84dd0a8e 0x1f3c4bd87730e1e 0x165422387d50f96) (w 0x13d445d898b14e6 0x22e41a988b70d4e 0x161445786eb1166 0x22b40e885831162)) (q (w 0x2e9a1a9c0910052 0x2441a981a5188e 0x12bc2cc40919166 0xd1e2f4834686a7) (w 0xa4456858303a1 0x22cc45e851d1162 0x17a42f044478122 0x128c06b8af889bb))) (q (q (w 0x13d61a4867f0b0a 0x151e06d80d316a9 0xbd432cc6270d95 0x1c7628f88730a2e) (w 0x111a3b5c3431859 0x22c445980910e3a 0x111e2c186ec8123 0x22b4048871d8cf2)) (q (w 0x2772048c8b90052 0x264c16947fd833e 0x13cc51b848c9013 0x22d64e182c6911f) (w 0x22b464881730f81 0x2445d288ab0052 0x24633586ec8053 0x257e21e83410939)))) (q (q (q (w 0x30024bbc249051d 0xd9e19783670c0e 0x1b2c3648625078d 0xf1e45585ef05e2) (w 0x22f4303c6270c75 0x3dc3eb498b8de2 0x27d623583349387 0xf1c17883bd0d8e)) (q (w 0xdb6455836d0c6a 0xdb61b686270c71 0x22f437988bb1316 0x2e921e3c8b30de2) (w 0x3dc598498b89ae 0x29ce38782c694d7 0x176a547c3c117d1 0x262c1e34acb8bd2))) (q (q (w 0x1bbc3d9498b8052 0xf1c2d1898b1176 0x1d921e3c1d10052 0x17a431e86390b4a) (w 0x22f437888b30b47 0x181a3d9c1d10052 0x153a1b6c7b306da 0x1bcc45988b90bd6)) (q (w 0x153e014836d1176 0x304c17981a310e5 0x10a460e88350612 0x1b4445585b51686) (w 0x2d9c45b8381078e 0x22c437788bd15de 0x22cc2bf88ad0af6 0xa41b688bb0de6))))))) (q (q (q (q (q (w 0x169431e43c783a2 0x22ec37988b3078e 0x153c0e8802906da 0xf1c2ce863c878f) (w 0x22ec37988b30a9e 0xa601481d106da 0x13da0e8cba31171 0x19dc34f436d829e)) (q (w 0x153e1548b7c878f 0x1ece01880d70025 0x2312456c1e30481 0x234245bc8cf0c5a) (w 0x1eac21b498b8c9a 0x2b562dd861095a7 0x8fa5adc2df0d7d 0x19444c54b6383ea))) (q (q (w 0x2d9e35288be9317 0x2dd60a881550e09 0xcd25cec6ab1781 0x18625d1c5510a9a) (w 0x152c3654ba5875a 0x2ec60b482d48a97 0x30025dcc67911a1 0x1194233845d137e)) (q (w 0xee431d49bf8666 0x234433c89bf066a 0xfd402e809b13fe 0x229453888c307e2) (w 0x233c31688c50c5e 0x15fc59a8c02937f 0x18b446289bf0b0a 0x172c5304bc1919e)))) (q (q (q (w 0x18bc45286490c7a 0x2d625ffc6eb119e 0x2ffc4684c018a3e 0x2f0419a846708ba) (w 0x26fe53888c3137e 0x19225e0c5cf0479 0xcd45ffc46708ba 0x300e33c85bb18d6)) (q (w 0xcd4609c61d0c75 0x234433c85bb17fe 0x26fe4df8a711186 0x1fda04ac0950481) (w 0x307637286d102b2 0x2322616cbef11a1 0x17a426f8581183a 0x288445f8c2d0c72))) (q (q (w 0xed420e88371196 0x129c1998421077e 0x18c445289bf14e2 0x28861c988d089bf) (w 0x59e510863502cd 0x59c30885bb11a1 0x59e61689bf0dd6 0x230c5388c0311a1)) (q (w 0x84402e823e9443 0x137c0b38a21073a 0x59e1e28631114a 0x2ffa26fc20f05a9) (w 0x1bac4688a218b76 0x103c19a4c03985a 0x23144df8a711186 0x2bd20b3cc0302ce))))) (q (q (q (w 0x29c420783350c4e 0x26fc31688c51186 0xb2257ac167119e 0x1b940ac8b9d0bf2) (w 0x90260ec6e30db2 0x80c11f4c2d8b96 0x311e4618c2d0bc2 0x311c04c809b13fd)) (q (w 0x92460e88bf04b2 0x22944688bff0c9a 0xcd422e84670c5e 0x1c3c4618a71081e) (w 0x1eec57a88d50a3a 0x1b8c2cc87d50f96 0x20dc0d583f90da2 0x26fc20b88cb0836))) (w 0x59c467862d118a 0x57acbb9094e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(20,95663820357678),(33,846779545692643467),(40,4908925023005668913736418567250122),(42,126033247002113479417102347),(72,1818743),(74,96218408689799),(80,74357941011906633402073300),(89,16980541628),(112,3122240455364105195389349438561857214248787978),(119,534854176828931903333271257224),(133,1107986675685073031),(134,599230082514666463382942113997),(159,2596388618048186500213983955599382),(177,8670960626972128403595),(179,8670947104626494529590),(184,119859250954395),(185,1013426478418354370),(197,1139544308938367130),(198,16510574807),(215,13761721485134651785282),(217,16309379274),(228,1324083581899038726),(229,1342130966160039946),(231,2900067),(232,98417968144430),(233,1819509228529057826),(237,1468216364308684806),(238,1324087979945549830),(255,197919140020264),(257,873794546454290578),(261,1121520016502104258),(295,1378131176279400466),(296,1378133375302656018),(309,7627107077052457967527538069274708),(310,4237315833064344102634289852899956437501411394),(329,21270041497080665636292930020198055958),(349,304561661671733006622443962382),(350,1288082823433101326),(380,94905289007684416478355482),(403,14794739153262386675778),(414,990912328639307915),(415,1468220762355195910),(419,1121531562313834703),(421,74357129233564152257699975),(422,999913480378237063),(424,963883583378350214),(425,871548477747684348347026112544),(435,76472749426898052079804617),(436,135255098466470),(438,856691382891383663476418764829),(441,8006823787224095662220),(452,2150183031385254387290908018622474),(455,7822351843989569159307),(457,133606502392010),(462,981897982156300426),(463,1053955576194228362),(464,1053962173263995018),(467,133606435258439),(472,8302034753247082201248),(477,1704041),(483,1121523865061097655),(489,846786653761970476090539827225),(493,9187496484833185874073),(520,8670969627573977489550),(529,1843401),(538,1522263958689046546),(539,1522266157712302098),(546,981902380739747986),(547,16510574799),(569,67962582286409492337425954336688807950),(594,133606435258566),(607,1013430876867412128),(613,1286177),(614,15772115098),(622,136905708060838),(623,1058449279075868826),(631,1108019665061036083),(632,465553800343721692271894050689252906500118),(634,118761685901459),(666,2515266406971510306941989988876316),(673,995415927595483293),(675,118211392790675),(677,1139540463198052540),(679,833261598843330606),(682,1139544311555875029),(686,1135030266232520860),(687,1108019114164330709),(689,9335110970919423123616),(721,16711950559),(732,13872496542762679066649),(755,1675407238955171892),(770,8191291231262544846987),(771,2072784),(779,200118431989836),(780,200119438647372),(784,1139539913509396685),(793,1819515279467200558),(811,1675405039931916340),(812,16980345020),(816,129207784562893),(836,73450951463258936370118850),(854,14905527725538191032378),(857,113945981302062516437450784),(884,128150859795137595272052798),(890,1819525176280154208),(891,14351864145614343323654),(892,8191291231259122057351),(893,14499438098204019736582),(894,14647012050793696149510),(895,128451098641342737766514699),(896,526953045662433298),(897,14942159955973048975366),(898,15089733908562725388294),(899,1842027226665910306),(900,3449143),(901,3481903),(902,129662016957052695708565536),(903,3547451),(904,124826313791197365041610814),(905,1747451634491129890),(906,1769969632627982370),(909,3350797),(910,16309248207),(911,3481873),(912,3547409),(914,3318037),(916,3449113),(917,3514649),(918,3547417),(920,3350811),(921,3416349),(922,3514653),(923,3547421),(924,3383583),(928,21270122678717397669985486023612956698),(929,86745150473336546038366270),(930,1787984031137464354),(931,1805998429646946338),(932,14499591248083033849922),(933,1765472083938754606),(934,130568711434366853621465150),(935,16309272759),(938,3350827),(941,14362984543),(943,3547439),(945,3186995),(946,1941664),(948,3350835),(949,1121531562313769161),(950,2842935),(951,91580484546663522352119846),(953,3547447),(954,3383611),(955,2744635),(959,940873120095352198416701022237),(961,124804368777350),(962,3187043),(963,2028448957264014187361744988487686),(964,3187015),(965,14647165200672710262850),(966,3318097),(967,14942313105852063088706),(968,15052993570294320398402),(969,3318099),(972,8265136760399987286172),(973,3383631),(974,2596450522304369832752552287092758),(975,3481935),(976,3514703),(979,133050705985670),(980,3187027),(982,1053922586415644778),(984,3383639),(985,950366185211486346),(986,3449175),(987,3514711),(989,3383643),(990,2842911),(991,86441664482179099520139278),(992,1704137),(993,3514715),(996,657604719695413264),(1000,14315123807345938333762),(1001,1288077325875019802),(1003,3394610777814538125334),(1008,16309248215),(1009,3383659),(1010,3416427),(1012,2974043),(1013,129758144512205),(1015,217710618034252),(1018,36875447501963431344578585),(1019,38689205292378635322474513),(1020,309520677191744295699076333600),(1021,35666890738833514956013593),(1022,2072609),(1026,38690127728666462082613303),(1028,73449401725068866288173190),(1029,309520677191744295698539462688),(1032,1427413770109361534672600563486242101388689470),(1033,65894279538853478674096266),(1034,124524082349806706055938108),(1036,3416445),(1037,86744928842159794621399066),(1039,21270122686147456569133365357963624504),(1040,16577724512),(1041,125733008155908336922640446),(1042,126941933975522966097346622),(1043,777464128104497185438401183773),(1044,837771247530205330),(1045,40710203821436259967096535114588864568),(1046,14832763085),(1095,20273120492813733996094991264643596310),(1110,11745214599),(1114,104878816136379232241926170),(1115,1053955574717079606),(1194,121510599205058),(1195,9076798002144061571143),(1196,2231297813310500691268169204154382),(1197,783720353071489158),(1198,3449209),(1199,609139949763289459779853476041),(1200,977399330331181209),(1201,103366442328209),(1202,21270102396305980740333668465476108313),(1203,21270102396309607517792516752657547296),(1204,2892063),(1205,21270102396305980408148146756421730326),(1206,1139534414675984537),(1207,297140974198442152776033648692),(1208,106692426496977927421018174),(1209,21270122678717397780733518756146823200),(1210,1058466873409683663),(1211,1107986675685179443),(1212,119311173296331),(1213,3547423),(1214,9076626847213594812551),(1215,1094478076094898346),(1216,129359785614752224446758974),(1217,2482463),(1218,15839617219),(1219,128657491705979),(1220,86441664500193498298056718),(1221,9076743940254351663158),(1222,136351656632407),(1223,136353804632183),(1224,747749033136291575730931097614),(1225,8965991420966902775942),(1226,3689592037712513531922),(1227,1288079525166710806),(1228,1900749),(1229,1062978716421144715),(1230,15772016779),(1231,11179150281119969263630),(1232,16980541611),(1233,139103993397456),(1234,1013431976714764441),(1235,2040044),(1236,8302025745496863408282),(1237,9335174032860487762098),(1238,103914385932346),(1239,21270183535851542438757256940415844384),(1240,1013431976446255264),(1241,1818839),(1242,963850593868234838),(1243,3514721),(1244,1013431976446206112),(1245,86745150360733360006496288),(1246,316941969902744220258340618254),(1247,8006823785576304336950),(1248,1135026965348048954),(1249,27808651491856697866321945),(1250,3416379),(1251,2580767),(1252,981864992377716826),(1253,3121499),(1254,1134987379708313724),(1255,1008886590141939808),(1256,837749804301860922),(1257,247613398103517356856889901090),(1258,9335065929974340403360),(1259,118211460325578),(1260,106692426510490925729153116),(1261,1139534415615557826),(1262,2072736),(1263,12282355882),(1264,8966117539351138853062),(1265,122060556427459),(1266,3383607),(1267,968375087236792470),(1268,94907281323600021660590106),(1269,13355992209000575574090),(1270,2810167),(1271,86744781268205005653196822),(1272,2810143),(1273,2393557092557860841794184916713494),(1274,1103503418432487618),(1275,1135043459901522039),(1276,2547999),(1277,927841586917597262),(1278,1117005969500332110),(1279,819735405792378934),(1280,11745214603),(1281,1135007169977966679),(1282,1107986125593895062),(1283,1139532216458084546),(1284,9150593984536427307062),(1285,931039717589282766653393403976),(1286,3514655),(1287,1117015867252465760),(1288,1117010367815278650),(1289,1013429225385042039),(1290,846779546028261515),(1291,1139547611231617208),(1292,1532088),(1293,139103993200841),(1294,103366643826827),(1295,1108007568553828502),(1296,1108019114768277717),(1297,1117015865104982112),(1298,2580791),(1299,93998483759847569669636122),(1300,133606502391978),(1301,16510623951),(1302,12282355854),(1303,106390194929469984248299552),(1304,2892111),(1305,8302030243598127038518),(1306,3416411),(1307,2842967),(1308,1108019114768220338),(1309,1135030815182258254),(1310,2744607),(1311,272370990074076802768334700561),(1312,136354475286653),(1313,1117015865105063990),(1314,123156040745056),(1315,136905506955477),(1316,67103057766500568564629638),(1317,68009899709672679297040544),(1318,2393557092557860841794184916680718),(1319,102266258841646),(1320,12483674175),(1321,12617777209),(1322,14631485535),(1323,123708951314567),(1324,127556637876399),(1325,14362894431),(1326,16510378150),(1327,15906234534),(1328,13960077478),(1329,16980074656),(1330,927821796849270862),(1331,1008926173768187931),(1332,113812004266123),(1333,292182261094393750386712453134),(1334,2596450522304369832752552287059982),(1335,9076640358562769608851),(1336,1777865),(1337,130870721258093759498108954),(1338,1053965469784858720),(1339,9298167939323382202461),(1340,15772238013),(1341,16577724511),(1342,65893393987040003142942866),(1343,124524082331790107717861432),(1344,1933393),(1345,2023510),(1346,16576872534),(1347,2028404386284037923460473700827142),(1348,247607957051741242705001398278),(1349,113647623803040771750133816),(1350,12765709902292852490266),(1351,136904030421197),(1352,16576593974),(1353,114856992344515369245704252),(1354,96217402032263),(1355,20273120413575898894537983137881047062),(1356,9150422825756194070571),(1357,116562259992770),(1358,930969599633477189229053665305),(1359,940873120095352198417775075357),(1360,129207784136843),(1361,8670969634171181908110),(1362,1062972671187845264),(1363,106692426492474327390945336),(1364,139103993348266),(1365,95207262005507409876238374),(1366,139104597401820),(1367,139100838338653),(1368,8191345281055680061587),(1369,3481963),(1370,15906234510),(1371,12685009038),(1372,896305464738883709021490470959),(1373,1103514963975757970),(1374,139102986403949),(1375,130870721258093759498174506),(1376,15839396041),(1377,1950108670390173718),(1378,1139545411738575036),(1379,122060489121946),(1380,1094477526137757862),(1381,136905708290246),(1382,123709823844559),(1383,113647623803040771749904440),(1384,139104597278907),(1385,1801489334609272850),(1386,133606435012778),(1387,1094495120404332698),(1388,999917328669425806),(1389,1013431426891710658),(1390,999917328669425865),(1391,1013429227600052418),(1392,1121520016837673154),(1393,9298280544713001599177),(1394,930969599633477189228986564633),(1395,128452869835063674763034666),(1396,123708951314630),(1397,136355885326525),(1398,1013426478418329794),(1399,16980476124),(1400,1094477526070509718),(1401,1094477526070542490),(1402,8006778740779172716598),(1403,130870721388699248270729266),(1404,9076798002144061571279),(1405,139100771664026),(1406,8670969634171249090758),(1407,106390010462029247152390169),(1408,819750799357165583),(1409,1643868843061608482),(1410,995408227322675336),(1411,304559849242337867548942614550),(1412,86745150360733360006561824),(1413,2596388618048186536242780974563350),(1414,999919527894032538),(1415,10551929457416452915225),(1416,777464128104366579398798975002),(1417,1094498968359362743),(1418,12550815898),(1419,11621872138888998502414),(1420,1013431976714674321),(1421,21270122678717397780733520955706949664),(1422,21270122678717397670044048764036431898),(1423,21270122678716490975679337792155541566),(1424,309520677191744295698673778750),(1425,693282995252667918627511648273),(1426,2028466290842674116885172300431366),(1427,135253957615782),(1428,9187586567822124949714),(1429,76171477328801311168807090),(1430,16980541660),(1431,579423041886100376785130193090),(1432,292182261094393750386712428558),(1433,62478705876360715487430557067434180696),(1434,2040016),(1435,2596440612436383308479007469862934),(1436,11326598117525976858630),(1437,103366442328217),(1438,2028466291749516060052333485178886),(1439,136905574121656),(1440,1013429226861772953),(1441,123709286916290),(1442,104576031423286146071388189),(1443,127557913182402),(1444,316941969755170284161741307926),(1445,10551947485560401297437),(1446,10551960980964577091606),(1447,9187586567821520986325),(1448,702645114417455128),(1449,7674746342559779528844),(1450,118211594543254),(1451,1108019114164265138),(1452,2596450515956845183492593700569114),(1453,940873120095352194018654511133),(1454,102815746990234),(1455,15772434602),(1456,1108019113089736755),(1457,11745214507),(1458,86744781268205005653295126),(1459,837769594638655542),(1460,2454463744304090334784360649203726),(1461,174244180207763565984792705282789303648285),(1462,292182262275129497288859451418),(1463,871548476862227118711013711904),(1464,139103993299131),(1465,16980467920),(1466,15089733922307694616582),(1467,86744486264428210126667790),(1468,102816686514329),(1469,139100570230937),(1470,100067235586094),(1471,1108013066850197639),(1472,135255501094951),(1473,15570952337),(1474,21270122678717397669908923731241484314),(1475,21270122678717397669908923180881625114),(1476,13023824688490924425238),(1477,21270122678717397669908921531949793302),(1478,10551947470165225160721),(1479,9076798002144061571207),(1480,999913480378728583),(1481,2474686732181540971100388301422614),(1482,3652752582862803386374),(1483,1310777),(1484,16980345037),(1485,123707676098713),(1486,12765570287955624935483),(1487,2596388618048186500213983955599374),(1488,1121520017039089872),(1489,1013431425616593053),(1490,200119438647377),(1491,1540129),(1492,307044494512725194975226642484),(1493,139104060407995),(1494,21270122678717397780733520955170078752),(1495,74357498213481072832348354),(1496,986391685037899933),(1497,1121531559427752086),(1498,1139547611231781084),(1499,16711647415),(1500,16577380406),(1501,94905178255164030256037930),(1502,8670983146620136865997),(1503,114856992344515369245573180),(1504,135805323829418),(1505,1013431976244936864),(1506,9076897096180008968405),(1507,76171477328801312108347602),(1508,1108013066850058414),(1509,1121531563521540185),(1510,21269879237803836422893505246585421841),(1511,247615211787444229074806390802),(1512,93696104843582412694151218),(1513,70730351783727463988322508),(1514,1139544861982810325),(1515,2040030),(1516,1108019665060642899),(1517,1139544312227045589),(1518,139103993299101),(1519,102816283861146),(1520,1933417),(1521,129207784546506),(1522,16510623963),(1523,102816283967515),(1524,16712040656),(1525,86441664446150300957622289),(1526,1121524414548639938),(1527,1990878),(1528,129757339050187),(1529,133606502162635),(1530,100952648237410513916125198),(1531,1121515618656944322),(1532,1121531563521802423),(1533,16712106200),(1534,2231297813008084768923774814994446),(1535,1108019114164297941),(1536,2596450515956808276490345509003290),(1537,1058465223739359286),(1538,10551947485560669921312),(1539,67962582286409492337425954336688685066),(1540,139102986543292),(1541,136905506881749),(1542,86441664369585259001626649),(1543,104879037767555983658958910),(1544,86441553801714655719301145),(1545,15772287181),(1546,174244180207756136531020662605006894219289),(1547,104576695564620694282690589),(1548,1925328),(1549,9076798001593969721479),(1551,1139531666299707580),(1552,1704096),(1553,873790146729861258),(1554,16617195862012337906097615151594356742),(1555,1818807),(1556,32947139744648418761965634),(1557,31737992492042912719716392),(1558,128108339781774),(1559,1108019113090236533),(1560,136904366022857),(1561,10551929457416050253841),(1562,1532064),(1563,1094477525197996179),(1564,10552235719785313468438),(1565,104576695632174688693272605),(1566,9298276039463636992210),(1567,16979853469),(1568,74357498213482722636710082),(1569,1121515617918664857),(1570,15772434619),(1572,16309379259),(1573,135255098466502),(1574,15772434634),(1579,247614002861624614445631684626),(1580,1139532215182966941),(1583,15168364745),(1584,16711418009),(1587,133606435119305),(1589,129207784661197),(1590,1135044011537178840),(1591,15839338695),(1592,1933513),(1593,56831271436799871424332747846074318855),(1596,8671014673466326098114),(1597,139103993299146),(1599,6937420967582208273945560611455046),(1601,1121531562716496025),(1602,1067481768373346442),(1603,8929070911221921112234),(1604,1089974476467519658),(1605,316948316947800696835816341529),(1606,2028466290842674116885172300505094),(1607,9076640358011872919699),(1608,123709353738286),(1609,9335110974767915237570),(1610,1900625),(1619,133606435135689),(1622,995412079908815042),(1624,1094478076094898330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2095307,get4 s2095307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2095307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fc0f18c2d0bc1 0x143c32683e501b2 0x1b7c3688b330a1a 0x18bc45288d10b06) (w 0x6ac2cc87cf12ba 0x129c371841b106e 0xfe436884171196 0x23242c18bd711a6)) (q (w 0xcd4233845d15ea 0x29c431688c5081e 0x26fc4aa8167119e 0xfda1f2cbb91186) (w 0x160c1f283970132 0x22944628af51192 0x59c467862f0c5a 0xe5e22e844482cf))) (q (q (w 0xcd21f2c6791441 0x172431b49bf9806 0x59c330840f0c3a 0x288653888c3137e) (w 0x2bd628880db0a19 0x174412083ef0dd9 0x22940b3863d0b9a 0x173651088cf0c5e)) (q (w 0x234433c83e70dd9 0x3e45264a2182ce 0x173651085cc949b 0x28862688c7915c1) (w 0x18b446788c3137d 0x26fe2e688c514e2 0x2cce3168c13119d 0xed431c85c90c15)))) (q (q (q (w 0x26fc30e81671666 0x1734462862d119e 0x17361da83a082cf 0x26fe27d8a37090d) (w 0x184430683b90739 0x28c651883dc946f 0x16c20d7c1af04d5 0x964169426b8832)) (q (w 0x2ee604b82409667 0x300e05c837516a5 0x307616a80d905a1 0xbe2616c7cb0b29) (w 0x15cc0cc4c47829e 0x1a942f34c4f8292 0x99c3b3880104a2 0x3146503850e8ecf))) (q (q (w 0x128a629c1d50bc5 0x25aa62ac49d0f66 0x176c2f185e503aa 0x31761da842a98b7) (w 0x29ee2b28a7b0dd9 0x4a631c5650dd9 0x117c6564c6581aa 0xd94634c5150a22)) (q (w 0x31de12d864e98eb 0x128a2e6c5cd07e9 0xa524bcc3f512f2 0x85c31c4c7d83c2) (w 0x325e0f385e29903 0x178a555caab0589 0x31d41f94c998692 0xe543084c7587ee))))) (q (q (q (q (w 0x1b1c1e0855a9937 0x25e45aa4c9d8d92 0x17824bcc34915b2 0x1c640344c9f8692) (w 0xbc2f14ca18dfa 0x10fc5aa4ca3805a 0x32a60fb8a88994b 0x31424bbc1d512ed)) (q (w 0x2b1c1988541183e 0x307e2f485dc8a83 0xbdc12582dd0585 0x2a3e5478ae085ef) (w 0x18da628c0651511 0xee43084cab8bde 0x1f441f4cad8c1a 0x23c5364caf811e))) (q (q (w 0x41433884889967 0x236c0a3887c996b 0x32e62988594996f 0x32ee46486711239) (w 0x96a65ec1051661 0x192c32480dd188a 0x2afc3a64c458ce6 0x74618081d0997f)) (q (w 0x308a660c1c30611 0x330e11f823d00b2 0x307417f88c30402 0xb8c10082d50402) (w 0xc042a74cc58552 0xbec45f454f998a 0xaa42a78cc585fe 0x2df61808b7c8a9f)))) (q (q (q (w 0x331e16a8c1d1985 0x11ac3324cc98402 0x33363658ccb8d8e 0xb3e11e8289059d) (w 0x333e3258b570cd1 0xd42359c6b30d1d 0x1c344064cd186d2 0x334e2dd85e28e1b)) (q (w 0x2dc266ac5bb0bb9 0x332e17586231996 0x199266bc45f0889 0x2adc16a4665958a) (w 0x19943314ac58402 0x147428f888c8cc7 0x222c25e88508ccb 0x24cc25e886299b3))) (q (q (w 0x33765a1863c99b7 0x337e470851f10ed 0xf72670c7db039d 0x19ec3764ce38702) (w 0x1a0c0ef829699cb 0x81e10382d483bf 0x199444085311269 0x1b8436a86b299cf)) (q (w 0x196c3634ce98dce 0x33b633986ec99d7 0x2cf2677cb3311a1 0x27fa1c1c38306f6) (w 0x19445ec4cf185fe 0x29de6738a7697b3 0x1932679c2ff1195 0x15f43764cf58cf2)))))) (q (q (q (q (q (w 0x33e665188ac99ef 0x33ee20f84250669 0x319454ac02b1529 0x1bac14a828f19fb) (w 0x276c503855a99ff 0x34062358c59077a 0x84c10b86cb1342 0x340e1028b5e9343)) (q (w 0x2ec2682c3330855 0xb9c1824bb185da 0x34265a187c09a0f 0x156a685c62718e1) (w 0x34043654d0d877a 0x343e1788d018d8e 0xdb2688c57b165d 0xfe45d6436d8d56))) (q (q (w 0x34561c084f89a27 0x277a68bc4270669 0x5a42874d1983ea 0x34760fc85fe9a37) (w 0x347e1a880090889 0x1874690c5eb0669 0x34962f486689a47 0x349e01d803913a5)) (q (w 0x2862694c39507e5 0x1bcc4a94d2b8556 0xb52696ca41127e 0x12cc42c4d2f85c6) (w 0x12cc42b4d3191d2 0xaac1e34d3391a6 0x34de155830a9a6b 0x34e625784b310c9)))) (q (q (q (w 0x34e443684b11279 0x247c25e88609a77 0x34fe69d89271a7b 0x24326a0c3811299) (w 0x8fa6a1c85f0962 0x90a6a2c05f00b2 0x784147424383c2 0x24e425888689a8f)) (q (w 0x21ac258893a9a93 0x353617883049a97 0x8f26a7c21b0c75 0x17a469a4d5180b6) (w 0x354e10989de9a6b 0x8444cd4d55860a 0x35466a882409337 0x355e1978b411371))) (q (q (w 0x356620b8429195d 0x2e6a606c1a11819 0x8041674d5b855e 0x17a434f42cf860a) (w 0x357e29f89a89abb 0x16f24c8c62f1321 0xc743d945bd863e 0x358661a8cc48f67)) (q (w 0x1daa4f0c58113c1 0x161456c476b8cea 0x34e669c8d3c95b3 0x2f5257cc58515f1) (w 0x19cc5a74bd58cbe 0x2e762b98b9c969f 0x2b721a3c675068d 0x1a9417b4add8b0a))))) (q (q (q (q (w 0x32d62bb8cb485ef 0x77a5fcc67717f1 0x15c45a241df8226 0x204e18e8812968b) (w 0x209a61dc5731875 0x15e45f548278d46 0x305e2b88c1697d7 0x26221e9c67107a5)) (q (w 0x16141a549898ae6 0x30460d08c108697 0x257a1b3c36b06cd 0x15dc3df495f8b0a) (w 0x34763548d1c8f7f 0x2c1a15dc6db0575 0x278c59746db8dba 0x2cbe18a8c56960f))) (q (q (w 0x25ba5e9c58517a5 0x12c4645496f8b8a 0xe26189838898af 0x31a24bcc58512f1) (w 0x15d46394ac7958e 0x2c7e3538b1e98d3 0x2f225b4c57716d1 0x15bc4df4c738cea)) (q (w 0x15be2b7888e937f 0x2932447c58318e9 0x15dc6034a4d8aee 0x30562bb8c14980f) (w 0x316a408c5791021 0x2408c4c5b8cde 0x18c1ce4117822e 0x2ef208cc60b0c1a)))) (q (q (q (w 0x19fc57c4bbd8af6 0x2bf62c18afc95f3 0x30ea63ac67f1931 0x15a41e94c3b8d46) (w 0x15a617d898887a7 0x1efa4afc67b12bd 0x18bc68e47bf85fe 0x2c7e2b88b1e9313)) (q (w 0x19a25b4c66d16d1 0xac450c4c8b85ce 0x24fc0d2888c9933 0x229c52887409a3b) (w 0x34f655b83088e83 0xd426b1c5170a1d 0x129433c85bb16fe 0x35962e8824096ff))) (q (q (w 0xc126b3c395111d 0x2ad431d4d698562 0x35ae4db8594956b 0x35b648d8403109d) (w 0x35be418840310f9 0xe726b8c1e114bd 0x2f843484d73876a 0xc225f0c7cf12ba)) (q (w 0x25745674d7585de 0x35e610d89a69aef 0x35ee18480b10c75 0x18ec2de83e90bc5) (w 0xa5c102821704ae 0x31f21f4c1e1047a 0x33442f14c7d8d02 0x35f61c0860299a3))))))) (q (q (q (q (q (q (w 0x331a6bfc20113bd 0x330c16a4d81841a 0x360e00580090402 0x33da6c2c0d302dd) (w 0xb8c1674cf78cfe 0x145c3868690859f 0x18ec0c385e507f2 0x8f452f82150c72)) (q (w 0xc144748299051a 0x1b8436a82ef176e 0x67c06680d30dce 0x216408888dd0962) (w 0xc12066c2fb020e 0xb3c066470d85de 0x2c451640cd81a6 0xa346a783049b0f))) (q (q (w 0x362e16c83049b13 0x361c31d8d8914bd 0xb3c47080cd038e 0x33617d810701a6) (w 0x28b2167c1e114c1 0xb3c0e28417013e 0x3360068a95019a 0xbfc50c830319dd)) (q (w 0xe045bb4cef998a 0x34c6774195832a 0x153c50c40cd819a 0xc246a98d6096ef) (w 0x354410089d099df 0x2a5417d828d047a 0xa3667780cd1aaa 0x1024e5c9cb0d79)))) (q (q (q (w 0x2b5c464437586ea 0x26f416b814904be 0x1fc02e88d50a62 0x20dc46588750806) (w 0x231411f8cc31a0e 0x153c0df81c3036a 0x4540078a69041a 0xa3466289ff0236)) (q (w 0x1b540788a95019a 0x336677819f05fe 0x2592146cb771989 0x1b9c37086d50806) (w 0x33141718d8292cb 0x22b604d88ac95af 0x2dde20d8417038d 0x330e12085d107e9))) (q (q (w 0xb526b0c2011989 0x23426c1ccc500b2 0x360c6788161186e 0x2b5c17f8cc505ca) (w 0x2f043764c37847e 0x2ddc0e3863d0afe 0xb8c6c14d87812e 0x360e6b0823f198a)) (q (w 0x2c431e85e91931 0x30dc6c38d83013e 0x33146778d61047e 0x277c146cad7051a) (w 0x7841464ad78402 0x274434083e8986f 0x354412082fb0136 0x8f4109830487d3))))) (q (q (q (q (w 0x309a6c1cc371ac3 0x20e44b288e10b4a 0x18e431d85e50162 0xa642a78859042e) (w 0x23a41f488db1b06 0x334677819f05f6 0x90411e8ad7051a 0x19dc5d943e9986e)) (q (w 0x3341468c3707d2 0x29446958b7c819b 0x34c16943e9819a 0x2b5e2dd8cce92cb) (w 0x34325d9c10f13cd 0x294261bc63b0cbe 0xb42677c0cd186a 0x18ec0e8c21703a2))) (q (q (w 0xc044558c911686 0x203428e8d6a9157 0x17943138691117a 0x1b8436a863d0c76) (w 0x74431c4c918dce 0x1f3c4ae86910bca 0x12f464883f90b32 0x1b8436a88ab1166)) (q (w 0xc0c14c819f0dce 0xc0442a88b11176 0xfa40668a510a9e 0x1fa430146e799de) (w 0x29443738a188fd3 0xc0445e46e7819a 0x33450c8a509157 0x22f63138ccc9163)))) (q (q (q (w 0x309a648c21705a1 0x3345be86e70af6 0x14246178ce89ad7 0x5a44398c270a62) (w 0xa6412a867d05a6 0x153c42a88bb097a 0x67c52888ab1172 0x2df467783030dce)) (q (w 0xc041f48d6b1166 0x33a2373c8b1019a 0x1b2c05985170ca2 0x35ac45984bd0dce) (w 0x33bc1818299033e 0xc0442a83e91176 0x744458854f019a 0x294467788b10606))) (q (q (w 0x154456f40cd819a 0xfa6281849c83a3 0x24c2230c4610ccd 0x5ba2a7c8890a4e) (w 0x18660e82d500c2 0x331a2a8cd33118d 0x160c28a46e7841e 0x5140a1870490ab)) (q (w 0x22ae39b817c90e7 0xc22458c67d0c99 0xc414848b38372 0x2df245dc2551592) (w 0x25fc665428d851a 0x5ba564c2e30412 0x16455b4c2f8302 0x279a677c2d105ae)))))) (q (q (q (q (q (w 0x10b46b149e78222 0x13dc5ec86bc9a67 0x358e3e1881717b3 0x35ae35189810e22) (w 0x205635187111029 0x360e33d85850dd9 0xa8c25980fb12d5 0x16042c1835092d7)) (q (w 0x36262f48c729b0f 0x2bb629d853915d9 0x121637084850335 0x243a67cc6eb19f1) (w 0x164a6c6c5810b0a 0x164e04083811462 0x2202518ca4f0051 0x6642b48a4f828e))) (q (q (w 0x36462f48bc89b1f 0x20e446d851f0b25 0x239443b88e111be 0xe04495459394f6) (w 0x1aa41634d939222 0xbec17e88be9b2b 0x293e0ac8a4e9b2f 0xb426ccc3810fad)) (q (w 0x189c4d34d9b85ce 0x367e04089169b3b 0x368608280f710c1 0x368e1418a250591) (w 0x2c6a6d2c6f31759 0x24ec43586f3097a 0x1bcc4b94da794f6 0x36ae0a488769b53)))) (q (q (q (w 0x36b642c80f911b9 0x368442b80f9118d 0x233c67188c49b43 0x69c0d4884499c7) (w 0x8d44c185689b5f 0x18bc4a44db185f6 0x36c603e8db09b67 0x162446d84030b25)) (q (w 0x20e40d888e50c5e 0xdac4f0459390ee 0x15e45fe436b86ca 0x18c42bc874097fb) (w 0x4141424741914e 0x36d60a38c0c914f 0x25fa5c2c2fb1709 0x1bac6a34db78412))) (q (q (w 0xb1c11582849a8f 0x28344e287091302 0x21926dcc73b0e7a 0x1da44014dbb81ee) (w 0x99c12786570ed3 0x200e3388924849f 0x1af42ca86511795 0xdbc057803e9797)) (q (w 0x16c02b821e815f 0x18c4317891480af 0x87e0e2830880b7 0xc7c18e832d178d) (w 0x22c612a88b086df 0x13e26dec6791455 0x34a245ac6ab116a 0x87405b4d298b06))))) (q (q (q (q (w 0x56403e8198816f 0x18bc0fc8db09b7f 0x37061ca890c9b63 0x331a6e1c5290f1d) (w 0x14a43c84dc58436 0x19442774dc78a5a 0x37261cd861089df 0x370a5b7c4b916dd)) (q (w 0x8346774dc38a5a 0x372e2dd880299df 0x1d6a6e6c6a31239 0x328c6684dcf812e) (w 0x374e298887e9ba3 0x2e426eac08f0331 0x55437b4b91872a 0x295e1ca8a569baf))) (q (q (w 0x1fba6ecc5e9167d 0x348c31d47ef8e8a 0x51c43f4ddb9686 0x377e10b89a69bbb) (w 0x1d326f0c4290c75 0x5645464a7394e6 0x378e1bc8395123a 0x37963ad839514a9)) (q (w 0x379e2bf84190b65 0x1af425385170b69 0x2d5c3288cfb103e 0x37a638888170c96) (w 0x10d26f5c4a71815 0x13e427d87af0a42 0x40402685f90e0a 0x265c2b48d9501fa)))) (q (q (q (w 0xbec39c87750f76 0x2e12026c1590d4a 0x37b648e8a5502b2 0x37be3278b570889) (w 0x21fc29884031759 0x37ce0ea82869be3 0x37d635f85f709f1 0x114c6fbc35d165d)) (q (w 0x165c20284f70d7a 0x247c420851d0b2a 0x1b44490857f012e 0x348c66e44538dc6) (w 0x248c2dd8a2916ae 0x114c48685870c5a 0xb14163824d03ea 0x271451a88190f96))) (q (q (w 0x1c42b4873b0e72 0x1bac35282fb11e6 0x13da229c91d02b2 0x192c21686511396) (w 0x272e37186d10c9e 0xfe46fcc5cb0c79 0x1343e585970482 0x14744e585bb1246)) (q (w 0x1b44352889711e2 0x3372026c1590dc6 0x248c2dd8b571bb6 0x247c515890d0c5a) (w 0x23cc48e8453009a 0x844308404d8dd6 0x33e42218507136a 0x18b449185bb0c9e)))))))) (q (q (q (q (q (q (q (w 0x1bac0268583121a 0x13646388dd17de 0x1b4428e8b091719 0x112c6fb44538dc6) (w 0x13dc2ca8597074a 0x2ec51a87cb151a 0x15a44da873b0e72 0x248403880990136)) (q (w 0x56437186d10d4a 0xabc66746e38a3a 0x25ec4cb8da11676 0x193c21684f70f8a) (w 0x272e0ac86a50d5e 0x8fc0da8ddf0561 0x247c37183050612 0xc22371cbef0afe))) (q (q (w 0x1b8c2c38b8d837a 0x1842371cbef123a 0x110c2838cd10406 0x248c2dd864f19f2) (w 0x1b8c2c1890d0c5a 0xb7c43f8bef0dd6 0x2374479804d05b2 0x112c1ae896e809b)) (q (w 0x165c2ca824b074a 0xb1454684f70d7a 0x271451a88190f96 0x1a9417d873b0e72) (w 0x358a371c51d0de2 0x9ec162877d0eea 0x35ac33786e3132e 0x1a9417d86f10a3a)))) (q (q (q (w 0x291c5a1427b82b2 0x28d45ec4cf9966a 0x6f46ba4bd99032 0x2f64293887f1ac7) (w 0x87a6edc6a50e76 0x2fac0388841156e 0x87e0ac82fb0ad2 0x243410f81591bb5)) (q (w 0x1bac13d891f1456 0x87e5f788f1118e 0x87c3778cf9124d 0x23cc478827b123e) (w 0x87e5f786eb118e 0x368413dc1b50611 0x9341644ddb932e 0x9b44918b2f0bee))) (q (q (w 0xe941ae8dcb0896 0x165c4e584f70b2a 0x2484478851d151a 0x19bc0ac86a505f6) (w 0x2e3448f45f7918e 0xbec4c085f71397 0x271450686eb0d4a 0x1f2c39d8819146a)) (q (w 0x17de5f78ddb0e72 0x21fc2fb86f11395 0x295410f82d905be 0x1c45b1421f923a) (w 0x17de17d8199058e 0x21fc29f81bd1351 0x26a64798141028e 0x35d24e5c1b51ae9))))) (q (q (q (q (w 0x1fc4208b638372 0xde01b80a8971b 0x371c38d8b7500d6 0x165c2cc83570a5a) (w 0x6e4420840307be 0x1e7c3e582ef0612 0xaf439f87390e3e 0x21fc4e58861171a)) (q (w 0x2484478814702aa 0x1bc446e88c7112e 0x37de630898e86af 0x21044e281bf1046) (w 0x65c5f585f71b42 0x25bc35d45f785f6 0x12dc2cb86130a5a 0x1fdc20180570976))) (q (q (w 0xc240dc8841013e 0x23c44e582ef10c2 0x243446e86a505f6 0x116c4b740578de2) (w 0x5f435e83ad06ba 0x14c42ca86bf0b2e 0x8f40f1805710fe 0x19bc12581f5047e)) (q (w 0x1f2c4c082c5058e 0x283439989c51032 0xd5c2fb873b0e72 0x160c48f890d0de2) (w 0xbec4788bef0af6 0x13410f86a5118e 0x75411e405791ba 0x17de2b28bee875b)))) (q (q (q (w 0x124035405780ae 0x74c38d80390152 0xf746e18dc70a5a 0x1fdc20184bb0b2e) (w 0x210438f879f0f96 0x6e4430873f0e72 0x2e3418489cb0332 0x247c48686f106ae)) (q (w 0x23c45f7857b0b06 0x237417d88971242 0xb7c16e82d910fe 0x87c02b85f711ba) (w 0x18f201cc8dd009a 0x105c59a40499986 0x15e3098be8809b 0x15ec199853b0219))) (q (q (w 0x7d40ea8a96821b 0x87e17d823f0482 0xa6414082130759 0x24921abc3090616) (w 0x272c43040398072 0xeb60d281a910fe 0x28a435dc62d1245 0x86c4208097121a)) (q (w 0x34f443f81a30426 0x2a5e0cf83091396 0xb1c6e1c9c70339 0xbbc43f4dfb85f6) (w 0x2a5c6fec8610342 0x289a54bc19f0612 0xbec43f8357028e 0xc2416c88dd0d4a)))))) (q (q (q (q (q (w 0xe454b892486af 0x15ec60b891c944f 0x28a45f787c31246 0x373c04b8981121a) (w 0x237435282fb1a7a 0x86c109898f10fe 0x249c37783091396 0x289c1d6891f18c2)) (q (w 0x21fc0d18841033e 0x2472513c0391396 0x37f24d4c1591352 0xe40cf8309144e) (w 0xd5e4e583568073 0x1bda01cc0391249 0x10345a04a278202 0x741ae8786881b))) (q (q (w 0xebc022845b017a 0x65c2ca85970d7a 0x205c0bf817d0332 0x1dd439a8a0d136e) (w 0x51c29882c50efa 0x15b435282fb05be 0xa6438640bd8de2 0x231c10f80711662)) (q (w 0x272c6d0856d0d4a 0x225c1d680bd10fe 0x87e36f88f11242 0x9b43c785f30c65) (w 0xd7425b8d391032 0xf1439d813f074a 0x376c28e87d708a6 0x23c448e858702b2)))) (q (q (q (w 0x1a9411082fb1242 0xeb4378856d0b12 0x114e4e58da110c2 0x243414c8b8d1661) (w 0x18ce36f8583060a 0x114c3bac8b31081 0x87c16c8bef0c66 0x272c6d0856d118e)) (q (w 0x225c1d680bd10fe 0x243210fc8f11242 0x37b4536858300fe 0x1b8c4cb445385f6) (w 0x96a319c56d02b2 0x145c28986e381ba 0xf742cb814106f2 0x27143cf87cb058a))) (q (q (w 0xaf439d873f0e72 0x160c486807f0806 0x114c3378633123a 0x368443088c705f6) (w 0x87c2b68bef1396 0x225c1d680bd10fe 0x92437888f11242 0x114e46e86a50072)) (q (w 0x12c03b81511511 0x2e2c536879d053e 0xfe459a463385f6 0x56428e813e952f) (w 0x2e36378856d05f6 0x27c12081d504fd 0x1cf4004800d0e12 0xc1415e829904b6))))) (q (q (q (q (w 0x24742c1890d00fe 0x263c5f78a97171a 0x114c16c82dd0c66 0xbec10f8b631082) (w 0x1bc42b686a5118e 0x21fc4e58da110c2 0xe412483ad017a 0x23c4490889711ba)) (q (w 0x206c0cb421f924a 0xeb635282fb1352 0x96c52a80d91abd 0x368418482d9075a) (w 0x237447989cb037a 0x87c48f80390492 0x1c40e18d3c88a7 0x247c1d681991b42))) (q (q (w 0xb143be8a0d043e 0x21fc16f82fb028e 0x92446e86a508a6 0xeb649285f70072) (w 0x2184630898f06ad 0x67c6b1887f0342 0x231c10f891f075a 0x316201cc0390492)) (q (w 0x87e31386cb18e2 0xd5e12083ef0bc5 0x2d121d6c6511515 0x31c450343ef8f7a) (w 0x65c15f871088a7 0x1a32319c73905f6 0x147c1b6481b83de 0x40402286f69517)))) (q (q (q (w 0xbec5a6819901fa 0x13442d74045828e 0x134c67d4dcf8762 0x1b2267dc5af0b62) (w 0x1b0434c4ddb8cb6 0xc1c0e188609bdb 0x18ea6fec2990546 0x189c6ffcc711a02)) (q (w 0xe449482f111e6 0x38062cf89dc8073 0x1141d7835d0fa1 0x5fc2ca859708aa) (w 0x1cd450689b702fa 0x119c5a34045828e 0x23cc2f48dd90d3e 0x33e21d7c685150a))) (q (q (w 0x184c549445591e6 0x362239aca29188a 0xf0419a4a858b76 0x1cd2549c63b14e2) (w 0x300c31f47358b76 0xb1c022877c9807 0x1a9417d81470a62 0x2a0c56b40458de2)) (q (w 0x380e124892519f3 0x38163e18de31899 0x2b5c12482c30efa 0x237435282fb0b76) (w 0x243431789231252 0x249401c88af0c62 0xa02703ca83123e 0x2b541248de30eda))))))) (q (q (q (q (q (q (w 0x1db649482fb15ae 0x67c0da804510fd 0x29ec44b892111e2 0x2bdc48e4045923e) (w 0x9246f183950f8a 0xbec33c8ad715aa 0x249457bc9290d4a 0x247c46e8e0703ea)) (q (w 0x18c4486862f1246 0x2cc2703c039115e 0x2104151807d1c06 0x6d40dc88611b42) (w 0x1b7c53d88c7033e 0x380e493862f1246 0x2d7a118c76f0461 0x1dbe0758189042a))) (q (q (w 0x21846d081a91661 0xda419a855f0ede 0x231c479823103aa 0x19e436f891f14f6) (w 0x18c448685bb0cc2 0x8c6124862f1246 0x106c05bc0b70c75 0x8c4038807d1082)) (q (w 0x248c17d867915ae 0xb64318890d0c5e 0x381c16f887f1c06 0x237401c88af1252) (w 0x380c16c8a53124a 0x24a470382df10fe 0x8c646e8039115e 0x249433c8a530ed9)))) (q (q (q (w 0x380c11881f50456 0x381c16c82df10fe 0x247c49488c711ba 0x243431789230dbe) (w 0x8ae01c88af0c62 0x1dc2118c2df10fd 0x2b5c12482811c0a 0x237449488c705f6)) (q (w 0x18c448686df123e 0x18bc49185bb0cf2 0x112330c039115e 0x24a44638e030462) (w 0xb641098af6808b 0xa8c4308045061a 0x231c46e86610532 0x24343178923123e))) (q (q (w 0x249c01c88af0c62 0x8ac1128227124a 0x2492022c039115e 0x18bc4918045150a) (w 0x2a22022c039115e 0x89611c81d903ae 0x55448e888f00e2 0xb1c126814102b2)) (q (w 0x248447882c305ee 0x1a9417d88f3112e 0x8ac0fa8ad48457 0x92467c42319bc6) (w 0x24a435282fb0586 0x66400a8b748cc3 0xcdc2c78dc7192e 0xf741f086bf06aa))))) (q (q (q (q (w 0x2b5451483790c26 0x19840fa8a830b76 0x23c4118890d011e 0x22bc46388971242) (w 0x26043e187a1141a 0x205c3a6870f0ebe 0x29ec352898f0e22 0xbec494891f0de2)) (q (w 0x163e6f181b28463 0x96a330c8dd1252 0x16ec6688ccf0012 0xbec11c81d51506) (w 0x1db601c88af11ba 0x1dbe15081d70501 0x3f408086f70e26 0x7dc15c82b5033a))) (q (q (w 0x1984486808f0eda 0x2484478823105ba 0xe445788c7112e 0x26043e18a0d124e) (w 0x263c3a687730ebe 0x247c3788a7b0d4a 0x8c646e82fb1252 0x2d5c19a8a9b0f81)) (q (w 0xde41c586030b6e 0xb0c12488f30456 0x56448e89290d4a 0x248c0fc82fb1b2a) (w 0x23c112422b8cf2 0x5440aa822b121a 0x225c49088f11b2a 0x248c0fc82f705f6)))) (q (q (q (w 0x344c31d42259252 0x91c30986b70356 0x1f6c3b081cf1312 0x8e40eb87070e8a) (w 0x1d7c44b89211322 0x7e417b88230fca 0x1bc4352874d0e1e 0xb64184424785f6)) (q (w 0x5441268b868cc3 0x6e433046b785f6 0x21fc123807d1082 0x8c4491822505be) (w 0x1d7c01c88af118e 0x208c3f2874d0e1e 0x247c37886a5131e 0x237417d8a7b1252))) (q (q (w 0x8e40c78286844b 0x11411289248463 0x24346f1888e844b 0x5044798071011e) (w 0xeba123c159123a 0xebe15e8861055e 0x2372123c929048e 0x9dc0ce458f8b1e)) (q (w 0x243404782390e8b 0x22bc1238b870b1e 0x26043e18a0d0072 0x1bc4352874d0ebe) (w 0x237449488c705f6 0x243404783ae848f 0xabc6d0422b8456 0x6e40f6830d050a)))))) (q (q (q (q (q (w 0x1f437b88410e26 0x8cc11c80830112 0x231c44b892111e2 0x20c3a28b8683db) (w 0x75c38986f702aa 0xb7c43f81ed03b2 0xbdc123822b05b2 0x1d7c3b9870f0fca)) (q (w 0x1d3441186b7141a 0x225c49088f11302 0xe445788c705f6 0x24a437888dd0d4a) (w 0x8ae50683ae83db 0x8ac3be42478eba 0x91c11c82790586 0x8ae49486a505f6))) (q (q (w 0x210448685e91705 0x8ac123c08f00fa 0x7b446e8039115e 0x5446eb422b918e) (w 0xebc6e182c8875f 0x9f413c81d70e26 0x2cea13cc2fb03b2 0x283415e8861055e)) (q (w 0x23c413c82390eba 0x22bc17d88971242 0xb7416c88c70d4a 0x8ac12382df10fe) (w 0x24a401c88af03da 0x7d439a41ed91ba 0x1c4440b81f91246 0x247c3788a7b0d4a)))) (q (q (q (w 0xabc186422b85f6 0xaf40cc8861033e 0x23c2c7890c848f 0x8ac16c82b9048e) (w 0xbec4c08a0d0f86 0x24a437886a5118e 0x247c0f681f91246 0xe445788dd14f6)) (q (w 0xcd42f68c728457 0x372c622865d195a 0x7d40fc89230456 0x231c46e88f303da) (w 0x247c53d8039115e 0x8ae1d7871283db 0xbdc11881d903ae 0x1c3c3b9875f170e))) (q (q (w 0x8c617d86a50e9a 0x11411281ed1249 0x24346de8924808b 0x1d6a0f6c8af0c62) (w 0x1a944e288231b7a 0x263c49489270dde 0xbec01c804503da 0x1a9417d82c711ba)) (q (w 0x24a446e80451352 0x21fc0de8660844b 0x2374494822505be 0x9144204225808a) (w 0x16ec6f48a87046e 0x40413a8277033e 0x23c40ce81991506 0x7dc47988971242))))) (q (q (q (q (w 0x260450681f91246 0x92417d874d0ebe 0x91e37786a5170a 0x10441428b411b41) (w 0xa842bf81c51bce 0x8a4543890d1082 0x1c4044808f00fa 0x24844788b85048e)) (q (w 0x26a446388f3112e 0x1dcc0fc892303ee 0xbec37786a50e9a 0x9d607e8a26848f) (w 0x9d40ce8229050d 0xb7415a876f0e26 0x1d345068773048e 0x225c49088f11302))) (q (q (w 0x26a435288c705f6 0x2b52114c1f70dde 0x7e449182291bca 0x249c4c7822503ea) (w 0x1140f68929115e 0x16c20f6c8dd0072 0x379c112cbc31526 0x2434420857f038a)) (q (w 0x8a6047807d1ab2 0x7dc0ec81d7150d 0x9e62f48c82848f 0x116022845503d9) (w 0x24920f6c57f1361 0x12e42c84045808a 0x18bc0fc8cbe84fb 0x2a0c37642b985f6)))) (q (q (q (w 0xc365cb828485bb 0x26e2208c2fb1555 0x2fcc305445595c2 0x248c486861b0b76) (w 0xe4457862f0c62 0x197c5e244b9808a 0x163e0ea8369066a 0x16ec32583ad0bb9)) (q (w 0x152455e43ad8cf2 0x574029891d0c02 0x198614c8d4c8c03 0x1ade11c818f050a) (w 0x1cd617d81f91b2a 0xc123a2c4b91249 0x1adc163475b8532 0x188c51446b785f6))) (q (q (w 0x1adc3b0c1f50ebb 0x27143af87351246 0xbec3a687731046 0x2c9c56046b78de6) (w 0x262430986cb18b2 0x180438187d9039e 0xb1c4918ddd05e6 0x9341398247075a)) (q (w 0x225c49088f10492 0x75433c82fb11e6 0x1d84491473583b2 0x1adc39a82b90586) (w 0x257441187e5138a 0x249437982fb104a 0x22bc46388dd0e8a 0x263c53d80450072))))))))) (q (q (q (q (q (q (q (q (w 0x179a35bc91f124e 0x17ac5e447458ffe 0x16ec31083350b76 0xd0c486476191e6) (w 0x22bc00a808d192e 0x1ffe6e08c4c8edb 0x8e43b68a87010e 0xbec44b892111e2)) (q (w 0xe445788c711ba 0x18841248b57066a 0x21e47985bb008a 0xe41248b570ec1) (w 0x1aa449185bb008a 0x1aac48e89251506 0xe54626476191ba 0x22bc04787fe8edb))) (q (q (w 0x7d455447ff8b76 0x16ec36c82fb0472 0x223e49286a91246 0x2484478822b0581) (w 0x3f465482fb112e 0xa04143829d0202 0x1d644e287090ede 0x23c43b0888f0eae)) (q (w 0x231c17d88971242 0x263c4938045115e 0x1aac48e89250ffe 0x1adc46e86a91246) (w 0x16ec310858f0072 0x248c48e89251506 0x23cc35b86a90d56 0x1c0a080c04511ba)))) (q (q (q (w 0x402160c0890106 0x8e2080c0451b3a 0x1d343af8b87031e 0x7dc13a458f85f6) (w 0x1dbc14e87130b1e 0x186c666458f850e 0x18bc25c89230d6f 0xb640228039115e)) (q (w 0x13c27d47598202 0x7bc0438a87123a 0x193c328842d0d1a 0x248447885bb0c96) (w 0x25744c087c3112e 0x741198249104a 0x8e44638773050a 0x1d343af8039115e))) (q (q (w 0x206a043c8dd05f6 0x13c3638a870ca2 0x7be4c486030c26 0x7bc0e782c10fb1) (w 0xa1400e80871246 0xad411c82330eb6 0x2484478824d056e 0x208c3f282d9112e)) (q (w 0x2a0c412895d0ee6 0x249c379874d0ebe 0x263c3ac892505f6 0x22bc53d891f0202) (w 0x11446e88c70072 0x21c2c78280810f 0x231c44b892111e2 0x1d343b98039115e))))) (q (q (q (q (w 0x249c379898f0eb2 0x237417d8a7b123e 0x180c1d48618810f 0x1e143f981cf1312) (w 0xeb449187130e0e 0x92412582b504e6 0x75435788971242 0x197c36441ef83ae)) (q (w 0x1884119ca07066a 0x16ec1b48159123a 0x1862140c67911e6 0xea402987050fe6) (w 0x14e35789890c06 0x5360a6860110fd 0x30c3828ce100a5 0xbec44b88f10506))) (q (q (w 0xb82029c2d9029a 0x1d1c37b87810296 0x534029829d0e26 0x23c45c382811246) (w 0xb6435788971242 0x1d343b988230fca 0x1d74491405385f6 0x7bc02981f503f2)) (q (w 0x20944ae88230fca 0x75c0ec81d505f6 0x1bcc3ac8087124a 0x231c46e8927131e) (w 0x29ec0228039115e 0x1146ce8101123e 0x21e2a48bdc80a7 0x247c15d81a510fe)))) (q (q (q (w 0x1aac48e86a91246 0x7541b482328297 0x16ec31087ff0296 0xe445788f31506) (w 0x248c08082d9008a 0x2494355891d0d52 0xb1a029c8dd00a6 0xbec3ab89c51352)) (q (w 0xb1c0c782848203 0x208c3a689c50ee6 0x2f6c5a1414b85f6 0x536479861b16e6) (w 0x7be492818f9246 0x64c1638a250509 0x40411c814b0322 0x1cd2080c1f905f6))) (q (q (w 0x20944e287e512ba 0x52e49282fb1046 0x52a0c8c1c504d5 0x7bc0808a8318c6) (w 0x26a46ca4101918e 0x52e17d8757138a 0x23cc0a582290471 0x2a4a0a5c1f905f6)) (q (w 0x23c6fd419388ca 0x2fbc2bf890d1352 0x248c0fc814b04ee 0x249408086d3029a) (w 0xb040e94101918e 0x196421189da8297 0x23cc08082d90453 0x2e5a080c98f124e)))))) (q (q (q (q (q (w 0x8ce15188610386 0x4020c7c1f9031d 0x237449284b90466 0x11401c88af118e) (w 0x3302080c92700a6 0xa0c6d0826b85e2 0xbec16187790e12 0x231c119818f118e)) (q (w 0x26a46d08da2831f 0x248c0fc88c705f6 0x63c16c814d1982 0x23740c782d91bfa) (w 0x11401c88af118e 0x4044c7892700a6 0x276c2d74039924a 0x1146ce80388203))) (q (q (w 0xe435481ee8073 0xe646e804500a6 0x1a9428e815917b1 0x63e2dd8cd0829b) (w 0xbec0ac89e90299 0x18a45f641ef8d4a 0x345a119c63b0c7a 0x354467e42818842)) (q (w 0xade0f08c7d051e 0x186215dcd5119fd 0x109c31e42e19606 0x23c2b443ad8bd6) (w 0x1aac1c08ab88973 0x3c414a458f8c62 0x283411c819b03aa 0x18063bd877d0e16)))) (q (q (q (w 0x36fa30cc1c119f5 0x1bc417d851d1612 0xecc0238ca08c43 0xb1c35f80f301ea) (w 0x1c3c40c8b4d02fe 0x1f543e6897b0e6e 0x51c16f86a505f6 0x252431689168da7)) (q (w 0x1a84351892e8e27 0x1d1e336894e8e6b 0x24ca3abcb3904a1 0x25ca3acc9530a3a) (w 0x233c20186a10c5a 0x1fc3df475b918a 0x24cc2c189188ebb 0x10e10680428ec3))) (q (q (w 0x9b23bcc6eb12f9 0xfe4202863b0c26 0x24cc28e86a30b2e 0x12bc4a28905095a) (w 0x37ba3bdc81d0faa 0x212442582550b76 0x11c442187f90c5e 0x8540c347818dd6)) (q (w 0x12bc20189188fff 0x231240dc5950b2e 0x1cbc0af488f8b06 0x23c3b0472f8dfa) (w 0x8e23b0c7bf1696 0x260e0cd897d9306 0x86c4d4c21705a9 0x27a63518bd89363))))) (q (q (q (q (w 0x1eba512cbd91275 0x32421b815f0e62 0x2324201888e82bf 0x1bac5e54731906e) (w 0x1ce43e5873b1032 0xc4418a848c911f 0x7340638756944f 0x32bc2c18842818f)) (q (w 0x160c48a475780fa 0x83c424892f00fe 0x30b2529c7570052 0x101c6e34a89894e) (w 0x30a2549c5950b32 0x18bc0144aab8be6 0x4145b287d29573 0xa431788ce957b))) (q (q (w 0xb52560c2010412 0x120c5c447ff8ffe 0x120e36b8b590b2a 0x120c23a847d1725) (w 0x1e6c24283de8907 0x1b7c3ea87cb12f6 0x11f423c8958890b 0x1b6a23ec4850b32)) (q (w 0x18bc4a6448589d2 0x13a610082090052 0x256628e86a30d79 0x252256bc6a31261) (w 0x2ae44434af78d42 0xa255cc2090402 0x2c243df4b03958a 0x12b41ff8b369673)))) (q (q (q (w 0x25a43df4b878672 0x2e26201807f0b2e 0x32ca5c9c7091be5 0x2c411f4b978c62) (w 0x1ce45448c828163 0x2e4c39e4a898bd2 0xb2c0b78197142a 0xb2e124814101b2)) (q (w 0x137250ac0710f7d 0x286226ec1d5066e 0x12bc59c4b93855e 0x2d2a59cc9330eae) (w 0x20c25e1c4af1612 0x2f165a587bf00fa 0x1f2c2ca897b0ef5 0x12bc42689530e72))) (q (q (w 0x2f1439c87cb0b2a 0x1dee53b8d2d1672 0x23242ca8969189d 0x2f2e50488751602) (w 0x34b423880290ef6 0x80416a477b94ee 0xb2c50c830317b7 0xb2e0da819f020a)) (q (w 0x313c0388ac1047d 0x165458d87d512f6 0xb2c50488751192 0x67c2388a770ef6) (w 0x263469681bf036a 0x14c440d42cb9726 0x21f448d883f0f96 0x4143df8b970e72))))))) (q (q (q (q (q (q (w 0x14c43188da49583 0x234c46a8731118a 0x26346578ac110ea 0x2fb6257884c97bb) (w 0x9025f9c81b0b2a 0x1efc143807103aa 0x67c3ea897b0ee6 0x35bc1a94c2d820a)) (q (w 0x35b41a94c739116 0x2fcc639853112a6 0x5041078d2e86a7 0x20dc4628beb0eb6) (w 0x30b44bd8a0911aa 0x2f7401483530faa 0x11c416584e70b06 0x9240df81b5033e))) (q (q (w 0xb2e5c9898d1a5a 0x2fce62786eb1511 0x30ec2168a39129d 0x12bc4a589531116) (w 0x1f2c4c085950c5e 0x1cec39c8a0d146a 0x29dc5e58b39178a 0x263469686eb08e2)) (q (w 0x160c5ee4a398052 0x34b40148a3909ce 0x1af432984369473 0x21cc16987af05b2) (w 0x122403b81410286 0x1ec440c87bf0fa6 0x1f543e587cd12f6 0x226447a84af0b2a)))) (q (q (q (w 0x41449988811086 0x2a34555826c90e7 0x222c4268149080a 0x12bc25684a9128a) (w 0x260451385970b2a 0x28d440c87b50f96 0x1cec39e8739141a 0xb5c55c8b1a9557)) (q (w 0x1f4c4458141095e 0x4144398aab1696 0xea43f74873833e 0x1af413481f10be6) (w 0x262c347868b0d72 0x20644ae842d151a 0x1f343e78b590f76 0x165458d81490f96))) (q (q (w 0x282443a88d31192 0x11c443988cd1122 0x263469686eb033e 0x2f0c49a426994ee) (w 0xea64a9888d11aa 0x34b40cf8a7704d2 0x1c40a08ac484d3 0x67c3f7c7bf0fa6)) (q (w 0x2354107875a90e7 0x23143fb814105ae 0x25ec4398a09106e 0x9a42c183530faa) (w 0x34b40cf84711472 0x6d41658b93131a 0x5042664269837e 0x1f4c5298be68597))))) (q (q (q (q (w 0x29a461142d78f7e 0x964107823d047e 0x2ce4498802906de 0x1a84351892f1192) (w 0x1d6e36686eb033e 0x232416b84af1611 0x1a84351875b1266 0x11c453b85870752)) (q (w 0xa216bc6cd033e 0x1c46578a53047e 0x1fda3adc19f0f7e 0x20dc46288cf0596) (w 0x11c4350875b1412 0x1d7448d42cb8d9a 0x25ec16588d5109e 0x139c2c183530faa))) (q (q (w 0x2e4c366819f05ae 0xa340df81b504d2 0xb5e1548a188597 0x14c444442cb8596) (w 0x1e8423d83de8eb7 0x11ee4c0897314da 0x253a3aecad712a1 0x5245854873895e)) (q (w 0x294e35089389317 0x52403887571605 0xa6455e8cbd0282 0x33cc44182491432) (w 0x1e72534c8cb0ce2 0x82453a89390d42 0xb4c16881410402 0x286415783031a5a)))) (q (q (q (w 0x33cc338810514d2 0x6fc0da819f1196 0x29a616b82cb127e 0x24ca555c62d14d9) (w 0x165440d84af0b06 0x60c0c082d29037 0x2c0e35088d49573 0xa42ca807d17d9)) (q (w 0x1c43b88241136e 0x2c2e0828cbd0506 0x243a555c07f1555 0x16542cc851d0806) (w 0x11941b884e09787 0x20521b8c69d0d36 0x80411f469b8a3a 0x2f162388da0902b))) (q (q (w 0x32402580210e5d 0x2c3c0cd84890916 0x1f543e5897b0f62 0x23c0cd4bdd81f2) (w 0x2c225f6c0f917cf 0x13da584cb4b0a3e 0x252223bc7c308ee 0x1843074c238d4e)) (q (w 0x30b62c182090c46 0xe9404182750fa1 0x13dc27c8c4f0896 0x2c6c51a835d12f6) (w 0x1e744118bad0e9a 0x24ba13ac1490a3e 0x252a650c62f0c36 0x99c0634ca98c36)))))) (q (q (q (q (q (w 0x32461758c90995b 0x2c6c4c084770f39 0x11dc36b848288ef 0x120e28f898a88ef) (w 0x1e743db84eb0911 0x1aca4c5c9811636 0x1b1c36586510a2e 0x32f635389389967)) (q (w 0xb4a643c217190d 0x26a265fc6cb0a02 0x186c02d49a985d6 0x33ce175865899c3) (w 0x1d8646987611115 0x2abe40f8aaf1635 0x1e4264ac5e51929 0x25ec1fd852b08e6))) (q (q (w 0x11ce3a689731636 0x321603186091909 0xb4c12a89a91999 0x213c28e88429353) (w 0x18ec1de842a99f3 0x1640b74cfb98e2 0x14d267ec0b500b3 0x10842ad4cff925a)) (q (w 0xfbc62744218c76 0x1b2a689c51f07df 0x11ac210445388a6 0x1086059862719e6) (w 0x313a68bc1411961 0x1aac23b4da392f6 0x1aac3ce4dc182b2 0x32c3804dc382b2)))) (q (q (q (w 0x11cc25487908e03 0xffc1fd8a0d180e 0x1d0423d8981028a 0x18c447188d71126) (w 0x2e12239ca31011e 0x53c43e447b8492 0x2fc41c94741921e 0x1a9449a4dd78c36)) (q (w 0x37a65b989149bc7 0x17062e285c10d15 0x1bac148812f1ab9 0x31c462e412f855a) (w 0x171630d860f16e6 0x37ce43a866f1115 0x22ec6f78a1d0f05 0x324245dc6eb04aa))) (q (q (w 0xc642ed4c87990e 0x13b42424dfd863e 0x1c1407f8488890b 0x1a2c1af8791167a) (w 0x146c28c86c90ca2 0x25cc4ae87b50a2e 0x13c2276c8251636 0x1f543e5897b0f62)) (q (w 0x13c4242859489e3 0x6640ab84ec890b 0x1d34536897b0206 0x28d41d284f889db) (w 0x13c628d8823175a 0x24c2701c51d08ed 0x1bac0854e059846 0x381e25787f88217))))) (q (q (q (q (w 0x3826003800902dd 0x26aa103c2e9040d 0x317431d49ab8dd6 0x240ba4e0b98e2) (w 0x380c46a4175800e 0x380e36b86711976 0x380c706c159117d 0x3132701c6711976)) (q (w 0x155c6044e0f8636 0x1aac6f14c0985ea 0x284470388e89bc7 0x3702703c8eb11be) (w 0x384649989530a3a 0x18ea709ca991295 0xc4c5fe4e159362 0x5044d84e178622))) (q (q (w 0xa440838dee9c33 0x1e9420541078dd6 0x25dc11c440b8f16 0x1bac0fc82b90f4b) (w 0xb0a4bbc74d0ebe 0x1b2a3d2c6eb0f4a 0x364c49c4e1b8d12 0x310662083da9c3b)) (q (w 0x386a6e8c6eb1ba1 0x386e3188ce111de 0x1b223a3c7471249 0x20ae28b858d1056) (w 0x164213ec3ff04f9 0x201c4158691192a 0x26043888aaf136e 0x1ac6358868e9057)))) (q (q (q (w 0x1cd449a86a71299 0x325625786908e6b 0x24a2415c4af1055 0x18745f44a039406) (w 0x226447a89d29c3f 0x86c31c4e21925a 0x253428e892e9c47 0x389e63883349c4b)) (q (w 0x1bac32486e30c95 0x11ac62c855a8dc7 0x38a636386cb18e2 0x1c0a707c31f1c1d) (w 0x1bac6204e2b82ba 0x86c3064c418bd2 0x56e0ad8e2a9c5b 0x1dba3f5c7eb0231))) (q (q (w 0x1f7421b81ff0196 0xc9c3a481af0f56 0xf6e26783da8edf 0x7e45dd47dd9882) (w 0x310c54d8e1e9777 0xab42f483c709aa 0x135628f8b44878f 0x18bc0fc87e91739)) (q (w 0x310612b80128fd3 0x25225f8cbf114f1 0x333270fc8e70d52 0x22f2643c2e7190e) (w 0x6d461f4e2b85e2 0x6940a381989c5f 0xc1c15788bc9c63 0xb9413d4e3385ce)))))))) (q (q (q (q (q (q (q (w 0x21046f889289c6b 0x38bc26a88889be3 0x387c4118949146a 0x75c04682389c6f) (w 0xbdc546870702b6 0x1f643ed8e3712a2 0x23441c08603039e 0x7e444f89011286)) (q (w 0x2714014894911ce 0x1d7c41187e5146a 0x2222046ce1f0e9a 0x67c0d2815b9aea) (w 0x14c0828b971c6f 0x16c04689310b02 0xa470f891711a2 0x19bc1ed894e811b))) (q (q (w 0x23442de808d1006 0x208c51a84d4811b 0x22244a48c2307b7 0x314c11c4e399c6a) (w 0xf7c2fd833718a7 0x6fc425840307ba 0x1c2c3cf89511c66 0x1efc5cb873f0d42)) (q (w 0x2494082808f034a 0x1bac71c89310b02 0x22244a488d10052 0x1f122fdc5bd1c6a) (w 0x13540d28da39b46 0x16044988e33811e 0x38d444485fb1006 0x234448b8949011a)))) (q (q (q (w 0x23649d802900b6 0x17ee4a68d9d1295 0x1bc448587dd1a59 0x38e66ce894e8fbb) (w 0x2342de86f30fba 0x36fc424408d9276 0x344c6b747dd91ca 0x344e657838107ba)) (q (w 0x38c271dcdbf107d 0x239448a8887011e 0x23c0d28d8e9c63 0x38f646f890f1102) (w 0x12bc6d487bf0e61 0x38f42c080530ec2 0x36a6657874d12f6 0x38c435487bf117d))) (q (q (w 0x236c35489149c7f 0x9d60d282749c83 0x38c46898d8f11b5 0x36a44bd879f09ce) (w 0x32bc02d874d0dd2 0x1b2c686863a9a27 0x16042aa82f10c4e 0x67c0df8d13131e)) (q (w 0x2340148e2f13ba 0x11042504d0d9b3a 0x38a2721c1091b53 0x189c365863b077a) (w 0x344c4c7858105e2 0x27740cf81b5037e 0xa46ce8d0d063e 0x147c4dd8c4e9a1b))))) (q (q (q (q (w 0x24cc33788c89c8b 0x37cc2c08e451c8f 0x39266578d13131e 0x392e47486a91295) (w 0x12bc72582af142d 0x6ac4184e4d894e 0xd543b74e4f834a 0x41465a8a270916)) (q (w 0x31cc39883ab0a56 0x1f2c2e085990b2a 0x392c4ae87090f6a 0x38fc6ce873d0e72) (w 0x27740cf81bf195e 0x139c2c080531c9a 0x343436b89871c5e 0x1cc6357808d0052))) (q (q (w 0x1cfc19b870b18a5 0x100c0a38199147e 0x24644458a99109a 0x32bc37986eb11d2) (w 0xa402d8d9d0052 0x1dbe35786f30bf6 0xb6c1be824505c1 0x36544c48603046a)) (q (w 0x1cfc4e287e50e16 0x21340a381990e76 0x2514450888b1532 0x32bc36688e91232) (w 0x1dbc2db8d9d0052 0x27740cf81b5037e 0x16c39886f30bf6 0x24ca398c6af0052)))) (q (q (q (w 0x33ca3b7c94b0d4e 0x32fa629c62719f6 0x6fc6294c739922 0x1cc63988c53986a) (w 0x254c4458c471265 0x38fa623c8e91296 0x311a65fc35312d2 0x208c40389c50d1a)) (q (w 0x23aa67dc9870e22 0x38f471886bd1776 0x1f344bd870f1032 0x37cc0d285970faa) (w 0x361c4c38a7719f6 0x96c3288009192e 0x1bac66786e30492 0x1b8e14c802900b6))) (q (q (w 0x1934250810904b5 0x1d0446d41098dd6 0x4242168b1f09ee 0x164471e8e31094e) (w 0x1f2c51a897b0ca2 0x1c44411874d19f6 0x4264c3829900b6 0x38c46238b4513f5)) (q (w 0x25ec38787bb1c7a 0x6942cb87d50f96 0x161c53b81091be6 0x222c0a382f88213) (w 0x38c464a88e912a6 0x1d3440389c512f6 0x164602d87111046 0x38c42cc86a11a39)))))) (q (q (q (q (q (w 0x203c406897b136e 0x164472584af0d22 0x4242c08053131e 0xfe42f286e30b92) (w 0x86c31d863918e2 0xa6418482d905de 0x2340148c610616 0x1a9447241098e62)) (q (w 0x1b8e6bc83048b23 0x32fc0294741855e 0x27ee65789870b02 0x22fa64acc4f1c79) (w 0x165433786870efe 0x271440c87cb188e 0x160464a873b0e72 0x35b46b7898f0a62))) (q (q (w 0x1d044fd8e491a26 0x67c0da81bf195e 0x42639880290212 0x1c2c11c85e91701) (w 0x28fc0cc83370e7e 0x213c6b68caf028e 0x67c0da81bf111a 0x246c4a681f918c2)) (q (w 0x4243788d2d11d6 0x1cc4014805b0dd6 0x1aa435088ea8213 0x22fc35488ce8d0f) (w 0x27ee2b488ea8eff 0x243449186a11be1 0x66251fc98f1252 0x18ec4d88b818282)))) (q (q (q (w 0x1d345d6897b07f2 0x23543378952988f 0x11bc3e08334997f 0x30ec54f842d0ca2) (w 0x28d440c86130c52 0x313c1fc873b0c76 0x37cc65f8e471c8a 0x157453b8735188e)) (q (w 0x4e40998a3f0b02 0x2e4c696836f1432 0x6fc0da819f0dd6 0x30d40df8caf14d2) (w 0x1cc4046802900b6 0x129c250408d8212 0x19bc0a38a728213 0x34b449e82d91106))) (q (q (w 0x232c63083091aea 0x7e435489dd11c2 0xe1437f413391c2 0x9140ec8c51150e) (w 0x8d411c82db049a 0x27143858d950592 0x51c0cc873b0e7e 0x6fc4418845195e)) (q (w 0x226c49b819f036a 0x7e4354891111f2 0xa402d88e10266 0x4ce04688cb1272) (w 0x314c099446f986a 0x24ac6d18c168e63 0x24fc534891f0b02 0x6fc4418caf0e62))))) (q (q (q (q (w 0x4cc237819f036a 0xa404689111272 0x4ce154830a811b 0x221c25781470fed) (w 0x24544a588491246 0x1604497446f91ca 0x1bcc2018e4508de 0x24544a58849110e)) (q (w 0x21dc23988dc88df 0x1d1c4bb88db08e7 0x3bc5d947318052 0x25dc23940ef821e) (w 0xaa46a6410f8052 0x2afa4bbc08d08e7 0x16642c987d503f2 0x6fc1854593930e))) (q (q (w 0x1a94298888e947f 0x25344438e3108de 0xb0a237ccaf11ca 0x180637581f90c02) (w 0x236c46e847d021d 0x1b8a087c0290c02 0x333a300c08d0552 0xa3e375828f0b96)) (q (w 0xfe41478249021d 0x1cc410d863b0c72 0xb640cf802900b6 0x129c077410f8d0e) (w 0x10ac01f85930666 0x18ec638810b07f2 0x16045d982490436 0x25dc2378601021e)))) (q (q (q (w 0xc1416c81b5033e 0xaa451f830b195e 0xb0a01fc029011a 0x7e40a38249162e) (w 0x17ec475888d025e 0x1b3437986f11a5a 0x6d416c8caf007e 0xa41858305033e)) (q (w 0x2341548a3f12ee 0x3be04788da807f 0x1cec4e281f90f49 0x232085c73f0e16) (w 0x42a01fc03f05ae 0x2faa085c6a91b16 0x67c0da8883028e 0x2114040810b0616))) (q (q (w 0x2382087c2a9147e 0x24e4014810f05ae 0x16c046803f1222 0x24ea01fc0cd0052) (w 0x2e22046c6eb1ad6 0x100c425410f8a62 0xa3e6f189c0825f 0x29e2161c1a51699)) (q (w 0x6fc16bc61f1c16 0x21dc08788ea8857 0xc12087c8bf1072 0x10ae01f830b0856) (w 0x363c237cc9510ed 0x43e08788da8b27 0x17145b98c711341 0x383c30d89dd037e))))))) (q (q (q (w 0xb5e16b83088b8b 0x37cc2c081a51929 0x1e7c4bd86e9131e 0x245c04783dd0f46) (w 0x2d7c1fc83790b76 0x35d460c821314f2 0x18060df8309055e 0x239c398c6a512a1)) (q (w 0x84c5af85bb0f4b 0x18060df83090c02 0x160453b89bb1b1d 0x25de6968a39008a) (w 0x23a4298866f1b49 0x25dc45f887711d6 0xfe462e839304ba 0x32bc30f863b18e2))) (w 0x180416b81b5033e 0x171401482af1a5a 0x25de01f8b7d0856 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(20,95663820357678),(27,673463561068343382183501725703),(28,117660227911766),(31,70730425593216806878912606),(33,846779546028187787),(34,1135024766325276758),(36,999913480378507406),(38,16711950543),(40,4908925023005668913736418567250122),(41,1008923976758902870),(42,126033247002113479417102347),(43,16711811181),(44,981870491076804751),(45,128656685785135),(48,8043694750228364476572),(67,139103993290909),(70,167637071446217461355036680890260966306285010991677466),(72,1818743),(74,96218408689799),(80,74357941011906633402073300),(87,114908562792582),(88,941348540797690001),(89,16980541628),(91,114359947894926),(94,2535548817783202240660741470552093),(99,19949416080169151672434694),(102,63),(112,3122240455364105195389349438561857214248787978),(119,927843781712404495),(128,76472860125376342553804960),(131,4929185149990771092706637930447001),(132,9076766473646993752153),(133,47690577781742718134961544437264932878),(134,8929237562002467578061),(135,2810174318593444055955371281409046013213622304),(139,117659959230615),(140,8707921672962785788108),(151,1089950281171083343),(153,12282232985),(159,2596388618048186500213983955599382),(165,247607957051772771202001682447),(166,567631866714062022251580496247747135373371),(173,16241655836),(175,27203930368164196423786506),(177,8670960626972128403595),(179,119309226336310),(184,119859250954395),(185,1013426478418354370),(186,119859250946183),(197,1139544308938367130),(198,16510574807),(199,74357904082383091088539782),(200,1013431976714690705),(201,121510599196866),(202,18279055392630417381045287687523844110),(215,4192714342501109069515531197592107008643366978),(217,16309379274),(228,1324083581899038726),(229,1342130966160039946),(231,2900067),(232,8302030247998388715677),(233,1819509228529057826),(237,1468216364308684806),(238,1324087979945549830),(239,968374537145409671),(246,123709555335328),(247,567643165213034355052562289315338158309435),(255,197919140020264),(257,873794546454290578),(259,102814874550411),(261,1121520016502104258),(271,139101241573533),(274,8302034751597546324128),(276,139103321997500),(277,247607957310049706232072331270),(280,11693407055853687609674535034093227788670758895650),(281,136903426441410),(289,100617059385486),(291,2028404386284037923464322595741730),(295,4427745545029807398930),(296,1378133375302656018),(308,2810198825071643320456015714935940285224116286),(309,16980385945),(310,4237315833064344102634289852899956437501411394),(314,95792116569996409354217544371510555173626156408913949),(316,136905708208281),(317,12617752729),(318,871548477747684348347361648713),(320,116562259886225),(326,1491007),(327,138553096355963),(329,21270041497080665636292930020198055958),(347,1107992173310566575),(348,2596450522304259152287012330291247),(349,8228121656369522008230),(350,1288082823433101326),(352,14942159963120948363279),(353,10551974511006724628502),(357,5111721884662335048160665150406743),(359,13960143023),(363,1058469071560114320),(366,1818710),(368,37480722248663320767037474),(379,11585118260682304167978),(380,94905289007684416478355482),(390,93697654509696192677724182),(403,14794739153262386675778),(414,990912328639307915),(415,1468220762355195910),(419,136904366022863),(421,9076770979996071747719),(422,999913480378237063),(424,963883583378350214),(425,479159448337096241561647962776356321419296),(427,9076816020390324592806),(435,9335052420275641114825),(436,135255098466470),(437,1094495120404390089),(438,104575551798932480008347677),(439,1135043462049980611),(440,616568497505045712391198146712),(441,8006823787224095662220),(442,128103306305670),(449,2028466291749516073564784185065478),(452,262473514573395310948597170186),(455,7822351843989569159307),(457,133606502392010),(459,981904030141407378),(462,981897982156300426),(463,1053955576194228362),(464,1053962173263995018),(467,133606435258439),(468,2810231491347998756752060769105911685355069472),(470,1646737),(471,14351864159359312551942),(472,8302034753247082201248),(477,1704041),(483,9187537008432262865049),(489,12618009843415447429145),(493,174244844984052925642194242179016189001757),(498,133606435135701),(500,609133602865842994829267132614),(503,264946977058585755172139671566),(517,247617025176164643819313709072),(518,8302012229201295851673),(520,2474746143630839403718395256160282),(528,76472823213858402589704337),(529,1843401),(533,67708074074118798229839966),(538,1522263958689046546),(539,1522266157712302098),(546,981902380739747986),(547,16510574799),(553,1139540462795243708),(554,75263934305755116376440992),(560,138554908754131),(567,3189303323845227973494222890049723637491302414),(569,16980041881),(571,174244844821761458442766064199009841709082),(573,3630868268580297488532157522993178),(574,174244346361263039099129208286631193477134),(577,2596388618048149642754633555484694),(578,174245011137520208386426633567524085825558),(594,133606435258566),(604,10551947481162623344672),(607,1013430876867412128),(613,1286177),(614,15772115098),(618,12765628837499559862301),(622,136905707020327),(623,1058449279075868826),(628,76169226488188918829924414),(630,852685658491333205603958528785831240566712470384195342402170531348494),(631,1108019114163478579),(632,174244844984052922619768999159504390324250),(634,118761685901459),(666,2515266406971510306941989988876316),(672,9335052420825128337562),(673,995415927595483293),(675,118211392790675),(677,1139540463198052540),(679,1089990967061094493),(680,9150548930945954291766),(682,1139544311555875029),(686,1135030266232520860),(687,1108019114164330709),(689,9335110970919423123616),(692,1288079525166710798),(695,2474746153303426691882579531448342),(711,109411771653779054783848495),(712,1053944575775694954),(713,389319253399075680358181505133022166646798),(721,16711950559),(732,13872496542762679066649),(734,16242262243),(736,13872528070710259392600),(738,1139539913375072409),(742,579423041812259353445935464586),(755,1675407238955171892),(763,1990751),(765,128651182932074),(768,1544931373441795923720063225732163956446666357146577780783),(770,8191291231262544846987),(771,2072784),(779,200118431989836),(780,8302034753245873905809),(784,2535541389237194631481143540842513),(793,8376952114625567328139169700773910),(811,1675405039931916340),(812,16980345020),(816,2072633),(817,1117027414004564156),(818,1134992874514653275),(835,138550948356203),(836,73450951463258936370118850),(845,21270183525948022604103072556266274876),(854,14905527725538191032378),(856,7626502961406555443754267258323000),(857,21270102396309607517792518952217673760),(859,1139547061408850108),(861,1053959967998656591),(873,3936255772883612713417317975465829871642681360),(877,37177715971965069708967958),(881,2039992),(883,1058452577677959343),(884,128150859795137595272052798),(890,1819525176280154208),(891,14351864145614343323654),(892,8191291231259122057351),(893,14499438098204019736582),(894,14647012050793696149510),(895,128451098641342737766514699),(896,526966790027632680),(897,14942159955973048975366),(898,15089733908562725388294),(899,1842027226665910306),(900,3449143),(901,3481903),(902,1507485),(903,3547451),(904,124826313791197365041610814),(905,133056612122735),(906,1769969632627982370),(909,3350797),(910,16309248207),(911,3481873),(912,3547409),(914,3318037),(916,3449113),(917,3514649),(918,3547417),(919,1825580289944514897476308764278790),(920,138554706452539),(921,3416349),(922,138554170359931),(923,3547421),(924,3383583),(928,2039961),(929,86745150473336546038366270),(930,1801508028521545780),(931,136355683942519),(932,14499591248083033849922),(933,1765472083938754606),(934,130568711434366853621465150),(935,16309272759),(938,3350827),(939,1004381887781003279),(940,9298276025712023183453),(941,1089956880120029277),(942,138554707230843),(943,3547439),(944,5801383232308193050851189006393376),(945,3186995),(946,1941664),(947,14905523218638552064018),(948,3055923),(949,136904365957321),(950,129207784661199),(951,1117021365079072888),(953,3547447),(954,963873684887093264),(955,2744635),(956,8228076619822955438215),(957,188591443028348077445422372469811811423738403467280416),(959,1053944579600900150),(960,1367149166502466290955188100572956026778278795367248298000),(961,124804368777350),(962,3187043),(963,2028448957264014187361744988487686),(964,3187015),(965,14647165200672710262850),(966,3318097),(967,14942313105852063088706),(968,15052993570294320398402),(969,3318099),(972,8265136760399987286172),(973,3383631),(974,2596450522304369832752552287092758),(975,3481935),(976,3514703),(978,138554706968699),(979,133050705985670),(980,3187027),(982,1053922586415644778),(984,3383639),(985,116009685147786),(986,3449175),(987,3514711),(989,3383643),(990,2842911),(991,1288077325875019790),(992,1704137),(993,3514715),(996,657604719695413264),(1000,14315123807345938333762),(1001,1288077325875019802),(1003,3394610777814538125334),(1006,47524647393715216801991026997924847648),(1008,16309248215),(1009,3383659),(1010,3416427),(1012,302089711967283698051345506351),(1013,1062978719844090062),(1015,10552379879505288159264),(1018,36875447501963431344578585),(1019,38689205292378635322474513),(1020,309520677191744295699076333600),(1021,35666890738833514956013593),(1022,2072609),(1023,8117414171977022914708),(1025,133055269232695),(1026,38690127728666462082613303),(1028,73449401725068866288173190),(1029,309520677191744295698539462688),(1032,174244844984052920806121974789232365453374),(1033,8043735295270199910538),(1034,12550791310),(1036,3416445),(1037,479158783215844972532790555094674007392273),(1039,21270122686147456569133365357963624504),(1040,16577724512),(1041,125733008155908336922640446),(1042,126941933975522966097346622),(1043,94905288935628472513347613),(1044,837771247530205330),(1045,2821300181224171059276249166908696098427617336),(1046,14832763085),(1066,986403781008244890),(1081,1117025755005132887),(1095,3200495894282560338342020448148432384889946144),(1107,93696104843582412694151206),(1109,130869614444426742494085140),(1110,13892968583),(1112,1099011913835569335),(1113,12617752721),(1114,1906774311216278323433512003518490),(1115,1053955574717079606),(1117,4929177720839230414862171413864594),(1118,139104865894588),(1194,121510599205058),(1195,9076798002144061571143),(1196,114852675792886372848328764),(1197,783720353071489158),(1198,3449209),(1199,8966104026902922125513),(1200,977399330331181209),(1201,103366442328209),(1202,846779546229465235),(1203,21270102396309607517792516752657547296),(1204,2892063),(1205,2596448046424069869537922126233625),(1206,1139534414675984537),(1207,36272091504896278249619508),(1208,106692426496977927421018174),(1209,21270122678717397780733518756146823200),(1210,1058466873409683663),(1211,304930057170180314852544059197164824043614),(1212,1108003719725891726),(1213,3547423),(1214,86744486120294877625630734),(1215,1094478076094898346),(1216,129359785614752224446758974),(1217,2231297807869153785267636800765966),(1218,15839617219),(1219,128657491705979),(1220,13355929156955920621615),(1221,1427413770109361542101147641164213307345993750),(1222,136351656632407),(1223,136353804632183),(1224,91277847263391892245962766),(1225,8965991420966902775942),(1226,3689592037712513531922),(1227,1288079525166710806),(1228,1900749),(1229,129758144094347),(1230,15772016779),(1231,11179150281119969263630),(1233,139103993397456),(1234,1013431976714764441),(1235,2040044),(1236,9335169497371264868506),(1237,9335174031209878143154),(1238,103914385932346),(1239,21270183535851542438757256940415844384),(1240,15906332826),(1241,1818839),(1242,963850593868234838),(1243,3514721),(1244,1013431976446206112),(1245,86745150360733360006496288),(1246,316941969902744220258340618254),(1247,2474746153001084556514479980462106),(1249,27808651491856697866321945),(1250,3416379),(1251,2580767),(1252,981864992377716826),(1253,1286297),(1254,1134987379708313724),(1255,1008886590141939808),(1256,837749804301860922),(1257,247613398103517356856889901090),(1258,9335065929974340403360),(1259,118211460325578),(1260,106692426510490925729153116),(1261,1139534415615557826),(1262,2072736),(1263,12282355882),(1264,1094495120471548102),(1265,122060556427459),(1266,3383607),(1267,968375087236792467),(1268,567631866714062022251580482735848741634074),(1269,13355992209000575574090),(1270,2810167),(1271,86744781268205005653196822),(1272,2810143),(1273,2393557092557860841794184916713494),(1274,1103503418432487618),(1275,1135043459901522039),(1276,2547999),(1277,86447494099196842124509198),(1278,1117005969500332110),(1279,819735405792378934),(1280,11745214603),(1281,1135024766056366199),(1282,1107986125593895062),(1283,1139532216458084546),(1284,9150593984536427307062),(1285,931039717589282766653393403976),(1286,3514655),(1287,1117015867252465760),(1288,1117010367815278650),(1289,1013429225385042039),(1290,1288108114348269600),(1291,1139547611231617208),(1292,1532088),(1293,139103993200841),(1294,103366643826827),(1295,1108007568553828502),(1296,9187537022178238865602),(1297,1117015865104982112),(1298,38093129719518655252854973640386275745467155841050),(1299,12618104422856248549398),(1300,133606502391978),(1301,16510623951),(1302,12282355854),(1303,106390194929469984248299552),(1304,102266259095598),(1305,8302030243598127038518),(1306,3416411),(1307,8670987648019868237962),(1308,1544941101288227401431574624659667163443220345833526902816),(1309,1135030815182258254),(1310,2744607),(1311,12349284497),(1312,136354475286653),(1313,1117015865105063990),(1314,123156040745056),(1315,136905506955477),(1316,67103057766500568564629638),(1317,68009899709672679297040544),(1318,292180448849430021604422918158),(1319,119857236893723),(1320,12483674175),(1321,1053965466496622688),(1322,14631485535),(1323,1058469622188728455),(1324,127556637876399),(1325,14362894431),(1326,16510378150),(1327,15906234534),(1328,13960077478),(1329,16980074656),(1330,927821796849270862),(1331,1008926173768187931),(1332,623989487873820196308674920535),(1333,292182261094393750386712453134),(1334,2596450522304369832752552287059982),(1335,9076640358562769608851),(1336,1777865),(1337,21270122678717397669908923731241418778),(1338,1053965469784858720),(1339,1135030266030686301),(1340,15772238013),(1341,1835103),(1342,65893393987040003142942866),(1343,124524082331790107717861432),(1344,1933393),(1345,2023510),(1346,1121529913650102446),(1347,2028404386284037923460473700827142),(1348,5821668124742176717550095176532000),(1349,104575662488404121520398365),(1350,12765709902292852490266),(1351,9187491980134114263234),(1352,16576593974),(1353,555399311443244053174594868276047936487441),(1354,11745288327),(1355,2039889),(1356,9150422825756194070571),(1357,116562259992770),(1358,930969599633477189229053665305),(1360,129207784136843),(1361,8670969634171181908110),(1362,1062972671187845264),(1363,106692426492474327390945336),(1364,139103993348266),(1365,21270122678716490975620775050725212177),(1366,139104597401820),(1367,23112091084588409317591033175316038438868797030432),(1368,8191345281055680061587),(1369,3481963),(1370,13960077454),(1371,12685009038),(1372,995398333932773533),(1373,1103514963975757970),(1374,292180145695574860019785793562),(1376,12656157488277839320997310988858008130786795234050759027064846),(1377,1950108670390173718),(1378,102816082509966),(1379,8191340771957957787802),(1380,1139547060938694839),(1381,136905708290246),(1382,123709823844559),(1383,113647623803040771749904440),(1384,139104597278907),(1385,1801489334609272850),(1386,133606435012778),(1387,133055537717371),(1388,118211393175694),(1389,1013431426891710658),(1390,118211393175753),(1391,1013429227600052418),(1392,1121520016837673154),(1393,9298280544713001599177),(1394,930969599633477189228986564633),(1395,128452869835063674763034666),(1396,123708951314630),(1397,136355885326525),(1398,1013431426891784386),(1399,16980476124),(1400,1094477526070509718),(1401,1094477526070542490),(1402,999920078253801619),(1403,133056611459195),(1404,118761685926095),(1405,139100771664026),(1406,1058466322915647686),(1407,106390010462029247152390169),(1408,819750799357165583),(1409,1135007169910759478),(1410,995408227322675336),(1411,70730351792736862400528588),(1412,2596388618048149642768378994360349),(1413,185590796587043935533756399552586374447475681571258400),(1414,999919527894032538),(1415,10551929457416452915225),(1416,777464128104366579398798975002),(1417,1094498968359362743),(1418,12550815898),(1420,1013431976714674321),(1421,21270122678717397780733520955706949664),(1422,21270122678717397670044048764036431898),(1423,316948317316753594907674402878),(1424,309520677191744295698673778750),(1425,693282995252667918627511648273),(1426,2028466290842674116885172300431366),(1427,135253957615782),(1428,9187586567822124949714),(1429,76171477328801311168807090),(1430,16980541660),(1431,30226318708694410943070226),(1432,292182261094393750386712428558),(1433,1094478076094660755),(1434,2040016),(1435,2596440612436383308479007469862934),(1436,22655762208468784052008482813651258568287466151968),(1437,103366442328217),(1438,2028466291749516060052333485178886),(1439,136905574121656),(1440,1013429226861772953),(1441,123709286916290),(1442,12765628834750780792861),(1443,127557913182402),(1444,316941969755170284161741307926),(1445,10551947485560401297437),(1446,10551960980964577091606),(1447,1121529913046393045),(1448,702645114417455128),(1449,7674746342559779528844),(1450,118211594543254),(1451,1108019114164265138),(1452,2596450515956845183492593700569114),(1453,940873120095352194018654511133),(1454,102815746990234),(1455,15772434602),(1456,1108019113089736755),(1457,1286289),(1458,86744781268205005653295126),(1459,837769594638655542),(1460,36573216146140613979545614),(1461,174244180207763565984792705282789303648285),(1462,292182262275129497288859451418),(1463,871548477747684348346489184288),(1464,139103993299131),(1465,16980467920),(1466,15089733922307694616582),(1467,941366132379713688),(1468,102816686514329),(1469,139100570230937),(1470,12215238719),(1471,8966176093292985958600),(1472,10552235719785313468430),(1473,15570952337),(1474,2596450522304369832751454587600922),(1475,316948316947796188837672386582),(1477,21270122678717397669908921531949793302),(1478,37782510941179011878092822),(1479,9076798002144061571207),(1480,8670969634171249090695),(1481,16711639193),(1482,3652752582862803386374),(1483,2596450522303779469388200177565718),(1484,16980345037),(1485,123707676098713),(1486,1558296054712582203),(1487,2596388618048186500213983955599374),(1488,1121520017039089872),(1489,1013431425616593053),(1490,200119438647377),(1491,1540129),(1492,307044494512725194975226642484),(1493,139104060407995),(1494,21270122678717397780733520955170078752),(1495,74357498213481072832348354),(1496,1139531114798727325),(1498,1139547611231781084),(1499,16711647415),(1500,113811198886033),(1501,777463220856730152255233605679),(1502,1058469622188753101),(1503,114856992344515369245573180),(1504,135805323829418),(1505,58490453889899880895847191819340480529),(1506,100065759387671),(1507,76171477328801312108347602),(1508,1108013066850058414),(1509,1520403213154090190209635224104538354583744102501259329568),(1510,21269879237803836422893505246585421841),(1511,247615211787444229074806390802),(1512,93696104843582412694151218),(1513,8634058129426297249996),(1514,1139544312226996437),(1515,2040030),(1516,4650040252121596086284948347598748770292432922),(1517,103366643802266),(1518,32245695745540884501927056432726435207445026668569),(1519,102816283861146),(1520,106696411020721096252653624),(1521,129207784546506),(1522,16510623963),(1523,86441664446150301964304406),(1524,16712040656),(1525,10551893428619433951249),(1526,708130115438087748311943741465),(1527,1990878),(1528,1062978719642673341),(1529,2776746334512437866235170510929613752457469966),(1530,100952648237410513916125198),(1531,1121515618656944322),(1532,136905573990583),(1533,16712106200),(1534,272370687658154458373945507854),(1535,1108019114164297941),(1536,2596450515956808276490345509003290),(1537,8707800039484533383308),(1538,10551947485560669921312),(1539,8296213655892576266989453027950602),(1540,16980222109),(1541,136905506881749),(1542,86441664369585258800300057),(1543,104879037767555983658958910),(1544,10551947485560871034905),(1545,15772287181),(1546,21270041529265293084488919141702647833),(1547,12765709907790410670109),(1548,1925328),(1549,9076798001593969721479),(1550,103366643761299),(1551,136905708290214),(1552,1704096),(1553,133056611442779),(1554,16617195862012337906097615151594356742),(1555,1818807),(1556,32947139744648418761965634),(1557,31737992492042912719716392),(1558,76473229064756467764519068),(1559,8154442753819477688458),(1560,136904366022857),(1561,10551929457416050253841),(1562,1532064),(1563,626471715551034407630944288924),(1564,10552235719785313468438),(1565,1558314196654506013),(1566,9298276039463636992210),(1567,16979853469),(1568,8965991418767879520390),(1569,1121515617918664857),(1570,9187577560622870315190),(1572,16309379259),(1573,135255098466502),(1574,15772434634),(1575,10551947471814962421774),(1576,16616688715103144019930474951534026758),(1578,609133602681357529796647903370),(1579,38689980096166527024807961),(1580,1139532215182966941),(1581,40878345185219534017054552869594128406),(1582,8265082710607321956496),(1583,15168364745),(1584,16711418009),(1585,2015327),(1586,873796744135131270),(1587,133606435119305),(1588,6937411064062484277705970576605191),(1589,129207784661197),(1590,1135044011537178840),(1591,15839338695),(1592,1933513),(1593,9335056924423077978290),(1594,124259244040358),(1595,74357904041848494076903570),(1596,8671014673466326098114),(1597,139103993299146),(1598,101167352111254),(1599,6937420967582208273945560611455046),(1600,1900715),(1601,1121531562716496025),(1602,130305953980587),(1603,1139547061408456886),(1604,1089974476467519658),(1605,1117027411990913211),(1606,2028466290842674116885172300505094),(1607,9076640358011872919699),(1608,139104127246514),(1609,9335110974767915237570),(1611,9076816006644751515782),(1612,136351992692888),(1613,1058470171944542378),(1614,76473561110659443088392348),(1615,1108013066112065702),(1616,9335119974262937174063),(1617,135255097991303),(1618,986406529786888339),(1619,133606435135689),(1620,1139547061072363626),(1621,136905037054153),(1622,35363515455182450766987270),(1623,113259361722383),(1624,1094478076094898330),(1625,344404971363275334754116773926459914256416),(1626,1540279456911474743),(1627,927843788289327131),(1628,871548477895258300936769241117),(1629,981902378725728346),(1630,1053965466362183771),(1631,1135043457754038391),(1632,15101034649),(1633,8597182651829029560462),(1634,12483739711),(1635,873801694353678506),(1636,106665245892783),(1637,1139547061408850107),(1638,1139547061408858300),(1639,9298276041113441419442),(1640,9076816015442455085190),(1641,1108019114768122022),(1642,1108019114768400550),(1643,995415378779332754),(1644,9150287705671201398812),(1645,9150566928848098377817),(1646,127558450053314),(1647,8264979100320718872634),(1648,1139541011677962287),(1649,55500015417953798553689371923616022542),(1650,16309272791),(1651,1135026963334570077),(1652,299616551934913580619765579808),(1653,1139547611231781052),(1654,16712098014),(1655,102816284008587),(1656,819735405792378943),(1657,16980345019),(1658,134156727763122),(1659,1843415),(1660,9298140877039728304144),(1662,539804727027128049786806173832),(1663,4421872330836653025046226767724572),(1664,9335115465721481019580),(1665,15772434607),(1666,8265100726655300206736),(1667,16980074680),(1668,123709286850754),(1669,2072777),(1671,1139540462124204226),(1672,579423948580465087757011222722),(1674,856691383371008017142481805338),(1675,1094478076094898203),(1676,12282355755),(1677,8191345281055680061597),(1678,1135030261869674529),(1679,65894353330339971014918343),(1680,128107333386434),(1681,1067482319941173442),(1682,138554908680404),(1683,2028448957263792763382466160500745),(1684,1058466322915647630),(1685,16711639223),(1686,138555109933185),(1687,12550750362),(1688,9150422813659485626426),(1689,999919524135018579),(1690,16711876791),(1691,16711606432),(1692,1008923974476701785),(1693,1117015863091470423),(1694,11745362062),(1695,1117015867252736089),(1696,9298212923638247186507),(1697,7896134288640320413774),(1698,11745321099),(1699,1004403884255756463),(1700,8634085116382599127127),(1701,1089994265327247447),(1702,2072760),(1703,1704125),(1704,11745411211),(1705,12685074607),(1706,12349530287),(1707,8302034742800513499289),(1708,123709084262415),(1709,136904298692761),(1710,136905708208312),(1711,8302021228151058964634),(1712,12349464742),(1713,1843357),(1714,128106460733582),(1715,8670956116774357254286),(1716,136352059801752),(1717,22473297456806569269327483087330754015156354121754),(1718,9298086833846011830353),(1719,7600761199081552486428),(1720,15906300079),(1721,981899631557959818),(1722,1310877),(1723,127248039273705349965348920),(1724,2039997),(1725,129754989731983),(1726,896305464738879200475201789994),(1727,12550856879),(1728,873801694353678475),(1729,16309215439),(1730,981870491076845706),(1732,136904365752494),(1734,122609975640142),(1735,708167594684214037983493619726),(1736,1121531562313564334),(1737,8265123242997524987979),(1738,94904624722236330264051738),(1739,102266795712559),(1740,32342160285471893740584982),(1741,139100771729578),(1742,2072825),(1743,1089984362675576847),(1744,117659959230487),(1747,40213690508615571774412528589986054176),(1748,74357903996815247387312275),(1749,837755298705260571),(1750,963872585039691799),(1751,123154966257689),(1752,32342123247851515010088977),(1753,133056611344431),(1754,86441664369587459568410649),(1755,1094503914685292727),(1756,26217113033393180132215478096262584998140011823126),(1757,1008889885857603607),(1758,16309297359),(1759,708130115585585138058687414289),(1760,21269879237803836422943049239727923232),(1761,2596440616365613601159938968911894),(1762,1067459776865493162),(1763,123315045737123898500644930),(1764,1058470171944239243),(1765,1058470721364090935),(1766,981902374900555862),(1767,9187491980684071288992),(1768,8338932741695190909071),(1769,7895909093815544946774),(1770,86441664446150301964304410),(1771,1139544312159920335),(1772,16712106168),(1773,1139547611231649980),(1774,963856087936098331),(1775,2039979),(1776,15839535249),(1778,129206979223647),(1779,1013428677307007121),(1780,1139525068759318606),(1781,136905506857049),(1782,76473745677189818688970968),(1783,74357904041852894002430098),(1785,1116992773615968284),(1786,4237612559786820511574042027233526084966637594),(1787,963870386554085495),(1788,15235416231),(1789,302085781556268755175642152974),(1790,16510681283),(1791,139104060195004),(1792,139103322235101),(1793,23021081860500975126571284011529782347784895578144),(1794,133056612221051),(1795,343045836346270491715129250161718150512672),(1796,119857237680263),(1798,837769592356388891),(1799,1925315),(1800,2810231491346903417496339588029678280260411424),(1801,9150639005139001606187),(1802,13960175770),(1803,33248374926741210455556110),(1804,15906332699),(1805,626471110792895620445891321903),(1806,8634085152673193787467),(1807,133056611958907),(1808,65889777961274712714018856),(1809,1900733),(1810,9298212975316300472413),(1811,129756600828098),(1812,76473265962754263198744764),(1813,16980574450),(1814,129207784415402),(1817,32342344752912631037550621),(1818,12550643865),(1819,16241139745),(1820,16980525176),(1821,47524079382244239129027634770234171424),(1822,47524322924691855512473328265187541039),(1824,1053955574985613390),(1825,74357903996815247387336851),(1826,2596388618048149606725836536520718),(1827,1117012566570098778),(1829,1117021362931589240),(1831,85771571437601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2095307 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31741c98731021d 0x187c029863b18e2 0x6d44bb828f0b02 0x34b430082d7033e) (w 0xa421585c5055e 0x245a087c03f16fa 0x11216bc2131452 0x32bc5608e451b1a)) (q (w 0x67c0da81bf10fa 0x18ec1fc82d70612 0x1b7c31888c50c3e 0x2df4014810f0db2) (w 0x10ac15785c51a5a 0xe4c49d4045807e 0x1e7c1fc83dd06f2 0x19bc30f86e90c76))) (q (q (w 0x24f4318808f0d4a 0x24fc48888cb11c2 0xfc2e28d2d008a 0x10ac1578b7d0052) (w 0x43e0df8c34808b 0x2b5216bc6a31085 0xb8c1048c8900c2 0x142c56a8c8880c3)) (q (w 0x18417184cd0412 0x1ea421a40619c6a 0x112c1c487d10006 0x1a8c3a140038b2a) (w 0x114030803e8713 0x1161718306807f 0x24a2030c2d7109d 0x68c44142d79b9a)))) (q (q (q (w 0x180633689188b8b 0xfe01f82a90855 0x353a215cddd11b9 0x1f46fd47318836) (w 0x22340fc8105028e 0x23ac46a894d109e 0x26867018bac92ef 0x18bc4bd87dd125d)) (q (w 0x1bc451789a10faa 0x86c31d83f912ee 0xc2c0cf81b514ee 0x16140298b7d0052) (w 0xb6401f8583130e 0x2c2c00481e68fbb 0x28e4124825b1796 0x34b41778a771c9e))) (q (q (w 0x1f7414c82af131e 0x2df4178873100a6 0xfc2c189870b0a 0x1f40ac8dfa8fbb) (w 0x2114495810503f2 0x1f7449c88cb11c2 0xb644c380530e62 0x16142c18b7d0052)) (q (w 0x103c31d4731807e 0x160c48386271c52 0x233c5848886881f 0x12bc415862f125e) (w 0x67c0da840f0de6 0x160c18283090532 0x1f762c28d9d131e 0x261c0298b7d0052))))) (q (q (q (q (w 0xfc2c287310b06 0x31441c386fe9057 0x74c12681d90e06 0x9145dd823905b6) (w 0x36c44e2870b1bf6 0x211439d873f00fa 0x6d40df89971106 0x7e40828159033e)) (q (w 0x232c47089dd1256 0x226c47c8a751272 0x2df4014882b126e 0x160c4c3858500a6) (w 0x12bc708482b807e 0x263c6968e071636 0xc1418482af033e 0x261c2c280530b06))) (q (q (w 0x25de2c1827b14ee 0x1cec4e281ef1291 0x221c08282df0586 0x24bc46788e5129a) (w 0x9ec4bb86d10c5e 0x161402985830dd6 0xabc51f884492ef 0x29cc6fd8d2d00fa)) (q (w 0x56413d888305be 0x24fc0fc81050ce2 0x24e446588e11256 0xa4415897714ea) (w 0x261c2c2805316fa 0x1cc6398803f0b06 0x28343b084af155d 0xabc0cf898f1302)))) (q (q (q (w 0x1d8618283090532 0x1b1c2358a9b16e5 0x383c30d82f10d96 0x25de30f8bf09057) (w 0x9ec4d0c03f0e62 0x27064d0830484f7 0x28e2517c1a51611 0x6fc1f1839304ba)) (q (w 0x187c184863b033e 0x14c5be89c1055e 0x1cc4415828f0b0a 0x9ec4d0803f0b06) (w 0x23623d808c84bb 0x2346968a851275 0x24fc2c1892b16fa 0x2364658671007e))) (q (q (w 0xa646dc8ba7132d 0xb7c04686d1060a 0x299c44181050ce2 0x232c470892b127e) (w 0x268413d8a7704ba 0xa42c1882b051e 0xfc2c2805316fa 0x6ac59c40538e62)) (q (w 0x2362c188c91086 0xb9c5be87610051 0x67c659425d9c6a 0x341c18486270532) (w 0xb9c12e876f095e 0x160c6168d9d131e 0x38d401f858505ce 0x1f7401f425d80a6)))))) (q (q (q (q (q (w 0x14c1738b7d0052 0x9743668c2d04f7 0x14c71a82e7007e 0x1a9c616892284bb) (w 0x247449386f304ea 0x231c44b88f11242 0xa42c1825d10fe 0x36744c782e716fa)) (q (w 0x14c71a803f0b0a 0x197c54d863a84bb 0x23ec64380b30c4e 0x14c1738d9d04ba) (w 0x9ec491425d807e 0x18bc36c803f0b0a 0x9ee5be802904ba 0x1cc671a82e71859))) (q (q (w 0x18bc398827b1271 0x2df4014803f04ba 0x9d448e425d80a6 0x9d644b88f11242) (w 0x14a13dc87f118e 0x2e4c02947319c6a 0x1cd41348c348ec3 0x160c5be805304ba)) (q (w 0x2df4014827b007e 0x263c39885830e6a 0x1d84696803f0b0a 0x12bc517426984ba) (w 0x24bc46788871296 0x34b4134862f1246 0x160c2c287310ec2 0x9745be8029007e)))) (q (q (q (w 0x1bac6e58d9084d3 0x1f46278389118e 0x21fc494891d1082 0x160c2c28c3514d2) (w 0x9745be8029007e 0x1dea13dc053021e 0x393c12e8b7d0b06 0x9d443f4389807e)) (q (w 0xa458d8a090712 0x160c12e8a7716fa 0xfc2c2898f1c9e 0xea4351808c84eb) (w 0xb5c727858314ee 0x393c014827b04ea 0x160c5be825d1c6a 0x9a4029810f0b0a))) (q (q (w 0xb2c61a408d807e 0x161404686f11252 0x23612e8053007e 0x2474420807d17e5) (w 0x29dc61a8a6910fe 0xa471a8e4f0b06 0x97404686d116fa 0xfc029810f0b0a)) (q (w 0x30ec00184f884eb 0x1cec39c8a350f96 0x39146278405080e 0x2474420814900fa) (w 0x21fc49488f11242 0x29dc72782750712 0x23436886d91c6a 0x160c2c283c5021e))))) (q (q (q (q (w 0x14c5be8029007e 0xe13485f104ba 0x247c046ca691869 0x1614029825d0006) (w 0x14e2398003807e 0x9766e08dab08ed 0x2cea134c9691b1d 0x223a13ac2a905de)) (q (w 0x210446e8dbf05be 0xf1a13dc87f1252 0xb5e42482cb9c1e 0x313a165c2cb110d) (w 0xb5c03e82cb1512 0x161413d825d0c5e 0xaa451f8e4f019a 0x9ee2c1828f0dd6))) (q (q (w 0x1d5c16f888f1b1d 0x9ec46f8881126a 0x393c0668583051e 0x9d469582a9147e) (w 0x9240a6873a84f7 0x249405e82df1b7e 0x23c4490884111ba 0x53643f8929112e)) (q (w 0xb2e14786eb04ba 0x2f42dd8249020d 0x20cc42588391092 0x20c4427883b108e) (w 0x222c2578620820f 0x7ba16bc88d10ee 0x253c4a988e905be 0x27143e58595095e)))) (q (q (q (w 0xb5c627873b0e72 0x18bc375810700fa 0x41e375814d0596 0x210c3ab82691035) (w 0x33408388df123a 0xb645ec41079c9e 0x1a8c37582551176 0x5240cc873b124a)) (q (w 0x247403e892910fe 0x41c537808d1082 0x1bac51f8e4f04f6 0x33413a8a770552) (w 0x160c02985850006 0x6ac3104107807e 0x42c1e3894c829b 0x22340468c4f11d6))) (q (q (w 0x213c0d5807d04ea 0x242c49a8929147e 0x41c36886f11a5a 0xfc2c18585019a) (w 0x41e02980030552 0x2892134c0cd0051 0x1bac4e288270492 0x36fa13dc2df0d46)) (q (w 0x1cec51f88450346 0x234470427b84f6 0x161448f82a904f6 0x9d44418a6714ee) (w 0x3342c1892b127e 0x14c13481070006 0x29e449c427b807e 0x234470810b176e))))))) (q (q (q (q (q (q (w 0x28d453b84f906f2 0x299c0d181990e76 0xaa451f884500fa 0x24fc35182751106) (w 0x1b44696892b019a 0x9a4083891f04f6 0x16142c1800300a6 0x1aac4734003807e)) (q (w 0x218c6e18858807f 0xfe01f893080a7 0x217c43184b910b1 0x218c3558858811b) (w 0x232435588be820f 0x262c25884848217 0x3532134c4b101f2 0x145c32c427b8556))) (q (q (w 0x25ec3ea82cb8b2a 0x213403e819b05af 0xbcc07c866d1166 0xea60dc89dc8713) (w 0x15a40cc8d1711b9 0x1f416587d512f6 0x2474165c3a91082 0x34fc17987470712)) (q (w 0xe262c482210006 0x101c1d5844d19fd 0x1ce43e585990b2a 0x1d5c4218b690336) (w 0x22cc47a80f9019a 0x5dc06682691266 0x247417982ca878f 0x1abc1c483c7124a)))) (q (q (q (w 0xc69f82f3019a 0x21a2165c5890442 0x13b435381071592 0xbcc459882f00fa) (w 0x216c42988671a7e 0x2184436866d10c6 0xb2c2c482210006 0x16142c180cd04f6)) (q (w 0x222a165c2f3174e 0x24721c4c9330906 0xe24336887f0906 0x11de07c886c878f) (w 0x1a40bd44ed8cda 0x1eac21a832508a2 0x20c37e80050e32 0x1cdc627807d064b))) (q (q (w 0x16545ac87d512f6 0x3cc07a81490a3e 0x21fc48e889711e2 0x34fc1e384ed10c2) (w 0x88400186d704f6 0x268a1e3c589019a 0x14bc0d784ed8bca 0xfe44c38595089a)) (q (w 0x30544ae87cb06aa 0x1ce43fd8b490f3a 0x237c16181470e7a 0x9a447a892d1102) (w 0x14e35780530712 0x218c083851f04b9 0x14e02980f910a2 0x21fc48e8b6b11b9))))) (q (q (q (q (w 0x14e2c48d3f00a6 0x32cc70282551921 0x26a40a083890f3a 0x18863538aae820f) (w 0x1966431886d10d2 0x247449386211245 0x2b24083865901f2 0x14c17383050532)) (q (w 0xf1c13d85891a7e 0x3342c185850596 0x14e2c482210006 0x2142083c2e31b6d) (w 0x14c1e3c1a9034a 0x162411080030596 0xb2e6eb88bc80a7 0x32846594621910e))) (q (q (w 0x1b7c2c183890906 0x162411080031a7e 0xb2c43443898b0a 0x3e416589228cb3) (w 0xa6431083890cb2 0x161406682f1060a 0x88400180530c5e 0xc1e3827b0b12)) (q (w 0xc12165c5890442 0x383c47f438985e6 0x189c659840e8c43 0x16240018d3f05e6) (w 0x8841c482990b0a 0x9ec16580530dbe 0x14e16582f3174e 0x236c65b86a90f39)))) (q (q (q (w 0xe262158dd48597 0x2d2416583f91bd1 0x246465b80f90cda 0xfe430342cb90be) (w 0x114a23ec47d081f 0x1966354862711b2 0x11de5368aaf08ed 0x1964313862108a5)) (q (w 0xb2c047847d08ee 0x3342c482210006 0x26a42808cf28597 0x34fc14c85870596) (w 0xbc42c482210006 0x2492165cd4d0556 0x66223bcc7304aa 0x23c23b842b05ae))) (q (q (w 0x34fc17882cb121a 0xc2c38d4d0556 0xb2e06685890442 0x108661a8421038d) (w 0x11de42f84bd1231 0x160411080030841 0xc92210c5890596 0x25ec39b8c4f1b7e)) (q (w 0x3d42ca8b590faa 0x1aac241851f01e6 0x23b443e8cb71b1a 0x11c406688db112a) (w 0x11f60668592864b 0x884001832510bd 0xb5c23e43258b12 0xb5e2c08325011e)))))) (q (q (q (q (q (w 0x21a2280cca90c75 0xfe428084bd16e6 0x28d466d84d51c8a 0x11dc047847d0e76) (w 0xc21082d719b2 0x160406685890442 0x9ee13d82f10596 0xbc445e84531c35)) (q (w 0x18c46ce88ef00b6 0x1a9c68a42cb99c2 0xf1c165827a85af 0x9ee2c482210006) (w 0xb2e41c84b91085 0x302445986271549 0x23a2210c58905e6 0x23425c847d897a))) (q (q (w 0x9ea280ccdb08ee 0x12f4417427b8842 0x165c23b8403109a 0x14c13d44218b2a) (w 0x9ee61b86ca80a7 0x1ac19f803b0151 0x1c1441c87170f2e 0x55c459837b0dee)) (q (w 0xf741ef80f301ea 0x66c0cc889311ae 0x1b7c0bb84b9011e 0x1e6c3ea872112f6) (w 0x22cc165437b8f96 0x1f544bd837b0806 0x22cc67c437b89ce 0x139c2cc85950806)))) (q (q (q (w 0xdec4bd808c8b27 0xf142c9808d8faa 0x139c2c482210006 0x16146df884086f7) (w 0x161446d46219c76 0x24a237eca110cb3 0x165428e891b0b0a 0x188631087390f96)) (q (w 0xdee1bd86fd1166 0x164e31889710b25 0x188432cc65911b9 0xa3c1bd85931166) (w 0x3844508437b89ce 0x164e23886df0cda 0x2c3c310c8b3105d 0x389237ec1591b7e))) (q (q (w 0x165431783f91832 0x28343e589810b32 0x20e238cc4e70e72 0x36b4459819b00fa) (w 0x11c42c987190dfa 0x1624110800306f6 0x2321bdc4e7051e 0x139c2c482210006)) (q (w 0x21bc25e8952811b 0x1f2c04687108dfb 0x1bf428e88b30842 0x34ec2c284770c62) (w 0x884001837b1a7e 0x139c14782ab0b12 0x1f544bd84b8811b 0x11be077846e86f7))))) (q (q (q (q (w 0x161c237837b0649 0x1f544bd84e70b12 0x36fc36943258b2a 0x24a444b88f110fe) (w 0xf142c2865910c2 0x162453b82210006 0xc943ea897b09ce 0x139c2c48a770b2a)) (q (w 0xdec4bd846e864b 0x14021bdc4e70faa 0xb7c35f881d12f6 0x2162237ccd909ce) (w 0x184c540447d88fa 0x11dc1bd846f0b2e 0xc23e8d3f0b0a 0xc37e85890442))) (q (q (w 0x162453b828f0442 0x2c44437437b89ce 0x15a4587822d10a2 0x304443b422d82b2) (w 0x1c3c12e822d10b2 0x165419287d512f6 0xa3c0468a7706f6 0x1624110800309ce)) (q (w 0x1ac054408d8556 0x1c5c19f83210076 0x2dd437b83df0f2e 0x5440aa80f50806) (w 0x6640cd82cb0153 0x218c47a808f1166 0x162411080031132 0x1c844bd86df02ee)))) (q (q (q (w 0x3d63e5879b0faa 0x6640cd80a91081 0x225c478808f1166 0xc07a858110c2) (w 0x1b7c0bb85890442 0x1e6c3ea872112f6 0x363448640a98f96 0xb2e459884281eb)) (q (w 0xc8616585810ee9 0x2a4508858111bd 0x24a435288dc8153 0x18c44b9828f0b02) (w 0xc8420185990152 0x2fb443640a981ea 0x2fb443743218cda 0x224c46b8bdc88df))) (q (q (w 0x1c4423786a510b2 0x25ec3e586310642 0x32bc0cd45018faa 0x140442f80f91166) (w 0x14060bb87d512f6 0x35b2369c8b31099 0x1cf44ae88b30d62 0x188407c8bed172e)) (q (w 0xa6420186d30cda 0x2a428085950b32 0x88400182ab011a 0x306402d46218b12) (w 0x1a943368caf14da 0x236c48c80f91166 0xfe4310891b10be 0xc05485010b32)))))))) (q (q (q (q (q (q (q (w 0x23415585890442 0x2a4c32a87068153 0x1ca43e5868f1646 0x66c39e873912ba) (w 0x24742c980f900fa 0x23d449689330596 0x161449a889910c6 0x88400180a90b06)) (q (w 0x23415582990b12 0x34fc2c08cda8153 0x16041c445018b12 0x24a21c4c0f51c7a) (w 0x162453b85811ba6 0x160c2c2891c8c43 0x16543ea897b0712 0x2fb442c43898c42))) (q (q (w 0xc8423787110d4a 0x1f544bd87cb0c62 0x217c65b8b0e8643 0x220407c82c28d63) (w 0x1ac42c1886311be 0xe243ea897b0642 0x162411080030a02 0x14c45f688508643)) (q (w 0x1624110800308de 0x1c1e298888a8da7 0x1c5e238866d13ee 0x21da390cc191299) (w 0x1a1c39085310d4a 0x18c43698a0d1302 0x14c448d472187f2 0x1c5c390873190fa)))) (q (q (q (w 0x165453b85830e43 0x2a41c483210b32 0x884001808d0a02 0x2365d382ab0b12) (w 0x16642ca851d1ad9 0x210c2c088408153 0x10da3abc0f50806 0x1e543d581db0002)) (q (w 0x23604683048ec3 0x1dd6210851d0df9 0x1dee43784b11251 0xd4c2c381691c29) (w 0xaac2c4875708e2 0x254a1a9c59907f2 0xeec34847078e0e 0x1b4c39e895d0e0e))) (q (q (w 0x22cc31087310e2e 0x16642ca83f906a6 0x162411080030a02 0xc141558299011a) (w 0x2a63ba80a886a7 0x382460e837519f9 0x18ec4d88217043a 0x19942cb83f90c7a)) (q (w 0xd4c27380a91166 0x2342c482210006 0x18f21a9c3050556 0x19b40cd873d1aee) (w 0x24cc48e80f900fa 0x16641fc88630596 0xc69f859514ee 0x30e2165c5890442))))) (q (q (q (q (w 0x13a424282d50e32 0x24a44fb80f904d2 0x1654165851d10de 0xd4c2c185851a7e) (w 0xc18282990556 0xb2e04685890442 0x2fb423786a110d1 0x1d1c4c08925122e)) (q (w 0x1604498435380b6 0xb4c266825506a6 0xfe45fa85e286a7 0x16f448b86eb0c76) (w 0x1334144825500b6 0x2e043cd82d31362 0x1f5418287cb12f6 0x22cc657808d0596))) (q (q (w 0x217c07c80f48513 0x5040cc8197011e 0x1624110800306a6 0xc14155897b136e) (w 0xd4e04682cb0faa 0x50416982551111 0x19a2237c199189e 0x245c45884350892)) (q (w 0x3cc38287af085a 0x23b423b84831876 0x21f448d885f112a 0x11bc04780830112) (w 0x11c42c482210006 0xa241a984e70b0e 0x1f2c3dd897b0b12 0xb2c3ea83050556)))) (q (q (q (w 0x7cc0a54083811a 0x66c09481430caa 0x2c3c572869117ba 0x24b448e866d01f2) (w 0x24d444c886311ea 0x1f54396897b1266 0x21a20a5c7cf12ba 0x2604317892301f2)) (q (w 0x133412a8c230e8e 0x6640cd814105a6 0x504599884a83e7 0x21343368b0f0f02) (w 0x34fc427882f1082 0x36cc4c042898b12 0x133412a8c230e8e 0x87405a435385a6))) (q (q (w 0x2e0c20d83750c76 0xa2445983531c12 0x52c0f9807100fa 0x20c2c185851a7e) (w 0x25ec18282990556 0xc16587d5136e 0x23415985890442 0x2366bc8083974e)) (q (w 0xe242cc87210b29 0x88400183210a02 0x11c4192414b8b12 0x52c273837b0b0e) (w 0x1624046814b85de 0x2ddc31d408d8106 0xc177821b0616 0x23404185890442)))))) (q (q (q (q (q (w 0x29dc1908594811b 0x2320f9c58905de 0x52a046c08305c6 0x25dc472414b8b12) (w 0x1c64317870f045a 0x16542c9825d0faa 0x7cc1778665064a 0x160c2c2828f1a7e)) (q (w 0x162411080030296 0x20c04682ab05c6 0x23417783c6811b 0x20c2c482210006) (w 0x6ac0d4882e8107 0x52e300890c811b 0x7ce499866d1239 0x8b6445866d10fd))) (q (q (w 0x20a12ec2e3174d 0xc2a029c053019a 0x1a1c2c840838372 0x14e0298c268513) (w 0x2cb2165c2f312c5 0x2bdc4a843218cb6 0x1a1c144894c864b 0x24d466d8bc28513)) (q (w 0x2a621080a919f2 0x24d21a9c9fb1269 0x15621bac8eb02b2 0x44c3c1437b877a) (w 0x4bc48b41138222 0x254c05e888a825f 0x23a448288a1128a 0x23ac0fc894c8713)))) (q (q (q (w 0x11be1a484a2886b 0x243a242c71114fd 0x65c04780ef02b2 0x243a274c0cd0336) (w 0x1ada2c8c8db0d56 0x337c46f459385e2 0x19960dc81848c03 0x1a1e43b814911bd)) (q (w 0x1ade44581a50711 0x35ba369c99f0469 0x248a38bcd6d0a62 0x352449147198cda) (w 0x216425888dc8e43 0x1dd671183088eaf 0x2ba3c0cd9f1095 0x159400140af804a))) (q (q (w 0x1e5e1388bc48007 0xb12103c165040d 0xbec16342c585f6 0xb2617d82c8858f) (w 0x26423eec67f12f1 0x160c551481b85f6 0x20ae17d8d94904f 0x2a2a0c8c57f0321)) (q (w 0x15b4161483b8ace 0x223e6ce8e2a8587 0x303245dc0d512c9 0xca46ab496385fe) (w 0x229e33888a692cb 0x36d24b8c66d15c9 0x15ac5b7497785fe 0x9f6379827c92f3))))) (q (q (q (q (w 0x2d6a4c5c67117a1 0x19bc4b549918d4a 0x267e2e18c2892d7 0x22d24d0c2fb1b1d) (w 0xc046df48b585f6 0xae635482b89347 0x82a0a6c5670299 0x734123420b8662)) (q (w 0x26a617f8abc848f 0x2db22bac57517d9 0x159c51749b18aee 0x27ee3538bba9383) (w 0xb823f4c6ab0fd1 0x1bcc4b342e18b86 0x4fe2b6813e92cf 0x2a1a05ec1a50179))) (q (q (w 0x1bc434d456d839a 0x120e2b384828d37 0x29ca512c579172d 0x159c7224a2f85f6) (w 0x28fe3508df49473 0x36e20d7c5c1035d 0x159c0f74a6785fa 0x16ec33c864883df)) (q (w 0x29ce1958c7894d3 0x25e2453c2ff114d 0x1a0415b49798de6 0x9f62b5827c856f) (w 0x25622b5c2ff1315 0x15c416b49598de2 0x15c62b989a285af 0x26a2105c3290415)))) (q (q (q (w 0xc042ba498b8ce2 0x268e33889b08aeb 0x1a6a4d4c2fb13f5 0x69424145678ace) (w 0x1a6e1808a248907 0x87a4d8c1a51471 0x1bc40f7421f85ea 0xbd620183dc83df)) (q (w 0x30024fdc3311a09 0x1c644a54a25829e 0x2104336884c8e33 0x29fe38782c49473) (w 0x2a1e43486a910b1 0x1fd2544c0f91699 0xc7432447f585be 0x2a4e69888dc9517))) (q (q (w 0x20c254fc14f1119 0x68c6274aa3834e 0x212c498888900fa 0x6845514aa5819a) (w 0x134c1d84aa396a2 0x289c4784aaf8b5e 0x16cc1b98b52957b 0x248c259886886e7)) (q (w 0x2b0629e85b0957f 0x237646e84af11c1 0x2642564c2e31461 0x2bd43d34ae59032) (w 0x393c2e2884495eb 0x24fc25789288b8b 0x203c4bd819a9613 0x2c460d088829617))))))) (q (q (q (q (q (q (w 0x24f20cac1490329 0x81411f43898712 0x2cce21e850c962f 0x2ce616f81470589) (w 0x2cee43581a11111 0x21dc41c807d189d 0x40ee4b5191be 0x73438a89950ea2)) (q (w 0x16fc2e18988839b 0x8e413181e9039a 0x7e440d89a91056 0x1cfc4e287e50e16) (w 0x7360ac862f0e76 0x26a20eec9db0d95 0x237447441e98492 0x392c3548abe84c7))) (q (q (w 0x1aa449c45bf9526 0x73425c45c391c2 0x279a0e6c08f05f6 0xcdc62b425384a6) (w 0x1d464cd88e48e2b 0x144421685170525 0x1aac4e442938a2a 0x8446e4451193a2)) (q (w 0x145621c864c8423 0x181240dc5490a1d 0x84c45e460580c6 0x2a6c1f8482b9552) (w 0x36406d864e932b 0x26a6352891a9337 0x243a4e8c55f0ab1 0x318a4f3c5730af2)))) (q (q (q (w 0x6f461f4aa98d02 0x29962bc8a6496a7 0x14524e4c5731391 0x1741fa45158cbe) (w 0x95c220864e96b3 0x15dc4da467d8cfa 0x15e62bc8916936b 0x12722b9c5731261)) (q (w 0x27225adc31d0632 0x14324e4c00f0022 0x29ec2b28ae90922 0x2b741a083e896d7) (w 0x1e0c63a43e9866a 0x13d61a484f518aa 0x299221fc43f1561 0x236a532c00f0022))) (q (q (w 0x15e25b6c87d1672 0x29925b7ca7b082e 0xe2c56f4a658016 0x15dc01c4b7d8636) (w 0x29ec5be8b6a9703 0x159453d85ad0af2 0x328c2bb8a8296d7 0x26d42de8565069a)) (q (w 0xcf62bc833d16d6 0xcf21a6caa91701 0x2dac2b2834d1562 0x11743e084e2867b) (w 0x278c5708b41067a 0x29ec2bc810d0aca 0x3794028410d96d6 0x2dac08685790aca))))) (q (q (q (q (w 0x105c53d85650b5a 0x1462b98a7b0af2 0x142086c00b1391 0xe6427a40518bee) (w 0x292a19ec34b13ae 0x16a42628adf0632 0xfa21a6c5390a76 0x14ec2b2834d16b6)) (q (w 0x15e40288a7b0a72 0xd144f0434d8cfe 0x14e45328adf066a 0xd340288a7b0a76) (w 0x2b7c4af83348733 0x11762638b5a87d3 0x19ec1cc83e906de 0x14ec29e8565069a))) (q (q (w 0xd3653d80510a72 0x2d6c19a439996de 0x169c1cc867b06d6 0x14e429d8565069a) (w 0xcd21a6ca7b00a2 0x14429c853b0846 0xd361a68a5b14f6 0x105c4eb83b717a5)) (q (w 0x279c52a805114f6 0xedc4eb436b869a 0xfa61a685728733 0x19ec2b285a90679) (w 0x279c1b58a5507d2 0xd3453d8051021a 0xe6456f81ec867b 0x4340288a7b067a)))) (q (q (q (w 0x105c1a689e714aa 0x1461a689e714f6 0x436199843b160d 0x349a19ecaeb060d) (w 0xd36093812901c6 0x31da1b5c2b10615 0xe6618f831d0022 0x462068c0d101d9)) (q (w 0x19bc46743e98c36 0x37cc16f8cbe8acb 0x246c16b89348ae7 0x2a7c49a4577929a) (w 0xbc01584a28af3 0x169e03f88308947 0x13da2fbcd191461 0x213a3e0c05102b2))) (q (q (w 0x108c5d1495f80fe 0x265c3de87c08847 0x27264fd837a936b 0x270a4f0c9fb0ab1) (w 0x232c49c88651b26 0x2346d788649387 0x279e07b8d98811b 0x1440a782df1169)) (q (w 0x15944a54a4b8702 0x295603f82bc8acb 0x2fba52dc2a318b5 0x11ec6b54a658afa) (w 0x268223dc05105f6 0x293c04782f9138e 0xcc42ac42f980a2 0x18b44874a7b865e)))))) (q (q (q (q (q (w 0x1ef416b4a9f925e 0x16ec1e089d09553 0x26ec5f549d18d12 0x2e724ddc0510806) (w 0x25ec51a85690796 0xbec3a688231016 0xef44164ab180a2 0x29840dc89e0905b)) (q (w 0x27860f08309105a 0x302c1bd4aeb85de 0x1c4516437b966a 0x12e42b48a231462) (w 0x1f1451a897b1046 0xbec488893905ae 0x2c1e02881590566 0xd7425a8b2f0f81))) (q (q (w 0x1fe42788a3501fa 0x19bc4118dc31016 0x3f6028815905f6 0x12d60298aeb1461) (w 0x244c48c80fd118a 0xa3c583855d08e2 0x3f602885170566 0x2bae17788b3106d)) (q (w 0x2baa5b5cb631099 0x2ac45b5866f096a 0x145c58380fd1376 0x1574159828f05f6) (w 0x1574265805102b2 0x290207eca6506f6 0x274453280fd06f6 0xac207eca650cf6)))) (q (q (q (w 0x2d8c0da89c9059e 0x28c41bd8d750e1a 0x2744028855d00b6 0x272c66d44b58cf6) (w 0xa3c17d85171636 0x1442ae892b0566 0x14c4f08a309393 0x27224f0c0510aba)) (q (w 0xbbc4f08e47174e 0xdec495855d0566 0x12d407e892b0de2 0x278207eca650566) (w 0x28d44118cbf05de 0xa3c17d85170aee 0x34b449f855d0566 0x56433d89d100a2))) (q (q (w 0x299425a80fd126a 0x29941bd40fd8566 0x13bc35e40fd81fa 0x53c23d44b5858a) (w 0x110412d447b85be 0x20a606a882889df 0x192a0f7c9c503dd 0x1f142db870f03d2)) (q (w 0x5641c082d70fd2 0x1924277864a83d3 0x1392277c67b17f2 0x166c53d855d1396) (w 0x1fa607e846517de 0x1fa407e89551669 0x1fa625c892a81fb 0x2e72212c4250b65))))) (q (q (q (q (w 0x1f024e4c9391b26 0x2d324f0c2b3130e 0x244c43e8b2f018a 0xf2c4d04a4180a2) (w 0x13c41ae844b1482 0x278427c85970b2a 0x28d450689b71392 0x261c17d88231302)) (q (w 0xf2e02881590566 0x2786488862d1271 0x290602889ef032d 0xbec4e489e1181d) (w 0x272602882b3130e 0x156a558c61b18e1 0x1a242dd83c10aaa 0x1e66197879895d7))) (q (q (w 0x1f0253fca7f0fa9 0x20a44d547c18d56 0x7a44884497892e 0x1d0a4d5c9391256) (w 0x24cc7238e3d0de6 0x1d0e02882b305f6 0x1bcc48c81e90bf5 0x7a64d586f31266)) (q (w 0x2c1e48886f31231 0x7e470986f31271 0x2dbe02882b31462 0x18e2212c1c50849) (w 0x12842e485d714be 0x157c28a825b01aa 0x15f433d882d0ab6 0x27241e383ca8a2b)))) (q (q (q (w 0x37cc71989fc8797 0x156a4e4ca230aca 0x2e0632f8b7d905a 0x7a43a189c90795) (w 0xc02d8b811356 0x145c23885151462 0x15f435782fb0cf6 0xf2e02882b3130e)) (q (w 0x3f41e5845f16f9 0x3f45758bef0afa 0x3f410f8bef0afa 0x14565588c588797) (w 0xbc452f8d0114c1 0x1d0e2be879903c2 0x2e044d581e900a5 0x19ec28b87431462))) (q (q (w 0x15f407e86af0566 0x15f407e8aeb00a2 0x3f410f83cb17de 0x127424b84a083d3) (w 0x17b42e4833508be 0x13bc1788ceb0782 0x7a432d8a170d32 0x7a607e82b30cf6)) (q (w 0x2df21e0c4c513b5 0x7a42328bef0b36 0x155c53883348797 0x3f40f484650796) (w 0x16a4145830681fb 0x1b0c2be8b5b143e 0xcac19685610ab6 0x15642be845c83d3))))))))) (q (q (q (q (q (q (q (q (w 0xcac196867b06de 0x14c2fb82c88517 0xb5c3e286f30e1e 0x241c47d860b11fe) (w 0xa2c360865b0aa6 0x1444124815903d2 0x23bc1cc864f0c92 0x3c008831b11ee)) (q (w 0x3f418f800b063a 0x14433d85170566 0x7a6532855c81fb 0x222c469814912c5) (w 0x13921e5c05110da 0x117653d8465166a 0x60e0c0818317b5 0xe0424bc4031799))) (q (q (w 0x239441c88e10c5a 0x67c28b818311b6 0x10c40444c580a2 0x125e028849689df) (w 0x4a04ac1e30129 0x5960b2816182c2 0x14460288aa90331 0x133c2ac83bd08b9)) (q (w 0x35d21bdc37b08ca 0x302c6968b63098a 0x15f4416855908ca 0xef607e867b0dda) (w 0x2cbc2db86150bf9 0x20b42ac84490abe 0x1f2c16b827d0192 0x208c3888a350fca)))) (q (q (q (w 0x22fc6cb866f1642 0x11c421188e100a6 0x238c39a867b0a2e 0x18b40f483bd1462) (w 0x1bbc46d88e50702 0x23a402880fd11d6 0x32c4158427d81fa 0xc6ba8a190302)) (q (w 0x1176172842317de 0x9f60f483bd04fa 0x246a1bdc42306f5 0xaf21dec9110de2) (w 0xdec13e44c5947a 0x60c184427d83d2 0x9f446f82e508ba 0x7a41bd81e901fa))) (q (q (w 0xd3c0f185e28307 0x10c0b084ee83d3 0x5860da82b08087 0x22c213ec1ab092d) (w 0x27421bdc45f08d6 0x60e0c1867b14ca 0x237c43b8cc507b5 0x236c472862d130e)) (q (w 0x23a437988bf0cde 0x14407e8a6511c2 0x9f4459883887b7 0x23a437983db05e6) (w 0x18b453288e10a2e 0x236c46f88e50702 0x60c6ce818301fa 0xf6c575818287b7))))) (q (q (q (q (w 0xf6c0c1851514ca 0x1444f78be687b7 0x125e047851088bb 0x13be43486a710c5) (w 0x155e1738a7d1b35 0x155a2acc0511639 0x35a22aec4410c8a 0x15860c183db05ce)) (q (w 0x158400182e71991 0x33942be818307b6 0x25fa1edc1831b3a 0x21da02fccb100be) (w 0x1f2c3dd84d50752 0x216423e81a90b2a 0x1bcc13e883908e6 0xe04376857d11c2))) (q (q (w 0x236c33d85170c5a 0x2baa1d4c05111d2 0xea447286ed0afa 0x19ec1ed818311be) (w 0xea4472851501fa 0xf6c0c180fd11be 0x175c27284a08753 0x44433e8c8f0552)) (q (w 0x1e642ab855d04a6 0xdec12a867b193a 0x2ae4531425385ce 0x60c672857d04a6) (w 0x36741ed83a904aa 0x3c408441838306 0x18b43538b8b103e 0xc22084c0510cde)))) (q (q (q (w 0x4c45bc42538b52 0x287c129855b09ca 0xcac196832916b6 0x1f2414c82ca84a7) (w 0x18b41c0827d0212 0x182c47f41098de6 0x23ec2ad8cf10212 0x196c48382530afa)) (q (w 0x92432886c10d86 0x2c4c327864913fe 0x23dc47788d90516 0x3c008831b0656) (w 0x2c18e8319065a 0x19ec07e8183063e 0x19bc4a7400b8a2e 0x2464316894a801f))) (q (q (w 0x246c316894c8023 0xf5c1e48b9e81fb 0xf442cb410980a2 0x1eec4bd87cb0332) (w 0x14408484f90f8a 0x60e02886b28213 0xa5c0ef81110025 0x1440cb41118d06)) (q (w 0x66e028819a832f 0x16620efc051090d 0x1442ca425380a2 0x66602881988517) (w 0x13e20cec0510339 0x14427b42cb80a2 0xca602884f28637 0x122a1bdc0510b2d)))))) (q (q (q (q (q (w 0x14424643a980a2 0xf5e02884888793 0xf721edc05109f5 0x1441ef43dd80a2) (w 0xf8602883e087bf 0x2cc2239c05114d9 0x14458d448780a2 0x122e0288b4c8913)) (q (w 0x1c42246c0511715 0x14440f44f380a2 0x13e6028874c89ef 0x208a27dc0511049) (w 0x1444c0451580a2 0x158602886e88abb 0x1e722cac05118fd 0x144014459780a2))) (q (q (w 0x166602889728053 0x259a1b6c05106d9 0x1445d6459b80a2 0x172602889628b53) (w 0x26822fbc05119c5 0x144518461580a2 0x1a0e0288b848cfb 0x22d2359c05114cd)) (q (w 0x1444bb46c380a2 0x1c460288a3e8dd3 0x27a215cc0510571 0x144118474380a2) (w 0x1d360288dfa8463 0x3702319c0510c65 0x144278479d80a2 0x1f260288a2e89e3)))) (q (q (q (w 0x2aaa404c051144d 0x144210481f80a2 0x9a602882688843 0x1b4a411c05114d5) (w 0x14402946d380a2 0x656028819480a7 0xbd2412c0511305 0x14454442f580a2)) (q (w 0x22d60288cb89163 0x2b22054c0510151 0x144242496380a2 0x259e0288b0a890b) (w 0x2af2274c05109d1 0x1444d7497380a2 0x260602889f292ef 0x2f9a4c1c0511b85))) (q (q (w 0x14414949a180a2 0xa4e3e1855c80a3 0x31b24d5cd9d12a1 0x240c547890313b6) (w 0x1c452649af882e 0xee41f883f3066e 0x105c2bf86d50d9e 0x24944358be9033e)) (q (w 0x2e842538ae109b6 0x240c4d78acd0b62 0x2b321f9c4170afe 0x32ac2f78ae31bda) (w 0x105c33a83f309ae 0x131c6368ba087e7 0x75452f44db924a 0x27262f48774935f))))) (q (q (q (q (w 0xa24e8cd631111 0x187c4d349e9847e 0xa1426e83de93df 0x1cf439f87090f3e) (w 0xa6446880f70336 0x1b443678305176e 0x356c43581ad0daa 0x35e41f9891707f2)) (q (w 0x358c44484291096 0x212c03f8675166a 0xfcc48b8b350852 0x137618f8a8a87e7) (w 0x27ce18282e304b5 0x8ca4ffc61f0231 0x86c1824a1f9686 0x289e31e863b0d2e))) (q (q (w 0x16943ba86970615 0x19cc26e8a270dda 0xfcc513ca47143e 0x1b0e0a786c287e7) (w 0x21da517c9f10791 0x237c46d88e507de 0x217c3fa88da87df 0x4623fac91b10fa)) (q (w 0xc6a31ac41d0c6a 0x210218dc73b146a 0x1fc0cd4a3180fa 0x298e03e819a947f) (w 0x2421c5c38b13ad 0x13d2048c8030b0a 0x9e2251c5850946 0x3c40184cf0cd6)))) (q (q (q (w 0x29964b4837a84f3 0xf7a230c46117f5 0x12ec3c8495792ae 0x16042864a67896e) (w 0x1474253893108c2 0xdec12983790a2e 0x1b7c367840305ea 0x3c04889171006)) (q (w 0xfe44ab450d92a2 0x15f426384db08c2 0x1e7c3e5850d1276 0x69c0cd873f0e72) (w 0x1b7c370866b00fe 0x245c3388803001e 0x9e443580f70122 0x362405883088123))) (q (q (w 0x85c6bc861f0b7a 0x244425863d134e 0x9c400785e91b3a 0x3c69a88d0801f) (w 0x2442688cdc8123 0x16f2048c5e91206 0x25411e8cd1040a 0x9e62be8c268163)) (q (w 0x3c46880910e8e 0x112c23a8b2e8123 0xfec28d837a88c3 0x14740ac8510898f) (w 0x8044a8894911ce 0x21ac0d4888f040a 0xaa448b893100e2 0x16142c0823d0482))))))) (q (q (q (q (q (q (w 0x1d1c61381e1056e 0x1b3c02980291206 0x24449d800f11a2 0xaac15b44d18dc2) (w 0x14c01484d109b7 0x234437086cf1206 0x3e048893b001e 0x662048ca3d07bd)) (q (w 0x5a45ae44d1828e 0x255e3e582528a1b 0x3243c34a6b8e72 0x2fc3c34a6d889a) (w 0x1614237445988b2 0x49c05f819688df 0x255405c40bf81e6 0xcdc1d440b9827a))) (q (q (w 0x29ee5b1888881e7 0x29f60ce897b09f1 0x10a4184821906e5 0x132c44481ad1096) (w 0x38dc49d819f10d6 0x8de123823686e7 0x67c48182250b65 0x2222544ce371276)) (q (w 0x134c2d78ba30346 0x2a242148b431096 0x24ec0cf890312ca 0x10921b9c3731c6e) (w 0x186c365442589b2 0x1366001886a89a7 0x179e2f3876904a1 0x1da60e08b410b69)))) (q (q (q (w 0x229a26cc4d906e5 0x253a544c73d0e12 0x1bcc37889ab9356 0x90a547cb491517) (w 0x25ec0cd8aa980e2 0x14344444aab8faa 0x3e4555850d916a 0x83c49d886b1a96)) (q (w 0x2b5c366850c957b 0x2bdc35787a5041e 0x199c23581628a1b 0x1de45378abb0f4e) (w 0x12bc4a782ad0d3a 0x160449286eb094e 0x3c41548c7c82c7 0x2af40b1850d1556))) (q (q (w 0x1e942c0820f124a 0x1b343578ad715ee 0x332a0b1c5890dba 0x5b457d450d855a) (w 0x14343bc8a6f0f4e 0x1e3a286c20f0dd6 0x2e1c57f852f0a56 0x143443580f91556)) (q (w 0x2ec435689251112 0x24044a184e70b02 0x254436e86cd001e 0x83c2f882b302c6) (w 0x240c1758cc682c7 0x38d4444450d8402 0x6a40d2886b0ccf 0x15ec48b893b02c6))))) (q (q (q (q (w 0x14343ae83250b06 0x143610289de82c7 0x2e6a0b1c1631c3e 0x28d41ed46ad8552) (w 0x17362e683f693bf 0x29be0f086810bc5 0x77630d8ab103b9 0x262a555c071047d)) (q (w 0x25ec6084abb828e 0x276c2ce8a1a957b 0x1b1432f894e9593 0x241c3038b431592) (w 0x2b5e1c0894a8d8b 0x1cfc3cf86c507ba 0x10a4426807f17d6 0x1b54368860707f2))) (q (q (w 0x15fc48c857b1266 0x1ef63de83da8d8b 0x2b8e2f48a2117f5 0x2bae3d1897b0331) (w 0x28fa57bcc81047d 0x1b54368807f0122 0x2c2e4f883d68123 0x2c6e33a85e91bf9)) (q (w 0x1e7c1eb838307b9 0x1cfc19d83390f6a 0x1b3c0cd80910e7a 0x24603f86d50da2) (w 0x23fa080c9b90201 0x16ac50d49b9930a 0x28f45f54b1d93b6 0x2bac1ee4b2187ba)))) (q (q (q (w 0x2cc60a0819895d7 0xb1a5a6c07d0331 0x26146804b5b938e 0xed408c49858c36) (w 0x12c40284b798c16 0x2ebc1b285da96fb 0x2e160e2830a9703 0x2e2625980f907ad)) (q (w 0x2b3a23dc52708f5 0x149c3a14b8b8546 0x92415a8742972f 0x236c0ac89c516da) (w 0xf225b6c87d0a4e 0x12041f04b9b8f6e 0x38b2240c7a1033a 0x3e451f4b9f840a))) (q (q (w 0x70c4188bad90a2 0xf225d7c19f038a 0x2ec61ed819d07aa 0x22ca5d9c1490b91) (w 0x106c31d4bbb85ca 0x2f162e5823c9787 0x2152518ca310331 0x6844304855872a)) (q (w 0x2d8c43f830b0552 0x2f2e12e819f0072 0xe2573cae70ac1 0x4cc4304bcd84ba) (w 0x67c177887f035a 0x67c1848bcb1082 0x2e8c5574bcb979a 0x14741454bcd92ca)))))) (q (q (q (q (q (w 0xe04316827c97a3 0x180630083ee84fb 0x2f4e4918671119d 0x331a5ecc3f904a5) (w 0x23cc5eec20105c6 0x27664ec8bd097cf 0x269c6d08e191691 0x2fbc59a800307f2)) (q (w 0x263c37086cf1796 0x162401c88c71006 0x231c5f7880297d3 0x2fa65f4891e97db) (w 0x2fb62538bed0af6 0xf142c385a11669 0x28ac5f44bf1931e 0x2fb42538bf1121a))) (q (q (w 0x2fbc01c866b17ce 0xb425f4c8c71006 0x2f243218bed9bbe 0x2f9c1718be90d32) (w 0x19ac4c788c71006 0x19ae4c785e90072 0x158234ccd791991 0x70c00148039566)) (q (w 0x285e6218a1697cf 0x2f325f4cdc50c71 0x5a42894bcd836e 0x28c60a08a3097e3) (w 0x1bc449383f3123d 0x2f9c5f74bf38dde 0x30d46a682b117eb 0xb9c49288f31992)))) (q (q (q (w 0x2b9a5fccd9d0072 0x2b9e31686a70702 0x117c28280db0889 0x3006171803888bf) (w 0x302635f85f30595 0x24944798cc917e9 0xc1415880391802 0x248a5facc010612)) (q (w 0x2fd2600c62f1892 0x28c416a4bf58bd2 0x248c35084f912f6 0x300410b861f0436) (w 0x24a45f9866b1796 0x231c17e803917f2 0x28c5fa8639124a 0xde421d8bf09463))) (q (q (w 0x14c42fe891d10fe 0x16a455985170a3a 0x16dc49186a10ac2 0x2e0448f8b7f0c62) (w 0x10a41d68281121a 0xfe451888411706 0x2a0c31c863d0c26 0x231c5e588f305fa)) (q (w 0x24a45f989250cd6 0xeb65fa803917f2 0x2fd4335c20117d1 0xe41d688af11e6) (w 0xeb654f84728073 0x23543658a330c75 0x22be52188d30dde 0x234c377862711a9))))) (q (q (q (q (w 0x1bbc46a82f1115e 0x2b6c2d748af91a6 0x23ce61a88be918f 0x13c3c34a3185f6) (w 0xdb45ce80c50896 0x66400e87c309e2 0x51c2cb855d141a 0x762d4848906ba)) (q (w 0x13e16f85bb0969 0x1e42062c3f906f5 0x2c821b6c4a9095a 0x367446a44b580fe) (w 0x101420387d089e3 0x73c0fd8d7c8f0f 0x1b4436687850dee 0x1e162dd8a3683f7))) (q (q (w 0x5ee072844d02f5 0x5ec22580a50249 0x4dc01e40a581ca 0xddc1fa80ad004a) (w 0x17b41a185b30d3e 0x962bf867509ae 0x221a01ec6811409 0x180a056c94d0a4e)) (q (w 0x268c46841259006 0xdde0a48886826f 0x135e46883730f7d 0x150a401c6751ab9) (w 0x223c6964a0598e2 0x2c8633c8cd49467 0xc4c18b85fd11f9 0xf24225843697d3)))) (q (q (q (w 0xabc401444b8752 0xf661ec83a897e3 0x3c408287dd1249 0x1bbc1f9894e97e7) (w 0x276c58e856297eb 0x3dc4c145639206 0x7844684b1d85f6 0x11be33f846e97f3)) (q (w 0x16c2369c07d0da5 0x2dc20dbc553036e 0x1d74702803f0ac6 0x240c5648e048aa7) (w 0x38145b885530eba 0x1b9a2a9c03f0eba 0xfa2b1c90305d6 0x3222564ce050412))) (q (q (w 0xa456482e700a6 0xfc36e86cd0ac6 0x154c49d8e050eba 0x16606c8058807f) (w 0xf822a9c7b107a5 0x15fc0014563811e 0x41451787be8ebb 0x64e4aa8192945f)) (q (w 0x20ba4aac61b1371 0x34cc1eb49b98962 0x2b2627d87b50912 0x158a600c46901d9) (w 0xa251ec9a1147a 0x9544474c0d819a 0x24ec02988b8981f 0x95450c82ab1a5a)))))))) (q (q (q (q (q (q (w 0x247a607cc0f1afe 0x1c4250882501f2 0x2bc458281d50bae 0x139402080db1336) (w 0x155c6c281c71c12 0x197c55c87990ab6 0x31cc3638ccd0d96 0x85c0fa8a1d0dd6)) (q (w 0xaa443280cd033e 0x82453a8b150612 0x303c6bf82e305a2 0x165a020cd2b1432) (w 0x2bc40788113141e 0x24ec3758ccf0b96 0x10449f86a10c72 0x5040298a751272))) (q (q (w 0x67c1048217143a 0xb8c1688309019a 0x303c58a8d2b1afe 0x1bcc0208d2c8227) (w 0x34b2020cd2b0226 0x241c49e80531bfe 0xb8c16882170082 0x35fc6068d2b181e)) (q (w 0x67c23e8ce88083 0x35344ee82990552 0x1b1c328804105f6 0x2a089c6cb0a2e) (w 0x66a272c7e11b06 0x190c01e855781e2 0x1a4c03885e50bba 0x7844bd895d0482)))) (q (q (q (w 0x1bac14587d50f9e 0x353414c86510de6 0xaa42728d3f174e 0x145c08986631a9a) (w 0x282089c6c70d96 0x1bac2af864909fa 0x189c17881128bbb 0x24cc07c89968227)) (q (w 0x114c2ad46638b06 0x1b2c235821f105a 0x241c17886270d8e 0x25a445a41138226) (w 0x249c43685011162 0x1a4e49981a50b02 0x213434981bf0265 0x14c40a381a51376))) (q (q (w 0x24cc2c1891905f6 0x94c4b4819a8d27 0x1404201807f01f2 0x6e40da884d10da) (w 0x1a4c4458d75033e 0x160c2c08919124e 0xa2a349c2fb1266 0x249c69f866312d2)) (q (w 0x5644dd89190b0a 0x6e40da884d10da 0x147417d8d75033e 0x34b402088e90d26) (w 0x351a331c11312a6 0x1adc0e382490552 0x1e6602081130cc6 0x25dc065844f049d))))) (q (q (q (q (w 0xb7c28e86a5144a 0x1d0c3e684c6849f 0x1bac065894f08c2 0x53c16f851d128a) (w 0x47c455444f8492 0x113c41d89b50f8a 0x161448c8109003a 0x21b412784bb1a7e)) (q (w 0x67c3cc81bf0712 0x2284482894504e2 0xb7c28e86a505f6 0x1a4c331888b029e) (w 0x23a40898d2d12a6 0x47c43644618082 0x1cdc148817d0552 0x20ec4da87c501e2))) (q (q (w 0x7208fc14f0dd6 0x161448c8109089e 0x4cc4368d3f0976 0x34b41c48249023e) (w 0xbec4508905128a 0x254c16f851d0d4a 0x104474888b029e 0x22d41278a7e823f)) (q (w 0x1a946968271023e 0x222c0a7895305be 0x11840d2804111d2 0x254c34986631116) (w 0x44c696804111d2 0xf1c0cf8132823f 0x1d42099c19f1aea 0x2adc41c809f04fa)))) (q (q (q (w 0xc2c18281bf0436 0x196415487790b0a 0x34b4257847d04c6 0x104475851d023e) (w 0x35c4307417d8226 0xb2c4728379040a 0x2392127c14909aa 0x2d8c41c827d0a1a)) (q (w 0x93e32c824f10ee 0x10cc0e9872501cd 0x2c8c09386530caa 0x21646d689711712) (w 0x2d8c0da82991072 0x238c0bb8d750e1a 0x1ec43ea872d1126 0x19b423887cf12ba))) (q (q (w 0xa2c3e587bb049e 0xa3c09988eb0a3a 0x3042131c67d09ce 0x3102165c859019a) (w 0xb6455b87430132 0xb2c1548779060a 0x98c43b814911ce 0x1f3446c86eb0b0e)) (q (w 0x93c23887d512f6 0x5f414587cb0f76 0xa3c09988eb0a3a 0x44c696811f09ce) (w 0xc220bec0410cfa 0xfe4167424f9aa6 0x15a439c87cb06f6 0x28342b4426380e2)))))) (q (q (q (q (q (w 0x34b413142cb8aba 0x2b3a131ca2d0226 0xfe42c2863d13ee 0x25743e582530152) (w 0x1cf439c82990dfa 0xd4c3868b63036a 0x104131851d14ee 0x139c08f81131a5a)) (q (w 0x5f41278a2d00e2 0x2a6020867d0266 0x180c1bc8a050a25 0x16dc0a0842b0c8e) (w 0x155c6e88199052e 0x1b842c185811246 0x1bac1b786d70dbe 0x118c23484a082fb))) (q (q (w 0x4c0c3834f01da 0x66441482570282 0x7cc27281110c2a 0xdbc15b86e102fa) (w 0x7d46a88d710dd6 0x8f410282150426 0x5f446f411183c2 0x1f2c4bd87e30222)) (q (w 0x1c40cf828b0faa 0x7d410982050612 0xaa4516823d0a02 0xdbc15b8d7103c2) (w 0x446375866d001e 0xa2a0bec3eb0c75 0xa64154850117c2 0x35c40f08a5d0576)))) (q (q (q (w 0x47c69686eb0222 0x44602081130266 0x19a42898333073d 0x95c14b8cf501a6) (w 0x94a12bc6eb0886 0x1a444ae87cf1502 0xa640178a590bca 0x7843758a5d0576)) (q (w 0x160412b80b084c7 0x4c04f8b6319ce 0x35446b8851704c6 0x8f410286eb14ba) (w 0x4cc0be81e10482 0xaa428082411ae2 0x7843758a5d0576 0x160c2c281f28163))) (q (q (w 0x1284600818682fb 0x95e00481f302ea 0x37c01d872d0255 0x94c0c387d10faa) (w 0x1fdc2018141075e 0x218451c852d0a52 0x27dc490889711e2 0x191c12b85811422)) (q (w 0x2a54651802f052e 0x5f407a809f002a 0x19b4007862116c6 0xaa428080b10dc2) (w 0xaec10982150532 0x29741208d51047a 0x145c09986eb03c2 0x8f41098d7a805f))))) (q (q (q (q (w 0x442058cd7103c2 0x47c0548d2d005e 0xbe11080410226 0x2eda054c47907bd) (w 0x2232017c02f1aa6 0x66a06fc8eb09a2 0x23ec26d40f581f2 0x9d44324111805e)) (q (w 0x11cc26880f91106 0x238417d855d141a 0x14344f041138082 0x67c6ba85c4823f) (w 0xbc431384528257 0x44c0becd2d0267 0x247c058811f0256 0x23ec2c18581141e))) (q (q (w 0x4445168071005e 0x189c13d80b28163 0x34b451982f1043e 0x24e41c08aea8167) (w 0x244408f8ba70223 0xfe41f58213040a 0xbec0f0863b047a 0x23840ac8a2d00e2)) (q (w 0x24ac6b88041005e 0x24aa058c02f0162 0x1a94355893f0266 0xbc47d88e10162) (w 0x161448f402f8082 0x44e03f84728163 0x265c48880f90161 0xaac37140b18972)))) (q (q (w 0x1b2c27f81b2823f 0x24fc49c82f10c46 0x13e449d86a50d52 0x5f44708587141e) (w 0x23ec528857512f6 0x160448f800310ca 0x47c2c189110c62 0x4ae020802f0cfa)) (w 0x68418482ef1105 0xbc0018865033e 0x2fb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123160269013145),(2,14794586003383372562438),(5,1094496220117393614),(7,1982583),(8,1117021364273741935),(14,95792116569996409354217539419750398032107254963240989),(18,1121520016233717961),(20,11677450286),(23,123160269086895),(27,673463561068343382183501725703),(28,14362787926),(30,100617260753046),(31,16242131067),(32,123160269119671),(33,73449401725068867697614982),(34,12550865056),(36,999913480378507406),(38,16711950543),(39,4237569023252361173392255620607114772293591066),(40,302207133539606031787214812046776286314518),(41,100613904670767),(42,126033247002113479417102347),(43,16711811181),(44,981883135527706767),(45,128656685785135),(47,1094478076094898315),(48,1135026962529476624),(65,12349317265),(67,139103993290909),(70,123155504037921),(72,175602318527068736271817242003670500032529),(74,11745239175),(80,74357941011906633402073300),(82,386607293526248905388787115886390836117521),(84,826979915844452123267624984590),(86,9298212941231439978587),(87,14026924169),(88,5801323811183134219849802237345817),(89,1117015867521515649),(91,114359947894926),(92,4482892891504940055132043203412104),(94,309515236545801054768156917789),(95,708186330525516752222779809811),(98,12987449150588899262496),(99,19949416080169151672434694),(102,63),(104,116562393759893),(111,708177871660764664016010477582),(112,3122240455364105195389349438561857214248787978),(119,927843781712404495),(121,12618469227620272365590),(122,10551929457416452907022),(126,1135035762783256687),(128,9335065933273479266464),(131,133606434889911),(132,21270122661382308037343490877753131034),(133,981886985562972214),(134,73450877617735296687448270),(135,12550611089),(136,318541516053183147841400709903865992134670),(137,2596450522304369765198557876502545),(139,117659959230615),(140,8707921672962785788108),(143,2039991),(146,2596450522304369891319141471076394),(149,8265145768147587694624),(151,1089984369185792081),(153,16980336834),(155,73146727097892496008806426),(159,316941969902744236751417720854),(165,1117010369157455950),(166,37782510941183409924726801),(173,16241655836),(175,27203930368164196423786506),(176,1116994424628584605),(177,1089993717652512891),(178,873801142584434822),(179,119309226336310),(184,119859250954395),(185,1013426478418354370),(186,119859250946183),(189,703175635050066454381190127628),(190,1008928924359196705),(193,2596448046424512636448182318333984),(197,1139544308938367130),(198,16510574807),(199,74357904082383091088539782),(200,123709823770769),(201,14832836802),(202,2231330003076105049099598001520654),(203,1288063580436119574),(204,1288063580436119566),(205,1288063580436086798),(206,1288063580033433614),(215,511805950012342415712345062848172661473346),(217,16309379274),(219,9335065933272942092441),(228,1324083581899038726),(229,1342130966160039946),(230,32342123337929555341336608),(231,2900067),(232,8302030247998388715677),(233,1819509228529057826),(237,1468216364308684806),(238,1139539913442083004),(239,12618104419557713788998),(244,1108009767576920199),(246,123709555335328),(247,1032516350667594072068798775355),(249,1117012568717582426),(253,529539513112485302137709621561208896372742),(255,197919140020264),(257,873794546454290578),(259,12550643851),(261,16711950537),(264,1058470171944280203),(271,16980131997),(274,8302034751597546324128),(276,139103321997500),(277,247607957310049706232072331270),(278,1117010365802012700),(280,1427417853497764600781885775894221886650138658),(281,136903426441410),(283,3367562265836258047163505322140769285803696142),(289,100617059385486),(291,247607957310063223079140941863),(295,12282355872),(296,1378133375302656018),(297,12987084341976047943712),(302,1531937),(308,2596440616365724281638125322895385),(309,16980385945),(310,4237315833064344102634289852899956437501411394),(316,15101255863),(318,38689574267799654932013073),(320,116562259886225),(324,138554170097787),(325,12987084341976316444704),(326,1491007),(327,138553096355963),(329,12802616914984861286462),(348,38689980141187678482087983),(350,1288082823433101326),(352,14942159963120948363279),(353,1288082823701569558),(354,11585104750433446281242),(355,11585104750433446215706),(356,11585104749883086422042),(357,2596450522304369819241755216969742),(359,13960143023),(363,12765628834750780792858),(366,1818710),(368,4575283464424284028962),(378,100949364658410351719751694),(379,11585118260682304167978),(380,4421951568671201013072014170390557),(390,93697654509696192677724182),(397,10588980588047464284186),(400,139104933011676),(402,138554707361915),(403,14794739153262386675778),(404,12765696388745191374922),(414,1117027412594852000),(415,1468220762355195910),(419,136904366022863),(421,9076770979996071747719),(422,25577393810344079191474197003150556801400622465041),(424,963883583378350214),(427,9076816020390324592806),(435,9335052420275641114825),(436,135255098466470),(437,136351656968344),(438,123314123386405015691821122),(439,1135043462049980611),(440,616568497505045712391198146712),(441,16242163745),(442,1135026965348057115),(443,1053928081825947675),(445,12987084341976316379168),(449,2028466291749516073564784185065478),(453,986406529854464205),(455,7822351843989569159307),(457,133606502392010),(459,981904030141407378),(460,1108019112083669174),(462,981897982156300426),(464,1053962173263995018),(467,133606435258439),(468,12618104419557713690646),(470,318540521079376868638147761187674380222478),(471,14351864159359312551942),(472,8302034753247082201248),(477,1704041),(478,1135030265225158734),(480,9335065932723790733506),(483,85772108308513),(484,12618104419007622332438),(485,86447346507247450219020379),(489,12618009843415447429145),(491,12618104419557713788950),(492,846786654278452288556441452559),(493,12765696388194831515674),(494,12322920481182758551566),(495,12322920481182758518798),(496,12322920480632667160590),(498,133606435135701),(500,9335110971468910543052),(503,38884340952089902338576046780894674958),(505,16711950465),(517,247617025176164643819313709072),(518,8302012229201295851673),(519,2072657),(520,2474746143630839403718395256160282),(528,7140022261010161706786314215194656),(529,123709890773149),(530,1013431975439179921),(538,9298212957725321977899),(539,1522266157712302098),(543,8191345281056015605907),(546,981902380739747986),(547,16510574799),(549,846853145456794517391634776082),(554,75263934305755116376440992),(556,16617236399593237087901235419493253126),(558,2393519946497520687196037970133014),(559,121510397894811),(567,118761685901462),(569,316949526648482628005477400590),(571,9150512885652569923662),(573,40878689812870283938162433041975697437),(576,71285652315485863904083522476197494798),(577,38689205305894382006935574),(578,2596450523211359417449391061450808),(579,35665377961693285567348750),(580,2596450522304369846279847602012192),(581,1288061931168702486),(582,2596450522304369688634067220054038),(587,264946977058585755173146329114),(593,74356907868127269129150602),(594,133606435258566),(602,272370990074094817166844182545),(604,10551947481162623344672),(607,1013430876867412128),(610,1508759205174255630),(613,1286177),(614,15772115098),(616,10551816865776501235726),(617,139103993299132),(618,12765628837499559862301),(619,10552627603329692393486),(620,1089994266803183640),(622,135256306770115),(623,1058449279075868826),(626,16309264599),(628,86446239810705904330080278),(630,139103993200745),(631,1053962169773678616),(632,136901412487222),(633,15237587132714522099774),(634,609133602681357534744449990790),(635,2596450523211359444474287360557112),(636,15938563407515485061182),(637,15495841549746455822398),(646,15772082351),(648,264946977058585755172139646990),(650,15348267597156779409470),(666,2515266406971510306941989988876316),(672,9335052420825128337562),(673,995415927595483293),(675,118211392790675),(677,1139540463198052540),(679,1089990967061094493),(680,9150548930945954291766),(681,15237447501882203758617),(682,1139544311555875029),(684,2596450522304369823761299306692634),(686,15790989454925808648254),(687,1108019114164330709),(688,15643415502336132235326),(689,12322920480632667160623),(690,1117021362663121002),(691,309520677413163774677482979388),(692,1288079525166710798),(693,1396163716999209010),(694,247607957310063223078670909446),(695,2474746153303426691882579531448342),(696,10551947470166701637649),(697,76171477040523100018942011),(698,10551929466763308433433),(699,856730678146176996341057290266),(700,9298140883638609731611),(711,109411771653779054783848495),(712,981897980947685454),(713,139104865894635),(714,846853145456794517942531948614),(715,316949526648482628005477433366),(716,2596450522304369846277648041885728),(717,299617157098822180734593597472),(721,16711950559),(723,702640712008826895),(724,2596450522304369846279847065141280),(732,13872496542762679066649),(734,16242262243),(735,74962034856206089942163545),(736,13872528070710259392600),(737,1053965470590263392),(738,123155772473377),(740,1288059731944095769),(742,70730351783723065270190218),(750,9003105606939493245142),(755,37481017324501010477375506),(763,6774904225824438300009259652792334),(765,128651182932074),(768,38884462676264130927638665006579712014),(770,999913480378474635),(771,2072784),(778,10552519480646496944142),(779,200118431989836),(780,8302034753245873905809),(793,1022577162429878804993747976214),(794,71032989103035038140342478),(811,1675405039931916340),(816,2072633),(818,8117414155484147122321),(819,133053457571868),(821,127556369473711),(830,12483674158),(833,316949526648482626907777941530),(835,981886983817609243),(836,73450951463258936370118850),(844,136902218309807),(845,38690127764690308614586390),(854,123707676090521),(856,5801279234161369998748403662045216),(857,390665427347916058340759913963029447000086),(859,76171477058537498595827762),(861,1053959967998656591),(865,27808651491857247890653213),(866,5132063719318283562344938603806746),(873,272365548764086810580510523409),(877,37177715971965069708967958),(881,2039992),(883,1058452577677959343),(884,1288061932712206361),(890,1819525176280154208),(891,14351864145614343323654),(892,8191291231259122057351),(893,14499438098204019736582),(895,128451098641342737766514699),(896,526966790027632680),(897,14942159955973048975366),(898,15089733908562725388294),(899,9298275991627162722397),(900,3449143),(901,3481903),(902,1507485),(903,3547451),(904,63145347830456800377835441619514777626),(905,133056612122735),(906,60148782423788759269638169),(907,76169927396920719559073873),(908,1117021364810604650),(909,3350797),(910,16309248207),(911,3481873),(912,8634085150470546735193),(916,3449113),(917,3514649),(918,3547417),(919,1825580289944514897476308764278790),(920,9298086840441269624910),(921,3416349),(922,138554170359931),(924,3383583),(928,2039961),(930,1801508028521545780),(931,136355683942519),(932,14499591248083033849922),(933,1765472083938754606),(934,36874451373270504478785550),(935,16309272759),(938,3350827),(939,7896044216647773003834),(940,9298276025712023183453),(941,1089956880120029277),(942,122609439457433),(943,3547439),(944,990470509479418734849806630983),(945,3186995),(946,1941664),(947,14905523218638552064018),(948,68010194857576208979402897),(949,136904365957321),(950,129207784661199),(951,1117021365079072888),(953,3547447),(954,1900704),(955,2744635),(957,9298122867041077305433),(959,1053944579600900150),(960,1089984369185382415),(961,124804368777350),(962,8966176085595867398282),(963,117269494288329120636485649),(964,3187015),(965,14647165200672710262850),(966,3318097),(967,14942313105852063088706),(968,15052993570294320398402),(969,3318099),(971,83568722632727),(973,3383631),(974,2596420805395902334365445023817760),(975,3481935),(976,3514703),(978,138554706968699),(979,133050705985670),(980,3187027),(982,1053922586415644778),(984,3383639),(985,116009685147786),(986,3449175),(987,3514711),(989,3383643),(990,10588980587497104424986),(991,1288077325875019790),(992,1558296054712647739),(993,3514715),(996,316949526648482626907777875994),(1000,14315123807345938333762),(1001,1288077325875019802),(1003,3394610777814538125334),(1006,118211392749710),(1008,16309248215),(1010,3416427),(1012,708169410360348741612343779360),(1013,1062978719844090062),(1015,10552379879505288159264),(1018,5111677307637213204353439175917610),(1019,38689205292378635322474513),(1020,309520677191744295699076333600),(1021,35666890738833514956013593),(1022,2072609),(1023,8117414171977022914708),(1025,16711876792),(1026,38690127728666462082613303),(1028,1540295949585768470),(1029,309520677191744295698539462688),(1032,174244844984052920806121974789232365453374),(1033,8043735295270199910538),(1034,12550791310),(1036,3416445),(1037,9335052420824926757018),(1039,2596450522304259084734115619192849),(1040,16577724512),(1041,35665377961693285567373326),(1043,1058466322848465038),(1045,1139547061408850146),(1046,1810637),(1066,1058466323049865370),(1081,1117025755005132887),(1095,2072818),(1107,1396163716999208998),(1110,13892968583),(1111,136351656714294),(1112,10551929455767185498137),(1113,12617752721),(1114,106390195055573522660458525),(1115,1053955574717079606),(1117,103366643605651),(1118,139104865894588),(1123,68010268694098697191440544),(1134,8265105217604838694970),(1145,100066296021046),(1194,139103993094250),(1195,15200693630821194137632),(1196,14020088509750865256508),(1197,783720353071489158),(1198,3449209),(1199,1134986279256711183),(1200,977399330331181209),(1201,12685000750),(1202,1013431975439237273),(1203,1697891146526801934),(1204,2892063),(1205,316949223900415307494430392345),(1206,1139534414675984537),(1207,36272091504896278249619508),(1208,113643749955257344492765209),(1209,1540348728224276502),(1210,1058466873409683663),(1211,2596457951153752739105010686066720),(1212,12987052816778052313120),(1213,3547423),(1214,86744486120294877625630734),(1215,1094478076094898346),(1216,292180448849430021604422926358),(1217,316948317427429539805841850390),(1218,1139539912368390332),(1219,128657491705979),(1220,13355929156955920621615),(1221,3209985700644520198170),(1222,136351656632407),(1223,136353804632183),(1224,114852675792881974466011165),(1225,8965991420966902775942),(1226,8191309245661054550210),(1227,1288079525166710806),(1228,1900749),(1229,1108019114163789971),(1230,15772016779),(1231,4021867635813772755010),(1232,10551893428620440633366),(1233,3247018808627060539418),(1234,1013431976714764441),(1235,2040044),(1236,1135020364050055227),(1237,16241361016),(1238,103914385932346),(1239,15906234407),(1240,38689205305889983960424462),(1241,1818839),(1243,3514721),(1244,5608458770086332391440),(1245,316941969902739733151790350353),(1246,316941969902744220258340618254),(1247,2474746153001084556514479980462106),(1248,38689205305894383684870173),(1249,318541518243955759350142703307765137760288),(1250,3416379),(1251,2580767),(1252,2039968),(1253,1286297),(1254,1134987379708313724),(1255,1008886590141939808),(1256,16242188316),(1257,247613398103517356856889901090),(1258,9335065929974340403360),(1259,118211460325578),(1260,21270183535851542844599137361109647392),(1261,1139534415615557826),(1262,2072736),(1263,15385134046661587845146),(1264,1053965471932342368),(1265,122060556427459),(1266,3383607),(1267,264946977058585753524415758361),(1268,93468018327598),(1269,13355992209000575574090),(1270,2810167),(1271,2040043),(1272,2810143),(1273,101167285035154),(1274,1103503418432487618),(1275,1135043459901522039),(1276,2547999),(1277,1008923428546789520),(1278,1117005969500332110),(1279,1058470171877425356),(1280,11745214603),(1281,1135024766056366199),(1283,1139532216458084546),(1284,9150593984536427307062),(1285,931039717589282766653393403976),(1286,3514655),(1287,1117015867252465760),(1288,1117010367815278650),(1289,1013429225385042039),(1290,1288108114348269600),(1291,76473745663660875314561177),(1292,1532088),(1293,139103993200841),(1295,136904298889410),(1296,9187537022178238865602),(1297,1117015865104982112),(1299,16712098017),(1300,133606502391978),(1301,16510623951),(1302,12282355854),(1303,35666521781434042158415886),(1304,100066296062006),(1306,3416411),(1307,8670987648019868237962),(1308,1117010364996706320),(1309,1135030815182258254),(1310,272370687658154458374952189974),(1311,10551893428619433918481),(1312,292172589687836826756245045270),(1313,1117015865105063990),(1314,123156040745056),(1315,136905506955477),(1316,67103057766500568564629638),(1317,309517351981630540618521722909),(1318,292180448849430021604422918158),(1319,119857236893723),(1320,12483674175),(1321,1053965466496622688),(1322,10551974502760118951953),(1323,1058469622188728455),(1324,127556637876399),(1325,40878345185219534017054552869526773782),(1327,15906234534),(1328,13960077478),(1329,10551816859179431411729),(1330,10589007612394074669088),(1331,123314123386405014953541657),(1332,134156727967954),(1333,10589007612393806233632),(1334,16617236416925606785221221818539524102),(1335,124258102993071),(1336,1777865),(1337,1058473470882119885),(1338,1053965469784858720),(1339,1135030266030686301),(1340,15772238013),(1341,16241532956),(1342,316949526648482628005074747406),(1345,2023510),(1346,1121529913650102446),(1347,1053944577587634200),(1348,1292580925569687590),(1349,16241401953),(1350,12765709902292852490266),(1351,599192298712236986838741630998),(1352,16576593974),(1353,9150548933144977547322),(1354,11745288327),(1355,2039889),(1356,9150422825756194070571),(1357,116562259992770),(1358,930969599633477189229053665305),(1359,1053962173397459034),(1360,129207784136843),(1361,85772108693537),(1362,10552627601128924774447),(1363,106692426492474327390945336),(1364,100617059385359),(1365,11745443855),(1366,139104597401820),(1367,8302034753245873963161),(1368,16980467913),(1369,3481963),(1370,13960077454),(1371,12685009038),(1373,26296313544650701335167005),(1374,15975290243231479210009),(1375,8634040080387332194393),(1376,9335065933273680707744),(1377,1950108670390173718),(1378,102816082509966),(1379,8191340771957957787802),(1380,20280777359200725239286936106308746567887605727254),(1381,136905708290246),(1382,123709823844559),(1384,139104597278907),(1385,1801489334609272850),(1386,133606435012778),(1387,9150638968849547518027),(1388,118211393175694),(1389,1013431426891710658),(1390,118211393175753),(1391,1013429227600052418),(1392,1121520016837673154),(1393,1121530463406268610),(1394,126035239624317294332043293),(1395,316948317353714637049302597674),(1396,123708951314630),(1397,272370990074094817166844182542),(1398,1013431426891784386),(1399,16980476124),(1400,1094477526070509718),(1401,1094477526070542490),(1402,73148203431966120212512902),(1403,15570690190),(1404,118761685926095),(1405,139100771664026),(1406,1058466322915647686),(1407,106390010462029247152390169),(1408,819750799357165583),(1409,1135007169910759478),(1411,1117015866715676750),(1412,9298167937122211668057),(1413,10588962571449663111190),(1414,999919527894032538),(1415,10551929457416452915225),(1416,1008892084880678937),(1417,1094498968359362743),(1418,12550815898),(1419,15772016782),(1420,1013431976714674321),(1421,2040003),(1422,316948317427429538156305973273),(1423,316948317316753594907674402878),(1424,133606435258534),(1425,693282995252667918627511648273),(1426,2028466290842674116885172300431366),(1427,135253957615782),(1428,9187586567822124949714),(1429,76171477328801311168807090),(1430,16980541660),(1431,30226318708694410943070226),(1432,1288114709740126222),(1433,8966117539901095993546),(1434,2040016),(1435,2596440612436383308479007469862934),(1436,11585118295317188853789),(1437,133051377188897),(1438,2028466291749516060052333485178886),(1439,136905574121656),(1440,1013429226861772953),(1441,123709286916290),(1442,12765628834750780792861),(1443,127557913182402),(1444,316941969755170284161741307926),(1445,10551947485560401297437),(1446,10551816859179431444497),(1447,1121529913046393045),(1448,5801308944722312811832458984415264),(1449,16980385949),(1450,118211594543254),(1451,1108019114164265138),(1452,8191291231262612177035),(1453,10588980570453130428442),(1454,102815746990234),(1455,15772434602),(1456,1108019113089736755),(1457,1286289),(1458,86744781268205005653295126),(1459,837769594638655542),(1460,36573216146140613979545614),(1461,136349978918928),(1462,4650040252122164137364264548077301523368493099),(1463,74962034901235487602073643),(1464,139103993299131),(1465,16980467920),(1466,15089733922307694616582),(1467,941366132379713688),(1468,8707921672962785812686),(1469,139100570230937),(1470,302207133539606031787214812046222839455766),(1471,8966176093292985958600),(1472,74357498213481073033724098),(1473,15570952337),(1474,15101001873),(1475,316948316947796188837672386582),(1476,12618117946849270317081),(1477,931001334194510002175217164313),(1478,37782510941179011878092822),(1479,9076798002144061571207),(1480,8670969634171249090695),(1481,16711639193),(1482,3652752582862803386374),(1483,69290999354743899200632381495050477594),(1484,16980345037),(1485,15827837887833084313622),(1486,1558296054712582203),(1487,129207784415407),(1488,1121520017039089872),(1489,1013431425616593053),(1490,200119438647377),(1492,307044494512725194975226642484),(1493,139104060407995),(1494,5801155429879026014537874065817617),(1495,708169710489145041243779612700),(1496,3858494473146121242767440661582742288821600278),(1497,1288079524898250777),(1498,1139547611231781084),(1499,16711647415),(1500,113811198886033),(1501,12550643857),(1502,1058469622188753101),(1503,114856992344515369245573180),(1504,135805323829418),(1505,15839387793),(1506,128108339781802),(1507,76171477328801312108347602),(1508,1108013066850058414),(1509,14362001441),(1510,1013431974969450649),(1511,247615211787444229074806390802),(1512,106390195055573522862243872),(1513,1053959972763656298),(1514,1139544312226996437),(1515,2040030),(1516,12987449150588899229728),(1517,103366643802266),(1518,13020651695),(1519,102816283861146),(1521,129207784546506),(1522,16510623963),(1523,122607224758425),(1524,13356496618756112220227),(1525,10551893428619433951249),(1526,136901815656626),(1527,1990878),(1528,16711876761),(1529,1089984918807044119),(1530,133056007512189),(1531,1121515618656944322),(1532,133052652380214),(1533,16712106200),(1534,272370687658154458373945507854),(1535,1108019114164297941),(1537,8707800039484533383308),(1538,10551947485560669921312),(1539,8296213655892576266989453027950602),(1540,517286689427102113229400809651914871898138),(1541,136905506881749),(1542,1425454),(1545,15772287181),(1546,21270041529265293084488919141702647833),(1547,12765709907790410670109),(1548,1925328),(1549,9076798001593969721479),(1551,136905708290214),(1552,1704096),(1554,16617195862012337906097615151594356742),(1555,1818807),(1557,31737992492042912719716392),(1559,8154442753819477688458),(1560,136904366022857),(1561,10551929457416050253841),(1562,1532064),(1565,1558314196654506013),(1566,9298276039463636992210),(1567,16979853469),(1569,1121515617918664857),(1570,9187577560622870315190),(1572,16309379259),(1573,135255098466502),(1574,15772434634),(1575,10551947471814962421774),(1576,16616688715103144019930474951534026758),(1579,38689980096166527024807961),(1581,40878345185219534017054552869594128406),(1583,15168364745),(1584,16711418009),(1586,873796744135131270),(1587,133606435119305),(1588,6937411064062484277705970576605191),(1589,129207784661197),(1591,15839338695),(1594,124259244040358),(1595,74357904041848494076903570),(1597,139103993299146),(1598,101167352111254),(1600,1900715),(1601,1121531562716496025),(1602,130305953980587),(1604,1089974476467519658),(1605,1117027411990913211),(1606,2028466290842674116885172300505094),(1608,139104127246514),(1609,9335110974767915237570),(1611,9076816006644751515782),(1612,136351992692888),(1613,1058470171944542378),(1615,1108013066112065702),(1617,135255097991303),(1618,986406529786888339),(1619,133606435135689),(1620,1139547061072363626),(1622,35363515455182450766987270),(1623,113259361722383),(1624,1094478076094898330),(1626,1540279456911474743),(1627,927843788289327131),(1629,981902378725728346),(1630,1053965466362183771),(1631,1135043457754038391),(1632,15101034649),(1633,8597182651829029560462),(1634,12483739711),(1635,873801694353678506),(1636,106665245892783),(1639,9298276041113441419442),(1641,1108019114768122022),(1643,995415378779332754),(1654,16712098014),(1655,102816284008587),(1657,16980345019),(1658,134156727763122),(1659,1843415),(1660,9298140877039728304144),(1665,15772434607),(1668,123709286850754),(1669,2072777),(1671,1139540462124204226),(1672,579423948580465087757011222722),(1676,12282355755),(1677,8191345281055680061597),(1678,1135030261869674529),(1679,65894353330339971014918343),(1680,128107333386434),(1681,1067482319941173442),(1682,138554908680404),(1684,1058466322915647630),(1686,138555109933185),(1687,12550750362),(1691,16711606432),(1692,1008923974476701785),(1694,11745362062),(1695,1117015867252736089),(1696,9298212923638247186507),(1697,7896134288640320413774),(1698,11745321099),(1701,1089994265327247447),(1702,2072760),(1704,11745411211),(1706,12349530287),(1708,123709084262415),(1711,8302021228151058964634),(1712,12349464742),(1713,1843357),(1714,128106460733582),(1715,8670956116774357254286),(1716,136352059801752),(1718,9298086833846011830353),(1719,7600761199081552486428),(1721,981899631557959818),(1722,1310877),(1724,2039997),(1726,896305464738879200475201789994),(1728,873801694353678475),(1729,16309215439),(1730,981870491076845706),(1732,136904365752494),(1737,8265123242997524987979),(1741,139100771729578),(1742,2072825),(1744,117659959230487),(1747,40213690508615571774412528589986054176),(1748,74357903996815247387312275),(1750,963872585039691799),(1751,123154966257689),(1757,1008889885857603607),(1758,16309297359),(1763,123315045737123898500644930),(1767,9187491980684071288992),(1768,8338932741695190909071),(1772,16712106168),(1773,1139547611231649980),(1775,2039979),(1776,15839535249),(1779,1013428677307007121),(1781,136905506857049),(1783,74357904041852894002430098),(1785,1116992773615968284),(1787,963870386554085495),(1788,15235416231),(1790,16510681283),(1791,139104060195004),(1792,139103322235101),(1796,119857237680263),(1798,837769592356388891),(1801,9150639005139001606187),(1802,13960175770),(1803,33248374926741210455556110),(1806,8634085152673193787467),(1807,133056611958907),(1808,65889777961274712714018856),(1809,1900733),(1810,9298212975316300472413),(1811,129756600828098),(1818,12550643865),(1819,16241139745),(1820,16980525176),(1824,1053955574985613390),(1825,74357903996815247387336851),(1827,1117012566570098778),(1829,1117021362931589240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2095307 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ec1f181b31275 0x18c453a89110c3e 0x2c450680b30aba 0x2944095892b0d56) (w 0x238447d867d023e 0xbc00188650082 0x187c3f540b182fa 0x24ac0e689390b76)) (q (w 0x16142c0893b1222 0x23840be80b1141e 0xbc33e811f04e2 0x4cc05940b18082) (w 0x14c37989071a5a 0x10433e811f0162 0x1bcc470402f805e 0xef2029ce1316de))) (q (q (w 0x1e72058cb071b3a 0x205401440b38a3a 0x1382095c071011e 0x2cd42338a711686) (w 0x29f2099cdd91006 0x3ec1d4417d819a 0x309a131c4b104af 0xed41fa42758dd6)) (q (w 0x1f407a427b87ee 0x1344418885110fe 0xa5e5fa895081eb 0x3d60cd80f51b59) (w 0x276a155c1470da5 0x275456085b106ce 0x1bbc48c42b7882e 0x1c41fc89b08577)))) (q (q (q (w 0xd9e43e863b06a7 0x1ac439d8b6d122d 0x246415486ef0fea 0x20fc69b830b0346) (w 0x1bac06684290b4a 0x246c2be890d0b22 0x15fc2bd890f10fa 0x1cea1c4cc27005e)) (q (w 0x67c35886ef15ca 0x2edc18486ad1232 0xe2431d86130436 0x236c066891b0a4e) (w 0x15f4486857b121e 0xbc2bf8d6310fa 0xbc41144389984e 0xbc2bf88ef0712))) (q (q (w 0x15fc48b4229984e 0x8a461380410713 0x25fc10b863a873f 0x10461a82e30b4a) (w 0xe7c3a78229073e 0xe7e1098af28453 0x4c3c1831d1625 0xe7c65843b59176)) (q (w 0xf8e6ce8324873f 0xf8c70f82eb1179 0x15ec0174325864a 0x5ac0b687a687c7) (w 0x110e257828a8857 0x113e39e895d12e1 0x114e4918abf07ad 0x23c0cf897d0331))))) (q (q (q (q (w 0x1b6436e82290612 0x17c1da446183ea 0xb8c4bf405f8426 0x15ec02043b5864a) (w 0x118e39a8041984e 0xc245d58041185d 0x118c0048007042e 0x17c58a83b5059a)) (q (w 0x25fa020c325076a 0x784578405f85d6 0xa21dac3250082 0x17c16683b508c2) (w 0x50457881d50dba 0x118c1928041073e 0xb361f18c268083 0x2122020c041130e))) (q (q (w 0x33d21cfc8390d52 0xa24192865f0876 0x15ec4f183b1130e 0xec614489870a7a) (w 0xed643b86a9110d 0xec42e181a5187e 0x24aa1d8c289033e 0xb8c1d843e3997a)) (q (w 0x27321d8c19f0612 0x29ca230c7ad0d42 0x160459944638666 0x7a633f81e888fb) (w 0x10fa012c4130049 0x13942ee443f8b02 0x136e3528b38898f 0x22d2280c1a11161)))) (q (q (q (w 0xc044d045138de2 0x155e3368b888603 0x158a2c8c6f117a1 0xbec26845638c62) (w 0x98e338826289a3 0x292a2eec6a71af9 0x2c6c57146038a4e 0x128e33f84a28c43)) (q (w 0x28ba311cb1b0d31 0x15fc15b46478ce2 0x19663788976856f 0x13d2331c2fb1305) (w 0x6ac4dd44f58b0a 0x1a6617f8a408d27 0x2e020c1c6f30305 0x6a413446ad9bfa))) (q (q (w 0x656316819484d3 0x1172369c0cd16a1 0x5dc17c445d85fe 0x1b7e18a8a6c85f3) (w 0x422370c00f1b4d 0x1a8c23d41098da2 0x2960d680a488f7 0xd3237ec9c31255)) (q (w 0xbec00e41ad835a 0xd36107823e803b 0x13d22eec62d0bb9 0x105c31a44f58cfe) (w 0xd5e37583568c6b 0x422358c0cd0d61 0x10f460d41098dca 0xe407885810cf6)))))) (q (q (q (q (q (w 0xc9436e87d3032e 0x33d2392c3b10082 0x16bc28285390cd2 0x12cc2bd886f0386) (w 0x1cd419284a71612 0x16ba39bc95308e2 0xcf62bd81c3067a 0x30aa0ffc7df03fd)) (q (w 0xd64145852f089a 0xc1c2338c8a86b3 0x24fc183c1c3067a 0xa64151886f06b2) (w 0x1944345868f03e2 0xf5c4c0842d19ea 0x1b7436689530e6e 0x1f2c4ae83b1064a))) (q (q (w 0x1cf43da89730e72 0x5b40b584610e4a 0x11c436b81050282 0x1cd41448169111a) (w 0x2f9439a4737928e 0x1d0e39b83250ce6 0x7ac1ad80e313a5 0x4a4093852f089a)) (q (w 0x1dec13183d315fe 0x1b5c4b982af10de 0x28644a388a308e2 0x1ca408283b1114e) (w 0x1f2c39e87b50e12 0x5ac23087250e72 0x5a4446814102da 0x24fc39b87350512)))) (q (q (q (w 0xa6450c41eb8e86 0x7ae14481eb0a5f 0xa2439bc2e317d9 0xf5c380868e8e87) (w 0x24e2380c6d70d9a 0x75c38084af1982 0xac416882010052 0xacc02086dd05c6)) (q (w 0x33d2380c2991296 0x21a421689710ca2 0x1c044c5445388a6 0x4141d88299114e) (w 0x1b5c36684528e03 0x114e4a58471064a 0x129c257833d1271 0x1b34328868f067b))) (q (q (w 0x24e23a8c94b0dae 0x32d425384af134a 0x1de621685090a0a 0xc94229875119ea) (w 0x252a229c94b020a 0xc1c49c433d867a 0x1de467a833d0a26 0x1c0422982a310d2)) (q (w 0x1a8444387431296 0x1c243da87cb03d6 0x1c9439e873912ba 0x5a40a083b1064a) (w 0x1cd40b6816b08c2 0x2c0c467416b8512 0x1a3c00f8cac82db 0x7ae02588a70ad6))))) (q (q (q (q (w 0xc1e397804b0f7d 0x1040b6816b1629 0x1f8439a416b8512 0x1040b58039064a) (w 0x1b5c3668a9c82d7 0x114e529893e867b 0x11864a586a112a5 0x99c22d80c10bcd)) (q (w 0xa8c19e81270506 0x12cc36b86dd01f6 0x201c3dc87730e5a 0x111c48845e78f62) (w 0x250435488e28e03 0x23f435488d68e4b 0x5ac19083248e87 0xd6c0608bce8ea3))) (q (q (w 0x4a4093828304c6 0x201c39687730f62 0x1a3c1d5844d101e 0xa8c328859b0306) (w 0x1b743668e4b19ea 0x139c1d883250dae 0x3ec3a18725130e 0x10b425880410efe)) (q (w 0xe642a28a1686b7 0xc9433982af0ea2 0x15164c3816b0082 0x15aa2cdc9dd02d5) (w 0x1ee42f382bf0ee6 0x1b341ad8cb5182a 0xec436b86d90dba 0x1043bf816b0d5e)))) (q (q (q (w 0x140c02847798d0a 0x1b3467a86c90a0a 0x5ac1d883250dae 0x15141b84799895e) (w 0x5ac192865b0ea2 0x1516151877886e3 0xb4c568845f19e9 0x20b4713445f85ce)) (q (w 0x12bc0c14779863e 0x197c36087788307 0x5ac192847108be 0x1b0410b8baa8d83) (w 0x1bb2360c16b1b36 0x193c4cd84450a12 0x197c17382d30d82 0xc940b5847108be))) (q (q (w 0x33d222fc3250cf2 0x60c328879909fa 0xec419286d71c96 0x145c020877f020a) (w 0x5ac4c3853d0b86 0x166c181829908be 0x140c27e8b7c8a13 0xabc3268a870a0a)) (q (w 0x1b3428486730cb6 0x4141d883250dae 0x14f42e180410efe 0x13f622f816b130e) (w 0xdc6192867306e1 0xa1c1cf807d0391 0x1c0c06381bf0ea6 0x8414e82a1150e))))))) (q (q (q (q (q (q (w 0x50c0f5889306b6 0x122c65a83a9028a 0x1ec44ae87d30f7e 0x1f2c3e7897b0ee6) (w 0x392c257828b0faa 0x170c1da84fd06e2 0x1b3428b853d0a92 0x5ac1d886d70dba)) (q (w 0x1d0c4c3859b08e2 0x10422f877f020a 0x39042c1850e8393 0x1b743e98a3f0282) (w 0xd620f5c105130e 0x32d41d4868f03e2 0x25743da87cb0d16 0xed40f5873d0e72))) (q (q (w 0x1b340df81b5073e 0x4143a187250dae 0x15143bf41f1895e 0x1d4472584af0082) (w 0x1e1a150c45f0392 0x94c03b852b0dee 0x25ec3e587bf0516 0x50c3dc87b11126)) (q (w 0x1b6c1eb8147028a 0x1de08286d70d9a 0x10b467a865103e1 0x6d41cf83b500ee) (w 0x12bc1508a87037e 0x1dfc2cd83b1064a 0x392c3a187250082 0x1de22f81c90ea2)))) (q (q (q (w 0x33d40f58651089d 0xe7c1d883250d9a 0x70c54382a3038a 0x392c2cd80770b86) (w 0x117c3bf81c90ea2 0x51c2f341438082 0x50c21686db07ae 0x6f454385bf076a)) (q (w 0x392c03b85c30386 0x1dfc08281c90ea2 0x10436b859b08be 0x11c40b586af0762) (w 0x261c648816a80ef 0x261c6c1800b1756 0x1dc01c816b064a 0xe433d818d0082))) (q (q (w 0x106192804100ee 0x16ba03bc6410939 0xbc6134143837a 0x5163a78296805f) (w 0x21fa0b5c9c50589 0x3342be81bd175e 0x28e455e84f8831b 0x18441788411062)) (q (w 0x7cc07c811280c3 0x44e48e88631086 0x3340cf8c4f0319 0x13c5898a10831b) (w 0x10b438c87470b76 0x149c0a48c171876 0x20642ae89f7045a 0x1cec50689c5146a))))) (q (q (q (q (w 0x44c030807f031a 0x70c0cf82cd0452 0x15f413a81c5037a 0x13e0178c27019a) (w 0xfc39a8107051d 0xa2027c2cd009e 0x13c3188061859e 0x8a461380cd0b4a)) (q (w 0x1694167404f805e 0x305c4a54107805e 0x7264a9888b1266 0xa5c2c7897f11d5) (w 0x7243778935129a 0x34ba0e4ca350fca 0x1cec0cc80f50282 0x85c30f821b0392))) (q (q (w 0xa4047863b0c26 0x8a42be85a5020e 0x6f40e1819f059a 0x13c36a802f038a) (w 0x24cc377893481eb 0x23c58b8028820f 0x148c3c741c980e2 0x419f41eb8a4a)) (q (w 0x63a48b2f0f2a 0x7c642786ef1099 0xbc02780f50289 0x73c5d285fc809f) (w 0x1e3c3ec87f101eb 0x1b3425a83fd014a 0x3142052c6d50da2 0xa94710817b0862)))) (q (q (q (w 0x2941c2837d01c2 0x2c8c49688f51132 0x237a0a2c4b301f2 0x5140a08a4f0316) (w 0x1cf439987e50e52 0x66c19c833b0e76 0x12cc07c8b69149a 0x2204421892f1262)) (q (w 0xb34114891d10c6 0x7140de81c3033e 0x1b3c02786af005e 0x1b344f541458daa) (w 0x294205417b8da2 0x2d140ca852502f6 0x1f9451a87330702 0x385c39e87290e76))) (q (q (w 0x29636a86d10292 0x17c47281f700c1 0x2cf403286ff03ea 0x25241c1809107fa) (w 0x29444e89411092 0x293421783390676 0x8a425980f90aae 0x1b5436786af033e)) (q (w 0x52439e87b50e7e 0x1bfc68c802880bf 0x2cf43e8806503f6 0x148c200833b0866) (w 0x12d45fe83db0a4a 0x219c4178381168a 0x1b3402f885310d2 0x1cec3f28a350e7e)))))) (q (q (q (q (q (w 0x1b5436881491c2e 0x202fc19f0452 0xf6c29285230802 0xe045a284b517fa) (w 0x17c42089211246 0x1b342c481491c2e 0x28d42d286d50da2 0x309c0a2818d0e76)) (q (w 0x67c0e181c5009e 0x1442000c229005e 0x1e2c0ab87c70a6e 0x31a419c83fd167a) (w 0xe042178a4d0122 0x221c5b484b301f2 0x221443f883110a2 0x1e7c000887910e2))) (q (q (w 0x63439e873f0f6a 0x67c2c48229184e 0xbc0e281bd0386 0x1b44367804f0d5e) (w 0x31ea000c1450daa 0xde434086ed0b3e 0x1b44017822907ba 0xfe45b9405f809e)) (q (w 0x2eba032c04f00c3 0x17c3d1897b189e 0xbc0de819f0452 0x2bba02fc0650daa) (w 0x2a4430d86ed0b3e 0x16945b9406584e2 0x19402f89310e9e 0x13c01782cd0002)))) (q (q (q (w 0x413c802e8003 0x186c3628c268003 0x222c0a4804f033e 0xb34499802f037a) (w 0x12d420081ea80bf 0x1960a483810a22 0x1bd4032805f1295 0x2514445884d1266)) (q (w 0x1b4436a8001120a 0x67c16685890452 0x1abc01781c5037a 0x2dcc0274001809e) (w 0x17e0178c270b4a 0x1572048c66112e1 0x24427788690c5a 0x8a439e8a0d12ba))) (q (q (w 0x3e443140918cda 0x70c0cf819b031a 0x194459640a5819a 0xb3411480a50122) (w 0xbc2cf80cd0386 0x17c0008c27009e 0x1fc43f280f48123 0x19439d84b50fb2)) (q (w 0x524353862d0702 0x248443f8923031a 0x244478891d1082 0x6f40cf82cd0452) (w 0x15f402786af038a 0x17c0178c27019a 0x2ff423f89de809f 0x313c1c085970e76))))) (q (q (q (q (w 0x249c4a580f90292 0x222c3b789330022 0x17c02783c510da 0x4613857d019a) (w 0x67c01781c3037a 0x20d2000c229059a 0x1c4047807f145a 0xbc11481c50002)) (q (w 0x13e69e80288003 0x411483c5195e 0x34f202fc0cd00e2 0x10a405b406580e2) (w 0x4017807100be 0x86410d8c0280bf 0x10a4184830b0552 0x1b0a048c001005e))) (q (q (w 0x22344a684350702 0x252c54c8602814b 0x88405286ef1116 0x23a437788ea814b) (w 0x3d6000824e816f 0x53c2bc86ef1115 0x2b40524145820e 0x73414b83790366)) (q (w 0x41c05b8145096a 0x296551863103e2 0x248c55f866d0909 0xde41c08a791296) (w 0x25ec30a86d2815b 0x2b4089417b8f46 0x1794052817b07ba 0x33431887751546)))) (q (q (q (w 0x3d461389630afa 0xaa416c8c2107f2 0xc2c14783090532 0x9c46ba89dd186a) (w 0x17c166802f0452 0x2382000c0910002 0x12d2017c93f0d4a 0xf144958d9302b2)) (q (w 0x169431d405f85f6 0x608f80008123 0x27a02fc05f1089 0x25bc35e40a58502) (w 0x12dc05e82df0496 0x220446483fb097a 0x23d4496890f10c6 0x2b61ae86f11132))) (q (q (w 0xb7c443851110f9 0xdec14580ad03de 0x20643e585770de2 0x1cec39c86fd146a) (w 0x293c53b86150002 0xf1c5888864815b 0x3d405683ee81eb 0x29dc06689870227)) (q (w 0x4243168376823f 0x4220bdc6d9153e 0x340a0c5c6d90292 0x1b9431880290b76) (w 0x18ec6b9860e831b 0x65630f8205133a 0x67c0d28d75110d 0x23941748cc8839b)))))))) (q (q (q (q (q (q (q (w 0x1b64084817b02b2 0xa431688ff153e 0x221a084c6e50c62 0x424712851f043e) (w 0x18b447f8a9f039a 0x15f42c0818d13c2 0x2a9c2c841098b0a 0x18ec1a98ab682f7)) (q (w 0x87c313887d0d96 0xfe455a418d91de 0x1f342b4837b00e2 0x2d8435c41eb8e76) (w 0x10b42fc85f30592 0x28d440c87c1173a 0x1b440ac81eb138a 0xd9a0f5c51d0db2))) (q (q (w 0x332411f82e90436 0x21f20f7c8ef0402 0x7ac0cf81a51aea 0x63407e81ef11b6) (w 0x19ec02d89150052 0x243c37286d109ca 0x161408489110b02 0x16040ca418d8afa)) (q (w 0x1faa0f5c18d0b0a 0x125421c84a51a46 0x16ec08488ef0b02 0x1faa0f7c585031a) (w 0x11dc4ec41f38c3a 0x184c48d865d0a3a 0x7cc08c83e9066a 0x319c0f786490ca2)))) (q (q (q (w 0xc42f81a90b76 0x243c488818d03d6 0x1b4436c810911de 0x15f42c085850cf6) (w 0x16142c089fe8213 0x3dc464418d8666 0x2a8416a41eb90c6 0x16e446a41ef946e)) (q (w 0x7de49f895310de 0x218c49985b91191 0x3dc24641fb8a3a 0x866432893d0546) (w 0x201c0fb81fb1196 0x7de1468d2d09e6 0x32fc475801d1119 0x24d448488a3128e))) (q (q (w 0x391c28e8cbe803b 0x359431e41f783ee 0x35a20fdc9fb013e 0x87e000823f0426) (w 0x15f42c2867b0225 0x414685810e6a 0x87c0388b630227 0x7ee2be858503f6)) (q (w 0xb6432c808f08ed 0xc1407a801d023e 0x7ec01482b10e1a 0x924084858503ee) (w 0x19442be8b4f1a5a 0x16040c687350c92 0x340048555051a 0x463b80d50942))))) (q (q (q (q (w 0x19ec5ff843916ae 0x86c057863a803b 0x6fc184813d1a7a 0x8fc2e88c80815f) (w 0xc057809f0482 0x3406a84a1003a 0x16140008c770012 0x11b45ab8bff0afa)) (q (w 0x7633d84390c92 0x220c16c81b50309 0x266c10c847b0d06 0x463b88cb1446) (w 0x24ac470815905f6 0x424272801d127e 0x2d3c6968b570492 0x10e4324846d0afa))) (q (q (w 0x16040c687350cf6 0x81c441401d8aaa 0x1f0c0f48c17139e 0x288c10c855d0006) (w 0x24e449589111196 0x9240848585127e 0x1cd42be8b4f1a5a 0xa3412c8581031a)) (q (w 0x19ec5ab801d04aa 0xb6466340af8aaa 0x9541468567023f 0x10a09ec993041a) (w 0x253426a888d135a 0x15743e1813d1236 0x95414682b31a5a 0x305c1038df28087)))) (q (q (q (w 0x27f44ac88170f76 0x32fc08f85650b0a 0x4242be85850086 0x83412a85810e6a) (w 0x81c53b40439326 0x205c6c082d90d7a 0x10c723893509e6 0xcb408481e91326)) (q (w 0x19442be8b4f1a5a 0x63439a84390c92 0x7412a828d0b02 0x2bc2aa867b16ae) (w 0x2be17283088087 0x10c08fc0031931 0x2d5c5a7801d04aa 0x325a00ec57d0cf6))) (q (q (w 0xdbc5e3849517ba 0x10e12a801d0cf6 0x10e02184e519e5 0x137409ec6950941) (w 0x19ec18e83191bfa 0x19ec09e8648831b 0x123c322869c827b 0x2f745e441f7827a)) (q (w 0x454021818d0bd2 0x45612c82550cf6 0x15f408a86230005 0x2d8c04640438086) (w 0x3dc5d983011106 0x14bc13f411590ca 0x3dc08a873d0e12 0x24ac48888cb10ca)))))) (q (q (q (q (q (w 0x9fc14c89f2822b 0x924180873d0e12 0x7da0c6c0f70352 0xa1c13f89fd0532) (w 0x7de12485850cf6 0x50403682e9030d 0x2ecc0cb8caf10fa 0x7dc3b88a0d057a)) (q (w 0x161407b818d121e 0x96412a84e50b02 0x19ec2f181d50bb6 0x1b405a418d8352) (w 0x135441b8875016b 0x17dc46783f90806 0x1e7c11c81f50f0a 0x1cec39f8a350e16))) (q (q (w 0x1ffa0fbc8c9118a 0x66443a814105d2 0x232409581f7189e 0x16140d4818d118a) (w 0x95408484e50b02 0x4ae33d85e303aa 0x8540468b3105a9 0x662036c2e900da)) (q (w 0x61c0c48141033e 0x2142036c2e900da 0x1b603683c7189e 0x21441fc80b5105d) (w 0xe0426a83dd05ea 0x8e40fa878510d2 0x1cfc51a870b0f3e 0x217c047806d0e76)))) (q (q (q (w 0x1c272812b10c6 0x96400e80ed1946 0x75408a8031004e 0xa433d834f0bc6) (w 0x10c0f480cd0006 0x15f4084824904aa 0x1b2a013c5850b02 0x3494021c2eb1922)) (q (w 0x193c32584950bb6 0x74272867b004e 0x243c0ac88da804f 0x193c24a8aca80db) (w 0x2e6469040b58cf6 0x333c18e84950bb6 0x139433d864f016a 0x412d40b5803a))) (q (q (w 0x3b601380b50882 0x86208ac13d0bb5 0x1852095c8cb1446 0xcd209eca4f16b6) (w 0x7427283691732 0x19ec01380010732 0x181c0528ab6831b 0xcd431286cb03ce)) (q (w 0x13942c2818d18be 0x340048399003a 0x3b433d800118ee 0x19ec08a40a5804e) (w 0x307c2e88998822b 0x2f1c6188335022a 0xe6463b80d5014a 0x9c05a80ed0002))))) (q (q (q (q (w 0x66200ec01d0cf6 0x2382013c6150d0e 0x17e488893900be 0x29600182af1ac1) (w 0x2d6004800d013d 0x24d2076c14910e9 0x1bc470e41159a82 0x31a08ac0b1022a)) (q (w 0x1aac3e4418d84c2 0x1aac16541e982b2 0x7ce0f983e883ef 0x44649581111221) (w 0x125a0fdca0d0331 0x32fc4fe85650a3a 0x95408f42079c8e 0x7418f857d17ba))) (q (q (w 0x8362dd801c823f 0x2fec2f484c1168d 0x74321831f023e 0x19a210cc737023f) (w 0x175c32684a108ce 0x5bc6c2823d0882 0x80467782d105d2 0x10c00e85810cf6)) (q (w 0x217a0b7cb1509ca 0x66404788c501ee 0x81c2cb855d141a 0x34b40b780030052) (w 0x15f42c2825d0432 0x1cd458a81410212 0x139408f80430b02 0x36ec2cb4207841a)))) (q (q (q (w 0x34b40b78a230006 0x50427280430212 0x5be2be88cb162a 0xa40478a970221) (w 0x4240b786231222 0x160439a8b150282 0x15f427280430b0a 0x83408f820704ba)) (q (w 0x3312021c0cd0002 0x172c57b41118002 0x44c038811f8482 0x160453b801d0086) (w 0x172c34f416f8afa 0x15f426780a5055e 0x81e7118304814b 0x2804009812d1b51))) (q (q (w 0x7418f867b1a7a 0x18f43e580c4841b 0x83403880270e72 0x172c2eb81e3040e) (w 0x160453b80430222 0x19ec00e80a51a5a 0x15cc2ae40c58afa 0x1804013813d141a)) (q (w 0x90411e807103ea 0x2caa103cd2d051e 0x83633d848f0986 0x4242c280c5040d) (w 0x160402180010222 0x15f433d801d014a 0x19ec0b780a5041a 0x279c41c40c5803a))))))) (q (q (q (q (q (q (w 0x5be41b882f1092 0x1a4c13e815911c9 0xdd425a416f82de 0x147467c83811ada) (w 0x4fa103c16f1c4a 0x217c28e80f7152e 0x81c462891b00da 0xdc19f42198222)) (q (w 0x1f4438d878900d6 0xdf429484bb14ce 0xf7c1bd8253070a 0x1c7c3cf87cb05ea) (w 0x100c03f873f0e72 0x2324421886314aa 0x24b4497890f126a 0x213a01bc21911ea))) (q (q (w 0x1bc46b68375096a 0xac401b80b1022a 0xbbc45989cb0e1a 0x161423880c502ee) (w 0x444084857d0b02 0xac2035c0010086 0x272c386805f152e 0x17e00082ef1166)) (q (w 0x28d46968a230a29 0x29dc37e8b9d014a 0x238449c8d9300be 0x19ec2dd806b1256) (w 0x74084857d0b0a 0x160414780010222 0x1f942ee405f8086 0x24e43f481f90e76)))) (q (q (q (w 0x1ae495891111c2 0x217c58e89a713f9 0x177430988c5077a 0x2960fc80011312) (w 0x231442f80f709d1 0x2943f6897b0972 0x2d8c10340a58002 0x23ac07786f10c02)) (q (w 0x2c6000811111b6 0x1bc40b78b630159 0x24544a68e25011e 0x408880b1014a) (w 0x391a052c06b051e 0x2b41d68b63006e 0x7ac04786f105f2 0x24bc487893511be))) (q (q (w 0x4442db806b014a 0x16ec01bc28f0002 0x17c035c0030cfa 0x16042c2867b08e2) (w 0x10c00e81090afa 0x175c721801280bf 0x2adc11e802d0126 0x19ec1578003041a)) (q (w 0xc24109830b063e 0x67c2be84cb0b8a 0x132c07a801d00be 0x3d2009c57d00be) (w 0x172c31c405f8afa 0x86c02f8003047a 0x67c26583090426 0x5aa02fc01d0afa))))) (q (q (q (q (w 0xc2439d8a4f05b2 0x9c0898601037e 0x4442c28071016a 0x15f42c08a77051e) (w 0x7412485bb023e 0x4c000804304b6 0x19ec238806b00be 0x4242be85810b0a)) (q (w 0x9e02f8043003a 0xe7433e860f006d 0x85410e806f047e 0x6140c380b5036a) (w 0x17c01382ef16c6 0x96c00680d9019e 0x161433d84710026 0x424272857d0b02))) (q (q (w 0x4e0008043003a 0x4e41a2812d0941 0x197c18283350562 0x1b246ed862b0c82) (w 0x4c17889dd0d96 0xc7c272867b0002 0x29ac0cc4013803a 0x9e07b845c803b)) (q (w 0x211201bc0710579 0x1bb2021cdaf147e 0xfc02fc67b0026 0x182c1db811880d7) (w 0x27b41e4406f8b6a 0x27d42d64093850e 0x118c3108a21004a 0x962f4857f082e)))) (q (q (q (w 0x1e92052c54f12a1 0x2d9c46a40ad9b3a 0x3166218c828163 0xe2067cced0159) (w 0x1a9442c40ef8002 0xe9c056410990de 0x26a446d41138512 0x242c35288d8822b)) (q (w 0x5ae0d98288823f 0x3674067828f09fe 0x6cc056416f815a 0xa3c08f8c430722) (w 0x16ec5f141858512 0xa3c0568ae10722 0x13820f5c11f0512 0x61423881eb07ca))) (q (q (w 0x213a0c2c0ad0512 0x6120f5c8390d4a 0x6160568289194e 0x3bc23e839117ed) (w 0xa3c0b780ad030a 0x193a0c2c11f0512 0x143c63280d30f06 0x10f45c7839b093e)) (q (w 0x44a103c01308fa 0x405841138bda 0x28f40d48108841b 0x1b6436e80290006) (w 0x866147857b005e 0x6a4526807115ed 0x1b5c36e81090962 0x5bc08f820701de)))))) (q (q (q (q (q (w 0xa24089857b005e 0x6140678673051e 0x41410c80c5015a 0x5bc08f820701de) (w 0x44c08a839106f2 0x19cc1478289072a 0x8340678185015a 0x2ca419a41138bde)) (q (w 0xe4406785070226 0x19cc1478289023e 0x5ac05640cf815a 0xc8405640cf819e) (w 0x2b72056c0cf02de 0x33e1a08a9b16b2 0x16c2089c1691abd 0x4562bd842515b6))) (q (q (w 0x7a440b8a350e21 0x47e0ac84f30a2a 0xb5a0b5c1f515cd 0xe041ee416f8526) (w 0xb5402c82d0830b 0x7a6527868680b3 0x1202103c31b032d 0x23c4f4420d941a)) (q (w 0x2fac41b421980e2 0x15740828a0d118a 0x7e43e4421f8b2e 0x41358d688453) (w 0x380459682f10cb6 0x24c2127c389045b 0x1cfc3cf85630702 0x904014808f033a)))) (q (q (q (w 0x1bac6e885e3066e 0x15ec0f481110afe 0x93c2be80011b42 0x252411685bd04d6) (w 0xbc42694111845a 0x38e2088ce010222 0x21ac59d86990546 0x8b4007857b03d2)) (q (w 0x9ac2be80011b42 0x8b4468811103aa 0x2322088cb530002 0x190c0f7422d9c1a) (w 0x33cc08841ef85a2 0x1e24391424f9c02 0x99401d80e703b6 0x1ca4093812908a2))) (q (q (w 0x66c5b4873d0196 0x1ca409442598966 0x66c12c873d0036 0x12cc33880f71046) (w 0x17427a42598546 0x19fc1a589d707ea 0x18e45e2860c80bb 0x3bc009894e84bb)) (q (w 0x51c00088d30fa6 0x2cd2130c88b11d2 0x1662132c9a7077e 0xd8422c426b895e) (w 0x9e633c8cd284eb 0xfa13ecc0706d9 0x1f2213fc5810026 0xcd2140c683048e))))) (q (q (q (q (w 0x2b22146c3e5194e 0x2a3c49d42938282 0xa960668b488543 0x1be2154c7b707ad) (w 0x160c5c842c58056 0x218c351886e8593 0x1bcc37885fa8597 0x15ec21288c6859b)) (q (w 0xb5e19b8262859f 0x16ba172c8a710e9 0x672175c5b1081a 0x8c417b82770456) (w 0x7640eb870f12f6 0x1a8427c875f0472 0x12fa115c62f05fa 0x17c01c42318782))) (q (q (w 0x9de138800f0ce2 0xcd41b2807718bd 0x302c5fd80130c7a 0x17a458d826517ee) (w 0xbd60de84be80ef 0x265a17bc27b0669 0xd2417b42f981ee 0xac40da805885ef)) (q (w 0x2864171823f0c46 0x139c0008201186a 0x5ee25e817a80b3 0x31d41a4823b0b99) (w 0x24444f0816e8637 0x1e4c21b416f9272 0x9a065c0cb0ece 0x9fc4d940278546)))) (q (q (q (w 0xcfe2388a82865b 0x6b60d68451024d 0x334290842f163d 0xd1610088e68683) (w 0xfa1a5c00111a1 0x121a1a7c32510aa 0x4468800f0a5e 0x2a921a9c84b00fa)) (q (w 0x157428b8a0d087e 0x21ac19681b50b52 0xd4c08280f7124a 0x3340078a8b025e) (w 0x18c40cf800111a2 0x14bc4114353922e 0xd4c49d81c310d6 0x92400088d1001e))) (q (q (w 0xd4e0cf884b00fa 0xd4c2978bf3090d 0x4468800f033e 0x24006809d0492) (w 0x30d445c884b00fa 0xdcc2bd893a813b 0x245c0478301057a 0xd3e07b803f069e)) (q (w 0x24c431788551291 0x245c1a78bb309f2 0x1dc43b9808f141a 0x33400782831046) (w 0x2d54099434f81ee 0x3c481869b122e 0x234443580f71172 0xd4e49d8a8b0002))))))))) (q (q (q (q (q (q (q (q (w 0x253c1a984cd0649 0x2a2c1a782990546 0x7140dc893b1112 0x43c4358c35033e) (w 0x36406a80dd013a 0x92400088d11172 0x2524317848c813b 0x2ecc4988d67064a)) (q (w 0x6e449d88891516 0x283448b884b038a 0x1dc4038808f00fa 0x3c48182831046) (w 0x446880f7019a 0x12bc28940d5833e 0xd3e541894f01bb 0x276000809d04bd))) (q (q (w 0xa8c12fcbd7129d 0x172439e87090506 0x2344066800f01ee 0xa8c5b243538002) (w 0x2c521acc0f70b92 0x37449d435b813a 0x67c5f381c305ba 0xb8c44789510612)) (q (w 0x222439c87cb129e 0x68c5a6435d9c6a 0xd94087884a86cb 0x199c1ae88b9019a) (w 0xd740a0835a86bb 0xd74157804486bb 0x1145f38bd6808b 0xa5c0be404586ba)))) (q (q (q (w 0x5a41278141007e 0x6a459d893b17be 0x4468800f01ee 0x22221aec37310d6) (w 0x44688bb31776 0x3c27c897b1262 0x24ea1b2c03f019a 0xa8c0bd8309038a)) (q (w 0x17a44a8894f05c6 0xd9431789490c36 0x2f0c2f28bbb1676 0x4468800f1706) (w 0x29220bdc93110d6 0x253c70484b301e6 0x1ed416e8bd705a6 0x71c5bb873d0afe))) (q (q (w 0x234400780f71766 0x5ec498886b0002 0x222445c809d008a 0x275c49240f385c6) (w 0x26f46a5837907f2 0x254428e8591151a 0x2f7c0a0818116e2 0x1ce44a48a350f96)) (q (w 0x11cc15e862f0e76 0x6f449d807d01ee 0x334007819f01e6 0xfc435800111a2) (w 0x1140bd884b1262 0x3ce61a88b9013a 0x5ee318808f06b9 0x18c407b808f08e5))))) (q (q (q (q (w 0x3cc48b817b0303 0x22e4066800f007e 0x21ac04e800111a2 0xcb40c040f3808a) (w 0x3340078d4b124a 0x5ec435800111a2 0xb4e4bd8574838f 0xa2c19687d5124a)) (q (w 0x18c4066800f0912 0xd764478950865b 0x24ec0e3832d0a62 0x274022817b10d6) (w 0x71461a41c79172 0xcb65dd8889038e 0x2bb429c82331931 0x8ce02280011206))) (q (q (w 0x155c2b586530195 0x2f5c4a782a312e2 0x1ed416e8b7112a2 0x1cf4192895d0e12) (w 0x8cc07b8a3f0302 0x2344066800f0af6 0x3cc273886b0002 0x212c04e804502f6)) (q (w 0x32e45c8917065a 0x13e20b4c16917bd 0x3c19289490c5e 0x295c065417b819a) (w 0x65c4bd817b0856 0x33400088d101ee 0x2224022886b0342 0x50404e80f302d2)))) (q (q (q (w 0x94a065c8b906b6 0xb2416e83f91a96 0x24ec0e389170b06 0x25ec3e5817b0196) (w 0x3dc0d081970e72 0x22241ad81410856 0x22e406680f302d2 0x21ac04e800111a2)) (q (w 0x223c14b4045808a 0x11404eca8b1276 0x25241c38054808b 0x4f416c81dd0ada) (w 0x7640eb824718a2 0x1cec126824b0d32 0x5c406a807d01ee 0x212c55281591112))) (q (q (w 0x21ac0e281bd0546 0x240444f896d056e 0x234400789031286 0x24c401f88e70002) (w 0x253c14b811106e6 0x32e545893b07e6 0x163c11c81d705c1 0x1f94385852505b6)) (q (w 0x1cec39f8511027a 0x53c0fc84b9011e 0x2344066889f1112 0x24c41b9803f0002) (w 0x32c48b8bf50da2 0x24ec14b811116a6 0x152a065c8e71516 0x20ac2e38c9305e2)))))) (q (q (q (q (q (w 0x32c4a4861b0dda 0x44445c890307e6 0x114545893b052e 0x7e403e82348197) (w 0x18bc2f8817b0ebe 0x1e411c40d5819a 0x8a40ae856d03b2 0x91418482d90572)) (q (w 0x3c4a1890101aa 0x18bc00088d1019a 0x17c40bd875f03f2 0x8a40a78a7a80f3) (w 0x18bc007830905b2 0x239c49880791096 0x6f45524079807e 0x5ec4bd8079038a))) (q (q (w 0xe9420440798be2 0x2ac3c680550076 0x31440e9856d014e 0xad40ec81d7044e) (w 0x1acc142824d0496 0x944a782a306b2 0x1cfc48b87090e3e 0x1f458e873b0e7a)) (q (w 0x2a940ac818101ee 0x70c0de886b1112 0x250c480889f033e 0x2344066800f1206) (w 0x1624498803f0002 0x15fc112403b9096 0x245c053c41703da 0x22240d181f70c62)))) (q (q (q (w 0x24c4066800f1206 0x4da055c84b00fa 0xdcc435892504b2 0x2f3425381d1129e) (w 0x7b4012857f0b62 0x240c3188917082e 0x5dc03e88d1019a 0x4142be8924804b)) (q (w 0x7dc0be80d586e6 0x56403e80ab004a 0x446880cd001e 0xec4258931007e) (w 0xa641408284804b 0x1dcc184830b05b2 0xa6c0e9403b89f2 0x252401288e68157))) (q (q (w 0x22e402280cb00f2 0x234406a84b8804b 0x240401d40798002 0x71400088d11286) (w 0x18c42ae8a0d00f2 0x239c0ac80cd001e 0x64201dc931007e 0xec48b8de70326)) (q (w 0x22e44818025038a 0x2f0a012c0cb008a 0xee31789490c3e 0x7dc2cb807117e5) (w 0x33400783730076 0x56448b800111a2 0xfe460c89488077 0x352c13482a50c5e))))) (q (q (q (q (w 0x21ac4928da10352 0x3c01d80030b0a 0xfc00088b9019a 0x245c012893b0196) (w 0x24c402288e702b2 0x270412c89aa8077 0x24946a587fb029a 0x2344001858510d6)) (q (w 0x1f40ac89170002 0xec42581ab019a 0x239c49880251276 0x22e400780cb008a) (w 0x3564d9892480f3 0x12b4254899f04d9 0x16445c68443074a 0x250c480851d151a))) (q (q (w 0x105468740f382b2 0x20ac30d85c70c6e 0x3cc4a88d9d0dda 0x1e44d98925020a) (w 0x28d440c87cb02f6 0x1cec39c897b0c5e 0x6ac03e857103ee 0x3c481803b1096)) (q (w 0x446888b9019a 0x24c401f804511ce 0x245c012893b0196 0x12e415e84d88077) (w 0x239c00088d1011e 0x9449d8931008a 0xec318855d141a 0xfc00780cb1172)))) (q (q (q (w 0x2b42c94025819a 0x94a01dc3250f4a 0x1f2c4a784bd00c2 0x1ce419287a5015a) (w 0x3dc0d482bd08e6 0x446880cd001e 0x1860478a8b0c62 0x283426889cb1111)) (q (w 0xc1b9803b0aba 0x2a2c047806110d6 0x239c066800f0b12 0x18645c8631008a) (w 0x15ec4b28adb155d 0x240c065c1c300f3 0x446000836a81e7 0x94030893b01e6))) (q (q (w 0x14ec22a8ada826f 0x240c09b857b1b9e 0x4de01280611276 0x1cfc38582370555) (w 0x6b42ab413d89a2 0x1544a7837f0966 0x2a0c2b68c5117ae 0x227c0ec822304e6)) (q (w 0x1ca439d80f7028e 0x934268873d0f6a 0xdcc09e82450496 0x24044a180cd0c62) (w 0x154013825e80ab 0x234400786ed06a6 0x22241b981470002 0x7140de884b0f02))))))) (q (q (q (q (q (q (w 0x15ec079886b026e 0x22e41e280611276 0x9e012804511ce 0x326a02ac09d02f5) (w 0x2ba4694895b0ba6 0x1861ca841714ae 0x253c69c8bd915f9 0xdcc33a867f0ba6)) (q (w 0x27649d8a8b0b06 0x15422380610eda 0x66c39c897b0f96 0x22e406680f700fa) (w 0x160c1b9800111a2 0x4740128027122e 0x14f40c840558146 0x186545893b052e))) (q (q (w 0x446886e914f5 0x10642e98afc8147 0x5ec223876d013a 0x28c39c897b0f96) (w 0x47402a884b00c2 0x9402288e71172 0xc2202ac027122e 0x6fc04ec39514f2)) (q (w 0x1064135893a8147 0x3ce066800f07f2 0x12bc08282930b2d 0x253c07981151276) (w 0xdcc48186751506 0x1bb4066800f0b06 0xc9445c89490c5e 0x21ac0df80610146)))) (q (q (q (w 0x160c00088d100aa 0x1860138917004a 0x240444f81f90455 0x2522051c00f1286) (w 0x22e403e80a3013a 0x114473800111a2 0x245c030884b004a 0x21cc541409d804e)) (q (w 0x111c5eb834e8147 0x51c5a687390f96 0x70c0da893b1112 0x239c45c80cd013a) (w 0x245c2c18373008a 0x1544358025004e 0x961ae80611096 0x2a2c49d896d052d))) (q (q (w 0x240c02a886b004a 0x2bd2012c027122e 0x9e2c183950592 0x10da022c0f70601) (w 0x73c0924055889a 0x1d403d8b9480c3 0xfe421481851096 0xa1203ac901113e)) (q (w 0xa5c49d407b8546 0x16044d9409d9516 0x476100802481e7 0x4de26d89c709a1) (w 0x70449d853106f5 0x245c1e8807f1096 0x13443748bf310d6 0x1df450689b70916))))) (q (q (q (q (w 0x7843e482c711a2 0x3c11f824103ea 0x51c16f819f004a 0x22244a887a5013a) (w 0x104c563413d91ce 0x160c1ca893b01b6 0x2942988975004e 0x9e44489510a2e)) (q (w 0x72c30b87550fe5 0x1afc02380670bea 0x3dc070406782fe 0x253c43584a70546) (w 0x1340e18acd03fa 0x14c4013893b1292 0x1e9c03385170a66 0x227c04b80991096))) (q (q (w 0x1ccc11089431202 0xb439e87291032 0x271416381f5047a 0x157416f81470e76) (w 0x3c04e84d1141a 0x44688025019a 0x67c4a8888900e2 0x1bb42ea8210804f)) (q (w 0x24ec0e2857b013e 0x254401280a50a62 0x1fca016c02d1112 0xecc03486170e36) (w 0x5fc35f8067008e 0x245c389862d005a 0x20643998221004e 0x271416381f5047a)))) (q (q (q (w 0x254416f81470e76 0x1c42688a0d0aba 0x3c04e8889033e 0x1e9409e8025019a) (w 0x12cc12b402791ce 0xb8c6a68026805b 0x70c17540478606 0x1c40cc404d8afe)) (q (w 0x2fcc0cb4067819a 0x1a62034c067019a 0xac407b89a7135e 0x1c344e5829910d6) (w 0x44688025001e 0x2adc5068066814b 0xb7c18482c70efa 0xacc0528889004e))) (q (q (w 0x9e01286a50d5e 0xd72033cab11309 0x19dc1484027804e 0x1c458b40a5855a) (w 0x4141a540db804a 0x249406d819d01c3 0xfc2ae8a0d0afa 0x3c127809d0af6)) (q (w 0x68c0ad40db819a 0x2ec209ec19f1096 0x5aa0a6c43301fe 0x378410682190c26) (w 0x36c4a4838107b6 0x15fc48b8931027a 0x145451a857d124a 0x2742bd803f0aba)))))) (q (q (q (q (q (w 0x36e066800f049e 0x56444480af11cd 0x24c40cf80db0292 0x1d431d40db8af6) (w 0x252457385dd0c26 0x245c01281f5041e 0x1584559879f0afe 0x3c127809d007e)) (q (w 0x5644738153019a 0x239c5ae857b1262 0x5040a481591112 0xd2a03ac57b1262) (w 0x283406d80750fa6 0x27401f89250aba 0x3c127857b0afa 0x9c473403f819a))) (q (q (w 0x940fa820100eb 0xc940708596813b 0x24ec54580cd001e 0x2aa446840db807e) (w 0x165c50681050332 0x94066800f0aba 0x27401f893b1516 0x322410d825c81c3)) (q (w 0x36c0708163004a 0x66206dc09d004a 0x157450680e19556 0x3c06d892504fe) (w 0x24ec5458025019a 0x38206dc09d007e 0x1572070c025019a 0x3c0708a0d0076)))) (q (q (q (w 0x27406d8a8b019a 0x1e9204ec03f1276 0xc9206dc32509be 0x9410d821304ba) (w 0x222417488e681c3 0x2fe209ec14902b2 0x24c42c08925020a 0x8f40708473027a)) (q (w 0x3c55b821300e2 0x2745458025019a 0x38601f893b1c6e 0x222407c89cb10d5) (w 0x24c42c08925028e 0x9466488e702b2 0x38dc04e890301c2 0x1820adc03f1276))) (q (q (w 0x1f6c3d7844b07aa 0x22c4a481f516ea 0x56c23981c90432 0x240444f84fb0f6a) (w 0x54454580cd001e 0x16044928583122e 0x332447381591262 0x27448180e1004a)) (q (w 0x18601f893b1c6e 0x184192808701b5 0x51c0ac88891262 0x944818cc911ce) (w 0x24ec71b809d0282 0x97201fc0e1007e 0x1c4c030c2050c3e 0x33244734087804a))))) (q (q (q (q (w 0x160c4988159027a 0xfc0128903010e 0x36e08e82d4813b 0x38611f83ed0c21) (w 0x940fa820f00e9 0x15fc49d8e37013a 0x3841f58df880eb 0x9403a823f047a)) (q (w 0x146c1aa81ae80eb 0x26045a485910a32 0x253c2f284af0886 0x3c4808b350c7a) (w 0x222209ece37019a 0x147c6a5895116f6 0xfe409f82a10a3a 0xa644ae87cb027a))) (q (q (w 0x1f4c34c873d0e72 0x7540f088d1020a 0x38dc03a85bd06ae 0x161449d8931124a) (w 0x334007857f0b06 0x27401f86d1004a 0x90a01fc03f010e 0x41403888d1040a)) (q (w 0x9406682a1003a 0x17a4356401d9276 0x18c2e64075966a 0x1c426b408787ee) (w 0xfc012823f013b 0x28e33a80a2827f 0x3c2cc84af04bd 0x2a2c01f8373019a)))) (q (q (q (w 0x57601f86ec82b7 0x35601f815b01a9 0x103c06a415b952e 0x6e43ad86e082c7) (w 0xfc1b980cd037e 0x1d940ad894f0b12 0x18ec097816312a2 0x21aa097c0d507f2)) (q (w 0xee44b0415b857a 0x297c2e883f109ea 0x26c04c863b1206 0x9401f863d1986) (w 0x1c426b892502b6 0x2344097863d1986 0x283406a83f90002 0x94066800f0aba))) (q (q (w 0x27204dca8b007e 0xb8c373409d807e 0x9419289030076 0x32943d3403b8136) (w 0x2dca04dc025115a 0x2b6408d406780ce 0x354404c806303c2 0x18fa06ac8ad001a)) (q (w 0x24c42a185eb082a 0x85c10a8159030e 0x240c47380270426 0x4be0fa803f06e6) (w 0x3a409782e901b5 0xec38988ad0f4e 0x51c01340db804a 0x222408e802791ce)))))))) (q (q (q (q (w 0x7d401f837301b6 0x341018d5081b7 0x36012890301b6 0xfe41fb87151249) (w 0x181403180d50fba 0xfc012800f0132 0x26601d87131516 0x21c00284e715a5)) (q (w 0x27465a802100e6 0x25ec3d888d10336 0xcdc3ea87cb14de 0x315c12984491096) (w 0x227c1fc8a9b0836 0x33400789031202 0x2a2c01f8373004a 0x3e401d87130b7a))) (q (q (w 0xfc024802480e7 0x2342024c03b0e26 0x257453785df1716 0x66c526873d066e) (w 0x253c02480710476 0x352c07c8073166a 0xfc1b980cd001e 0x2ec2de8a8b0b12)) (q (w 0x22b443580990f4e 0x126012803b0e26 0x26c46880f114b5 0xc6c53784a7129e) (w 0x2a0c1a484f5068e 0x21ac04c8049124a 0xfc0668903001a 0x1c4c45685bd1516)))) (q (q (q (w 0x255a006c03b004a 0x4fc31e873907f2 0x5740518a830b9e 0x94006823d03c2) (w 0x36545803f06e6 0xeac22687490e95 0x94c2218355079a 0x1ed43e583a907ae)) (q (w 0x250c480873d0e72 0xdcc0128221001e 0x2a0c01d8a8b007e 0x14464286388093) (w 0x239c0ac8931104e 0x8fc1a685d90b9e 0x1f4c0cd80710482 0x253c46881050092))) (q (q (w 0x19d434080a31506 0xdcc01280cd001e 0x342f88a8b007e 0x249401f89b2801b) (w 0x36006815c8093 0xeac1aa813d179d 0xa2c1d4844d07f2 0x5740518cb504a6)) (q (w 0x1ce44ae87b50f96 0x234403481050e7a 0x34c06c8925007a 0x22b43d380bb0a8e) (w 0xdcc00789431202 0x35140a08a8b007e 0x1ec025001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,123160269013145),(2,14794586003383372562438),(5,1094496220117393614),(6,16241606753),(7,1982583),(8,1117021364273741935),(9,16309280983),(14,4908925023606737032591142161743898),(18,1982638),(19,1089973367223877661),(20,11677450286),(22,103367622220589221632466969),(23,1135030263882932320),(27,1288108115019358233),(28,14362787926),(29,16241246305),(30,16242040929),(31,1982687),(32,15704932475),(33,708169407630230618703531286550),(34,10551893424772149936153),(35,133053591855260),(36,1982550),(38,1013430876330541209),(39,87970460188718),(41,74962034901242087692312619),(42,1522267807382396946),(43,16711811181),(44,12550791259),(45,128656685785135),(46,67103352950440044709593282),(47,1990871),(48,1925295),(50,11745361935),(51,16980467900),(53,14631493755),(54,981897980947316763),(55,4787230566592869173743951543910560),(58,1121531562313826510),(59,136905708429527),(60,1013430325702033561),(61,767559398716689967781463138326),(65,12349317265),(70,123155504037921),(72,129757473398945),(73,2393539759583294891717242340556822),(74,11745239175),(80,74357941011906633402073300),(81,135805927170137),(82,1121496924475826326),(83,123708951249056),(84,826979915844452123267624984590),(85,122105197386627706570162201),(86,16711630971),(87,12550668445),(88,1135009372893569078),(89,2596457947526274276961973910855712),(90,113259563843727),(91,1135043458022514746),(92,4482892891504940055132043203412104),(94,309515236545801054768156917789),(95,708186330525516752222779809811),(98,9187586561772730466457),(99,19949416080169151672434694),(101,123709756555417),(102,63),(103,67103316043440548249878667),(104,116562393759893),(110,106390084357094681826557981),(111,708177871660764664016010477582),(112,8670987650768714457258),(118,819740900195745819),(119,1753174),(121,1794263),(122,123155772538913),(126,1135035762783256687),(128,9335065933273479266464),(131,1135043460169998426),(132,1135009370880303128),(133,981886985562972214),(134,73450877617735296687448270),(135,12550611089),(136,16644309144),(137,8302021228152870928541),(138,68010157964082561720459409),(139,117659959230615),(140,8707921672962785788108),(143,174245343525700791347945119472096861716539),(146,2596450522304369891319141471076394),(149,41210611579739728238132741528665702450),(153,1121513967980052632),(155,4611951758295341178894),(161,1013431976714764445),(162,76171477202652687275352091),(165,1117010369157455950),(166,471007626116469878267509846382961687216147),(174,2015474),(175,27203930368164196423786506),(176,1116994424628584605),(178,873801142584434822),(179,119309226336310),(180,120409074057373),(182,1135035761172635702),(183,318541518000373707325052466081063988871194),(185,1013426478418354370),(186,119859250946183),(190,38690127764707349635448846),(193,299617157098822182934086615072),(197,33551270577037458050121757),(198,19949416102687149809287174),(199,74357904082383091088539782),(202,129207247683759),(203,1288063580436119574),(204,1288063580436119566),(205,1288063580436086798),(206,1288063580033433614),(215,511805950012342415712345062848172661473346),(217,16309379274),(219,9335065933272942092441),(230,128649974784033),(232,8302030247998388715677),(237,1468216364308684806),(239,12618104419557713788998),(244,119859250954267),(245,1135009370343432208),(247,606664070164329536047505957034),(248,1135043455203942416),(249,1139539913509388494),(253,1932078327150100494),(255,222108395831336),(259,302085178237160674217995485206),(261,16711950537),(271,280422913200741333182418261824553955360794),(278,981886985562406939),(280,9335065930524633088160),(291,247607957310063223079140941863),(295,16980386015),(296,1378133375302656018),(297,12987084341976047943712),(304,86447346691911527884062752),(305,12618009843414642122777),(306,2040013),(308,316948317427456577348403970073),(309,21270122686147456347713885829465620512),(310,4237315833064344102634289852899956437501411394),(314,136128400686889749762659555718424179056646),(315,974903),(316,133606434980006),(317,999912930488664206),(318,3189142692455342283396361881936385701073502218),(319,14967038075),(324,138554170097787),(325,12987084341976316444704),(326,1094503916631589058),(327,138553096355963),(340,15827837888383175770134),(349,1117005965943611470),(350,1288082823433101326),(352,14942159963120948363279),(353,1288082823701569558),(354,999913480378310791),(355,11585104750433446215706),(357,1135026963066347544),(358,128651518361697),(359,68010158000111358739423377),(361,15975272224433916608537),(363,12618469216075332902937),(370,93698466337585965700530204),(378,1013430876867412125),(379,67103316043440548182769806),(380,10551947470167238508569),(384,1288072927291637782),(387,3189129079498663883898924197570814065795809286),(390,93697654509696192677724182),(400,139104933011676),(403,14794739153262386675778),(404,12765696388745191374922),(414,113643565487816607464349721),(415,2023639),(416,316950433342833844125086425167),(418,133052652412986),(422,129205167054990),(424,963883583378350214),(428,299617155106384648695468736537),(437,136351656968344),(438,123314123386405015691821122),(439,1135043462049980611),(441,16242163745),(442,1135026965348057115),(445,12987084341976316379168),(453,986406529854464205),(455,7822351843989569159307),(457,133606502392010),(459,981904030141407378),(460,1108019112083669174),(462,981897982156300426),(463,1053944577050763280),(464,1053962173263995018),(468,12618104419557713690646),(471,14351864159359312551942),(477,1704041),(483,85772108308513),(485,86447346507247450219020379),(489,12618009843415447429145),(491,12618104419557713788950),(492,846786654278452288556441452559),(494,12322920481182758551566),(495,12322920481182758518798),(496,12322920480632667160590),(497,1053965472737747040),(505,16711950465),(519,2072657),(520,2474746143630839403718395256160282),(528,7140022261010161706786314215194656),(529,123709890773149),(538,9298212957725321977899),(539,1522266157712302098),(545,106390195037559124419862560),(546,981902380739747986),(547,16510574799),(553,1135035763991208032),(556,16617236399593237087901235419493253126),(560,1135043461243691128),(567,118761685901462),(569,316949526648482628005477400590),(573,4990074440047642064276421045870621),(574,1094495670428688586),(577,38689205305894382006935574),(578,2596450523211359417449391061450808),(579,35665377961693285567348750),(580,2596450522304369846279847602012192),(581,1288061931168702486),(582,2596450522304369688634067220054038),(593,7969961827574884720778),(594,133606435258566),(610,1508759205174255630),(611,1099011914909606109),(613,1286177),(616,1288061931168702478),(619,10552627603329692393486),(630,139103993200745),(632,136901412487222),(633,15237587132714522099774),(635,2596450523211359444474287360557112),(636,15938563407515485061182),(637,15495841549746455822398),(640,1288077326143430681),(646,15772082351),(649,12987070831177165439005),(650,15348267597156779409470),(666,2515266406971510306941989988876316),(672,9335052420825128337562),(680,9150548930945954291766),(681,15237447501882203758617),(684,2596450522304369823761299306692634),(686,15790989454925808648254),(687,1108019114164330709),(688,15643415502336132235326),(689,1504245711217672239),(690,1117021362663121002),(693,1396163716999209010),(695,2474746153303426691882579531448342),(698,10551929466763308433433),(712,12987070831177367224352),(714,846853145456794517942531948614),(715,316949526648482628005477433366),(716,2596450522304369846277648041885728),(721,16711950559),(723,702640712008826895),(724,2596450522304369846279847065141280),(732,13872496542762679066649),(734,16242262243),(736,13872528070710259392600),(737,1053965470590263392),(738,123155772473377),(755,6957173540361199186782824117305369),(763,6774904225824438300009259652792334),(765,128651182932074),(769,37782879876059936313393181),(771,2072784),(780,8302034753245873905809),(785,16711639215),(793,1022577162429878804993747976214),(794,8671019177616581804241),(803,3210102802481504583694),(811,1675405039931916340),(817,38689980154715519794282518),(818,8117414155484147122321),(821,127556369473711),(830,12483674158),(836,73450951463258936370118850),(841,38689205310393033831956497),(844,35665377961686688497614870),(845,38690127764690308614586390),(856,708163969013839111175342243872),(859,76171477058537498595827762),(861,1053959967998656591),(879,2028471242300489109506482273075206),(881,2039992),(891,14351864145614343323654),(893,14499438098204019736582),(896,1108008668333080654),(898,15089733908562725388294),(899,9298275991627162722397),(900,3449143),(902,1507485),(903,3547451),(904,63145347830456800377835441619514777626),(905,133056612122735),(907,76169927396920719559073873),(910,16309248207),(912,8634085150470546735193),(914,128655343706213),(916,3449113),(917,3514649),(918,3547417),(919,1825580289944514897476308764278790),(920,9298086840441269624910),(922,138554170359931),(924,3383583),(928,2039961),(929,128655343706179),(930,1801508028521545780),(932,14499591248083033849922),(934,36874451373270504478785550),(939,7896044216647773003834),(940,9298276025712023183453),(942,122609439457433),(944,990470509479418734849806630983),(945,3186995),(946,1941664),(948,68010194857576208979402897),(949,136904365957321),(953,3547447),(954,1900704),(955,2744635),(957,9298122867041077305433),(959,1053944579600900150),(964,3187015),(967,14942313105852063088706),(968,15052993570294320398402),(971,83568722632727),(973,3383631),(975,3481935),(976,3514703),(980,3187027),(984,3383639),(985,116009685147786),(986,3449175),(987,3514711),(989,3383643),(990,10588980587497104424986),(991,1288077325875019790),(993,3514715),(1000,14315123807345938333762),(1001,1288077325875019802),(1003,3394610777814538125334),(1010,3416427),(1015,10552379879505288159264),(1019,38689205292378635322474513),(1020,309520677191744295699076333600),(1021,35666890738833514956013593),(1022,2072609),(1026,38690127728666462082613303),(1028,1540295949585768470),(1029,309520677191744295698539462688),(1032,174244844984052920806121974789232365453374),(1033,8043735295270199910538),(1034,12550791310),(1036,3416445),(1037,9335052420824926757018),(1039,2596450522304259084734115619192849),(1040,16577724512),(1041,35665377961693285567373326),(1107,1396163716999208998),(1110,13892968583),(1111,136351656714294),(1113,12617752721),(1115,1053955574717079606),(1134,8265105217604838694970),(1145,100066296021046),(1194,139103993094250),(1198,3449209),(1199,1134986279256711183),(1203,1697891146526801934),(1204,2892063),(1205,316949223900415307494430392345),(1208,113643749955257344492765209),(1209,1540348728224276502),(1212,12987052816778052313120),(1213,3547423),(1216,292180448849430021604422926358),(1219,128657491705979),(1221,3209985700644520198170),(1222,136351656632407),(1223,136353804632183),(1224,114852675792881974466011165),(1226,8191309245661054550210),(1227,1288079525166710806),(1231,4021867635813772755010),(1233,3247018808627060539418),(1235,2040044),(1243,3514721),(1244,5608458770086332391440),(1247,2474746153001084556514479980462106),(1248,38689205305894383684870173),(1252,2039968),(1253,1286297),(1256,16242188316),(1259,118211460325578),(1262,2072736),(1264,1053965471932342368),(1266,3383607),(1271,2040043),(1272,2810143),(1275,1135043459901522039),(1276,2547999),(1279,1058470171877425356),(1281,1135024766056366199),(1283,1139532216458084546),(1284,9150593984536427307062),(1285,931039717589282766653393403976),(1286,3514655),(1287,1117015867252465760),(1289,1013429225385042039),(1290,1288108114348269600),(1292,1532088),(1293,139103993200841),(1295,136904298889410),(1297,1117015865104982112),(1299,16712098017),(1300,133606502391978),(1301,16510623951),(1304,100066296062006),(1306,3416411),(1307,8670987648019868237962),(1308,1117010364996706320),(1309,1135030815182258254),(1311,10551893428619433918481),(1313,1117015865105063990),(1314,123156040745056),(1315,136905506955477),(1318,292180448849430021604422918158),(1324,127556637876399),(1325,40878345185219534017054552869526773782),(1328,13960077478),(1329,10551816859179431411729),(1330,10589007612394074669088),(1332,134156727967954),(1338,1053965469784858720),(1339,1135030266030686301),(1345,2023510),(1346,1121529913650102446),(1347,1053944577587634200),(1348,1292580925569687590),(1349,16241401953),(1353,9150548933144977547322),(1354,11745288327),(1355,2039889),(1357,116562259992770),(1359,1053962173397459034),(1366,139104597401820),(1367,8302034753245873963161),(1371,12685009038),(1373,26296313544650701335167005),(1375,8634040080387332194393),(1377,1950108670390173718),(1378,102816082509966),(1382,123709823844559),(1386,133606435012778),(1387,9150638968849547518027),(1391,1013429227600052418),(1397,272370990074094817166844182542),(1399,16980476124),(1403,15570690190),(1404,118761685926095),(1405,139100771664026),(1407,106390010462029247152390169),(1408,819750799357165583),(1412,9298167937122211668057),(1413,10588962571449663111190),(1414,999919527894032538),(1415,10551929457416452915225),(1418,12550815898),(1419,15772016782),(1420,1013431976714674321),(1421,2040003),(1422,316948317427429538156305973273),(1424,133606435258534),(1426,2028466290842674116885172300431366),(1427,135253957615782),(1434,2040016),(1435,2596440612436383308479007469862934),(1439,136905574121656),(1440,1013429226861772953),(1441,123709286916290),(1444,316941969755170284161741307926),(1445,10551947485560401297437),(1449,16980385949),(1451,1108019114164265138),(1453,10588980570453130428442),(1455,15772434602),(1457,1286289),(1460,36573216146140613979545614),(1461,136349978918928),(1464,139103993299131),(1466,15089733922307694616582),(1467,941366132379713688),(1468,8707921672962785812686),(1471,8966176093292985958600),(1473,15570952337),(1474,15101001873),(1475,316948316947796188837672386582),(1478,37782510941179011878092822),(1481,16711639193),(1483,69290999354743899200632381495050477594),(1485,15827837887833084313622),(1487,129207784415407),(1488,1121520017039089872),(1489,1013431425616593053),(1492,307044494512725194975226642484),(1494,5801155429879026014537874065817617),(1498,1139547611231781084),(1500,113811198886033),(1501,12550643857),(1502,1058469622188753101),(1503,114856992344515369245573180),(1504,135805323829418),(1506,128108339781802),(1507,76171477328801312108347602),(1509,14362001441),(1510,1013431974969450649),(1513,1053959972763656298),(1514,1139544312226996437),(1515,2040030),(1517,103366643802266),(1518,13020651695),(1524,13356496618756112220227),(1525,10551893428619433951249),(1527,1990878),(1528,16711876761),(1531,1121515618656944322),(1533,16712106200),(1535,1108019114164297941),(1538,10551947485560669921312),(1540,517286689427102113229400809651914871898138),(1541,136905506881749),(1542,1425454),(1545,15772287181),(1547,12765709907790410670109),(1548,1925328),(1552,1704096),(1554,16617195862012337906097615151594356742),(1561,10551929457416050253841),(1562,1532064),(1566,9298276039463636992210),(1567,16979853469),(1570,9187577560622870315190),(1572,16309379259),(1573,135255098466502),(1574,15772434634),(1579,38689980096166527024807961),(1581,40878345185219534017054552869594128406),(1584,16711418009),(1589,129207784661197),(1591,15839338695),(1595,74357904041848494076903570),(1598,101167352111254),(1604,1089974476467519658),(1606,2028466290842674116885172300505094),(1611,9076816006644751515782),(1612,136351992692888),(1615,1108013066112065702),(1620,1139547061072363626),(1626,1540279456911474743),(1627,927843788289327131),(1629,981902378725728346),(1632,15101034649),(1636,106665245892783),(1639,9298276041113441419442),(1643,995415378779332754),(1658,134156727763122),(1659,1843415),(1665,15772434607),(1668,123709286850754),(1669,2072777),(1672,579423948580465087757011222722),(1677,8191345281055680061597),(1678,1135030261869674529),(1679,65894353330339971014918343),(1686,138555109933185),(1687,12550750362),(1692,1008923974476701785),(1694,11745362062),(1695,1117015867252736089),(1697,7896134288640320413774),(1702,2072760),(1706,12349530287),(1708,123709084262415),(1713,1843357),(1716,136352059801752),(1718,9298086833846011830353),(1719,7600761199081552486428),(1722,1310877),(1724,2039997),(1732,136904365752494),(1741,139100771729578),(1742,2072825),(1744,117659959230487),(1750,963872585039691799),(1758,16309297359),(1763,123315045737123898500644930),(1767,9187491980684071288992),(1773,1139547611231649980),(1775,2039979),(1776,15839535249),(1779,1013428677307007121),(1781,136905506857049),(1783,74357904041852894002430098),(1787,963870386554085495),(1791,139104060195004),(1801,9150639005139001606187),(1802,13960175770),(1809,1900733),(1810,9298212975316300472413),(1818,12550643865),(1829,1117021362931589240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2095307 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234400e83cd1345 0xdcc34080a31506 0x5045458589007e 0xf43898917001a) (w 0x24ea006c15d0076 0x11a00ec00d1ac6 0x24ec1858305037a 0x51c1a2403b801a)) (q (w 0x1c411f89d1004a 0x1a643b88a0d09ae 0x75401d8299114e 0x9401f8373001e) (w 0x124082800d1276 0x9a006c00111a2 0x7d401f83730402 0x2224012800d047a))) (q (q (w 0x2ee41a8400d803a 0x3e04a8a5903c2 0x9aa00ec1a7147d 0x5640ce40258cda) (w 0xee1838196804f 0x3201ecdbd0019 0x388c6b4403f97de 0xcc406740478002)) (q (w 0x14613c800c8093 0x21b2034c47d0019 0x1bc443786f31b3a 0x20dc03f88c480e7) (w 0x213403f8918810f 0x504124898a812b 0xa641008bdb05a2 0x2f7400088c3033e)))) (q (q (q (w 0x401c83050612 0x1cc432409985ce 0x26e1738cc080e7 0x26c04ecd9d1931) (w 0xc01f409b8002 0x404e80990136 0x26e14c88a68133 0x94a04ec4890255)) (q (w 0x93c01f40a38de6 0x14e6ce80528177 0x33e16683f31271 0x34e12782310201) (w 0x10d416680bb1271 0x8840678e130dde 0x70c1ac8868819f 0x34c1248141110e))) (q (q (w 0x366c57d85fb16a6 0x1b5436786af0132 0x24e447f8001119e 0xfcc4a540d3859a) (w 0x33c069894d0dde 0x33e166893903ea 0x14c47086f10869 0x14e06781f90442)) (q (w 0x241a069c3f3016d 0x1c9a06ac90b0dde 0xaec48d40d993ca 0x2ec61a80d281b7) (w 0x14a069c0cf03f2 0xb42069c0d3186a 0x2ec05b40e98492 0x33c0fc805307e6))))) (q (q (q (q (w 0x21bc377886c8203 0x40208ecd2d0386 0x3a4141412b9432 0x1c2409582990606) (w 0x7d408086d50d9e 0xc0c16a40e981a6 0x50450c80d303ea 0x1b54074873d032e)) (q (w 0x3a60698101033e 0x40600083f3115d 0x232c52186f109e1 0x21ba080c0010202) (w 0x2192095cd2d1726 0x34b409586f11726 0xb9c02f8c888257 0xe407b8cf70256))) (q (q (w 0x7d408080e9020a 0x70c42c412b8002 0x3a407b812b00a6 0x33c0fc80d30202) (w 0x17e02f800c80a7 0x2352067c2cd1271 0x34e00088cb0de2 0x446a86ef11a5)) (q (w 0xcd46f583a881d3 0x7542f08b27066e 0xa643b987b5114e 0x368409987ed0fce) (w 0x1dc06285ff0072 0x16dc2de82650c26 0x362458d86390c7a 0x1b3c36686750bd2)))) (q (q (q (w 0x34b406980010da2 0x33e0298221019e 0x1e41b5410187e6 0xbbc4458603020e) (w 0x354029800101b6 0x252c06782e3016e 0x33c05381010dde 0x1d32053c10101aa)) (q (w 0x1f603e814701ee 0x29c0de811d1116 0xb6402986cd0dde 0x40405b81f101d2) (w 0x2232053c0cf05c6 0x1b340de811d00fa 0x1ddc1ee407d81d2 0x28ec1c082c70102))) (q (q (w 0x3084083814507f2 0x1b44366836b00f2 0x2dc03e80d50002 0x7c4053894d05de) (w 0x33c02982e30202 0x86c6f0405385b2 0xac2029c0cf00a6 0xc2418281c307e6)) (q (w 0x14e02980cf0002 0x277203ec64f0019 0x36740008d4d02c2 0x23ec37989068103) (w 0x2de33c800c814f 0x29c6ff862700a5 0x33e0298d9d05e2 0xc2418281c30561)))))) (q (q (q (q (q (w 0x93c5f740db8002 0x14e0068053019e 0x27fa067c5a51826 0x33c080c0530b76) (w 0x33e006857f0af6 0x40420e861d00dd 0x16ec2bf857b094e 0xccc61e406f80a6)) (q (w 0x1ee41eb8101085a 0x42be80390d9e 0x14c2bd857f049e 0x1b3c3b9830c820f) (w 0x1bc083411d8daa 0x1be12780e9023a 0x1c51b82130611 0x16ec03781d5031e))) (q (q (w 0x42be8da10dd6 0x33c029857b0afe 0x1be01f800d07e6 0xaa2067cad50019) (w 0x255406a40e9885a 0x1a2400641078be2 0x4ae146800c823b 0x32097c1b30019)) (q (w 0x1294006413d9452 0x5165bf800c827f 0x30820adc1c3155d 0x57603781c30b42) (w 0x16d420e81010019 0x1e4026815b02ba 0x14c083806f0386 0x18ec20b811c809b)))) (q (q (q (w 0x41c0e18079009a 0x14c30f806f00a6 0x1bc4485404d87e6 0x19cc006406f91f6) (w 0x9e047802680f3 0x19a080c9ef00a5 0x404696805305e2 0x29c6ff404d809a)) (q (w 0x19e67a800c80a7 0x367406d862700a5 0x86c06d405385e2 0xfa053c0531a5a) (w 0x14c69680a70122 0x2d5c00640918222 0x105c5a180b504b6 0x30846f08bc51782))) (q (q (w 0x29c10987751a7a 0x2440e18c350612 0x14c06a8d2d0002 0x24636a804d0052) (w 0x1c2414282990dc5 0x1cc07b819b0e7a 0x19d42f48265018a 0x75404886cf033e)) (q (w 0xa411f8071047a 0x1bc06986d5009a 0xfcc04889c900a6 0x1360488ddf0122) (w 0x1862029c1fb0ab9 0x13246f382cf0016 0xf643df406f8afa 0x1f543e5897b0f62))))) (q (q (q (q (w 0x1aec4864073820a 0x28d440c8c088123 0x23c02940a7809a 0x29a2029c04d0c62) (w 0x1cec2168819177e 0x1a8c0828b4b040e 0xc82069c04d0292 0x35639a865b098e)) (q (w 0x36e43486a110dd 0x160c00986eb00e9 0x14b422c40d581aa 0xd8448988951236) (w 0x11457f82530096 0x208c0938129161e 0x79c06d80150352 0x17845ee80290006))) (q (q (w 0x26dc4b983a9066e 0x1dc43958a0d0f6e 0x114c0b681050ad6 0x92436b86dd0dd6) (w 0x15ec18f80390082 0x367402682990b06 0x2b412a8013167e 0x129c02080d50c86)) (q (w 0x5e40af40158bd2 0x190c00a8bfa8203 0x1cd200ac04101aa 0xf1a00ac0151b3a) (w 0x67c63040d58996 0x25c2c3410781aa 0x8540c440978006 0x7ba0adc23f156e)))) (q (q (q (w 0x15ec2bf820905c6 0x57e2d28c3482bb 0x1bac00083991685 0x586006815f148e) (w 0x1bac006836f1685 0x37ba0b1c161049e 0x84c05a8bc504b6 0x1bac1848ab70eea)) (q (w 0x15fc2d2857d0af6 0x16ec31a8b7e816b 0xa405a800c82d7 0x16a0b8c0cd0c62) (w 0x68c29382df01a6 0x358c05a887d0052 0x15f407788c5107e 0x342bf80cd02e2))) (q (q (w 0x34e0b5800c816b 0x15f42bd80b5153e 0x2d62bf81630662 0x15ec05a80d301f9) (w 0x58c198857d049e 0x5ac47340b58afe 0x15f446d862d11ca 0x15fc0b183310af6)) (q (w 0x34c00080b481a7 0x87c3df822c816b 0x34e026855d141a 0x41444888cd1649) (w 0x5ae0ac819d029a 0x5c62bd8d631101 0x224c0828c8d02f9 0x5c40b588bf11c6))))))) (q (q (q (q (q (q (w 0xce419d80d30346 0x15fc03f83df07ba 0x13ec3da857d01de 0x15743e187a1141a) (w 0x93c066857b051e 0x3ac0ad40d3809a 0x1c46ac887d0052 0x30cc0be81a310be)) (q (w 0x236c0368105180a 0xfe4069890f118a 0x112407785a50b3a 0x1574506857f02c6) (w 0x5842be8001131e 0x33405a857b051e 0x13a036c04d049e 0x4140be802700e2))) (q (q (w 0x210c41c883702b2 0x1574506806d107e 0xa3c05a8001131e 0x15f42bd857f01de) (w 0x5842d2824f019a 0x532013c15f009a 0x10a4013404f82a6 0x100c5328a3e80db)) (q (w 0x10f400640b5809a 0x3ae325800c81a7 0x320a6c6490019 0x16ec006415b8c9a) (w 0x586026825282bf 0x1a3a0b1c04d0515 0x134348416b809a 0x5e6026868a82e3)))) (q (q (q (w 0x320bdc04d0d19 0x10ec006417f8872 0x616026837a8303 0x320c4c04d0d79) (w 0x134239418f8cba 0x64e0268b368323 0x320cec04d0911 0x1343fb41a7978e)) (q (w 0x6ce026848c835b 0x2d220dacbb50019 0x13440241c1809a 0x71e61e800c838b) (w 0x320e4cc0b0019 0x13440841cb948e 0x74e02684f2839f 0x282a0ebc04d09ed))) (q (q (w 0x13427c41d9809a 0x7b6026851483bb 0x15820f7c04d0ab9 0x157c00641f1809a) (w 0x7ee5ea800c83ef 0x320fec04d0b2d 0x13413642018726 0x81e0268c568407)) (q (w 0x32050c0a10019 0x3114006420d97fe 0x8460268598841f 0x316a0d7c04d035d) (w 0x333c0064215809a 0x86602685a8842f 0x25aa111c36f0019 0x1344b84225809a))))) (q (q (q (q (w 0x8a663b800c844f 0x32115c04d0e21 0x37bc006422d9bb6 0x8ce542800c8463) (w 0x270211ac04d0c65 0x1342e04237809a 0x8ee02684828473 0x2e1a121c04d0d35)) (q (w 0x13440f4245809a 0x93602684208497 0x32129c04d04d1 0x134242425594d2) (w 0x966026899084af 0x1a4a12ec04d0cc5 0x2c006425f809a 0x436086800c8017))) (q (q (w 0x1562132c04d14b5 0xe640064269809a 0x34026847a84d7 0x9ce0268b1c84db) (w 0x49213ccb210019 0x1c740064125809a 0xa2e02684428503 0x2ca0bec04d02f9)) (q (w 0x289c00640b3809a 0x340268b96851b 0xa46190800c851f 0x47a10fc04d043d) (w 0x4c006411f809a 0x5be026816e8027 0xd0203bc0770019 0x1340124293809a)))) (q (q (q (w 0x136026809c804b 0x32037c06f0019 0x54006409d9892 0x360ae800c802b) (w 0x9e2d780270b69 0x149c16f822b058d 0x23920a7c6a5029e 0xa20aec8db0c5a)) (q (w 0x49a115c6e50c5e 0x21a414284bd01b2 0x3664a588cf1272 0x58214bc09911a9) (w 0xa6e25887390f96 0x9b447942a18aea 0x1bac0b38a131192 0x107c58c85b5022a))) (q (q (w 0x6840d18857106e 0x1ff446a819f1186 0x69446542a590ea 0xa9643a82a50553) (w 0x20dc3b4806d0c31 0x6940d188571196 0x21d446182a50342 0xaa61548874854b)) (q (w 0x1be0cf88c300dd 0xaae0d18429106d 0x9b63758df704d9 0x9b43168c19119d) (w 0x379c4628c35117e 0x1bc3fe88d50b66 0x20dc15581151192 0x230c0d088570346)))))) (q (q (q (q (q (w 0x1be43a819f0552 0x21d40d18b85106d 0x4ec05c41158552 0xf0c08a8131026a) (w 0x215c41b806f1682 0xa9415481a10346 0x132c43a819f1186 0x2e6124815a80df)) (q (w 0x2e8a08ac1bb1ae9 0x368412e41318416 0x74417a413580de 0x4aa09dc98f1186) (w 0xe45b4842d177a 0xe44034412b9186 0x1a6461812b15be 0x1dfc0cc897b03b9))) (q (q (w 0x34c5868d1b0282 0x59c03788c315be 0x10b468840d38a7e 0xe42718b69065e) (w 0x230c034810d01a6 0x1a629f88d310ae 0x1a4069c1bd1461 0x3684351819080d3)) (q (w 0xfc127857d11aa 0x4ec0b3806f01a6 0x15ec034410d9192 0xf408a8837021a) (w 0x45441b807f0276 0x287a034c03d118a 0x2a086c8c30396 0x1324034400b8a7e)))) (q (q (q (w 0x4342be800b0286 0x1b4610400b807a 0x4ee0de8bcd0257 0x10b42a681c7119d) (w 0x36845b480270496 0x263c09d885700d2 0x20dc043800b0072 0x1abc35281bd022a)) (q (w 0x22fc069806f1186 0xf4462810d11a6 0x2c5a988d48017 0x6dc1df86ca8017) (w 0x2f32086c24f05da 0x1b431d413b9186 0xa4c20087d08287 0x50c30e88cf0bee))) (q (q (w 0x1e7c0ab86f70276 0x7c410f80c30206 0x43446a86a30322 0xe41d188c5010e) (w 0x284c2648b41007a 0x2244466802702ce 0x20dc069806f1182 0x230c08988c9022a)) (q (w 0x230c684400b8016 0x2c01ecba30a9a 0x168c6e7400b9186 0x30e46181311186) (w 0x30c034803d004d 0x6f408a88c30016 0x9e6858a068017 0x17c04c80b704d5))))) (q (q (q (q (w 0x189c5778271004e 0xf6328817a804f 0x156a034cc6f1895 0x37fc195863b0b56) (w 0x189c36586c708d6 0x8da061c2f113ba 0x21dc46f88e111ba 0x30a069c2710072)) (q (w 0x42040c081004e 0x43640781dd02e2 0x66a089c5e502e1 0x194405c41159616) (w 0x4c605b80748173 0x2142ca89f10331 0x1f445ba87050f52 0x3fc08182fb0f22))) (q (q (w 0xcd450d88d4810b 0xfe404284490a52 0xa2c4bc81610756 0x1bc4608891119a) (w 0x17c01c84e71186 0xcd2042c15f18d6 0x2dc30d81fb00d2 0x512034c15f18d6)) (q (w 0x5e40d385e50662 0x10b412a865100d2 0x1f3c3d8895d03be 0x263c50480850f96) (w 0x2dc0af813111a6 0xf1402f80391186 0x32a042c8bf0b12 0x232c02f8da11186)))) (q (q (q (w 0x340c64b4085810a 0x60411480090197 0x4fc63585eb066a 0x21419b80b702be) (w 0x340c45240859186 0x17a4058898f0486 0xcdc0af813f00d2 0x21402f88c300de)) (q (w 0x35b40d88184810b 0xca207fc93f109e 0x12bc0084103984a 0x350c488413193c2) (w 0x50e4dc88448277 0x5820b3c7591279 0xe3c4ca41798806 0x1ef2024c5850092))) (q (q (w 0xcd20bdc99702b2 0xb1413d8b270302 0x606015831d0b06 0x21220d1cb9b03dd) (w 0x2c244a941a794c6 0xc405b81808363 0x406b811b0066 0xfdc54a80028303)) (q (w 0xac01980070742 0xc408b8acd00a2 0xe5c000811b0066 0x604222833319ae) (w 0x2c9c17b402b81ae 0x17424d87b30946 0x161418e84990926 0x12640bf80488063)))))))) (q (q (q (q (q (q (q (w 0x5fc018831d0056 0x924075402b8056 0x75419b85d70126 0x12607d807a8063) (w 0x104402ec249042d 0x272c5e28883028e 0x44658a230562 0x1abc470829905b2)) (q (w 0x208410d8639148a 0x84c11e81d50b86 0x269c184830b186a 0xe203dc3090436) (w 0x1cf438488a700ee 0x8f403881d50336 0x219407b8ddf047e 0x33414c82af1042))) (q (q (w 0x1ec0cf80011196 0x172c02e40938dc6 0x220c11e8071026e 0x2adc49f8e2311c2) (w 0x20450c870d0426 0x67c00088cb1042 0x176182809300f6 0x35e00080811195)) (q (w 0x1ec18188fb1991 0x92c380411780ba 0x24e40798039020a 0x1cec602411b9196) (w 0x47c23780a70072 0x46c4958a7702de 0x220c42282df028e 0x272c0968139037e)))) (q (q (q (w 0x45c47088210562 0x24e406b893f08a6 0x1ec0cf88cb019a 0x17400080931446) (w 0x1ee328815a80bb 0x232a049c28113c1 0x17411540a78002 0x9d409440d79272)) (q (w 0xfa08bc3ab024e 0x4144b9411b8b0a 0x158c476811b11e2 0x1e843db83130622) (w 0x19bc17e86a103de 0x22a208dc2210456 0x264484811b17ba 0x46e187803f0026))) (q (q (w 0x23c433887970345 0xbf43148013018a 0x19ac454822b134e 0x17a448486a1007e) (w 0x46c48286751b3a 0x31618a830f0622 0x19f411581f90249 0x17c43a183170626)) (q (w 0x23b208dc8d705f6 0x1c431d83e107d6 0x7d45f4823f0c26 0x7b409287a10fca) (w 0xc5c189831103de 0x16344df411f8be2 0x4140ac817b0ade 0x161447c88f511e2))))) (q (q (q (q (w 0x18b44768a2b088e 0xc4c18886eb023e 0xbec2f88743062a 0x31446b82770236) (w 0x2be4015846e818b 0x316062803e8057 0x46e338801311e1 0x2dc208fcbf70055)) (q (w 0x16440b189090a2e 0x2b143ae885b0962 0x1f4c03888d70282 0xc541888647180a) (w 0x160c47a80c511fa 0x1ec43e587b912f6 0x23c408d81051012 0x272c42d41258b0a))) (q (q (w 0x4940d281a910f2 0x4b6158870c824b 0x23f413889cb13de 0xd3446b4137818a) (w 0x1c43dc897b0916 0xc4408286471012 0x62c1344139862a 0x9fc47a851f0292)) (q (w 0x69409c88f10b02 0x23f418a813710f2 0x23b408d82ff018a 0x216a09bc8f9024a) (w 0xc0478563098a 0x49447681371152 0x496189831111f2 0x73c31881951151)))) (q (q (q (w 0x242447888f50d46 0x93c2be857b11da 0xc4408d81250afe 0x31447e83150626) (w 0xf2062c03f05fe 0x63c19a403d8bca 0x31400088c08237 0x4960df8c60818b)) (q (w 0x313209bc00d04b5 0x4dc0508333073a 0x28ac37680130462 0x1440f2815f016e) (w 0x32a003c0070012 0x4003815f016e 0x32e0af8b5e800f 0x347a09bc17316f1))) (q (q (w 0xe3419a41398922 0x5120b7c3190686 0x5340e38ba10d2a 0x1c0af80b70272) (w 0xa5412d41398176 0x2401a80330d2e 0xd440a2800d00fa 0x2e842d680a11a3e)) (q (w 0x4e4003815f016e 0x71c40982168013 0x46408e832f0012 0x57c05b813702de) (w 0x18c05d80070632 0x462003c0cb0402 0xccc10681f7159a 0x1e0af80b7000e)))))) (q (q (q (q (q (w 0x32c00386091899 0x2a5c0e0400782be 0x51c6d088570962 0x22fc4658875055e) (w 0x3340778671131a 0x18446740098002 0x42c188c50c5a 0x13440df8064801b)) (q (w 0x7f410f897b1b42 0x14c452800d03ba 0x22fc43a88c5028e 0x2400080cd01de) (w 0x26079857b0b06 0x78c18481bf013d 0x8f411f821b0736 0xc102813d019e))) (q (q (w 0x42c1857b0562 0x219407b81fc801b 0xd600985868067 0x674470825d1255) (w 0x57c10280e080a7 0x1965ad819680c7 0xa1c453804b0319 0x25ec3b987d30f7e)) (q (w 0x94c49f407d818a 0x232a04fc6a30596 0xe43388a030b22 0x146c28c8ba88143) (w 0xf407540bb818a 0x754020815f04f2 0x19bc14182850492 0x29a01ec70912ba)))) (q (q (q (w 0x27bc4f040cb8ce2 0x2b406581dd01c3 0x2fac4bd858101de 0x211444188e1028e) (w 0x3342bd85831222 0xc140af8b9e8197 0x3ae2bd858313c2 0x15ec2c1800d13c1)) (q (w 0x3ae2bd800301d6 0xbe01780690b85 0x3ac5f58a0d03de 0x21140658147141e) (w 0x244447d88e11106 0x15ec2e285810b06 0x12bc05140cb819a 0x1e6c4bd87cb04c2))) (q (q (w 0x11e40f740eb8f46 0x4c2079c0cd07be 0x241c2bd858300d2 0x392c30d82008233) (w 0x46457580f306f2 0x97c0d680eb0e0e 0x2540a38403141a 0x23a4445884d04c2)) (q (w 0x17142c080ef0b06 0x25606680cb0af6 0xcdc04281e100a1 0x296414c811280a3) (w 0xcdc028877f1aaa 0x25ec33687bf07be 0x25743e5879b0faa 0x1b6425781610f9e))))) (q (q (q (q (w 0x7ac034839e80a3 0x14403f883d010b 0x21d4286888680a3 0x57428688be81d7) (w 0x160c03f80eb09a2 0x3ae316857b0006 0x3ac079c001106d 0x25ec028802500e6)) (q (w 0xc2e281610faa 0x19b406584af0af6 0x3342c080ef012a 0xf344d180f2804b) (w 0x4140794051828e 0x3ac04281fc81d7 0x20f42c080ef0cda 0x20e40a38051019a))) (q (q (w 0x12bc0128d6f0806 0x16040778583012a 0x96065857b0b8a 0x414028c0011189) (w 0x160c2c080ef010b 0xc9c3a48760812b 0x1f2c1eb828b0a56 0x260439e87390f6a)) (q (w 0x10142038095032e 0x139c489857b0b8a 0x52c41f8cb710fa 0x160c0128919095e) (w 0x3142c080ef0196 0x2140e04095819a 0x32dc48c84af012a 0x16040778583004a)))) (q (q (q (w 0x334065857b0b8a 0x25ec3e98050804b 0x6146ce873080a3 0x2f41338656810b) (w 0x3fc40082df0312 0x12a42c58d9d0f1e 0x101444a89130d0a 0x256062883f080e)) (q (w 0x3ae2898d9d1235 0x207443e8085012a 0x236c65b80510faa 0x17142c080ef0b06) (w 0x9405680cb0af6 0x257c29885a680a3 0x7740548160810b 0x3f204ac0cd0f46))) (q (q (w 0x27bc44340a993de 0x25431680a90a62 0x145c14880850e2e 0x1442bd85c50b06) (w 0x3bc0658025015a 0x15c12c40f38b02 0x100c41c860701fe 0x3cc0c283f91ade)) (q (w 0x15ec2e28583103a 0x15e02880250196 0x1f4c07880a5010d 0x51c16184d10492) (w 0x20e44198847017a 0x3146b784031ada 0x55413e8160814b 0x221443b88710332))))))) (q (q (q (q (q (q (w 0x21406f85310a5a 0x3bc2c180a5030a 0x32c2bd85c50b02 0x15c4bd8051004a) (w 0xa4202bc0c5019a 0x17140c280858a2e 0x15c01280cb0af6 0x21a02bc057081e)) (q (w 0x51c26887d30002 0x31f2043c8391062 0x3c445f80a5855a 0x1fc51f87bf09a2) (w 0x21c0288003019a 0x9402b87d512f6 0x1604077857b0b8a 0x29443a40bd8b06))) (q (q (w 0x1fc51f87bf01e2 0x1f544bd8087017a 0xc012805100ae 0x17142c080ef0b06) (w 0x2eb2012c0cd0af6 0x13446d64051819a 0x15e066807f147e 0x142043c0011b41)) (q (w 0x160c028c6b100ae 0x942e2858101de 0x12c40b040578af6 0x19c4070817c814b) (w 0x51c03f80011196 0x2b405280bd91c2 0x2f2065c0ef01f2 0x3bc07c80cb0806)))) (q (q (q (w 0x2f639c87cb015a 0x32e31689ef10d1 0x2f44328403012a 0x25ec056858300fe) (w 0x9402b87390f96 0x15ec2c080ef0b8a 0x24446a180ea812b 0x17142c08583012a)) (q (w 0x1ce43e580250af6 0x294428409580ae 0x1f2c04a88831ade 0x3bc2c180570e72) (w 0x942bd85c50b02 0x92403d822680af 0x446583590546 0x51c08a8967085a))) (q (q (w 0x220c507893d00fe 0x1bac052891111c2 0x3e402b8d3f0b06 0x3bc2bd85c5004a) (w 0x77203dc0cd0b02 0x25ec4c083cd005e 0x220c0218a0f028e 0x3e448888fb11c2)) (q (w 0x76a017c0cd01de 0x446280490046 0x26043e887090f12 0x24640a5852b0e7a) (w 0x101c4898cb70d62 0x100c1268d6f080a 0x160c07c807b005e 0x15c69f85c501de))))) (q (q (q (q (w 0x3342c0857b004a 0x25ec0284023818a 0x171407785830faa 0xbe2c0857b004a) (w 0x8c432817910bd 0x160c02b8d3f005e 0x942bd85c50b02 0x1944556839e8047)) (q (w 0x26041e681d903ba 0xffc0778a39109a 0x1f7c6ce80cd0382 0x145c38b852b0f1e) (w 0xfec4ae87cb02c6 0x1cf439c897b07fe 0x51c07c85010382 0x20bc41c88471062))) (q (q (w 0x8c422883f0286 0x15ec2c185c5004a 0x314066858101de 0x98c1e681dc8047) (w 0x1cf43da897b0ce2 0x21c245402f819a 0x10e2c0885910a2 0x5843ea897b0a01)) (q (w 0x75404d88be8093 0x17a4120800f0266 0x66c213802900e2 0x23646d68b350542) (w 0x1dcc011858101de 0x5843ea897b0086 0xb92007c0cd152e 0x4cc0ea81e10532)))) (q (q (q (w 0x66c01480710482 0x12443d80f90542 0x16040778043001e 0x5843ea877312f6) (w 0x33a007c0cd152e 0x65a011cbd70a16 0xa6066828313f2 0x58c2c882670175)) (q (w 0xd544ae87cb02d6 0x7044c5873d0e72 0x41433887d31346 0xd7c05d4043819a) (w 0x5c40b1859104ce 0x1ce44ae87cb02d6 0x65c0e080290e7a 0x3340cb4049819a))) (q (q (w 0x15e066819a80a3 0xa1203dc0cd0505 0x3340c84095819a 0x2f6066819c8137) (w 0x1fea067c0cd0ff1 0x3340d940df819a 0x3ae06681c081c3 0x75a078c0cd03a5)) (q (w 0x3340ee40f3819a 0x3fe06681ee81fb 0x1c12002c0c50009 0x31429a4115818a) (w 0x47606283268233 0x1e42098c0c50f1d 0x31437d4133818a 0x4e606681fc826f)))))) (q (q (q (q (q (w 0x2dd209ec0c50405 0x3341084143818a 0x52e06281ae828b 0x8520a6c0cd1499) (w 0x33410c415d819a 0x5be066822482d7 0x371a0b9c0c5133d 0x3141604179818a)) (q (w 0x5fe06283ae82fb 0x1cba0c0c0c5048d 0x33411d4185818a 0x31e06280c68313) (w 0x95a0c5c0cd04a5 0x3344c0418d819a 0x6460668264831f 0x11620cac0cd147d))) (q (q (w 0x33405f4197818a 0x666062836c817f 0x132059c0cd0165 0x33401d404d819a) (w 0x33400e403b818a 0x13e066804e803b 0xc205ac0cd0169 0x3340d14031819a)) (q (w 0x676066880a8337 0x69a06cc0cd01b1 0x33408641a3819a 0x3160628116821b) (w 0x14a019c0cd0065 0x3340324053819a 0x1f6066807c80cb 0xf204fc0cd013d)))) (q (q (q (w 0x92403d403d819a 0x3cc05c80e0819b 0x3ce33f8c9e8173 0x2d203bc33f00ed) (w 0x19b401640b58356 0x45e3368182805b 0xf20c1c1a90541 0x139c04f403d816e)) (q (w 0x69e1e783a8813f 0x2354501807301e1 0x58a0d6c7cb1252 0x21bc3bd83d300aa) (w 0x5440a187af024a 0x22c4af87b7136e 0x228c04d80ff0272 0x23540828a03127e))) (q (q (w 0x2a405688eb1252 0x160c48d858109ce 0x49443740558af6 0x1540d581a9109e) (w 0x60a02ac57b127e 0x3034001886f152e 0x246c3118929127e 0x6ae54b81448153)) (q (w 0x160c2c080a900a9 0x6b202ac0010af6 0x4140b087cf007a 0x1d92054c92911aa) (w 0xfe46b6863b037e 0xa6450c88ea835b 0x6b407580a9028e 0x246c4e5888d1a3a))))) (q (q (q (q (w 0x24a446a8105127e 0x25ec50a8240835b 0x5c40b7880f03aa 0x2a41fc863d0bca) (w 0x6b443781a90546 0x24fc2c1891b1252 0x1540d889f712a6 0x446a857b0b02)) (q (w 0x1cf401e802e8153 0x21bc15e82a30306 0x24fc6068003011e 0x246c49480a9020a) (w 0x160402a89530b06 0xbe2bd800111aa 0x1b7a02ac2a30189 0x12c01083550756))) (q (q (w 0xaf43e980a5017a 0x283407887cb0352 0x3fc3db80fb07ae 0x2a612e8932811f) (w 0x2fc1d4801b0075 0x1cac50687b70252 0x19c407b856b0ee2 0x2fc00b81848037)) (q (w 0x65a01dc04b0252 0x5841b080170a36 0x26dc094812702c6 0xa402587710e56) (w 0x3dc0d4882300f6 0x5c0ab80c48307 0x14415e816302c2 0x1cac50689b70252)))) (q (q (q (w 0x94200bc0f70352 0x116c07387230ec6 0x99c0d481270182 0x55c00f80c68183) (w 0x1c9c39c8051057a 0x16e404a82670182 0x60c00b880d0ee2 0x5e25e81a901ee)) (q (w 0x3d200fc19f06d5 0x5aa046c08d16c6 0x3dc01440c187f6 0xac4041416b8546) (w 0x8bc60640838002 0x65e04c87348307 0x2060008081119d 0x6a62578bf11295))) (q (q (w 0x2f4c2b284cf17e1 0x38d444341ad8002 0x248c082892f0312 0x6be00088cf00be) (w 0x1b244a5865103b1 0x4c417987df045a 0x113428b8e250a36 0x1f2c1aa83d702c6)) (q (w 0x3ac4d1895d0f6a 0x30140ac873d0e72 0x62444381af11ca 0x4140d681cd1282) (w 0x4467805f1246 0x129c0d441af925e 0x6a602f8923035e 0x5820cbc197130d))))))))) (q (q (q (q (q (q (q (q (w 0x5e40cc83a906aa 0x272c44341998a5a 0x2044a641af8a62 0x24520d7c1af0103) (w 0x49442480b5088e 0x1e6257894b00f2 0x2d442481bf1a79 0x248c0828583122a)) (q (w 0x6a400088cf00be 0x1efc038803f035e 0x7340b187d512f6 0x248c00088cf035e) (w 0xc040ed40b580be 0x10dc19180b5181a 0x4dc00287950f56 0xea402580210192))) (q (q (w 0x1ec43df87d307ae 0x58c3ea87cb12f6 0x4140d681cd113a 0x4467805f1246) (w 0x1e40d781a909ce 0x248c08281a9035e 0x1600088cf00be 0x19a03cc08b0285)) (q (w 0x1f543288773019a 0x2f72033c163022e 0x1cc0a240b591fe 0x5459a83f9014a) (w 0x248c43488cf039a 0x142c4872117a6 0x160c48a85810002 0xf440a640cd807e)))) (q (q (q (w 0x41603980a5079a 0x2122047c08f0389 0x221c03f82f31166 0xa2412488231576) (w 0xa8c082808f0082 0x2d447280cd1296 0x248c5e98721122a 0x227401f85810b06)) (q (w 0x233c0e685891282 0x2d600288690002 0xbe2035c06b032d 0x1643ea88e512f6) (w 0x24bc0e685fb0b22 0x233c0028869016a 0x56402140cd8002 0x3341518237002e))) (q (q (w 0x24bc0e68941113a 0x144348923016a 0x10e02f8001119e 0x1c8425e80771295) (w 0x1443485890086 0x10e00088cf04ee 0x275c71283b90369 0x58428b83f90716)) (q (w 0x15c39c87cb02c6 0x129c13d807101ee 0x23fc0158349023e 0x21a400088cf039a) (w 0x68a015c013000a 0x16445c187d512f6 0x160c49785fb0bd2 0x248c39080fb17ae))))) (q (q (q (q (w 0x233c0e685890056 0x303400288690002 0x2f5a015c6850086 0x1dcc03d40b5802a) (w 0x2f4c39081aa819b 0x1400081cd0b12 0x10c606802b00b6 0x122015c0b500ee)) (q (w 0x227407b801702b2 0xa8c2b281cd1282 0x252c25e8001119e 0x1de00288690056) (w 0xd7c1d586b50231 0x16e40b8816308ae 0x104032895d0f96 0x9240c0873d0e72))) (q (q (w 0x3ac014869900a2 0xa607b84bd0546 0x203c4bd80830345 0x10c60681cd0b72) (w 0x233c07b802b1296 0x19600288690002 0x364393822f01e1 0x5fc39180e7024e)) (q (w 0x7342c4889d0112 0xa8c2b28043181a 0x3dc015894b097a 0x144348001119e) (w 0x64062408382a2 0x4a404a80a302c6 0x1ce439487090f96 0x2d625e82a30e7a)))) (q (q (q (w 0x19432a86530105 0xacc443894d0512 0xa40aa80b500ae 0x15940218c0d00ee) (w 0x22744a0802b1296 0x21a400088cf01ee 0x1992032c1cd000a 0x206c2a4854101a2)) (q (w 0x24542c1806505e6 0x55405a80450346 0x250444e80290282 0x252c0218c0d039a) (w 0x24bc443802b0aca 0x446780f700ee 0x612014c00510d2 0x2243958a0d017e))) (q (q (w 0x1ec41187710096 0x23940b4824902d6 0x73444e80f70052 0xa8c2b28043181a) (w 0x252c25e8001119e 0x221c00288690056 0x248a014c077125e 0x446780fb00be)) (q (w 0x1d12022c00510d2 0x38c1b183ab023a 0x144c19e817101ca 0x49c09480a302c6) (w 0x279439589b7100e 0x104124807b0ee2 0x20202fc4bd0546 0xb2032c0290a62)))))) (q (q (q (q (q (w 0x3cc2f08923066e 0x2540b881d50bca 0x2dc3b987b112ba 0x16c3ea87cb0f9e) (w 0x303403280bd02c6 0x17c25e82a30086 0x252c2b28029008a 0x233c00288690056)) (q (w 0xa64a081cd0002 0x3ba021c1530271 0x36743bd40458026 0x1960098d3f10ca) (w 0x6740a083f91c29 0x215c6d086710272 0x218405987570002 0x219443186af0596))) (q (q (w 0x5ca03bc01300ca 0xe9440c813d0be6 0x30143eb8b8d0e76 0x12b425488671b42) (w 0x20642b851d10c2 0x20e31689ef0e41 0x219469c80010101 0x19435782cb10c6)) (q (w 0x1c82040c0770026 0x21745ee822b0466 0x2043ab80011a7e 0x1de43280770026) (w 0x4c69f810710c9 0x354432407780ee 0x5e406081328103 0x4e404d808b0286)))) (q (q (q (w 0x442b8da10ce2 0x214c43380ad10b2 0x218443284ad0952 0x2042c1885f00ca) (w 0x1960098d3f00ee 0x3034121809d0029 0x160c42f885d17ba 0x215c3388da10102)) (q (w 0x1dc03288610002 0x217c04180131a7e 0x4c69f80770b06 0x19425880ee80cb) (w 0x19c413940778026 0x19447080011196 0x4c03b892b123e 0x5f414f80aa8103))) (q (q (w 0x2b141248c0d01c2 0x10c0a08071162a 0x24dc44d80330f7e 0x19c407f8a0d01f6) (w 0x1a8c021c013123e 0x44658d9d127e 0x19469f892b0102 0x34f2040c01300ee)) (q (w 0x303444188450372 0x90c0a3807100fe 0x3e433880330136 0x23840568013123e) (w 0x160c4888d3f014e 0x4c03b80650102 0x1c45628c0c8067 0x4e404d82430282))))) (q (q (q (q (w 0x8240118d2e80ff 0x19c403f80150047 0x160c48880011196 0x1dc48f806501f2) (w 0x4c69f80810066 0x20c09d4033811a 0x19601980131a7e 0x29d2031c06300b9)) (q (w 0x1dc00080630466 0x1940098d3f0066 0x12cc07c80a88067 0x218c043825c80c7) (w 0x4c54980ef00c6 0x40a031c0330af6 0x2b5c0bd40658676 0x2a4c0318475000e))) (q (q (w 0x1a8c2bf89190026 0x15ec499824f12a6 0x1fbc60640778066 0x263407f8243141a) (w 0x1a8c03b80010aa2 0x24cc4a9891901f2 0x15ec00980450966 0x1de019857f049e)) (q (w 0x1dc03fc5a30065 0x2065dd882e80ef 0x36845a5819510a2 0x3fc50680010aa2) (w 0x2184436866d00c6 0x15ec16588630026 0x15fc03b885f049e 0x18e01985a30066)))) (q (q (q (w 0x242008c0070021 0x2cd40084077800e 0x1dc03684b30107 0x1de009857b0afe) (w 0x217c316800710d1 0xcc2bf857b00ee 0x10b4032819a80ef 0x1edc3e1815b009e)) (q (w 0x3fc3348249141a 0x15444c6854d01c2 0x1a8c0d080011116 0x254c4a289191142) (w 0x93c2bd86eb1266 0x67c2da85170afe 0x484253803300da 0x2f2c25584b30246))) (q (q (w 0x1fc009807700c6 0x305c2118850809f 0x67c2da8007157e 0x218c42e84a700da) (w 0x1f0c2bf885f10de 0x18c5e5866d01fe 0x15ec02782cb0026 0x21b403b8033049e)) (q (w 0xce01985a3009e 0x3032027c3011819 0x5a031c7d505a6 0x2462032c8a3128e) (w 0x4fa03bc8d3020a 0x1cf419b895d0226 0x3e40ac8997031e 0x26340c5893280ff))))))) (q (q (q (q (q (q (w 0x21e00980010072 0xa8c4648135117d 0x632044c039131a 0x5141fc80890776) (w 0x401c898d0066 0x1ee2044c0870026 0x98c15f808b819a 0x64439e83370fa6)) (q (w 0x3ec375815f007a 0x8d403d40918546 0x28e40788070ee6 0xcc0c5809111bd) (w 0x2a60af815c814f 0x21c04480a70215 0x4c0008039131a 0x21c4c38088810f))) (q (q (w 0x2260af81f2810f 0x238c0698177002d 0x154a00bc8bf1126 0x58c03387cb085a) (w 0xbcc65486ca80cf 0x1f2c0b1851702ce 0x265c0c487391116 0x3032053c9330be2)) (q (w 0x2ae318815f1a06 0x234c47480fb014d 0x52a053c0130072 0x10bc28d813103fe) (w 0xd541eb81630b22 0x3ac4ae87b50f96 0x56439e873901be 0x233446488bf132e)))) (q (q (q (w 0x22fa05ac2a3054e 0x2de05a88c900fe 0x1cf4024895d0471 0x5c024c99702b2) (w 0xe405b80b5002f 0x58c00c8054817f 0x1dcc3e58129012a 0x1ee43d881550e5a)) (q (w 0x6613189a3040e 0xcdc02ac6eb0151 0x24b446f8019012b 0x2d405b80bf1132) (w 0x4c01c80331b42 0x9bc1b080ba8153 0x58c2c88239044e 0x1f2c40381270252))) (q (q (w 0x64c3dc87b10e5a 0x2de04a80fb04c6 0x263401980a9014d 0x29e00980010072) (w 0x58c31d862702cd 0x1ce407587cb07f2 0x24cc474899702b2 0xfe41dd81708153)) (q (w 0x56439e80eb12ba 0x2ee46488bf132e 0x4c01c80b5002e 0x9041f58a60802f) (w 0xcdc0ae80470b96 0x237c49780190456 0x2ec00b8899125a 0xd46d080a9016a))))) (q (q (q (q (w 0xe44c680330dd6 0x29c04380130002 0x33c04c8952802f 0xa8c05b40199266) (w 0xe4067829701f6 0x22c13140878026 0x15410b83370492 0xa8c07d86eb02be)) (q (w 0x21c46480990117 0xe44c680170032 0x6600980330002 0x401c898d0315) (w 0x1ac04740878026 0x21c44c892d1192 0xe44c680330032 0x5a00cc0130002))) (q (q (w 0x164115406b813a 0x252a053c8cf010f 0x2640324087810e 0xa8c033851d0a3e) (w 0x1ac05380fb010e 0x401c898d0066 0x6400b82b30026 0x2634019808a80cb)) (q (w 0x446489330072 0x592035c0130132 0x29dc1718bdb115a 0x2a7c49780670456) (w 0xa8c07d809900d6 0x19447b89331192 0x263401980170032 0x5e00980010072)))) (q (q (q (w 0x1bac07f80e90171 0x179c04a802c8033 0x24ac1f186ab0d46 0x2382016c0fb0546) (w 0x4c01c892b00fe 0x6406b88cb0546 0x232c15180fb005a 0x35a032c0130072)) (q (w 0xb400c8065013a 0x24f446582a301f6 0xe44c68033002e 0x1a200bc0130002) (w 0x5e2016c6eb04d6 0x2f404d813900f2 0x2334448802f0162 0x160c4628245117e))) (q (q (w 0x368401680130072 0x4c01c898d002e 0x69a016c0330002 0x51407f809b0f6e) (w 0x2314016877f00cb 0x160c01c898d0066 0x400980171b42 0x1a94034802e805b)) (q (w 0x23a44508945011e 0x1542f382d680d7 0xa8c00c82a30122 0x1cb401d40798d5e) (w 0x268c0a680dd0f72 0xcdc39e87cf04c6 0x1a941518055007a 0x1e401786a51126)))))) (q (q (q (q (q (w 0xcc03582a30032 0x36842738039131a 0x1bac1358013002e 0x23a01dc02d0002) (w 0x1ae4a288a11c96 0x92435488930035 0x104392805f0052 0xec03582a30032)) (q (w 0xe44c68033005a 0x4c00b8da109ce 0xa604e801b8002 0x194014809902d9) (w 0xe44c68033118a 0x4c00b8da10b06 0x1182016c01b0002 0x2514450808f0132))) (q (q (w 0x40201dc039131a 0x49c1e9833d08b6 0x279439587b7100e 0x121c03d804b0ee2) (w 0x19c020824902d6 0xcc01d82a30032 0x36842738039131a 0xacc0008013002e)) (q (w 0x6e014802d0036 0x160c45b80ab1189 0x9c09687308053 0x1dc151810500ce) (w 0x368400d80290b06 0x401c898d002e 0xc200dc0330026 0x15412a8279085a)))) (q (q (q (w 0x5c432885e50dd6 0x6447080a3067a 0x13a013c93d0546 0xa8c01e40298fde) (w 0x24440148026805b 0x64016873d0b06 0x170a013c93d0546 0x1c46068027102a)) (q (w 0xb439e87bf0602 0xa8c2c189110032 0x2ac0494027927a 0x6c4658911004e) (w 0xcc00b85831b42 0x4c0008039131a 0x15ec0034017811a 0x745b5401b802e))) (q (q (w 0x263407f8a0d0796 0x24cc48c80f90002 0x93c39a857f0022 0x5c00d80450af6) (w 0x232407681388023 0x15a005c8b70016 0x7544bd824100e2 0x11c2f2816f021a)) (q (w 0xa8c00c805b181a 0x93c39a857f0016 0x114008866d0af6 0x46d080330036) (w 0x400f80170026 0x146c276814a8017 0xfe41eb8163085e 0x25743da87cb06aa))))) (q (q (q (q (w 0x1cf439c818f01d6 0x1abc336899702b2 0x1a41e280888023 0x4200bc00b10ba) (w 0x217c2c188631b42 0x21b44308033002e 0x216412788650002 0x4600580130132)) (q (w 0x440cf8c3f01e9 0x1c2c34011849e 0x20ba00bc3c50026 0x100c428836b0372) (w 0x194039816101ba 0x442b886d0cda 0x214420180808037 0x1ce43e580dd02c2))) (q (q (w 0x21b400d81090052 0x234437800110ae 0x5c2bd88651b42 0x400988610066) (w 0x60a00bc00b0022 0x50442c807d158a 0x265c1d480710042 0x25ec3d8805700a2)) (q (w 0x164406787d50f96 0x8dc42884cb0037 0x160c43288631b42 0x21bc00b885f0afe) (w 0xcc00088570022 0x2c430886d0cda 0x19443240118026 0x218c2c1857b10be)))) (q (q (q (w 0x2bc0de804c802f 0x32d442880c709d6 0x5240ab8021053a 0x71400c88590f6e) (w 0x97407f81390136 0x21b433680330d4e 0x215c008886910c2 0x4c0008da10016)) (q (w 0x36c04c8a868033 0x368400c8016803b 0x2184436866d0066 0x2c008801d0002) (w 0xa6402440178026 0x2641798859060a 0x21446d0886d0cda 0xcc2bf8865046e))) (q (q (w 0x111c431801310c2 0x5c316885f0dd6 0x442b801110d2 0x2b0c42c40198016) (w 0x21bc2c880590faa 0x218c4328da10032 0x8ac42f84470afe 0x4c37580170c5a)) (q (w 0x2c00888690066 0x67c088400b8002 0x4540cc400b8016 0x13ac44c892d1256) (w 0x12c4db805306ea 0x8409c83d70192 0x26c07f87b70752 0x460568053010a)))))))) (q (q (q (q (q (w 0x5e49580431195 0x663b5838d0235 0x2f4338818910e9 0x15a00ec03914ee) (w 0x22fc5ee897b1602 0x28405988c30faa 0x401c86711406 0x2d8c00e401f8026)) (q (w 0xe40c586d7003e 0x83a00ec0130002 0x540af812f0032 0x23dc4648cbb011e) (w 0x367400e8899125a 0x401c8da10b0e 0x6600980330016 0x19c404f80170021))) (q (q (w 0x367400c892b1196 0x368401c800b0066 0x2a008c0010026 0x18c28940179b3a) (w 0xcc007887517ba 0x230c00980390016 0x3e2c18001118a 0x66201829b0329)) (q (w 0x6441b8b63001d 0x368401c8671118a 0xbc2c180010026 0x5c00580330356) (w 0x2c5c02e400f8022 0x26c1218071181a 0x3c46589110ce2 0x40098da10072)))) (q (q (q (w 0x2b2007c0110b06 0x3c00ac0150046 0x2c146800b0022 0x61c0ba81e6801f) (w 0x2bdc0e4846508d2 0x2a6c5bb821d0bc2 0x1dd431c83e707d6 0x2c2f48b351af2)) (q (w 0x4600086eb04d6 0x8ac119802b1271 0x4400580010c46 0x460098587001e) (w 0x1f5457b897b006d 0x16c45b80a5181a 0x1d41fc815f13c2 0xe437585e9166a))) (q (q (w 0x2c00885830026 0x20a008c00f0002 0x442bd806d0afe 0x3e0058685001e) (w 0x3c0cf89c90015 0x460cf89c8801f 0x21ba00ac0150015 0xcc6d080170036)) (q (w 0x442b867110ca 0x3c431801310c2 0x192008c00b0022 0x19c401980150196) (w 0x160c42f886110ae 0x35400080131b42 0x3c43280110016 0x21440de89c88023))))) (q (q (q (q (w 0x3fc43487c3182e 0x215c3388083000e 0x21bc165885f0002 0x1b4127857f10c6) (w 0x3c43080110af6 0x1e009800b0d0a 0x272c2e2400b9396 0x70c095400f800e)) (q (w 0x34c4744011800e 0xfac57b4015917e 0x8da00bcb350bd2 0x235444689531612) (w 0xb7c124828e8033 0x301444586b70e76 0x643758a09095e 0x21d200dc01301de))) (q (q (w 0x1eec40c87d3029e 0x1f2c3e6897b0e1e 0x6400d85910faa 0x37200cc01301de) (w 0x24cc49a87d312d2 0x1400c88c91102 0x400980ef000e 0x18400a805d03d2)) (q (w 0xc00989cb0186 0x34f200ac001000e 0x4c0cf800f012e 0x5600a80070006) (w 0xc00a80170069 0xabc1114015800e 0x1c3758a1917ba 0x5400bc0130132)))) (q (q (q (w 0x1efa00ac0070006 0x8f400481d51512 0x34f4109828900e2 0xc2c14c800d13ba) (w 0xc01281bf0612 0x4c01c8015000e 0x43c00340098002 0x2c00b80088033)) (q (w 0x1c3a080070006 0x1dcc31680fc8013 0x19c40d288a710fa 0x8f402e800503aa) (w 0x2774109800d0512 0xc24005830b0532 0x3c03781250032 0x401c8009033e))) (w 0x4c00180150b06 0x1f8011000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h57 h86 h95 h96 h115 h120 h125
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have good : Claims4 f s2095307 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u86 Z1051 86),Z2018,Z2724⟩,⟨⟨Z310,Z3951,Z310,Z310⟩,Z1363,Z2185,(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨(R u15 Z529 15),(R Z4097 u57 57),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u63 (R u15 Z1573 15) 63),Z2306,Z3324⟩,⟨Z701,Z1866,(R u127 Z2420 127),Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R u120 Z2053 120),Z2787⟩,⟨⟨(R Z352 u79 79),Z4013,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1403,Z2220,(R u63 Z3126 63)⟩,⟨⟨Z572,Z4116,Z572,Z572⟩,(R u34 Z1719 34),Z2335,Z3399⟩,⟨(R u15 Z778 15),Z1903,Z2466,Z3686⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3907,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2106,Z2946⟩,⟨⟨(R u1 Z414 1),Z4036,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1468,Z2252,Z3220⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,Z1777,Z2361,Z3465⟩,⟨Z821,(R u98 Z1948 98),(R u34 (R u18 Z2557 18) 34),Z3738⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3929,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3003⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,(R (R Z1526 u22 22) u32 32),Z2271,(R u63 Z3243 63)⟩,⟨Z650,(R u34 Z1812 34),Z2380,Z3547⟩,⟨(R u115 Z961 115),Z1984,(R (R u115 Z2645 115) u119 119),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 Z1058 86),(R Z2032 u56 56),Z2736⟩,⟨⟨(R u15 Z317 15),(R Z3958 u57 57),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1369,Z2193,Z3087⟩,⟨⟨Z542,Z4101,Z542,Z542⟩,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z2315,Z3333⟩,⟨Z723,Z1875,Z2435,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,(R u120 Z2057 120),(R u120 (R u86 Z2795 86) 120)⟩,⟨⟨Z375,Z4020,Z375,Z375⟩,(R u96 Z1426 96),Z2224,(R u63 Z3139 63)⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,(R u98 Z1730 98),Z2341,Z3434⟩,⟨(R u15 Z784 15),(R u34 Z1911 34),Z2474,Z3697⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3913,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1235,Z2117,(R Z2959 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4040,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1473,Z2256,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u15 Z622 15),(R Z4159 u57 57),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u115 Z1789 115),Z2365,Z3491⟩,⟨(R u18 (R u1 Z833 1) 18),Z1961,(R u115 Z2623 115),Z3756⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z3935,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,(R u18 Z1299 18),(R u98 Z2158 98),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,(R u86 Z1534 86),Z2282,(R u63 Z3247 63)⟩,⟨Z654,(R u98 Z1828 98),(R u63 Z2388 63),Z3561⟩,⟨(R u18 Z971 18),Z1991,(R u120 (R u115 Z2678 115) 120),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1065,Z2041,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z323,Z3983,Z323,Z323⟩,(R Z1390 u95 95),Z2198,Z3096⟩,⟨⟨Z554,Z4105,Z554,Z554⟩,(R u34 (R u1 Z1663 1) 34),(R Z2326 u125 125),Z3341⟩,⟨(R u15 Z739 15),Z1886,Z2456,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1150,Z2068,(R u63 Z2826 63)⟩,⟨⟨Z388,Z4024,Z388,Z388⟩,(R (R Z1444 u84 84) u90 90),Z2230,Z3183⟩,⟨⟨Z601,(R Z4130 u57 57),Z601,Z601⟩,(R u98 Z1736 98),Z2345,Z3449⟩,⟨Z792,(R u34 Z1922 34),(R Z2485 u128 128),Z3716⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3918,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1260 u57 57),(R u34 Z2126 34),Z2965⟩,⟨⟨(R u65 Z441 65),(R Z4047 u57 57),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1495 u95 95) u125 125),Z2261,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z630 15),(R Z4166 u57 57),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1794,Z2370,Z3500⟩,⟨(R u18 Z891 18),Z1968,(R u115 Z2630 115),Z3762⟩⟩,⟨⟨⟨Z300,Z3941,Z300,Z300⟩,Z1341,Z2170,(R u63 Z3037 63)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R u96 (R u86 Z1541 86) 96),Z2295,(R u63 Z3267 63)⟩,⟨(R Z667 u79 79),(R u98 Z1839 98),(R u63 Z2396 63),Z3578⟩,⟨(R u18 Z985 18),(R Z2005 u119 119),Z2700,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u86 (R u82 Z1119 82) 86),Z2046,(R (R Z2779 u22 22) u56 56)⟩,⟨⟨Z342,Z3997,Z342,Z342⟩,Z1394,Z2211,(R Z3118 u128 128)⟩,⟨⟨(R Z563 u79 79),Z4112,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u98 (R u65 Z1689 65) 98),Z2330,Z3375⟩,⟨(R u15 Z748 15),Z1894,Z2460,Z3661⟩⟩,⟨⟨⟨Z158,Z3902,Z158,Z158⟩,Z1155,Z2093,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R Z405 u88 88),(R Z4031 u57 57),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1455,Z2240,Z3198⟩,⟨⟨Z610,Z4136,Z610,Z610⟩,Z1751,Z2356,Z3460⟩,⟨(R u96 Z817 96),(R u98 Z1937 98),(R (R Z2512 u51 51) u57 57),Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3924,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1280,(R u34 Z2135 34),(R Z2990 u57 57)⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1500,Z2267,(R u63 Z3238 63)⟩,⟨(R u15 Z634 15),(R u34 Z1802 34),Z2376,Z3539⟩,⟨Z934,Z1977,(R u115 Z2640 115),Z3773⟩⟩,⟨⟨⟨Z306,Z3947,Z306,Z306⟩,Z1356,Z2178,(R u127 (R u115 Z3055 115) 127)⟩,⟨⟨(R u15 Z519 15),Z4085,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u63 Z1568 63),Z2300,Z3318⟩,⟨Z678,Z1852,(R u63 (R u15 Z2402 15) 63),Z3593⟩,⟨Z1038,Z2011,Z2716,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u86 Z1052 86),Z2020,Z2726⟩,⟨⟨(R u15 Z314 15),Z3952,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1364,Z2186,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z530 15),(R Z4098 u57 57),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u96 Z1644 96),Z2307,Z3325⟩,⟨Z713,Z1867,(R u127 Z2422 127),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1130,(R u120 Z2054 120),(R u86 Z2788 86)⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,Z1404,Z2221,(R u63 Z3127 63)⟩,⟨⟨Z584,Z4119,Z584,Z584⟩,(R u34 Z1720 34),Z2336,Z3412⟩,⟨(R u15 Z779 15),Z1905,Z2468,Z3688⟩⟩,⟨⟨⟨Z194,Z3908,Z194,Z194⟩,(R (R Z1181 u95 95) u119 119),Z2109,Z2947⟩,⟨⟨(R u1 Z417 1),Z4037,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1469,Z2253,Z3222⟩,⟨⟨(R u15 Z619 15),(R Z4147 u57 57),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u115 Z1778 115),Z2362,Z3467⟩,⟨(R u96 Z822 96),(R u98 Z1949 98),(R u34 (R u18 Z2560 18) 34),Z3739⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3930,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1293 18),(R u98 Z2152 98),(R (R Z3013 u90 90) u114 114)⟩,⟨⟨Z471,Z4057,Z471,Z471⟩,(R u96 (R u86 Z1528 86) 96),Z2273,(R u63 Z3244 63)⟩,⟨Z651,(R u34 Z1815 34),Z2381,Z3553⟩,⟨(R u115 Z962 115),Z1986,(R (R u115 Z2646 115) u119 119),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u86 Z1059 86),(R Z2037 u56 56),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u15 Z318 15),Z3959,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1370,Z2195,Z3092⟩,⟨⟨Z546,Z4102,Z546,Z546⟩,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z2317,Z3335⟩,⟨(R u15 Z726 15),Z1880,Z2446,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1142,Z2059,(R u86 Z2799 86)⟩,⟨⟨Z377,Z4021,Z377,Z377⟩,(R u96 Z1427 96),Z2227,(R u63 Z3140 63)⟩,⟨⟨Z591,Z4124,Z591,Z591⟩,(R u98 Z1731 98),Z2342,Z3437⟩,⟨(R u15 Z786 15),(R u34 Z1916 34),Z2476,Z3703⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3915 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,(R u34 Z2119 34),(R Z2960 u125 125)⟩,⟨⟨(R u1 Z426 1),Z4041,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1479,Z2257,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z624,Z4160,Z624,Z624⟩,Z1790,Z2367,Z3493⟩,⟨(R u18 (R u1 Z836 1) 18),Z1962,(R u115 Z2624 115),Z3758⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u22 22),(R Z3937 u57 57),(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3018⟩,⟨⟨Z498,Z4064,Z498,Z498⟩,(R u86 Z1535 86),Z2283,(R u127 Z3258 127)⟩,⟨Z663,(R u98 Z1836 98),(R u63 Z2390 63),Z3572⟩,⟨(R u18 Z973 18),Z1993,(R u120 (R u115 Z2679 115) 120),Z3808⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3868,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u86 (R u82 Z1107 82) 86),Z2042,Z2753⟩,⟨⟨Z329,Z3985,Z329,Z329⟩,Z1391,Z2200,Z3097⟩,⟨⟨Z558,Z4106,Z558,Z558⟩,(R u34 (R u1 Z1666 1) 34),(R Z2327 u125 125),Z3363⟩,⟨(R u15 Z742 15),Z1888,Z2457,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3898,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1151,Z2077,(R (R Z2829 u51 51) u56 56)⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,Z1447,Z2233,Z3194⟩,⟨⟨Z603,Z4131,Z603,Z603⟩,(R u98 Z1739 98),Z2349,Z3452⟩,⟨Z814,(R u34 Z1924 34),(R Z2486 u128 128),Z3718⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3920,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1273,(R u34 Z2131 34),Z2977⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1496 u95 95) u125 125),Z2262,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z631 15),Z4167,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1799,Z2371,Z3505⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z1970,(R u115 Z2634 115),Z3763⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3943,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1343,Z2172,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z513 15),Z4082,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u96 Z1542 96),Z2297,(R u63 Z3270 63)⟩,⟨(R Z668 u79 79),(R u98 Z1840 98),(R u63 (R u15 Z2398 15) 63),Z3579⟩,⟨(R u18 Z986 18),(R Z2008 u119 119),Z2703,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u86 (R u82 Z1120 82) 86),(R u120 Z2047 120),(R u120 Z2781 120)⟩,⟨⟨Z345,Z3999,Z345,Z345⟩,Z1397,Z2212,(R Z3119 u128 128)⟩,⟨⟨(R Z564 u79 79),Z4113,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u98 (R u65 Z1692 65) 98),Z2331,Z3380⟩,⟨(R u15 Z749 15),Z1898,Z2462,Z3680⟩⟩,⟨⟨⟨Z159,Z3904,Z159,Z159⟩,Z1167,Z2096,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,Z1456,Z2241,Z3199⟩,⟨⟨Z611,(R Z4138 u57 57),Z611,Z611⟩,Z1764,Z2357,Z3462⟩,⟨Z818,(R u98 Z1938 98),(R u115 Z2525 115),Z3733⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3926,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1282 u81 81) u90 90),(R u34 Z2137 34),Z2992⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1506,Z2268,(R u63 Z3239 63)⟩,⟨Z637,(R u34 Z1803 34),Z2377,Z3540⟩,⟨(R Z940 u51 51),Z1979,(R (R u115 Z2641 115) u119 119),Z3774⟩⟩,⟨⟨⟨Z307,Z3948,Z307,Z307⟩,Z1357,Z2179,(R u127 Z3056 127)⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,(R u63 (R u15 Z1569 15) 63),Z2302,Z3319⟩,⟨Z693,Z1854,(R u127 Z2411 127),Z3594⟩,⟨Z1039,Z2013,Z2720,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3854,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 Z1053 86),Z2026,Z2732⟩,⟨⟨(R u15 Z315 15),Z3953,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1366,Z2190,Z3071⟩,⟨⟨(R u15 Z531 15),Z4099,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z2309,Z3327⟩,⟨Z720,Z1868,(R u127 Z2425 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1133,Z2055,(R u120 Z2793 120)⟩,⟨⟨Z366,Z4017,Z366,Z366⟩,Z1410,Z2222,(R u63 Z3128 63)⟩,⟨⟨Z587,(R Z4121 u57 57),Z587,Z587⟩,(R u34 Z1723 34),Z2338,Z3418⟩,⟨(R u15 Z781 15),(R u34 Z1906 34),Z2470,Z3691⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3909,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1188,Z2112,Z2948⟩,⟨⟨(R u1 Z421 1),Z4038,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1470,Z2254,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z620 15),Z4149,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u115 Z1780 115),Z2363,Z3488⟩,⟨(R u96 Z823 96),Z1958,(R u34 (R u18 Z2561 18) 34),Z3741⟩⟩,⟨⟨⟨Z249,Z3931,Z249,Z249⟩,(R u18 Z1296 18),(R u98 Z2154 98),(R (R Z3015 u90 90) u114 114)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,(R u96 Z1529 96),Z2275,(R u63 Z3245 63)⟩,⟨Z652,(R u98 Z1826 98),Z2382,Z3559⟩,⟨(R u115 Z963 115),Z1988,Z2647,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,Z2039,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z319,Z3960,Z319,Z319⟩,Z1375,Z2196,Z3093⟩,⟨⟨Z547,Z4103,Z547,Z547⟩,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z2323 u125 125),Z3337⟩,⟨(R u15 Z729 15),Z1881,Z2448,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3891,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1145,Z2064,(R u63 Z2820 63)⟩,⟨⟨Z384,Z4022,Z384,Z384⟩,Z1430,Z2228,(R Z3149 u57 57)⟩,⟨⟨Z597,Z4125,Z597,Z597⟩,(R u98 Z1732 98),Z2343,Z3439⟩,⟨Z788,(R u34 Z1917 34),(R Z2482 u128 128),Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3916,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,(R u34 Z2122 34),(R Z2961 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1481,Z2258,(R u63 Z3232 63)⟩,⟨⟨Z626,Z4161,Z626,Z626⟩,(R u115 Z1791 115),Z2368,Z3495⟩,⟨(R u18 (R u1 Z838 1) 18),Z1964,(R u115 Z2628 115),Z3759⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3938,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u18 Z1306 18),(R u98 Z2163 98),(R u63 Z3024 63)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4079,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1536,Z2286,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z664,(R u98 Z1837 98),(R u63 (R u15 Z2392 15) 63),Z3574⟩,⟨(R u18 Z981 18),Z1999,(R u115 Z2681 115),Z3809⟩⟩⟩,⟨⟨⟨⟨Z88,Z3871,Z88,Z88⟩,(R u86 (R u82 Z1108 82) 86),(R u120 Z2043 120),Z2761⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,(R Z1392 u95 95),Z2207,Z3111⟩,⟨⟨(R Z559 u79 79),Z4109,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u34 (R u1 Z1668 1) 34),(R Z2328 u125 125),Z3366⟩,⟨(R u15 Z746 15),Z1892,Z2458,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1153,(R Z2088 u57 57),(R u120 Z2897 120)⟩,⟨⟨(R Z402 u88 88),Z4026,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1452,Z2235,Z3196⟩,⟨⟨Z607,Z4132,Z607,Z607⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2354,Z3456⟩,⟨(R u96 Z815 96),(R u98 Z1932 98),(R Z2487 u128 128),Z3719⟩⟩,⟨⟨⟨Z218,Z3922,Z218,Z218⟩,Z1274,(R u34 Z2132 34),Z2978⟩,⟨⟨(R u65 Z446 65),Z4049,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1497 u95 95) u125 125),Z2265,(R u63 Z3236 63)⟩,⟨(R u15 Z632 15),(R u34 Z1800 34),Z2374,Z3525⟩,⟨Z917,Z1971,(R u115 Z2635 115),Z3764⟩⟩,⟨⟨⟨Z304,Z3944,Z304,Z304⟩,Z1344,Z2173,(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨(R u15 Z517 15),Z4083,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u86 Z1546 86),Z2298,(R (R Z3290 u32 32) u56 56)⟩,⟨(R Z670 u79 79),(R u98 Z1841 98),(R u63 Z2399 63),Z3589⟩,⟨Z1023,(R Z2009 u119 119),Z2704,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u86 (R u82 Z1121 82) 86),(R u120 Z2051 120),(R u120 Z2782 120)⟩,⟨⟨(R Z347 u79 79),Z4007,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1398,Z2217,(R Z3120 u128 128)⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R u98 (R u65 Z1694 65) 98),Z2332,Z3385⟩,⟨(R u15 Z750 15),Z1900,Z2463,Z3682⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3905,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2102,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4033,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1457,Z2242,Z3200⟩,⟨⟨Z613,Z4139,Z613,Z613⟩,(R Z1769 u51 51),Z2358,Z3463⟩,⟨(R u96 Z819 96),(R u98 Z1942 98),(R (R Z2539 u81 81) u114 114),Z3735⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3927,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1283 u81 81) u90 90),(R u98 Z2145 98),Z2994⟩,⟨⟨(R u65 Z452 65),Z4054,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1507,Z2269,(R u63 Z3240 63)⟩,⟨Z638,(R u34 Z1810 34),Z2378,Z3542⟩,⟨(R Z941 u51 51),Z1982,(R (R u115 Z2642 115) u119 119),Z3794⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3949,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1361,Z2180,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z524 15),Z4093,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u63 Z1571 63),Z2303,Z3321⟩,⟨Z694,Z1855,(R u127 Z2414 127),Z3595⟩,⟨Z1043,Z2015,Z2721,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 Z1057 86),Z2029,Z2733⟩,⟨⟨Z316,Z3956,Z316,Z316⟩,Z1367,Z2191,Z3074⟩,⟨⟨Z541,Z4100,Z541,Z541⟩,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2313,Z3328⟩,⟨Z722,Z1872,(R Z2430 u79 79),Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1136,(R u120 Z2056 120),(R u120 (R u86 Z2794 86) 120)⟩,⟨⟨Z374,Z4018,Z374,Z374⟩,Z1414,Z2223,(R u63 Z3138 63)⟩,⟨⟨Z588,Z4122,Z588,Z588⟩,(R u34 (R Z1729 u2 2) 34),Z2339,Z3432⟩,⟨(R u15 Z782 15),(R u34 Z1910 34),Z2472,Z3694⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3910,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1208 u22 22) u32 32) u56 56),Z2114,Z2958⟩,⟨⟨(R u1 Z423 1),Z4039,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1471,Z2255,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z621 15),Z4151,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u115 Z1782 115),Z2364,Z3489⟩,⟨(R Z825 u79 79),Z1959,(R u115 Z2622 115),Z3745⟩⟩,⟨⟨⟨Z262,Z3932,Z262,Z262⟩,(R u18 Z1297 18),(R u98 Z2157 98),(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R Z484 u2 2),(R Z4062 u57 57),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u96 Z1530 96),Z2276,(R u63 Z3246 63)⟩,⟨Z653,(R u98 Z1827 98),(R u63 Z2385 63),Z3560⟩,⟨(R (R Z964 u81 81) u84 84),Z1989,(R (R Z2670 u51 51) u56 56),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1064,(R u120 Z2040 120),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u15 Z320 15),Z3981,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1389 u95 95),Z2197,Z3094⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,Z1659,(R Z2325 u125 125),Z3339⟩,⟨(R u15 Z735 15),Z1882,Z2450,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1148,Z2065,(R u63 Z2821 63)⟩,⟨⟨Z386,Z4023,Z386,Z386⟩,(R u96 Z1439 96),Z2229,Z3177⟩,⟨⟨Z598,Z4128,Z598,Z598⟩,(R u98 Z1735 98),Z2344,Z3445⟩,⟨Z790,(R u34 Z1918 34),(R Z2484 u128 128),Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3917,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1259 u57 57),(R u34 Z2125 34),(R Z2964 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1494 u95 95),Z2259,(R u63 Z3233 63)⟩,⟨⟨Z628,(R Z4165 u57 57),Z628,Z628⟩,(R u115 Z1792 115),Z2369,Z3496⟩,⟨(R u18 (R u1 Z840 1) 18),Z1965,(R u115 Z2629 115),Z3760⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3939,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u18 Z1308 18),Z2166,(R u63 Z3025 63)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4080,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R u96 (R u86 Z1540 86) 96),Z2294,(R u63 Z3265 63)⟩,⟨(R Z666 u79 79),(R u98 Z1838 98),(R u63 Z2394 63),Z3575⟩,⟨(R u18 Z983 18),Z2002,(R u120 Z2690 120),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u86 (R u82 Z1109 82) 86),(R u120 Z2045 120),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z336,Z3995,Z336,Z336⟩,(R Z1393 u95 95),Z2209,Z3112⟩,⟨⟨(R Z561 u79 79),(R Z4111 u57 57),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u34 (R u1 Z1669 1) 34),Z2329,Z3372⟩,⟨(R u15 Z747 15),Z1893,Z2459,Z3651⟩⟩,⟨⟨⟨Z146,Z3901,Z146,Z146⟩,Z1154,(R Z2089 u57 57),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨(R Z403 u88 88),Z4029,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1453,Z2236,Z3197⟩,⟨⟨Z608,Z4133,Z608,Z608⟩,Z1746,Z2355,Z3458⟩,⟨Z816,(R u98 Z1936 98),Z2488,Z3722⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3923,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1277,(R u34 Z2134 34),(R Z2989 u57 57)⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1499 u95 95) u125 125),Z2266,(R u63 Z3237 63)⟩,⟨(R u15 Z633 15),(R u34 Z1801 34),Z2375,Z3538⟩,⟨Z922,Z1974,(R u115 Z2636 115),Z3765⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3945,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1355,Z2174,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z518 15),Z4084,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u63 Z1566 63),Z2299,Z3317⟩,⟨Z671,Z1850,(R u63 (R u15 Z2401 15) 63),Z3591⟩,⟨Z1037,(R Z2010 u119 119),Z2710,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u86 Z1126 86) u88 88),Z2052,(R u120 (R u86 Z2783 86) 120)⟩,⟨⟨(R Z348 u79 79),(R Z4011 u57 57),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1402,Z2219,(R Z3122 u128 128)⟩,⟨⟨Z569,Z4115,Z569,Z569⟩,(R u98 (R u65 Z1695 65) 98),Z2333,Z3395⟩,⟨Z777,Z1901,Z2465,Z3684⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3906,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2103,(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4034,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1466,Z2250,Z3201⟩,⟨⟨Z615,Z4140,Z615,Z615⟩,(R Z1770 u51 51),Z2359,Z3464⟩,⟨(R u96 Z820 96),(R u98 Z1943 98),(R u34 (R u18 Z2551 18) 34),Z3737⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3928,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1285 u81 81) u90 90),(R u98 Z2148 98),Z2997⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1510,Z2270,(R u63 Z3241 63)⟩,⟨Z643,(R u34 Z1811 34),Z2379,Z3543⟩,⟨Z960,Z1983,(R (R u115 Z2643 115) u119 119),Z3799⟩⟩,⟨⟨⟨(R u15 Z309 15),Z3950,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1362,Z2184,(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨(R u15 Z525 15),Z4094,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u63 (R u15 Z1572 15) 63),Z2304,Z3323⟩,⟨Z695,Z1856,(R u127 Z2416 127),Z3596⟩,⟨(R Z1046 u22 22),Z2016,Z2722,Z3847⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
