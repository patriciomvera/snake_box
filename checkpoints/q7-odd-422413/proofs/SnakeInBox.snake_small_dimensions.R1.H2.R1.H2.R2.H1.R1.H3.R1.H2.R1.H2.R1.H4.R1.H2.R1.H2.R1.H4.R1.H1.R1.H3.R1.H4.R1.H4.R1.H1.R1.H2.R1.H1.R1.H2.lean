import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16643981413) (lf 155655) (lf 155655)) (lf 12685025453) (lf 65426781003799) (lf 3473695)) (node (lf 25840603750411) (lf 66524279136309) (lf 16980386005) (lf 3490139)) (node (lf 1253401) (lf 13490512007) (lf 109412288176133265261412394) (lf 10200924184)) (node (lf 53328528744465) (lf 114912858300615) (lf 66528305946681) (lf 14362001454))) (node (node (lf 10134560903) (lf 11142328842871013425166) (lf 53332287348821) (lf 3178801)) (node (lf 44533509529617) (lf 32439015923739) (lf 6510338079) (lf 3441003)) (node (lf 17044376608787) (lf 15638143177) (lf 139104127639757) (lf 10469457948)) (node (lf 1400995) (lf 114912858284177) (lf 8389615675) (lf 1982518))) (node (node (lf 900812294652502150) (lf 11289650596080848748562) (lf 136903762043081) (lf 3522875)) (node (lf 3422773267) (lf 16980091061) (lf 15101206689) (lf 3375485)) (node (lf 85772310036618) (lf 129206375243915) (lf 15839396016) (lf 13825064990)) (node (lf 11342766215) (lf 12470404363979179180050) (lf 1056879) (lf 15704342595))) (node (node (lf 7453250302387237781643) (lf 12685058197) (lf 12765696389844703002650) (lf 3457359)) (node (lf 954862087519248530) (lf 630857) (lf 1908841) (lf 10939924496)) (node (lf 52228882915343) (lf 1712333) (lf 136905641320629) (lf 14362001443)) (node (lf 1400875) (lf 5973385237) (lf 3326211) (lf 16242098262)))) (node (node (node (node (lf 1335431) (lf 138554169589866) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 103367511432038939215052822) (lf 3195173)) (node (lf 43432789794823) (lf 12416622745) (lf 16980385949) (lf 3408225)) (node (lf 119307280507017) (lf 14430036103) (lf 129758144512202) (lf 117657945423896)) (node (lf 10805813393) (lf 114363102478478) (lf 113643749955258445950812216) (lf 15704342574))) (node (node (lf 11208351879) (lf 26941189333009) (lf 66526426882073) (lf 3162419)) (node (lf 97316510998665) (lf 11585104750433446281258) (lf 6376054863) (lf 3244397)) (node (lf 32437539397651) (lf 1663051) (lf 16980484269) (lf 123155772080156)) (node (lf 1384611) (lf 15101206733) (lf 2072701) (lf 13825065018))) (node (node (lf 5033287691) (lf 133052988022946) (lf 123709622493337) (lf 3547567)) (node (lf 14161191059) (lf 1135011022027194524) (lf 16309379299) (lf 3539325)) (node (lf 10478020867438799962124) (lf 129207314768011) (lf 134706483716275) (lf 827422)) (node (lf 3825606697) (lf 133605361361107) (lf 1007711) (lf 117661569302606))) (node (node (lf 112709673787531) (lf 31339772796967) (lf 14698569883) (lf 3277139)) (node (lf 47832447000599) (lf 1745097) (lf 1908905) (lf 113259361976336)) (node (lf 10551960966121102950414) (lf 1679501) (lf 139104933028053) (lf 15033172003)) (node (lf 58827831894059) (lf 16443416787) (lf 3514795) (lf 14630559834)))) (node (node (node (lf 89070240874630) (lf 61026184060943) (lf 119311441649815) (lf 3326245)) (node (lf 113809185431691) (lf 16711622809) (lf 1008926177527169180) (lf 3539297)) (node (lf 119309428007049) (lf 5973352521) (lf 1941613) (lf 16241590296)) (node (lf 123705863905425) (lf 53331750412365) (lf 136905574121688) (lf 475190))) (node (node (lf 13356032135) (lf 11879686289) (lf 53332287234073) (lf 3424567)) (node (lf 7674638247921714299016) (lf 1548349) (lf 53332287299617) (lf 3309941)) (node (lf 50029859659795) (lf 50033081278475) (lf 7449960495) (lf 136349911810076)) (node (lf 1482921) (lf 123709085524113) (lf 14020102025499227619388) (lf 827450))) (node (node (lf 9597722763) (lf 7852171315) (lf 136904298930329) (lf 3293509)) (node (lf 12013756563) (lf 1515681) (lf 893029) (lf 3441023)) (node (lf 103914654638221) (lf 5436448843) (lf 1099011914909499570) (lf 16912449566)) (node (lf 12416524455) (lf 133605092909203) (lf 8658067577) (lf 128656685744206))) (node (node (lf 112710479126669) (lf 65424633258023) (lf 15101288653) (lf 3408215)) (node (lf 47830836371463) (lf 47834058006599) (lf 16712016041) (lf 9664503824)) (node (lf 18144022470673) (lf 44535523139599) (lf 1117027414004367540) (lf 1982499)) (node (lf 1417261) (lf 1745045) (lf 3391755) (lf 138553095848026)))) (node (node (node (lf 4764852231) (lf 61026049777679) (lf 972895731106496662) (lf 3440943)) (node (lf 113259362508934) (lf 33539064487963) (lf 1135030265628426396) (lf 3211625)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 13429788191944442740780) (lf 10469269532)) (node (lf 352291) (lf 14027448525) (lf 136904768684216) (lf 14630469686))) (node (node (lf 110511187370119) (lf 1450129) (lf 119311441764505) (lf 3359035)) (node (lf 1204243) (lf 68723570860077) (lf 106390194929471083827036192) (lf 3424633)) (node (lf 50031738707987) (lf 120410416455883) (lf 15906513073) (lf 376862)) (node (lf 30239724216359) (lf 1728595) (lf 16980484285) (lf 16912449594))) (node (node (lf 13624270987) (lf 12148170901) (lf 9150562459341049888920) (lf 3162443)) (node (lf 86321931657363) (lf 581699) (lf 15571108038) (lf 83572547584016)) (node (lf 12684861581) (lf 14027432139) (lf 68727597867061) (lf 1335350)) (node (lf 11879653513) (lf 1744981) (lf 3187075) (lf 119861129461846))) (node (node (lf 1171471) (lf 11437512781245968695318) (lf 14698586269) (lf 3359067)) (node (lf 118207768879251) (lf 118211393167559) (lf 61030211084363) (lf 138548129792016)) (node (lf 53328528793617) (lf 100949364644900102929465414) (lf 8121147447) (lf 442414)) (node (lf 7315365933) (lf 48934106587159) (lf 3490077) (lf 136354475212896))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 65426780905495) (lf 3490079)) (node (lf 43432789794827) (lf 31339772715033) (lf 15101239453) (lf 3539291)) (node (lf 84122774184073) (lf 14430101703) (lf 109412288176132714901618730) (lf 10200989720)) (node (lf 88521223381137) (lf 114912858267791) (lf 70926620893241) (lf 14630469678))) (node (node (lf 11208302727) (lf 11142328842320922066958) (lf 53332287348809) (lf 3211569)) (node (lf 79724190736521) (lf 67623924949035) (lf 6376087639) (lf 3457387)) (node (lf 17044376608779) (lf 14564270217) (lf 139104127639725) (lf 113260167282716)) (node (lf 1466531) (lf 15101206735) (lf 8255266907) (lf 16643981366))) (node (node (lf 1138699) (lf 11289668610479358230546) (lf 119311441666201) (lf 3277117)) (node (lf 5570256915) (lf 12684992669) (lf 123709555343520) (lf 3391869)) (node (lf 119857170497674) (lf 129207314800843) (lf 15570960560) (lf 14362001438)) (node (lf 92370185240710) (lf 120410953392339) (lf 1056863) (lf 1982531))) (node (node (lf 15944059559947) (lf 16443220149) (lf 12765696389844702937114) (lf 3490127)) (node (lf 1237015) (lf 696393) (lf 1621353596925313064) (lf 9664053264)) (node (lf 52228882882575) (lf 15906513101) (lf 139104664576213) (lf 14362632278)) (node (lf 32438747504683) (lf 7852433429) (lf 3350935) (lf 136353804124246)))) (node (node (node (node (lf 1204363) (lf 16644980856) (lf 1204363) (lf 1204363)) (lf 26941189349415) (lf 103367511432038389123694614) (lf 3227941)) (node (lf 43433863536647) (lf 16711622837) (lf 16980287645) (lf 3440993)) (node (lf 119309428007063) (lf 963883583378350214) (lf 129758144512170) (lf 119856968712216)) (node (lf 123705863938193) (lf 114363102445710) (lf 113643749955258445145505848) (lf 1982510))) (node (node (lf 13355835527) (lf 1369121227708629008) (lf 66526963769429) (lf 3309875)) (node (lf 114910844559497) (lf 11585104750433446281242) (lf 6376054815) (lf 3342701)) (node (lf 32437539397643) (lf 50033081294923) (lf 15906480301) (lf 10469810204)) (node (lf 1417379) (lf 123709085556881) (lf 68727329366077) (lf 14362001466))) (node (node (lf 2885902347) (lf 1482805) (lf 136903762026649) (lf 3178821)) (node (lf 10403111059) (lf 1548473) (lf 133056612294818) (lf 3359103)) (node (lf 86322065875085) (lf 981897982156300426) (lf 134156727894226) (lf 15704342558)) (node (lf 7046832169) (lf 133604958691475) (lf 974959) (lf 119860592590926))) (node (node (lf 95118293049483) (lf 31339772796951) (lf 14698504347) (lf 3293523)) (node (lf 30238650327059) (lf 1745101) (lf 16712016073) (lf 117657408552976)) (node (lf 10551960965571011592206) (lf 1695823) (lf 139104933028021) (lf 15033720928)) (node (lf 58827831861259) (lf 1777877) (lf 3547567) (lf 128657491050586)))) (node (node (node (lf 1105927) (lf 25841409253391) (lf 118211661586583) (lf 3211559)) (node (lf 113809185431687) (lf 136901614182553) (lf 1135030266031145116) (lf 3162467)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 68726792478797) (lf 136349643374616)) (node (lf 15100813465) (lf 53331750412361) (lf 136905574121656) (lf 548918))) (node (node (lf 13745036271623) (lf 11879653521) (lf 66526963769369) (lf 3473719)) (node (lf 7674638256168252850316) (lf 33539064504349) (lf 12987084341976450662480) (lf 3252619)) (node (lf 32437673615371) (lf 58829174300683) (lf 7449731119) (lf 138548935098396)) (node (lf 1482925) (lf 14027399313) (lf 14020102025499227553852) (lf 15704342586))) (node (node (lf 11476770955) (lf 4094107701) (lf 136903761928345) (lf 3342661)) (node (lf 14161240211) (lf 1450145) (lf 958565) (lf 3473791)) (node (lf 103914386137229) (lf 7315497035) (lf 133605831098546) (lf 376867)) (node (lf 11342766217) (lf 133605361344659) (lf 8658067553) (lf 16242032718))) (node (node (lf 112711552966797) (lf 65424633258007) (lf 16980386011) (lf 3424599)) (node (lf 47832447049751) (lf 47834057990151) (lf 15638012073) (lf 128652524994576)) (node (lf 53328528793629) (lf 61028331806791) (lf 1135041812513849524) (lf 1982627)) (node (lf 7315234859) (lf 1761367) (lf 3211535) (lf 15033213024)))) (node (node (node (lf 4764917767) (lf 11142049619144025096206) (lf 118761685827734) (lf 3457327)) (node (lf 113259295359110) (lf 33539064422427) (lf 6510338139) (lf 3342697)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 16980484331) (lf 10940022812)) (node (lf 417827) (lf 114912858316945) (lf 1121530463204868280) (lf 15033172022))) (node (node (lf 92919001391241) (lf 1466419) (lf 123709622509769) (lf 3391803)) (node (lf 1543675923) (lf 68723570860061) (lf 12987084341976047943712) (lf 3449251)) (node (lf 50031738707979) (lf 129206509478091) (lf 15638077617) (lf 442398)) (node (lf 30239724199943) (lf 50033618231379) (lf 139104597409980) (lf 13825065027))) (node (node (lf 11476885643) (lf 16443154611) (lf 9150593986187708924056) (lf 3342667)) (node (lf 117108257235091) (lf 614467) (lf 15571108006) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 1679563) (lf 13724918087123332661300) (lf 475171)) (node (lf 15637815465) (lf 5973385299) (lf 3195139) (lf 123159664394326))) (node (node (lf 25840603766799) (lf 11437512781245968597014) (lf 16980336845) (lf 3391835)) (node (lf 118207768879239) (lf 13893181639) (lf 59930564976683) (lf 85772107743256)) (node (lf 18143888220177) (lf 100949364644900102929465358) (lf 7986667575) (lf 475182)) (node (lf 11879686315) (lf 65426915254343) (lf 3359007) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 16242262122) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 103367511432038939215151174) (lf 3522847)) (node (lf 43433863536651) (lf 66524279136297) (lf 16980385997) (lf 3318163)) (node (lf 101715094462613) (lf 118211393151111) (lf 130307900334283) (lf 10201022488)) (node (lf 10805813401) (lf 113813078204559) (lf 113643749955258445950943320) (lf 15033172014))) (node (node (lf 13355786375) (lf 1450033) (lf 66526963769431) (lf 3244337)) (node (lf 97316511015053) (lf 67623924949019) (lf 6376087631) (lf 3506539)) (node (lf 32437673631771) (lf 15638012041) (lf 130307900154029) (lf 117658213859356)) (node (lf 1859747) (lf 123709085573265) (lf 8255266875) (lf 16912449590))) (node (node (lf 1006739467) (lf 133602810945683) (lf 136903762043033) (lf 3309885)) (node (lf 10134659219) (lf 16980091053) (lf 1859683) (lf 3416479)) (node (lf 33537319477275) (lf 120410416439435) (lf 129757943038128) (lf 14630469662)) (node (lf 1384489) (lf 133605092925651) (lf 1007735) (lf 16643981379))) (node (node (lf 86321394720907) (lf 16443154581) (lf 104576584825607806998102042) (lf 3539279)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 2040041) (lf 9664118800)) (node (lf 10551960966121102983190) (lf 14027432077) (lf 139104664576181) (lf 14630469667)) (node (lf 58827831877675) (lf 14564368595) (lf 3449251) (lf 138552827412566)))) (node (node (node (node (lf 1335435) (lf 16913416316) (lf 1335435) (lf 1335435)) (lf 61026184060971) (lf 119311441748167) (lf 3260709)) (node (lf 43433863667727) (lf 12416524441) (lf 16980222109) (lf 3490145)) (node (lf 101715094446217) (lf 1646665) (lf 129758144315562) (lf 123155503644696)) (node (lf 15100813469) (lf 113813011087502) (lf 136905641238745) (lf 16643981358))) (node (node (lf 11208417415) (lf 11879686289) (lf 53332287332377) (lf 3359031)) (node (lf 6493974569610265067656) (lf 11585104750433446215706) (lf 6375989279) (lf 3285391)) (node (lf 50031738724379) (lf 58829979623499) (lf 1135037413930401964) (lf 128653330300956)) (node (lf 1482915) (lf 14027432081) (lf 14020102025499227619436) (lf 14630469690))) (node (node (lf 5033385995) (lf 3825639475) (lf 136904298930377) (lf 3195205)) (node (lf 12013723795) (lf 1548465) (lf 827491) (lf 3383707)) (node (lf 103914386186389) (lf 1053962173263995018) (lf 134156727894194) (lf 1982494)) (node (lf 7046897705) (lf 133605361377491) (lf 974943) (lf 123159127523406))) (node (node (lf 112710479093899) (lf 31339772698647) (lf 120410617757850) (lf 3342675)) (node (lf 47830836371475) (lf 14228750536) (lf 16712016041) (lf 119856431841296)) (node (lf 1318945) (lf 44535523139655) (lf 136905641074869) (lf 15704342563)) (node (lf 129204227498123) (lf 16443449557) (lf 3383707) (lf 16242131034)))) (node (node (node (lf 1543626759) (lf 61026049810471) (lf 118761685926086) (lf 3309863)) (node (lf 79174434898054) (lf 1116994424494424216) (lf 1135030266031079580) (lf 3309923)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 68726792478765) (lf 138548666662936)) (node (lf 15100813457) (lf 53331750412305) (lf 136905573990584) (lf 13825065014))) (node (node (lf 84122371432583) (lf 1450153) (lf 123709622509781) (lf 3506487)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 12987084341976450662432) (lf 3375481)) (node (lf 50029859659787) (lf 58829979607051) (lf 15906709713) (lf 286750)) (node (lf 98967590600866) (lf 15101206673) (lf 16980549869) (lf 1982522))) (node (node (lf 10403045515) (lf 12416622771) (lf 9150593986187843240136) (lf 3211591)) (node (lf 14161436819) (lf 12416589985) (lf 15638225095) (lf 3506559)) (node (lf 10537312397) (lf 7315529805) (lf 2007157) (lf 1335342)) (node (lf 15637749927) (lf 981902380739747986) (lf 8658034785) (lf 136353267253326))) (node (node (lf 918828891648401546) (lf 65424633159703) (lf 15101288605) (lf 3490135)) (node (lf 47832446984199) (lf 12027628456416746422278) (lf 136904835670185) (lf 16241524752)) (node (lf 18144022437905) (lf 44535523106831) (lf 1135043461982617780) (lf 16644333688)) (node (lf 4094042157) (lf 48934106587207) (lf 3293463) (lf 128657893703776)))) (node (node (node (lf 79187223900077411688054791) (lf 11142328842871013457958) (lf 118211594469526) (lf 3506479)) (node (lf 1187857) (lf 67624059232299) (lf 6510338135) (lf 3359083)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 15906726093) (lf 10469359644)) (node (lf 811043) (lf 123709085573321) (lf 8389615723) (lf 827446))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 136904298930391) (lf 3473723)) (node (lf 1812127763) (lf 11658900734476825231388) (lf 15101272273) (lf 3187075)) (node (lf 120407060603027) (lf 113813212455051) (lf 15839592656) (lf 475166)) (node (lf 10846892702916925472774) (lf 50033618214931) (lf 1056891) (lf 14362001475))) (node (node (lf 13624369291) (lf 12416622741) (lf 1794139) (lf 3359055)) (node (lf 99516339658901) (lf 680003) (lf 15570878630) (lf 9663922192)) (node (lf 18144022454287) (lf 15906480331) (lf 139104933028083) (lf 1335354)) (node (lf 15637881001) (lf 7852433491) (lf 3260675) (lf 14362124374))) (node (node (lf 43432789811215) (lf 11437512780695877238806) (lf 14698520733) (lf 3440987)) (node (lf 83573018345606) (lf 14430052551) (lf 109412288176133265261609034) (lf 10200793112)) (node (lf 53328528777241) (lf 100949364644900102929432590) (lf 2039929) (lf 548910)) (node (lf 12684992683) (lf 48934106488855) (lf 3408159) (lf 15704342629))))) (node (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 103367511432038939215151126) (lf 3178789)) (node (lf 25840603750407) (lf 66524279136281) (lf 15101173917) (lf 3375457)) (node (lf 101715094462601) (lf 13893165191) (lf 130307900137643) (lf 113259898847256)) (node (lf 123705863938201) (lf 114363102478534) (lf 113643749955258445950943288) (lf 827438))) (node (node (lf 10134610055) (lf 26941189365777) (lf 53332287348761) (lf 3309873)) (node (lf 97316511015049) (lf 11584825526706189451290) (lf 6376087583) (lf 3539307)) (node (lf 50029859676187) (lf 8560262142083443769480) (lf 16980484301) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 14027448465) (lf 8255135803) (lf 548922))) (node (node (lf 1812062219) (lf 98968060313746) (lf 136904298930389) (lf 3350935)) (node (lf 12013707411) (lf 16980091037) (lf 1594329250314862626) (lf 3441021)) (node (lf 10478020867438799962132) (lf 129206509461643) (lf 134706483716307) (lf 15033171998)) (node (lf 3288670247) (lf 118211795902611) (lf 1007727) (lf 16912449603))) (node (node (lf 95117487743115) (lf 9002857885867424759956) (lf 14698569931) (lf 3162451)) (node (lf 47830836387863) (lf 1679561) (lf 1908937) (lf 9664151568)) (node (lf 10551960966121102983182) (lf 1941709) (lf 134706483601589) (lf 14631067738)) (node (lf 32438747488267) (lf 1745107) (lf 3482023) (lf 123159932829786)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 61026184060967) (lf 119311441748119) (lf 3309861)) (node (lf 81605370651179753903570950) (lf 16711622825) (lf 1135030266031145164) (lf 3514795)) (node (lf 119309428007061) (lf 5973286983) (lf 129207784521898) (lf 128653061865496)) (node (lf 10805780625) (lf 1712209) (lf 136905641107641) (lf 16912449582))) (node (node (lf 13355901063) (lf 1450157) (lf 66526963769417) (lf 3408183)) (node (lf 7674566190327676371080) (lf 11585104749883086422042) (lf 1843297) (lf 3482023)) (node (lf 32437673615379) (lf 58829979639883) (lf 7449960527) (lf 16241623068)) (node (lf 1417385) (lf 15101206729) (lf 114852675792889672658419772) (lf 15033172026))) (node (node (lf 80396297311661228071944203) (lf 4094074931) (lf 123709622395033) (lf 3260741)) (node (lf 14161207443) (lf 1515697) (lf 860261) (lf 3408255)) (node (lf 103914386186381) (lf 1679437) (lf 134156727763122) (lf 16643981342)) (node (lf 11879653543) (lf 120410953375891) (lf 14093889000144529899614) (lf 13825253454))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 15101288661) (lf 3359063)) (node (lf 30238650327047) (lf 1630279) (lf 16712016073) (lf 123154966773776)) (node (lf 18144022470681) (lf 61028331806795) (lf 1135043461982863572) (lf 15704809578)) (node (lf 94569476931722) (lf 2007253) (lf 3424519) (lf 136354072559706)))) (node (node (node (lf 2617368583) (lf 61026049810447) (lf 118761685926038) (lf 3408175)) (node (lf 113259362508938) (lf 33539064487979) (lf 1135026967093543068) (lf 3342691)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 13429720636300764741676) (lf 10469228572)) (node (lf 319523) (lf 123709085573325) (lf 1121530463204868280) (lf 14362001462))) (node (node (lf 92919001325703) (lf 11879653521) (lf 136903762043093) (lf 3522871)) (node (lf 7674638256168252833928) (lf 33539064438813) (lf 12987084341976450596896) (lf 3408249)) (node (lf 50031738740763) (lf 99740291179273090748661770) (lf 15906709681) (lf 1335326)) (node (lf 1368103) (lf 8265082710607389065360) (lf 139104664527037) (lf 16643981370))) (node (node (lf 11476787339) (lf 12685058227) (lf 8265118743802991411352) (lf 3342663)) (node (lf 1220629) (lf 103366442483872) (lf 15637995687) (lf 3539327)) (node (lf 12684861589) (lf 5436448781) (lf 68727597867093) (lf 442403)) (node (lf 12416589993) (lf 1089990970819895442) (lf 3162371) (lf 138552290541646))) (node (node (lf 918828892453707914) (lf 11437512781245968695334) (lf 16980336853) (lf 3539287)) (node (lf 84023517438318590189256710) (lf 12027664485213765386246) (lf 1925227) (lf 136349106503696)) (node (lf 53328528793625) (lf 61028197556295) (lf 8121147479) (lf 16912769148)) (node (lf 7315267629) (lf 65426915254355) (lf 3391773) (lf 16242180192)))) (node (node (node (lf 9597689991) (lf 11142328842871013457934) (lf 1777753) (lf 3522863)) (node (lf 44532435656719) (lf 67624059232283) (lf 6510338127) (lf 3391851)) (node (lf 1269787) (lf 14027399305) (lf 15906726061) (lf 10469425180)) (node (lf 1368227) (lf 14027448521) (lf 8389615707) (lf 15704342582))) (node (node (lf 900812294115631238) (lf 32439284424723) (lf 123709622509721) (lf 3506491)) (node (lf 5570224147) (lf 12685058205) (lf 15101272225) (lf 3219847)) (node (lf 120407060603019) (lf 129207314784459) (lf 15839592624) (lf 548894)) (node (lf 10846928731713944436742) (lf 12470386349580669698066) (lf 1056887) (lf 14630469699))) (node (node (lf 13624500363) (lf 16443187381) (lf 12765696389844703002698) (lf 3408207)) (node (lf 117108525703317) (lf 811075) (lf 15168225446) (lf 9663963152)) (node (lf 17044242358287) (lf 13758980237) (lf 136905641320661) (lf 13825761358)) (node (lf 15637749897) (lf 7852466261) (lf 3293443) (lf 128657222615126))) (node (node (lf 43433863553039) (lf 1515577) (lf 16980336797) (lf 3473755)) (node (lf 117657878806662) (lf 118210990497927) (lf 109412288176133265261609002) (lf 10939990040)) (node (lf 53328528777233) (lf 100949364644899552838074382) (lf 66528306077785) (lf 13825065006)) (node (lf 15906218155) (lf 65426915254295) (lf 3440927) (lf 1982565))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb2408c3cd0829 0xc4c1c448138636 0x1b342fd4815871a 0x205e35d86188bf7) (w 0x1ae240cc39b0711 0x4dc3d7481b8d76 0x207e18d845a903b 0xbb2410c4c909b1)) (q (w 0x1aec34548238886 0x17ec34346b98d72 0x17b436585ce904b 0x209e36686b48bdb) (w 0x1a1c365c6cd0d95 0x12e4415c5cf1053 0x18e63668638905b 0x18b2365c6cb0d69))) (q (q (w 0x9c1c54827904e 0x20c61ac8812905f 0xe8417648338716 0xcf417648358736) (w 0x20e62f58604906f 0x1b5a41dc6d50b9d 0x181630285cf0bd6 0x20f630d86af0c01)) (q (w 0x101241fc2ef0715 0x3ec20d484185de 0x168c2d287ac9087 0x211e09b8166908b) (w 0x21263c685770f01 0x212e2bb857b0f45 0x212c3f185790f2d 0x20ce419838c909b)))) (q (q (q (w 0x213e24d84a10e89 0x213c3f384a70e8d 0x21460f4821e909f 0x18a2429c7390e7a) (w 0x69c12086070d7a 0x18a612f85748483 0x2156189831b0835 0x88c42bc83d02cd)) (q (w 0x5a214ec29d053e 0x91a14fc17701ca 0x146c29e485984aa 0x1c8c1a1872c90b7) (w 0x139429f485d8e4e 0x20c61f2883090bf 0x153a430c4450b31 0x1b1434448638aba))) (q (q (w 0xe8c26148658d86 0x21a6277859090cf 0x1d42435c7630021 0x1a3c346486d858e) (w 0x1986357866090df 0x198a438c3af0985 0x179431846638d1e 0x21ce41284b68bcb)) (q (w 0x19e243ac4a30e89 0x21de34386798d9a 0x21e63d6859f0f71 0x18ea43dc5e90c7d) (w 0x21fe2fe887d8d8a 0x4243dc87b0d01 0x1dac00847678ece 0x1d763ae80109103))))) (q (q (q (q (w 0x1204441c39d05d9 0xe1a442c4c3090a 0x11c444148878606 0x1b4636885ce9107) (w 0x113c224848505d9 0x12041764889910a 0x10e4411488b890a 0x179e2f3861a9047)) (q (w 0x1f2230dc39705d9 0x1d0a446c7410956 0x12a644684ad0952 0x9ea316c6cd0c59) (w 0x8ec155488d904e 0x9ec2f48634911f 0x1aec33948918c06 0x1024449c5ff0ce7))) (q (q (w 0x19be366866e912b 0x1e5244bc5e50bfd 0x226e3ea88998af2 0x227639d857b0e85) (w 0x187a3acc7590021 0x11ec176461f8bd6 0x1e5c21287a2913f 0x19bc34348a18f36)) (q (w 0x1b0e36286c29147 0x1652301c5e90c05 0x1a3425b48a5888a 0x22243d245e98bd2) (w 0x1d8c0da468d8f2a 0x229e32582e48ec7 0x21323bbc7770369 0x1d3a454c43f08a2)))) (q (q (q (w 0x22b639d88ab8af2 0x178e0d385e30c21 0x1d1a308c55d0b29 0x1fe2457c4ab093a) (w 0x18ba458c79b0af2 0x15742a648b390fa 0x22de264850a916b 0x1a1c32ec6cd0cb9)) (q (w 0x22ee362867a9173 0x17443a848bd8ce2 0x2306181838a917f 0x1642461c3af1115) (w 0x198430048c58aba 0x174c2e887f8918f 0x1d1c2ea874e9193 0x233629385409197))) (q (q (w 0x233e3cd85d50f45 0x382318c8170c61 0x55e13083f102ae 0x98639c84ab0f01) (w 0xe2c1c380590129 0x23461ad82ec902f 0x22540b448d3870e 0x1ecc2d387ea91ab)) (q (w 0x23543c04845908a 0xe5c46948d78e72 0x1dfc256873891b3 0x21d643a874291b7) (w 0x21d425584a70fb1 0x1d04297874a90eb 0x237e3aa801091bb 0x1d0a3afc75f0021)))))) (q (q (q (q (q (w 0x22be45787db0942 0x1dae3b584a10e6d 0x2386110883d02d1 0xf1e21c83c7082d) (w 0x238e0e781d50a85 0x5a236ac68f0da9 0xc842a148e58c0a 0x10943c648e78636)) (q (w 0x14c43fa48e98f02 0x139c19348eb8f0a 0x1b3434e48ed873e 0xaec0f482ac8d3b) (w 0x6bc0d982948d9b 0x14c02b80ac91df 0x18be362862e91e3 0x162a479c6b90975))) (q (q (w 0xe3c1c548f58d6a 0x23e61c7854091ef 0x1b0c35b48fb8a22 0x9da35bc5870b5a) (w 0x18c411148fd8c62 0x240635e85d691ff 0x240e0d380030c0e 0x1622482c4e10b0d)) (q (w 0x7a411149078866 0x242e143870c9213 0xa486c323007d 0x12ea2ebc5d90bae) (w 0xbc1c544bb8866 0x243e2aa85ae8bb3 0x209e13d88270b15 0x18ec488c6c50c2d)))) (q (q (q (w 0x1edc0f4878c8c77 0x24561cf82ec9227 0x16222f5c5eb0c81 0xa1c4834641850e) (w 0x23ce21988f3120f 0xeda48bc3430719 0x246629f8541063a 0x246e02b80590a1d)) (q (w 0x1d0248ec51b0a15 0x1d1a48fc49f0942 0x247e48f87cd095a 0x248637e84a10e19) (w 0x248e3cd84a10e75 0x227a492c39f070d 0x1dac008489f88ee 0x249e45982a88ed7))) (q (q (w 0x1402494c6af0d45 0x1b1434f492b83d2 0x24be11980ac925b 0x14f2498c5eb0551) (w 0x244434f493389ce 0x2446288853c8d3f 0x192c333c6bd0ccd 0x196635e8658926b)) (q (w 0x11b2441c46f1105 0x13842c549378686 0x24ee0db827a9273 0x11b249ec2fb0715) (w 0xc0c1c6493f879a 0x250e23882ec9283 0x251601680310839 0x105c4a3c3eb05d9))))) (q (q (q (q (w 0xe1a4a4c36110aa 0xce4176494b85f2 0x10d421d82ec929b 0x2546182841c929f) (w 0x1502318c6310439 0x113417649538746 0x255e18a82ec92ab 0xbb2317c62f0cf5)) (q (w 0x97c2b9495987ce 0x250a4adc5910b32 0x24a4280495d88de 0x186e1ce861a92bf) (w 0x424b0c3a3070d 0x240432546ff8dfe 0x240a325c2e50006 0x42480c23d047e))) (q (q (w 0xebc17641a98352 0x25961b084c292c7 0x259e17382eb08b2 0x9f24b4c5eb0555) (w 0x128c3c146318c62 0xbac24a44a38f02 0xf3420b44938926 0x210e4118842892b)) (q (w 0xf244b5c3ef0a95 0x25be1a1838692db 0x25c62c881dd0b29 0x25ce20e8315082d) (w 0x25d63bc807b0dc9 0x11b24bbc8250969 0x15e4483497986b6 0x12ac0738164920f)))) (q (q (q (w 0x25f636285fc92f7 0x25fe2e786cb0b11 0x1b3a415c82b0969 0x173c22f89819176) (w 0x261624d85d31307 0x261e18e831309b9 0xab24c4c4c90a95 0x225c0b4498b90fe)) (q (w 0xd9c296498d84f2 0x264611a853e931f 0x9601283190081 0x5924c9c4e50a85) (w 0x25d40b44995826e 0x16fc1ff84b4932f 0x19ee4be867a9333 0x25f609b8463132a))) (q (q (w 0x266e1de83bb0c95 0x1126227844905d9 0x258a4aac44712a9 0x49c231499d8752) (w 0x263a4cfc5a3065e 0x26862a1853d0406 0x1a8e35186af0cfd 0x239c29f852b05d9)) (q (w 0x268e41284b88d5f 0x1bea4d2c12502c9 0x1024d3c6d902e2 0x26a605b80b3003e) (w 0x118a4d5c3030839 0xa440b49ad8b3e 0x1541c449af8716 0x21dc25a405d80ba))))))) (q (q (q (q (q (q (w 0x191c32d487788c2 0x196e00183370bc2 0xcec4d8c5210a11 0x1e2c1e687829367) (w 0x225c13c49b58b3e 0x101c4498168912f 0x268e4d18164936f 0x2256079889502c9)) (q (w 0x1c024dcc4e909b5 0x1b5433a49bb82ee 0x173a36ac4090b9e 0x194c17246cf8d9e) (w 0x6d40e089b88ca7 0x26fe2cf882a937b 0x19d2444c1931111 0x3cc36a46758d1e))) (q (q (w 0x91c00581ee8dab 0x270e1c783789383 0xabc4e2c5eb0dad 0x20940b249c78b9e) (w 0x18de32486369393 0x19262e782790dae 0x105a4e5c0e9050e 0xe1a4e6c415005e)) (q (w 0x161a4e7c3890056 0x9c1c649d184fe 0x25a24e9c951060a 0xaec1554969826e) (w 0x275e264896a93ab 0x2702412c82502cd 0x152c2a9850f04b6 0xbb41ae85250992)))) (q (q (q (w 0x1ce2292c75513ae 0x5e439c49c181e6 0x5924ecc6e313af 0x19cc20349db81e6) (w 0x7442cc49dd8d16 0xc2a4efc4ed09b6 0x13644f0c4db0062 0x2796272859093c7)) (q (w 0xc1c26f80290715 0x149428e895893cf 0x26ee4dd87388a4b 0x1d563aa801101f2) (w 0x16b24f4c137055d 0x4dc23149eb8aaa 0x194632882e493db 0x27be2cf84a70b9d))) (q (q (w 0xa1c4f786cb0b15 0x154c12d85748d97 0x3e438049f18a96 0x27ce20f8433082e) (w 0x1f41bd88b9096d 0x27de09b877a93eb 0x1b8a49ac93505c9 0x27ee0bc89f98472)) (q (w 0x1a024fec44b0b29 0x27142e746818d1e 0x27fe0798278938b 0xd2a500c1770e71) (w 0x280e285850900be 0x1de24e2c9c50555 0x20a425b4a0581e6 0x2604230482993de))))) (q (q (q (q (w 0xfac26149818b9e 0x281e0fe81ee93df 0x1324284896b11a1 0x13842c248d18a4a) (w 0x1e3442489e311d2 0x282e18184149413 0x59a506c4e50a79 0x67c0e14a0f80fa)) (q (w 0x132e0d284ca8387 0x9220f7c1a103dd 0x68c12342498346 0x21660d18858848f) (w 0x138a503c1a3140d 0xb6417b44cf899e 0xcde16d833685ef 0x90a271c4d30ab5))) (q (q (w 0x134428c42438336 0x145e26885168a33 0xefa1e0c2dd0781 0x65c0df43bf85ba) (w 0x6f60cb81bc837f 0x131a17ac2d905e9 0x128414f44c7833a 0xf1e07c83c6853f)) (q (w 0x241a2adc2fb11d9 0x129c4ca48ed8baa 0x265624d89ac920f 0x90224ec49d1331) (w 0x168436642418336 0x26162cf89848d9b 0x196a4bec5a712f9 0x1754479465b85b6)))) (q (q (q (w 0x266624d89be91e7 0x268a4cdc2dd1335 0x126c43b49a38942 0x1b562bd86d490ef) (w 0x20a246cc2e711b1 0x15ec4e548298942 0x98613088d6935b 0x241a46bc0091379)) (q (w 0x177c00149bd82ea 0x17862f080028bbf 0xa2edc5db0005 0x17bc00e40038bba) (w 0x13e2f8804e803b 0x69a2eec607034d 0x182c0d345ef8c12 0x181e30681a68be3))) (q (q (w 0xb920d3c60f034d 0x193c17246098c9a 0x182e36b85ce85cb 0x17da2e7c6d30b9d) (w 0x1b1402745f78d8a 0x7635d801c809f 0x1a4a2fcc68f0bf1 0x1afc2ed460d8d7a)) (q (w 0x17be35f85ee8bb7 0x17c2304c6bf0c11 0x1ab400145f18d66 0x181e35686068007) (w 0x17d2172c6ad05c9 0x1a1433545f58d0a 0x177e34285de8c1f 0x1782326c6850ca1)))))) (q (q (q (q (q (w 0x67c00845e18c8e 0x6b60d68010833f 0x420d2c1a50021 0x68c00841a18342) (w 0x6ae0d580108347 0x42323c7370021 0x1c6c008464f8ee6 0x19ae3ba80108ca3)) (q (w 0x42342c76f0021 0x240da40118dc2 0x3600681b48013 0x131a007c00f0369) (w 0x276a0dac4cd05be 0x129c4be44c78956 0x1a4e2bc88f28d1f 0x1b52356c5d31331))) (q (q (w 0x171c14e46b38956 0x1aee2e98828853b 0x150235ec2ef070d 0xd6c4ac46bf85a6) (w 0x132428488d10d8b 0x22ec32f46d38a4a 0x1b5609689d48cbf 0x1b5e00680090345)) (q (w 0x18aa370c3670a81 0xf9c4b5462b8bbe 0x15341f485528e37 0x1a044cf873887d3) (w 0x1cde29785a31076 0x1dfa3b7c57b0ef1 0x1dce3c487370746 0xd323bac1670e71)))) (q (q (q (w 0xe2c1c3882980b2 0x1dfc4d084d511e7 0x1e0c3b787730e6e 0x15e43bc47738f12) (w 0x1dfc3c6873712d7 0x105426a83030b22 0x1e0c3c487730f02 0x128c505877e8ee7)) (q (w 0x1e0c38e8773094a 0x120c1f383ef0e36 0x128e1f5846f0902 0x14f42a182030a59) (w 0xbb436984a28ee7 0x25f62af89e48947 0x266617982f10c95 0x1afa27cc4f90b65))) (q (q (w 0x128c4b2836706c2 0x26be4d784dc937f 0x1a5a4e5c2f31335 0x21024eac1b50bc2) (w 0x13e441d48418772 0x1a3c2fe86030d86 0xaec371817102ca 0x121c2a0871d0472)) (q (w 0x1dec079813706ce 0x1ce41d485a30ef2 0x1b4c3c488490f02 0x13944d044f98946) (w 0x16a436984f913b7 0x150a27cc4a30752 0x13844de8a1193f2 0x39441d86cb0c06))))) (q (q (q (q (w 0xc0c46c46cb8af2 0x1dec365852f0efe 0x168c17587390ef2 0x10fc3c687010752) (w 0x1b4c3c484f9087a 0x13e625189bf083e 0x34007800911bd 0x23661dc854e8d97)) (q (w 0x128c27c84850f1d 0x25ee093897a89f3 0x64c0c687010e3a 0x281439c49bd82da) (w 0x13e42388782937f 0x129c39c44f98946 0x128c27c84710f06 0x17444be878c8947))) (q (q (w 0x13e61f584810f1e 0xbb2502c44712f9 0x1e3227cc4a309f2 0x222c3c785d113b6) (w 0x128c27c83a90da6 0x20ec30181648947 0x1b4e36085b089f3 0x1b2a509c4a30f15)) (q (w 0x118250ac28b051e 0x147c2a04a178cf6 0x286e0b287389433 0x67a4dec9bd0e71) (w 0x5d44db4a1d8052 0x280a4dbc42901ce 0x1a642674a1f8a36 0x16446f46998bde)))) (q (q (q (w 0x102403c883e9443 0x288e03e89b6907f 0x2896073816f09f1 0x1c7439c8125141d) (w 0x5b40ca818d0dc6 0x28a61dc8416944f 0x1c02515c51f0a7d 0x62c0c386e31446)) (q (w 0x28b6015841c9447 0x28be2c284e10a79 0x1b2a518c35b0a11 0x13a41008a338582) (w 0x16ec1b0853d0a82 0x24d41df4a358a4e 0x28de2d3877a926b 0x260e297832f1305))) (q (q (w 0x101422f836d0965 0x20ec33988bb10de 0x12ca51cc6d10d9e 0x19cc344840506e6) (w 0x10121b9c67d1176 0xdbc1bb84b31146 0xdbe51c837308be 0x133a17bc01905ed)) (q (w 0xdce4bf8585039a 0xe3c1ca89f90a81 0x122c24682ec86ef 0x228e0b9871d0cfb) (w 0x1ce24fbc9f70e71 0x118c1bd84b702ba 0x20ec45d866310de 0x117a4fcc32f0d9e)))))))) (q (q (q (q (q (q (q (w 0x13241dc85090652 0xbdc1bc4a3991a2 0x178c35542f786f6 0x28f611886ca9477) (w 0x106c20a80cf07ad 0xb5c27089d0947f 0x145a4e8c9fb0a7e 0x139c26c45178d52)) (q (w 0x2442521c2fd1483 0x29162c285ad09c2 0x280a523c2fd09b1 0x19a41df4a4985ce) (w 0x118c17287390262 0x1b3c4fc88bb0722 0x1e1c297832f1306 0x132452149f98efa))) (q (q (w 0x293606183be9497 0x1e2c527ca4b0a49 0x10ac4fc878914a3 0x14f2529c42f084a) (w 0x14fa52ac3170626 0x7ba52bc541063a 0xd642a08a5983f6 0x13242848a030682)) (q (w 0x1e245298a5b916e 0x10bc22e836b13f2 0x1e2c474842b084a 0x183c34a49f98f1a) (w 0x13f406181b5077e 0x19e434e899508be 0x117a307c5ad0d82 0xbda34ec995149a)))) (q (q (q (w 0x1a7433f866106ee 0x182417286550cd2 0x1df43c3860f0a26 0x25ac4fc4377865e) (w 0x292451c46098f1a 0x150a34ec45d0992 0x149c3c749f98472 0xf641ee82ed0b5a)) (q (w 0x24d45218a498a22 0x30c26283930722 0x21bc23184fd0966 0x20ec45d892d0d86) (w 0x14bc19789830d9e 0x1e1c2888a510f12 0x2ba526c3f30efa 0x137c37180290046))) (q (q (w 0x12d4184839502da 0xd6434488df0966 0x142445d834106be 0xf4417684c91472) (w 0x182452688d1078a 0x29463c58a4b0f16 0xe4449a83dd145d 0x12cc061838f0726)) (q (w 0x206c45d886f08c6 0x260c36886cf1076 0x29443c4852f065e 0x1df43c383f3149a) (w 0x27c21eec6090f1a 0x14941748a2f8992 0xdbc1dc878b0a36 0x293630483dd0f02))))) (q (q (q (q (w 0xbcc204801506fd 0xe4c1c8899b14a3 0x118c28084b30096 0x22ec496866310de) (w 0x1b44367883b0ce6 0x29343c4852f065e 0xdbc3a987870a22 0x293630483dd0f02)) (q (w 0x234417384c91405 0xee43c5845d06d6 0x6d42814a5386de 0x29442eb804b14bb) (w 0xe4432688a70d2a 0x21bc23184b30726 0x19cc45d892d0cc6 0xcbc36886cf1076))) (q (q (w 0x293452987890a5e 0x1e041b783bd0776 0x1d4c3be878707ba 0xb8c17b43dd8c12) (w 0x176c3348655077e 0x11c00c80c30006 0xde41bd846308be 0x12cc343865d0cf2)) (q (w 0xefe11c854085ef 0xf763c6896b07b9 0x152a304c4c90a11 0x292c3c44a4d878a) (w 0x29362b18a4c94a7 0x178252fc5650a99 0xdf41bc8049002a 0x28bc420882094c3)))) (q (q (q (w 0xb9c17484e70ee6 0x102405f83c09083 0x5cc39c4a63880a 0x1494273882094cb) (w 0x299c27e878894cf 0x6d453182ef06da 0x193445386950cce 0x14443be87870726)) (q (w 0x206c1b946678f16 0xc3417243738da2 0x298c1dc866911a2 0x1e2c3be8787080a) (w 0xbb41e488d085cb 0x29a6177882094c7 0x234209ec13d11bd 0x1422535c3cd1496))) (q (q (w 0x1e2a536c51d067e 0x1e0c297878914d6 0x29c615f800c94df 0x26ea539c2390a89) (w 0x286a3aac75501f6 0x8e416b49bb81c6 0x2996532871c9437 0x94c0e6830d0d31)) (q (w 0x16142c48a0903f2 0x1d4c3c385ad0b62 0x298a34cc8490f1a 0x299c2738609067e) (w 0x2bc3714a099042 0xe540b6805300ae 0xc0425984b511be 0x149434583190626)))))) (q (q (q (q (q (w 0x1014304850f0ce6 0x13241dc83d308ce 0x146c52a4a7585de 0x1c6c53a8a2f11a2) (w 0x14bc3c484c91412 0x1e0c3c588490f02 0x155c1724a7787ba 0x1324504869905de)) (q (w 0x21243c087830f1a 0x94c2f142e58f16 0x16140e6869b0a2a 0x25fc1b985ad0b62) (w 0x1b3c36186d11036 0x155c33383be839b 0x1e1c1728789039a 0xf743c6836b0ea6))) (q (q (w 0x1b4440d86730f02 0xe3c36786c3125a 0xe5437183910726 0x29dc41d886f0966) (w 0xac450d41cd9092 0x1b0c4bf85b104fe 0x27e2172c16d0d9e 0x1b4440d858509c2)) (q (w 0x1e3c23f8a6486e7 0x212453b882b039a 0x2ba0e6c3dd0f06 0x4244bc836900aa) (w 0x105420e88230eaa 0x280438089a109aa 0x4261e6816d14d6 0x155e49f813f0931)))) (q (q (q (w 0x1e2c1e681090a95 0x20ac2d482e50aaa 0x20ec43784b3071e 0xb9617e84148213) (w 0x155451a889f1046 0x1c043c583cd06e6 0x1b8c084878f1402 0x21bc259838f072a)) (q (w 0x1e34537883b1056 0x4261ee8783039a 0x7362d888650969 0xdce51782e911a1) (w 0x4263c6896b0211 0x175c23c81210e39 0x10c4bc808905da 0x237c39c811f06fe))) (q (q (w 0x10544e689bb05de 0x1d4c3be89f3082e 0xba42ab4699883e 0xf34468834905ce) (w 0x5a41b886988aaf 0x1ce420b80e3096e 0x5b44e84699883e 0x144c15888a70d32)) (q (w 0x1e1c2d685b10a22 0x1ce4215842f0efa 0x1b4440d860b1072 0x21bc33186cf0d86) (w 0x105417e852f1076 0x8ec3244699883e 0x1a642aa85810a9e 0x1de42ab87890a5e))))) (q (q (q (q (w 0x105c4e680e311be 0x16a43c583cd13e6 0x1e0c474841f095e 0x1a663c6810907ba) (w 0x10543aac2fd113d 0x1e3c3c58865879a 0x1e0c474841f0d32 0x1e344b5810907ba)) (q (w 0xf762d0877a8213 0x119c53a8a670c11 0x23a43c083730d33 0x137c18b84da9377) (w 0x1c0d781c293a3 0x22dc1a4824703de 0x152c12d85b50c12 0x132444f89d10aa6))) (q (q (w 0x17144dd869913e7 0x1e2c47487810212 0x26ee4ee84b48d33 0x1e244eec5a50ef5) (w 0x1e0a34cc1090d32 0x42434c8a65946e 0x299e28d8a5a8d33 0x216a537c3090835)) (q (w 0x59253ac31b0642 0xf344f9487390e6 0x16943c5878f0f12 0xa1c13c49f38b42) (w 0x4244f9877a94ef 0x3e446f46998d32 0x1a6453249f381f6 0x288c39c41098212)))) (q (q (q (w 0xc0447181c28d33 0x28262648a0913a2 0x288e1908a270985 0x128c174899d1411) (w 0xb9c51187729413 0x182c41c82e9133a 0x212450487890a5e 0x4243c2878b0946)) (q (w 0x1a642614a098ef6 0x139c41083b9062a 0x21243c0878d06e6 0x125c25182e9133a) (w 0x128c1748a0905ce 0x1a663c581090f0a 0x1a64504c4e70ee5 0x128c17482e7133a))) (q (q (w 0x1a6608487850f16 0xd2e1a5800b07a9 0x1a62511c60d0369 0x284a34cc78f07ba) (w 0x10ec4384a27875e 0x14bc5294a659426 0x28261738a0894a7 0x291253cc0e31451)) (q (w 0x1a62522c6c31036 0x29ee084878514ca 0x125c53ec3cd05c9 0xba421d8a7b031a) (w 0x1a643c584a305ce 0x21c234cc1090f0a 0x139c42d4a7b94ea 0x212439b878894ff))))))) (q (q (q (q (q (q (w 0x122438e8a6514f6 0x1e2c25184730f06 0x1cde34c81090f0a 0x14bc532ca7f0f11) (w 0x47406280e09503 0x180c4de40c58236 0x2a043c685771076 0x1e0c3c584a30982)) (q (w 0x1e1439b869908e6 0x29e42304a838212 0x1ce409384f914f3 0x12fc0b686cf1176) (w 0x11cc3c184890e3a 0x128c39b84c11502 0x1e0434c81090f0a 0x59239bc78b1506))) (q (q (w 0x25ac39b4a17942e 0x11cc3c18a370f1a 0x42608487850d32 0x1a6623e847905d9) (w 0x70a2f4c5e91075 0xc626d84d90062 0x1474284473793be 0x28de27782ec92d7)) (q (w 0x2a06220843705d9 0x291a541c4eb09b1 0xc544f14a4789d6 0x112c1764a8589b2) (w 0x2a263808a8788a6 0x13944f283ef12b5 0xfac1b088129517 0xba4277895a9027)))) (q (q (q (w 0x2a3628e853c92b7 0x1662547c1d70d95 0xcfc4d84a918522 0x29e653c81649363) (w 0x284a549c56b0d95 0xe3c2a14a9585d2 0x29ce53986e2952f 0x2342546c99d1519)) (q (w 0x132418a8a85081a 0xdac2728a999042 0x2a76084878b1537 0x12d425989fb11f1) (w 0x27ee18b841491f3 0x1cda54fc4e50211 0x149434e4aa18992 0x42454f8aa09547))) (q (q (w 0x296a552ca9d0f16 0x2082292c4eb0a4a 0x2842553c3150642 0x1df417b838f072a) (w 0xbde2e285cb0ea6 0x107c3c4832f07e6 0xc6c5044a11953e 0x1dbe3b787809553)) (q (w 0x28463c28aa51422 0xbda555c52b0d95 0xdda17bc789065e 0x10c4216860f0a22) (w 0xa443804377865e 0x172c17b8377085b 0x15542cc83f30b8a 0x1e243c78a9f0b22))))) (q (q (q (q (w 0x279217bc76f0212 0x284417b83778aba 0x2a943c281090f16 0x954068824685ef) (w 0x183e07281648863 0x12d434888390e72 0x1c0420f8a010ef2 0x2a044bc811f088a)) (q (w 0x1dbc3c583cd0212 0x28463c282f70f06 0xbb2556c3671501 0xbf44ed8aaf86c2) (w 0x13942c8855f1563 0x1e2c3b783cd082a 0x27ec44f4ab38212 0x15742c8876f079a))) (q (q (w 0xbdc3c18a111566 0xbde084878b154a 0x1ab24fdc36b1531 0x2a6c3c4852f1402) (w 0x1e2c08484450e02 0x1ab620f82f70f0a 0x29724fdc9fb0f15 0x266c326804b0d2a)) (q (w 0x29444ca83930722 0x19d4340892d0966 0x20ec36786870cc6 0x1e24297832f0bda) (w 0xdbc1dd8a9f13f6 0x1e1c2cf86ad0f02 0xbdc3c287530efa 0xe3c539404b883e)))) (q (q (q (w 0x20ac27284b30302 0x167429785ed0d0e 0x2ab446887010f12 0x4241e68441088a) (w 0x1e0c20f82f70f0a 0x12ca1b7c78b0096 0x292420243bb883e 0x144433384fd06da)) (q (w 0xeec1c783910a7a 0xdac5548a85098a 0x1e3c2ce8781083e 0x19d449687890a5e) (w 0x20ec36786870d82 0x1e242ce852f0bda 0x12c1b78a9f153a 0x12e17b87850f1e))) (q (q (w 0xdac54c836b0a49 0xdbe22e878b0212 0x1e0c44f83211531 0x1e2c025836b06de) (w 0x4242ae8a3486df 0x2a02025c78b0096 0x280454443bb88f6 0xbdc3c2804b1056)) (q (w 0x1e242978109083e 0xdbc3c489dd06de 0xdbe50a85928097 0x12cc2d6838f1221) (w 0x14962cf86870d82 0x14bc5298aa30f11 0x155429286790bda 0x4241b584e513ca)))))) (q (q (q (q (q (w 0x167c02582f70f16 0xc3c1bc46678f0a 0xf6c06189350726 0xcbc4c18513132a) (w 0x16b4288869d0f12 0x198c34085910aaa 0x1e1c2f6883b0d82 0x4243c5836b0efa)) (q (w 0x1e142cf804b05ee 0xc3e54f87810cce 0x14bc333caa10f11 0x1e2c54f830f0d5b) (w 0x28f2187c04b0212 0xe542a286e303ae 0xc3c3c74787871e 0x12c2c88108861f))) (q (q (w 0x1e2c1b5869c9223 0x16b4288883b0d02 0x1b0454f89110aaa 0x1a7617b859f0bda) (w 0x149429e83f51385 0x1b042cf85ad0a22 0x1a743c4832f1306 0x20ec33189110aaa)) (q (w 0x1e142cf82f70bda 0xc3c54f86ad153e 0x1e3c02581090f16 0xc3c5358782861f) (w 0x16442af8ab10f16 0x4241e6841509ca 0x1e2c18787830096 0x12cc213842c861f)))) (q (q (q (w 0x15842d685110f0e 0x2a7c2c885990aaa 0x1a1c360830f0f02 0x1e14084878b0bda) (w 0xbde3c7804b05ee 0xbdc29784e50ccd 0xbde3c581090096 0x2a3a187c06f0159)) (q (w 0xfd629e85430a3e 0xbde3c783dd05ed 0xbda1eec5290b75 0x4243c5804b06ee) (w 0xbde2648a468097 0x16642b083f50ee5 0x2a544ce84ef0b22 0x1e2c251844d05ce))) (q (q (w 0x21a2216c1090096 0x113421685258aba 0x4243c5804b0946 0x42619486bc8097) (w 0x19bc33c840508be 0x199e28e82ec885b 0x1dd234ec30309b1 0xcec17646ad80f2)) (q (w 0x195c17082f48f0f 0xb8605e85e10cb6 0xee4236811f0ee9 0xe241778079080a) (w 0x7fc0f74657870e 0x1dd62b685948cb7 0x20be182882f0835 0x21a6049809111bd))))) (q (q (q (q (w 0xcde4538659066d 0x1014203801b05c1 0x28841c5401b809a 0xb861818887105e) (w 0x196607181690e71 0xc0c17080cf0835 0x1e432c42e19416 0x1a24522868a9223)) (q (w 0xba417c8a3e9387 0x27ee02b838893bb 0x1c02508c3470a1e 0x107c219841b13e6) (w 0x28f619d896a9443 0x28ca35cc6b90969 0xba42484a33858a 0x291e0798168948b))) (q (q (w 0x237c46883cb05d9 0x70a183c30705f6 0x1ac42714a498052 0xd6c4a344e38c9a) (w 0x155c09e84988c9b 0x274c23682e705d2 0x4f61e6834311a2 0x118a2abc4e109b9)) (q (w 0x4dc358c83b0d02 0x294e1a3838894a3 0x206252ec55f0a95 0xd7429e48198676) (w 0x29ae1cc84e5110e 0x29ce025877f1502 0x10341c34a898ede 0x1372206c33b11a2)))) (q (q (q (w 0x164c177827f1276 0x115c074855f0812 0x234249dc7810e02 0x28f417d82ed07ca) (w 0x1de2547c4c91042 0x19bc34886371276 0x291c3bc493b8d0e 0xe2439c80791533)) (q (w 0xbb41cc853d06ba 0x1a4441c893b0896 0x1e04025877f096a 0x1e2c272878514e6) (w 0x24ee1d389f88897 0x2aa422589d70dc6 0x2a24025877f151e 0x112e27287850f16))) (q (q (w 0x2452539c33b070d 0x13bc3b949158732 0x211a544c2ed073e 0xe7c4a5497792ee) (w 0x2a6e2728aa09297 0x16442cc856107e9 0x15840eb8aaa87eb 0x166429e85430ee6)) (q (w 0x152a54ec4e513ca 0x2a6c54e4a9f8792 0xe644be8a88953b 0x1dfc2258a9b153a) (w 0x2a72225c78b0096 0xbb254ec78d083e 0x2a741cc839f12fa 0x1dfc3c5844b083e))))))))) (q (q (q (q (q (q (q (q (w 0x251a225c78d0096 0xb3c2c94a9d94ea 0x150a550c4ef11ce 0x28d44a34aa383ae) (w 0xddc2ae8aa10aba 0xdde3c5878d0896 0x112e46f802909bd 0xc0c44388290715)) (q (w 0x1a240bc84b49053 0x21a445d87390dc6 0x26ac1dc83d108be 0xcf419c89f30f06) (w 0xc0c44388330652 0x1e242ce82eb083e 0xb9c175840d08b6 0x12c3bf878b0f0a))) (q (q (w 0x10363c783770afa 0x292c4da8a390f05 0x1e3c1b9813d149e 0xf3432c89aa827b) (w 0xe2c03c813d1052 0x1a1c41c86790606 0x1c0450084b50d22 0x1e2c3c2840d1046)) (q (w 0xddc2be804b0efe 0x15e453b413d883e 0x26ac071840d8ef2 0xfb431b854f0476) (w 0xbb43488701078a 0xe641cf84b31046 0x1e2c3c2813d071e 0x107c1bb804b0efe)))) (q (q (q (w 0x19660798906827b 0x2a3c1f2832108a9 0x2aa422a437386e6 0x27621b9c37307d6) (w 0x1dfa434c32113f2 0x15f43c5804b06e6 0x245209ec13d06ee 0x1dfc50582e1078a)) (q (w 0x112c1c542e18096 0x284417683070796 0xc1e46884c9147a 0x167c230801b08bd) (w 0x1a1c3c1866f0cf2 0xe3c1cc84b314c6 0x13dc46883b9060e 0x12c3bf87530efa))) (q (q (w 0x15f447488490f02 0xc1e12b82468037 0x14ac1b9c22f0a81 0x20e454c87388797) (w 0x1dfc1c580790d22 0x2682225c4b50096 0x270c2aa854b09aa 0x12d43c787890b3a)) (q (w 0x253432b444b8896 0xee421687830792 0x1a1c41c866f0896 0x12c3bf84b50d22) (w 0x10b63c787890b3a 0x1c741ae869911e5 0x1ce411c81730a82 0x2704204444b870e))))) (q (q (q (q (w 0x195e17786870cde 0x19c42a586c313d5 0x23e420484d50a22 0xbbc39c89bf13f2) (w 0x1e3c3c4859d0cae 0x195e3bc89d70dc6 0x16cc13f82b105ad 0x23e427085110b16)) (q (w 0x1ad439c89f90472 0x19cc33786c30d16 0x195c1dc84050ce2 0x275c371844b05de) (w 0x12c3bf842d02da 0x15f447488490f02 0x1e3c00d87890b3a 0x10b627489908037))) (q (q (w 0x26943c186990e39 0x1ce44df877b0cb2 0x112e34888390ef2 0x1b8c4eb838f0966) (w 0x12c3bf801b074e 0x6e2be88e90f02 0x12c3bf839f1081 0x20fc0b446578cde)) (q (w 0x1a1a338c739137e 0x1e042be84b50cae 0x6c2be88e91092 0x19ec0b5465785c2) (w 0x156a3a9c13708c6 0x156e3718701007a 0x6c32b89d71402 0x1e2c3c2813d05c2)))) (q (q (q (w 0x6e1bb804b0efe 0xf343c189f70d59 0x1a4441c8911083a 0xe1c02c8a21096a) (w 0xc0c025877f0716 0x1c0209ec04b0efe 0x26ac41180e3081a 0x18dc2a7823b1416)) (q (w 0xbb43488563078a 0x4f41c78399096e 0x12d209ec04b0efe 0x4f43c088e90896) (w 0x228c39c413d8afa 0xf34479413d827a 0x244420d8973153a 0x288425a86911072))) (q (q (w 0xbe41c5838700b2 0x1dfc09e839f05ce 0x19bc33842e18096 0x12d434886871072) (w 0xb843c0884911d2 0x1dfc09e839f0afa 0x275c2ad42e18096 0xe7c1708a0110d2)) (q (w 0x1dfc1bb801b027a 0x6e3c587850096 0x23da09ec4e50d39 0x7ac28142e185de) (w 0xdde27284dc83d7 0xc0c20d80cf1415 0x34c06589aa881b 0x13b414985988897)))))) (q (q (q (q (q (w 0x195e17d8a828ab7 0xbb2338c1cf0385 0xd741c346ad86c6 0xbe41e88414907f) (w 0x212615f815a9083 0x23cc19088210f15 0x284c261831508ea 0x6c54a861b090e)) (q (w 0x205a434c04b0efe 0x21a2451c2f9105e 0xab2434c01b031a 0x25bc3b9487b90f6) (w 0x284c190831511a3 0x282246fca950c36 0xbe41c388e98686 0x12c3bf8a950c36))) (q (q (w 0x125a47cc01b1426 0x128c1738869152a 0x1dfa434c01b0f16 0x128c173804b11be) (w 0x237e434801b0f16 0x2a2247cc8f910d1 0xfd617384ef07ea 0x1ce421480e704c1)) (q (w 0x1e040b681930e02 0xe1c1c482ef00f2 0x1e344748a950c36 0x128c47c876f07ea) (w 0x237c261878b10d2 0x12c3bf8a950c36 0xc5447942618036 0xc5453a88f287eb)))) (q (q (q (w 0x1a3c3bd476f85ce 0x130c28d86be8ef7 0x186c3c584a30ede 0x6c025877f152a) (w 0xbec47946bf84c2 0x1e2c25182e70d7e 0x12c3bf8a950c36 0x6c13084730036)) (q (w 0x28cc1b385ba8037 0xc84278858d05da 0x15ac2cd404b87d6 0x14a411a8a150d96) (w 0x2a4a130c53d0a86 0x28cc2a085bb045e 0x14a450a85948947 0x98427884a30b6a))) (q (q (w 0x1574294836e84c3 0x984025878b0a7a 0x174c3c785d50f1a 0x128e1f6859286df) (w 0xbb235fc81306dd 0x21a61b085bb07de 0xc7429a84f11466 0x1b2c2b585ba863b)) (q (w 0x14fc4c8822f1466 0x14a450a85988a6b 0x1afc18ec31d0a6a 0x1e3c2ea878d06de) (w 0x164a1b7c7850ba6 0x8d450a86cb0ad6 0x13943c64535845e 0x284a35fc01b0ba2))))) (q (q (q (q (w 0x237e2e8878d089a 0xd9c0c6856d092d 0x1b2c46f84c30b36 0x150c1178235142a) (w 0x1e341b786bf0a7a 0x289c00d878f0ba2 0x16622cdc01b06de 0x3944c642d185a2)) (q (w 0x1b2e1908a128d7f 0x5ec39c89bf0ef5 0x1e0438084890e3a 0x1b8c197894f0892) (w 0x14f44fc87890a4e 0x16ea365c6cb10b6 0x267c532477b8aca 0x49c50785fd1176))) (q (q (w 0x222c39c871d0dc6 0x130c0b6818d032a 0xdbc3bf87830d96 0x1a92365c59b0036) (w 0x289c36546a58cc6 0xab21b7c01b06de 0xd9c29e46cb8bd6 0x1dbc02586e385da)) (q (w 0x1e3c2ea878d07d6 0xe7c4a3477f8ba6 0x27923bfc77f0732 0xe641cf82ed0ad2) (w 0x1e343c7877f04c2 0xdbc00d85d50ba6 0x1dfe1b38a0c8ad3 0x1dbc2b48a130f09)))) (q (q (q (w 0x15a43c2836f0746 0x14943c547898b36 0x15a43c287891116 0x42420445258b36) (w 0x17fc45d867308c6 0x10a44de80e70bfa 0x1ce409388a30f02 0x1e340c981950e02)) (q (w 0x222c244871d0a4a 0x1e0c00d85bf0b7a 0xdbc2cd8789110a 0x1e141d185690f0a) (w 0x239a084c36f0ad2 0x1e3c2ea878d0a6a 0x1e3444f804b0ba6 0x6c2e9878f0baa))) (q (q (w 0x11c44aa404b8212 0x14962e8878d06df 0x149429ac4730f1d 0x42400d804b0f0a) (w 0x14961cb89548097 0x1e122b4c4e90a85 0x1e342ea85d10a6a 0x1e34130878e8a6b)) (q (w 0xb42130c5d50ba6 0xbb42e8878d09de 0x11cc23784710f1e 0x6c13087850986) (w 0x289c130c04b0212 0x6c3c785d30f0a 0x1c0614785988b37 0x166c130804b0639))))))) (q (q (q (q (q (q (w 0x6e084801b0a6a 0x1182025c3ed0ae5 0x33c0cf4109825a 0xc0c4264261805a) (w 0x14d62a787a0863b 0x16ca2b9c4c90a1d 0xf94419459b8576 0x1c764a883050836)) (q (w 0x1e4229ac5550a69 0x4cc2f047838b42 0x169c4f64785825e 0x121c24182ec8f13) (w 0x1e3e1d688cc8f1b 0x228e007800d0eb1 0x19c2466c8210f41 0xc8446646718052))) (q (q (w 0x14c43bc48cd862a 0x233646688df8f3e 0x152a451c0091145 0x1de2474c3ed07ca) (w 0xbb451e87950a66 0x23343d084c911d2 0x132447448cd91be 0xe661cc82ec91bf)) (q (w 0x235247cc3eb1285 0x2a344aa48d581ce 0x14742a04911888e 0x2cc0ec80249287) (w 0xafc451494d815e 0xc944d449b58586 0x1d624dec0b703be 0xbb24e0c0930122)))) (q (q (q (w 0x237c54289c38642 0x15fc2d649d78992 0x16b609686cc8aff 0x2766144828d1145) (w 0x27ae09384a702cd 0x11ec4f6c2fb05d9 0xf0c42a839893e7 0x1543b589d3004e)) (q (w 0x112c4438303071a 0xe66427891f115e 0x1d324e9c17f0e2d 0x247c4578951079a) (w 0x24c1c549f7909e 0x1ad44764a01860a 0xd1440983869423 0x27de01389f69427))) (q (q (w 0x28564b788130829 0x106a510c94b05d9 0x2842513c41504c2 0x9ec2a7862d0aaa) (w 0x13743b581b7019a 0x20cc1438321004e 0x24841f5892305da 0x2a0441180e30e9e)) (q (w 0x1d341e688111356 0x213c2e68339068a 0x22bc48f83030e8e 0x221c4098a269423) (w 0x284448f88af0606 0x27dc1e7876a9467 0x28cc26f84cb142a 0x24fc48f8303071a))))) (q (q (q (q (w 0x22bc4278a110732 0x221c1b08a208733 0x27de48f88af1422 0x27dc1e18a131415) (w 0x247c45783030732 0x6dc4134399909e 0x209e26c84df09c2 0x18b426e86b51271)) (q (w 0x3340d18279128a 0x209c265854f0476 0x10dc49087f9050e 0x17342e1843907da) (w 0x248c20f80e3142a 0x12841818a0b1426 0x22bc4d5884f0732 0x6dc4464827923e))) (q (q (w 0x1fe426e82870b12 0x15541768a810642 0x170c49f854f0672 0x248c20f80e30b9a) (w 0x3e449080cd0896 0x209c41980270ed6 0x12841818a0b1426 0x22bc4d5884f0732)) (q (w 0x204c443444b923e 0x136419082ed0672 0x2854413844b0996 0x247c45783031416) (w 0xf343fb444b909e 0x1284457884f0896 0x3340d143998732 0x11b41f38aae8347)))) (q (q (q (w 0x173612d82468897 0x106a3b5c5530a96 0x16ba413c38b1062 0xf342a948318a2a) (w 0x152c12d8552909f 0x91c2a9488d879a 0x251a446c3cd111a 0x105c4bc88af862a)) (q (w 0x7540e1491f883a 0xab2490c4d909be 0xf9420d463b8c76 0x140a491c30512a2) (w 0x196c2844939898a 0x1a7c28049f78a1e 0x284619084dc8d3f 0x112a50ac30309bd))) (q (q (w 0x28861c683890626 0x1242519c3031241 0x26aa51ac5bb06ce 0x209e1818941104e) (w 0x137a51cc30309b9 0x106a525c0290056 0x79c4814a4f85fa 0xc5c1c54a6383c6)) (q (w 0x136a532c39f0ee6 0x7442514a7789ca 0x128e26d80310e6e 0x2a0e11e82b50551) (w 0x186e26184830c35 0x2552544c35b0711 0x2a3e2618a8d8efe 0x222a508c2fb1421)))))) (q (q (q (q (q (w 0x239c3334a9385f6 0x2a66277853c952b 0x164a550c8590b29 0x2a844e1c8591386) (w 0x15742a6854b01aa 0x148418385ba954b 0x2a844748aa49557 0x15342a580d51556)) (q (w 0x3544e14aa58aba 0x270e474854d0a96 0x2aae285835d0a1d 0x1474284834103dd) (w 0x270c55582470366 0x270e2a6854b01aa 0x2ab603f808d0db9 0x2ab43a0807b0dd1))) (q (q (w 0x236e46d801a955f 0x101a558c08d11c9 0x2da559c0f30af6 0x4943914ab580e2) (w 0x1f6255bc7a90e82 0x2a8255cc7990af6 0x15342a580d51386 0x24c6498860a9387)) (q (w 0x2a8600680090c9d 0x3c00680090eb9 0x11a41f383d68ebb 0x2400686469577) (w 0xfa43144abd801e 0xd8c2964abf8a9a 0x1622296c53f0a86 0x274418546b98d72)))) (q (q (q (w 0x2b0e26484de9583 0x137a562c4c909b5 0xf9c1ea4ac785de 0x15c61f785709593) (w 0x150a565c0390229 0x10cc38544d789ae 0x26742a14acd8fde 0x2b4632e837a959f)) (q (w 0x6d2569c51b0a7d 0x2b5e2f18ad58d2e 0x16ea1bcc32f06f1 0xd9403b4ad98aba) (w 0x266a1b2c0ad016a 0x236256dc3310656 0xba424b48d98aaa 0xec41764add85ce))) (q (q (w 0x7fc55e43ab8756 0x244049864695bf 0x136418988e295c3 0x452571c4f309b6) (w 0x2b9e0c78ae5807a 0x2822574c1950985 0xb5a575c2e9133a 0x295a576c1d1039e)) (q (w 0xbb2577c529045e 0x169439e4af187d2 0xb144344af38e96 0x422577c52915de) (w 0xa2c2c941098b4e 0xe3c2f44af58ad6 0x1c06278870095ef 0xa3c2c9855d0e99))))) (q (q (q (q (w 0x139457a8abd09e2 0x2be6197874495eb 0xbb257dc32f08c5 0x17c5034afd8766) (w 0x13fa57fc8b70c12 0x2c4fb4b0183d2 0x1584582c2471607 0x2c1e264854b0aa6)) (q (w 0x2c12584c4c91479 0x1c6c1764b058992 0x132417d8b091617 0x2c3602f81ee9613) (w 0xc5c185891f14b5 0x33458681af0062 0x132400380d501a2 0x296a587c5071612))) (q (q (w 0x91a588cb090a0e 0xbb41e4854b0ace 0x191c1808b11067e 0x2c3e02f84c9161e) (w 0x2c46185800707a9 0x2c4e18483d10c8d 0x2c46176833f1621 0xc0450183d30c8d)) (q (w 0xfa45898b1105ce 0x141c02f8b0f0aa6 0x191a283cb090992 0xd2e1a583d30692) (w 0xc041a5851b13e1 0x142c58482e905fa 0x2c2c26485071556 0x141e26485071556)))) (q (q (q (w 0xf142a585671609 0xc2c33384c907d2 0x141c3048b09000a 0x143c32d8608960b) (w 0x141e2838b050992 0x150c582c1cf0061 0x141c4e883170626 0x277c55e45078992)) (q (w 0x182428781ff161f 0xb9c18a83010696 0x15842af8b090992 0x13b456f4b158a0e) (w 0x2c444f18aab0c12 0x13245898b1505da 0x141c2b0855f1612 0x2c1e583850695bf))) (q (q (w 0x2c1c1ac835d1419 0x2c1e283855f05da 0x2c3c26481af0061 0x2b7c583831509d6) (w 0x2b7e28384c90ac2 0x191c18084e513c5 0x152c2a68b1301aa 0x141c58484c915be)) (q (w 0x2c2b082468603 0x13244e185070602 0xbf41a54adf8a0e 0x2c242878aab05da) (w 0xfa42a98301000a 0x277a1a5c4c915be 0x73c28e82ed11ce 0x182455e84ed09b6)))))))) (q (q (q (q (q (q (q (w 0x15841a5805f03da 0xc0456f854d07d2 0xbb20f6c4c90a0e 0xd2e28e830189ce) (w 0x7b426480051241 0x7ba32dc65b0a0f 0x91a283c5070366 0x13942ba4adf81aa)) (q (w 0x16a456f854d07d2 0x7b441084c90a0e 0x2c1e003892095bf 0x2bbc2a04b09848e) (w 0x2c242a98adf0ea2 0x196c2838abd03f6 0x208426484df03aa 0x1c6c1a541d583da))) (q (q (w 0x142c0f688210697 0x1d420eac4c903aa 0x203a0f6c73d0b42 0x141e46487fb0baa) (w 0x1c1232dc12d0d61 0x1c32358c7b70852 0x1fe256fc4250852 0x2b7e56f8713084e)) (q (w 0x2bbe3ed84330e11 0x1f8a584c4330df9 0x1f2256fcadf15de 0xfa577c707084e) (w 0xafc55e4b0f863e 0x3ec08d4b118586 0x11244384037806e 0x8bc55e4b1385ce)))) (q (q (q (w 0x13944564b15846a 0xe8c1da8aae962f 0x152c06685cc9633 0xfa447483c5082e) (w 0xa3c1458abc8b9b 0x2c760ea874c9637 0x14b42c983ed1529 0xb9c5324a958b32)) (q (w 0x2c7e278852c94cb 0x12d2307c16f0c1d 0x1dfc5434b219142 0x8d411788a28eff) (w 0x1e541af83889647 0x1e40468975015e 0xd6c286435f8ef2 0x7840f4879f0a3a))) (q (q (w 0x59c30085e7043e 0x1de4112823912ea 0x5bc3c88125119a 0x2c963bf87030e76) (w 0x1e5411980250715 0x1e4046897506be 0xd7e39d877905a6 0x1e943cc85d312ed)) (q (w 0x1e6c0bb867d0d32 0xd7c592871f090e 0x107c3c8873b05ce 0x13724bbc77f0e06) (w 0x8e44ba4b25862a 0x2344198794964f 0x2ca639d877900f2 0x174c3cf8a750f49))))) (q (q (q (q (w 0x1a1c10f84b503d2 0x5a430085fb0bce 0xfac17683151652 0x107c3c8873b0ef2) (w 0x39c0bb8b2b919a 0x2a044aa87970f36 0x1c0c39d822512ee 0x10f43cb477f8efe)) (q (w 0x14324bbc3990956 0x2cb610f879f03c2 0x1cec4bb88130efd 0x1e6434c871e8eff) (w 0x25de0b38847024a 0x1dfc597c4e50b31 0x8cc451477f859e 0x11d438f4b31845a))) (q (q (w 0x59c42381250f32 0x14361b1850c9667 0x220c59ac94f0985 0x1e5c3ca879908e2) (w 0xe6425584ad094e 0x5bc30289ea966f 0xc7438f85d10b42 0xd7c24387a50f32)) (q (w 0x222c47c88d30e06 0x1e4421d843f129e 0x1cec59b877f0f46 0xb4c26183eb119a) (w 0x18242d6879e86bf 0x168430587a10bd6 0x1a3438f87990ba2 0x259c243847106ce)))) (q (q (q (w 0x130c46687a306b6 0x1d4a346c84d06d6 0x11cc46847538b4e 0xe1c19487530f32) (w 0xc5419080e71652 0x1a3422482ed0e06 0x1e443bc835f0f2e 0xfac39d8b370efe)) (q (w 0x1c0a1afc2d30986 0x16843cb884d144a 0x253c22481250ba2 0x11cc238871f0f4a) (w 0x1a3646687a308ea 0x19cc23089cb0811 0x17fc19583311176 0x5ac3a9830d0bfa))) (q (q (w 0xfcc42580e708b2 0x169c20f879d0eae 0x14d2080c101026e 0x11842d8823b0772) (w 0x21f445d86c30daa 0xaec0b78b330bfa 0x121c3d2871f0ba2 0x1e5c21d894f1116)) (q (w 0x169c1f587a30202 0x130c3468799026e 0x187c5964101966e 0x174432d860b065e) (w 0x12141b3871f0f4a 0x1124454835b090e 0x1e642d381010e06 0xd7c3ca808d0d1a)))))) (q (q (q (q (q (w 0x1de411284c3119a 0x2cdc3bf87a30f22 0xfa080c2d30e76 0x45c055832b8042) (w 0x125c1f880ab823a 0x1e5a198c36115ba 0x180c3408a7912f6 0xaac381863f02de)) (q (w 0xaec3cc8331024a 0x11bc38f823b0b42 0x120424182670f4a 0x204c4ce83ef07e2) (w 0x1e4416682cf0202 0x1cec59b8b230362 0x2c9c4bb410185a6 0x5dc25d86911072))) (q (q (w 0xcc405587028663 0x204c1c782e907e2 0xcc606e811c8157 0x38c07388550f2d) (w 0x14d6046879486bf 0xd7c4cb81690742 0x5dc25d86911072 0x126418f83310e06)) (q (w 0x1de416780ab05da 0x2c8c0d887a30f22 0x1e6c169873b166e 0xe3c3bf8101119e) (w 0x1c7a055c3611026 0x4dc092879908fe 0xd7c08d87028977 0x1c7a1afc31f01c6)))) (q (q (q (w 0x5dc0b987030662 0x2cdc18f835f10e6 0x14e4434435f871e 0x204c05584bb06be) (w 0x2c8c3c882cd059e 0x233c3cd82d30e76 0x1e52055c77f0202 0x234194835f8712)) (q (w 0x19e40b3846300f2 0x196e34886871072 0x105c3ca86c50711 0x59c0718079011a) (w 0x2341af468d82ca 0xd7e39d877900f2 0xe54362c2390dc9 0x14c441d46d5896e))) (q (q (w 0x1b543ca8337063a 0x105407c81ad0086 0xee41a88417139a 0x180c45d846108c6) (w 0x10ac381868d0bfa 0x12dc21988a1085e 0x1e4c2d3865b096a 0x1e8c3c887790f3a)) (q (w 0xb4c39d8b371646 0x1dfc08088cf0f36 0x1554133431d8156 0xaac2d880d70476) (w 0x17dc43e86c3028e 0x2c8206bc5a10576 0x35c2fe86890d1a 0x1a6444f871f0f4a))))) (q (q (q (q (w 0xb34167831d0f32 0x2cdc59187910ef2 0x233c3cd82d30e76 0xc76055877f0202) (w 0x193425a835f1049 0x1cec59b831d083e 0x404467879b05a6 0x270218ec0ab0efe)) (q (w 0x105420d8817019e 0x1e5417c882f0716 0x12d436a841f1142 0x1e6c169873b166e) (w 0x2ac3bf8101119e 0x46c0738702866f 0xbe418a83190f2e 0x1e404687950716))) (q (q (w 0x20e40b2816701c6 0xb3c18e83370d22 0xb4c39d8b370ef2 0xbec4b7431d8156) (w 0x14c4299879f0f2a 0x2cac071891e86bf 0x1e8417e8811079a 0x21bc1af883b109a)) (q (w 0x1a6423e85a1066e 0x12ec3cc871f0f4a 0xc7408f8137024a 0x2cdc3c88779044a) (w 0x233c3cd82d30e76 0x2ae055877f0202 0x1e6c05581790d89 0x2142055c73b0202)))) (q (q (q (w 0xfbc2ca41018a62 0x10ec47c431d888e 0xd7e0698aba866f 0x1b5a25dc4a70f11) (w 0x168454145f7801e 0x1a262558ab28cb7 0x283a346c4a5133d 0x129c42346c5895a)) (q (w 0x1b5e18d876e8dab 0x2c023b7c4ab148d 0x172414e477f8b4a 0x172616e8934853b) (w 0x2c7a271c4d309c5 0x168c4c14789835e 0x211e25589b6904b 0x262428c4ab11a9))) (q (q (w 0x277204bc097000a 0x14c43bf40998882 0x1d4e25387528eff 0x211a412c4a51049) (w 0x5cc39948478aee 0x15d42a648d18ff6 0x9c51648d587d2 0x140038140926b)) (q (w 0x208426489e08283 0x25ee1a18a2092ef 0x1be226bc4d70715 0x14224c1c7d7072a) (w 0x2962285c50b161a 0x265e45b860900be 0x267e2ee8a2309fd 0x24006800f0cd5))))))) (q (q (q (q (q (q (w 0x26de56084de8cd7 0x3f24e0c32f0a05 0x13a429649cb8196 0x1a8e351850293bb) (w 0x253a2b8c57107b9 0x119c20a49e1890e 0x288e0078aa0941f 0x24006800f0349)) (q (w 0x67e007819e944b 0x22be20b88af0839 0x236623088d90b61 0x20ec2f686810d82) (w 0x17b43694a2d8b3e 0x7543a546d38b3e 0x166252cc74d148f 0xa3c27685930096))) (q (q (w 0x1cdc25189568097 0x11bc4b144a389ca 0x3c37f496388e2 0x1a1237fc009001a) (w 0x29e6007800d0012 0x2a0e00780090341 0x3c00680090ebd 0x166440985429567)) (q (w 0x2b0611a84f11577 0x164a55dc4e51575 0x4943934add8a6e 0x2c360b386d51603) (w 0x16940f4869f0201 0x2b742dd469f8a62 0x13940184add9576 0x15742b58a22963f)))) (q (q (q (w 0x2aec1178ac115ba 0x17dc45a8aa08ad7 0xb1445ac00f144a 0x1cb2550c56b0582) (w 0xaa415581e9024a 0x2aee58685fd10fa 0x13c42c985b71321 0x1f9a2b5caa10ad6)) (q (w 0xab2550c7cd065e 0xeb41764ac18b4a 0x2c0609b8b0095bb 0xa3c14585291169) (w 0x289458f48b58ad6 0x15ac145828f1643 0x25664ac89cc8ad7 0x22d42b5822f10bd))) (q (q (w 0x3cc07287088ad7 0x9e445982ae916b 0x1e440f4879e964f 0x3c00488809653) (w 0x4dc38b4b2b801a 0x129c3a04b2d825a 0x14bc1bc44a7894a 0x2cce093872086f3)) (q (w 0x1c1439e80e70f55 0x1c0c0738796966f 0x5dc3774b39916a 0x20f436a4b3b82ea) (w 0x340084b3d843e 0x10cc2ea84b2967f 0x2d0e29888049683 0x2d160bc807b1679))))) (q (q (q (q (w 0x150a5a3c53103d2 0xf3448f4b49874e 0xc5c19088109697 0xc4c18d8810969b) (w 0x1c6c26a8810969f 0x24fc5a682ed0c9a 0x9ea5a8c3cd12f2 0x4943074b5381e6)) (q (w 0x2d5e0d1841696ab 0x9ea5acc08d0f99 0x179441d82ad042a 0x17f42ff860310fa) (w 0x56c038848e96b7 0xc451e830096bb 0x2d7e0dc82208603 0x141428e8957070d))) (q (q (w 0x245458f85990a7a 0x97c0d8856d09ca 0x15bc48a885a8adb 0x28f426a8a7292af) (w 0x255c28d893305da 0xc022b7c56f122a 0x6c42b6856f0992 0x15b62bd87e08603)) (q (w 0x255e29985310fa1 0x281c5b0c00b048d 0x169c43d8462940f 0x81c10180b290f7) (w 0x2d9603d874296c7 0x161a5b3c3430f91 0x156456b4b698b56 0x15fe2bf84b295af)))) (q (q (q (w 0x15b21a4c34910d5 0x13244dc486b8992 0xd141c449b9836e 0x4cc2eb4b6b8122) (w 0x2dbe272859296db 0x145a5b8c4510b29 0x13541c545178be2 0x15025b9c3a30a86)) (q (w 0x1b2c3054b75876a 0x1f6409b89948d97 0x21d25bbc3290686 0x130a5bcc4a90686) (w 0x15542d843a5874a 0x2dee2f686c10a9a 0xeae26184830755 0x25f25bec4870892))) (q (q (w 0xfa41ea4b7f883e 0x13ec2314b818aa6 0x28144ce44fb8b66 0x23625c2c9931707) (w 0x1c9246cc6c31176 0x264a5c3c12508ea 0x21fc0b54b898746 0x1f625c6c2ad1717)) (q (w 0x3fa5c3c137170e 0x95408b83310042 0x175a5c7c24504b2 0xf434c4b9181de) (w 0x91c06680c7022a 0xc443254b8f971e 0x1141f180bb002a 0x12d425b85b106ae)))))) (q (q (q (q (q (w 0x5240a3816702ca 0x17e4301886f0d82 0x494155863f0c72 0x174c25085a10576) (w 0x128409b88728177 0x13a456943e38ba6 0x24162aa89048c97 0x1a32569c02f01fd)) (q (w 0x72c2c34b938cf6 0x3bc02285d6972b 0x4944d2816701d6 0xe642398874808b) (w 0x2e662778ace972f 0x1d8a5cdc5b50b21 0xc444534b9d858a 0x12dc1f0804506ae))) (q (q (w 0x21bc0a38149096a 0x11609285f90c06 0x2a542cc83ed0d5d 0x51e272885f16de) (w 0x22dc4e18511121d 0x208451e84a28293 0x14443bf43578992 0x248438d89ec87c3)) (q (w 0xbb2251c4c9147a 0x17e62a088e706ce 0x18fa0a4c4c90291 0x168409282ad008a) (w 0xc0446a40458ba6 0xc0626483e90a9a 0x1f82357c92704ed 0x243e4c6823b0602)))) (q (q (q (w 0x11439281851672 0x1d843ee87bd02da 0x1f6c1cc87e50f2e 0x14442d949278b96) (w 0x1b045bb8609131b 0xaa431f86390d02 0x1eac2d083010476 0x14c43ef87e50ba6)) (q (w 0x1f843c085330f92 0x20e436a4b9f8fb6 0x2ddc1a186830fb2 0x2ddc31782769743) (w 0x1f9418085730476 0x8542e587e10c5f 0x1eac3cb8b9f03c2 0x1f2429887df0fb6))) (q (q (w 0x1c925cfc7810a66 0x1ef40b68185008a 0x1f6c1cc87610fba 0x8e41d380b2808b) (w 0x15cc4fb86eb00a6 0x86c5bb807900f6 0x18f431f85e70d02 0x1324180823b0552)) (q (w 0x1f7c3d587e50b42 0x1e0429987c90a62 0x239c5c74ba38fc2 0x1bac34c83010472) (w 0x1c940b481790fc2 0x4dc09286030fb2 0x9b41548b8d0c7e 0x1145d1821904d2))))) (q (w 0xe643d587e50b42 0x1f2429887df0fb6 0xa1c38487810a66 0x1e5c3f18743173e) (w 0x4db 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,770094),(14,127242025229758921382625287),(18,109412682498185),(24,15571108008),(27,65289927187896921448718471),(34,304928560875894903384829062903610084769823),(37,1135044011536842921),(39,126033247002113479417102347),(46,114363102093451),(75,13825605775),(76,9187568539678377894089),(85,1450038),(93,20771215915279992755492794126762762269),(98,534854176828936409132123234440),(107,69289822828910869462437613494195167258),(128,11142315338119512449038),(132,12765570287405265018909),(158,136904366022863),(160,10470252679),(163,138555176714416),(164,7707932216978113157462534891978812),(171,12684796050),(207,6641602578041531351174),(208,94018043199622),(209,98416425255046),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,2900067),(222,1324083581899038726),(223,1324087979945549830),(225,11275657350),(230,2596457951153752739106110197694496),(234,16309379102),(245,896305464738879200474060775435),(246,16912441374),(247,11544125578),(288,30225137972940911122120722),(289,1378133375302656018),(291,12081062034),(292,16241819827),(304,116009685147786),(310,5111781306087448100280680426373162),(334,304551687959880161493180997646),(335,10551974489564368805902),(360,136904768684193),(368,113808983597127),(370,118761685926089),(378,1468216364308684806),(379,1121529913650372809),(384,9298276039463636951218),(387,12685041810),(391,53199119357155448965939336),(398,136904298897592),(405,900812294585450633),(408,65288783476248604570755208),(411,123709756743895),(420,71032472540145679284093014),(421,1094505017351413986),(427,1121529913650512079),(431,16242073755),(434,435806883542358030672054009992),(439,136904298946777),(441,15839396013),(443,16711729318),(444,100949253964441708053258310),(460,1835103),(466,1013428677307007121),(469,1013428674152865937),(477,1139547609621012695),(479,15839395985),(480,1522266157712302098),(483,118211795427475),(485,13960323245),(494,139104597016749),(496,13356510121307851415599),(497,309514329630138465305336471574),(500,133605831123122),(506,70730204205267426326708425),(518,118761685901459),(534,1933481),(536,12416606363),(548,123709622419609),(549,986403230916870298),(585,138553499271324),(586,1094495120471548054),(590,12987043809579334107159),(593,133606435053702),(595,13825204315),(596,14362984543),(605,1558295503815794719),(611,10551929453568162258970),(613,16242262243),(615,197919140020264),(619,936862533759066254),(625,36272091504896278249619508),(636,2596450522304369832736059545567254),(637,517286689427102113229253177151978203340826),(643,138555109933185),(645,129758144512172),(646,1058460825156141226),(651,269902968788123804504984715298),(652,1639378441399271468),(658,1121520016837714127),(662,1135035764528513196),(666,927771213206642703),(683,13288915049),(685,136903694557337),(692,13960085673),(693,2072825),(694,133055269232695),(695,9150688575525322653903),(696,9335169527058145902765),(697,133606435012778),(703,517287686348098951916674426899431129071696),(717,114852675792889672121147421),(726,94905289007702009469853725),(740,30226318708694410943070226),(742,133605831139541),(743,15643415502336132235358),(747,14351864145614343323654),(748,936862532081139847),(749,14499438098204019736582),(750,14315123789751604543522),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3449143),(755,3481903),(756,316949526648482647251092111392),(757,3547451),(758,15237587132714522099806),(759,14499591230488700059682),(760,14647165183078376472610),(762,3318039),(763,98968060395688),(764,119311240396976),(765,3383583),(769,3514655),(770,10589007626139715092574),(771,14794739135668052885538),(772,133606502392010),(773,15938563407515485061214),(774,3187043),(775,86441664338046867269173273),(776,1139547611231617208),(781,1013428677307007133),(783,3547439),(788,1135043461982617785),(789,11326598117525976858630),(790,3383607),(791,1544941103023894443794174359906499696155580574143892209695),(792,2393596696664114803993399022370838),(795,3547447),(796,3383611),(797,11179276380811836080154),(800,930969599633477189229053665305),(803,80273610948638),(804,2596450522304369832749255295909910),(805,139103992938665),(806,14564286664),(807,133050705985670),(808,702641815480746012),(809,15052993570294320398402),(811,136904365957321),(812,86441553801713007995387935),(813,11585118260682304167978),(814,3383631),(815,2842959),(816,3481935),(817,3514703),(819,130307900211400),(821,1116991675178483832),(823,3383639),(824,11879637135),(825,3449175),(826,3514711),(828,3383643),(829,2842911),(830,16980181149),(832,3514715),(834,1053922586415644778),(836,12617969311018801094687),(838,12765628834200219279389),(839,3357640720225304567830),(841,36574286124860781162135577),(844,14698479773),(846,127558517186767),(847,32644945066125572801159182),(849,104878816352577855496470570),(850,2974031),(854,130306356682952),(855,2474746143630839403718395256193062),(856,1116976276444995642),(857,316949526353235657380768178207),(859,2596457951153937301134535438434360),(860,2596448046424512636449281829961760),(861,309520677191744295698539216927),(862,114363102478407),(863,2393557082885273603167948818817038),(865,3416445),(866,10551893412126692425745),(869,2596450522304369832751454587535386),(870,94905289007684416478355482),(871,15348267597156779409502),(872,15495841549746455822430),(873,316950433342874386967563034684),(874,10551947470165694996494),(875,1139530567056482505),(880,13960323248),(881,127557577605320),(895,810742502202212376),(896,16711876777),(909,16309305557),(910,968387729405624455),(923,136904768766168),(937,3357640720225237385230),(938,139102919516359),(940,80273610948662),(942,98967590600762),(943,927821796849270862),(945,963869287847886934),(947,981864992377716826),(949,133605831098514),(951,10551929453568162258958),(953,1135035764528775372),(954,1121515068766748853),(955,1135006073687965820),(957,1139544312226742453),(959,13355929156955920621615),(961,8389615670),(962,123615100291544634567647238),(963,1058462474557808840),(964,1135044010999939241),(966,15101132957),(967,139101979672721),(1032,1094495120471548102),(1033,1777873),(1034,113813011112078),(1035,936862535235272838),(1036,1058459725644046478),(1037,3449209),(1038,1008859099196284955),(1039,9150593986187708997784),(1040,133606435258566),(1041,119311441690777),(1042,4722897966455654596687),(1043,118211392749710),(1044,8634058129426297249996),(1045,316949526648482647251092176928),(1046,2596450522304369846280947113787424),(1047,972895730972352647),(1048,940873120095352198417707663405),(1049,977397681265098894),(1050,116562259992721),(1051,954876934080757899),(1052,3547423),(1053,15790989454925808648286),(1054,2482463),(1055,1067467474789310662),(1056,8966090515553747280019),(1057,968386083359498375),(1058,15705260155),(1059,36573216146123571549315086),(1060,6678442016945235722380),(1061,16643973207),(1062,16644751479),(1063,1094498968963571890),(1064,292180448849430005111681392654),(1065,11142328875306673487886),(1066,118211527385238),(1067,11179150264627227738126),(1068,12416606354),(1069,139103993397456),(1070,7490080713748104462364),(1071,16712040624),(1072,1121523864993988761),(1073,1139547611231568050),(1074,1139544311086121175),(1075,123709555335328),(1076,1139540462124204220),(1077,1058470721364090935),(1078,103914385932318),(1079,3514721),(1080,123709555286176),(1081,316941969976531196553514401814),(1082,14631485535),(1083,316949525873633822813762879514),(1084,138553095839802),(1085,28413114401664562478006298),(1086,3416379),(1087,2580767),(1088,1008886590141939808),(1089,123709756678351),(1090,1139534415280070816),(1091,118211460325578),(1092,139103322103961),(1093,16980385992),(1094,1094498968963571858),(1095,11585361489697134043162),(1096,10588962553855329222678),(1097,2810143),(1098,2393557092557860841790336626057242),(1099,10588962553855329320982),(1100,113257818808398),(1101,136353267245134),(1102,14362271774),(1103,16980336840),(1104,1117015867252219958),(1105,98967590600758),(1106,1121530462063755417),(1107,14315123807345938333762),(1108,123709622001783),(1109,136347428249630),(1110,16643973150),(1111,118211594518678),(1112,136354475204704),(1113,2580791),(1114,963853886832238615),(1115,133606502391978),(1116,2892111),(1117,3416411),(1118,2842967),(1119,138547123134494),(1120,118211460325518),(1121,16980386001),(1122,1139547611231748312),(1123,2744607),(1124,136354475286653),(1125,136354475286558),(1126,14563532854),(1127,136354475286582),(1128,9298167905236373741599),(1129,954877484105007302),(1130,9298276039463032750258),(1131,124256894943367),(1132,69290938346567771455082517461935292442),(1133,1687598),(1134,128656685785118),(1135,133606435135701),(1136,2231297803637913398598737577820174),(1137,13960028327),(1138,2596450522304369832736059545534478),(1139,14564270256),(1140,133605831155925),(1141,128657893744736),(1142,13872496542762679066649),(1143,136351858401432),(1144,6494024117452704669832),(1145,8634058125577939419334),(1146,124524082331790107717861432),(1147,113812742193233),(1148,123709756743880),(1149,11812053073),(1150,11179258364214034972710),(1151,11474370235647693996046),(1152,16616688732438838669006218255830958086),(1153,2028404384168011861222355525255174),(1154,113648066997780350145314872),(1155,10551947470165694996502),(1156,91277958146518317667762190),(1157,8264825958692135837751),(1158,977373487780929670),(1159,188591443150989924043144879453114813967327275860017166),(1160,1121525515402617049),(1161,136347495784491),(1162,14228791503),(1163,1058466322848465038),(1164,8707872122370828664976),(1165,129207784038539),(1166,139103993348266),(1167,986406529988247702),(1168,15168225414),(1169,968391031765778567),(1170,113813011112134),(1171,1544941102293020971030130799818357914426675726889794134030),(1172,3481963),(1173,896305464738883709021490470959),(1174,3416427),(1175,6235720152578331345032),(1176,2596450522304369832751454587600938),(1177,15839396041),(1178,118211594018951),(1179,1058466323049865370),(1180,109416162046433039307325482),(1181,15570952337),(1182,114363102470286),(1183,1094495120404332698),(1184,118211393175694),(1185,129206576586928),(1186,118211594215559),(1187,14564294856),(1188,118211594559638),(1189,118211393175753),(1190,62871485144761566481203340),(1191,123709622509772),(1192,968389382498336903),(1193,129757473267888),(1194,136904298930380),(1195,128656685785135),(1196,972895730703859847),(1197,1135044011537137865),(1198,15101288648),(1199,128452869835063674763034666),(1200,123708951314630),(1201,15101288657),(1202,123709555318944),(1203,9150598488137598763160),(1204,130870721388698148691918879),(1205,129207784546506),(1206,133605831172309),(1207,1058466322915647686),(1208,136905573990569),(1209,118211594494102),(1210,79168461332495),(1211,8966176093292985958600),(1212,120410617782426),(1213,1058466322848104590),(1214,136905506881749),(1215,2596450523211359444474287763423288),(1216,316949526648482645601623359514),(1217,9298086833846011830353),(1218,37783285790007848596029514),(1219,14027399334),(1220,134156727967954),(1221,10588980570453130428442),(1222,14020592919508079820860),(1223,138554371817644),(1224,15839592617),(1225,16711811248),(1226,12765709902292852490266),(1227,133606502391985),(1228,16617114724944771795730637837180223498),(1229,2028466291749516060052333485178886),(1230,15101231313),(1231,492749140259787098854652861109890529427490),(1232,138554170474704),(1233,316941969755170267668999782422),(1234,86441664356061815668711446),(1235,5756068777307792465944),(1236,515043509127709532471063355532),(1237,118211594543254),(1238,2596450523211064197477269607170073),(1239,1044949476652400784),(1240,1139539913509396685),(1241,1139539913509298381),(1242,103915124400182),(1243,1017931177355690118),(1244,133606434742311),(1245,2596440612436604673915340707856406),(1246,70427603630808318149271692),(1247,5838848023),(1248,896305464738879200475201789994),(1249,1121530463943221474),(1250,2596450522304369832751454587600922),(1251,2596450522304369832750904227741722),(1252,13023824671998182899734),(1253,85222352937094),(1254,118761685926023),(1255,114363102478471),(1256,15168250022),(1257,702614870398582801),(1258,3652752582862803386374),(1259,8966176085046648750284),(1260,101716369547318),(1261,138555177124048),(1262,1135035760770384041),(1263,136904366031017),(1264,123709622509725),(1265,1044959372726878408),(1266,16712106200),(1267,124258774278279),(1268,94905178255162380384550943),(1269,10551947455322220896270),(1270,116562125750471),(1271,123709354016928),(1272,9298276039463033012434),(1273,1139531116476752071),(1274,21269879237803835980167141126331162641),(1275,129207784521866),(1276,15570960529),(1277,936862535503929483),(1278,1121530461929537689),(1279,93696104843579114092118047),(1280,968388282986668167),(1281,8707921672962785788108),(1282,136905506955477),(1283,103915929886891),(1284,138554170278089),(1285,118761685926095),(1286,16712040656),(1287,986407080080007366),(1288,119310904795302),(1289,986407629298909323),(1290,124259244040358),(1291,302085782700070465039841312790),(1292,129206576349357),(1293,103366442352785),(1294,91819019985034),(1295,9335110971468910543052),(1296,986402131404865678),(1297,133052987965608),(1298,124806650757288),(1299,972895730300936330),(1300,118761685434451),(1301,129208186962093),(1302,40378910957826702979635958640248586266),(1303,9298276039463636992210),(1304,129758144512205),(1305,124259244040326),(1306,76473561110659443088392348),(1307,136904835760332),(1308,127557778923686),(1309,13466573562360965169186),(1310,129207784562893),(1311,8929206035155875692742),(1312,15168250054),(1313,15168364745),(1314,1008926176990273692),(1315,16308322334),(1316,11275657359),(1317,15167774855),(1318,1139544311555875029),(1319,118761685852310),(1320,2596450522304369832768498024538143),(1321,1058460275534053515),(1322,15839338695),(1323,15839338672),(1324,868382),(1325,1094504467595477198),(1326,1121529913046376658),(1327,1139544311555596466),(1328,556757449782777159774275282973507859963922),(1329,16616688732437931827063051094646210566),(1330,1135035762850996366),(1331,1139544312159879374),(1332,133606435258439),(1333,136903627759821),(1334,129207784661197),(1335,118761685434503),(1336,851274898848587915),(1337,1058460275534569670),(1338,139103993274569),(1339,16711958694),(1340,1053941280395296874),(1341,1139539913442140320),(1342,1094495120471548105),(1343,139103993200841),(1344,136903762043084),(1345,810742502403670154),(1346,1044959372928270542),(1347,136903761952921),(1348,114363102503054),(1349,138555177189592),(1350,136904298930384),(1351,136904298856608),(1352,136904768684185),(1353,139103322104007),(1354,76171514181751012748296364),(1355,15570698321),(1356,136905037054153),(1357,136905507037400),(1358,139103993274572),(1359,1099011914909573333),(1360,8265123242997524987979),(1361,127557308981417),(1362,1139547611231772898),(1363,133606435135689),(1364,138554170351817),(1365,129207784546474),(1366,79170139185167),(1367,113259361722383),(1368,21270122678717397669985477776269107222),(1369,927840490828922958),(1370,62871706577752443885592712),(1371,113260167282715),(1372,119861129699418),(1373,2609483940374458570428187575860215676626264078),(1374,98967590600734),(1375,9298276039463032791218),(1376,11585037196439035658266),(1377,133606434980006),(1378,133606435258534),(1379,15167963207),(1380,119861130453138),(1381,65289410570967669760229511),(1382,9150566928848098377817),(1383,127558450053296),(1384,124825649582289029129912334),(1385,117661100073106),(1386,3342435),(1387,309521584144376938896866738210),(1388,1139547611231781052),(1389,2028466291749516073564784185065478),(1390,116562259935377),(1391,1117015867252736089),(1392,932325396946477086),(1393,15168250025),(1394,65289410570967669760229521),(1395,7969898747490334834833),(1396,123709555343505),(1397,138554170417353),(1398,103365435777184),(1399,7896134288640320413774),(1400,1094498967956816050),(1401,15704481822),(1402,139104932429854),(1403,517497626549053662262234693664),(1404,981843547941068830),(1405,104576584884156252025380890),(1406,116562259968145),(1407,1094504467595239603),(1408,981870484633411611),(1409,129207784521875),(1410,127558516875431),(1411,15168225427),(1412,684613670324084766),(1413,133605831049416),(1414,708167594684214036332414230542),(1415,941344690761965702),(1416,103915124400158),(1417,123708548317337),(1418,12081045534),(1419,15637340190),(1420,123709084262415),(1421,136901614207006),(1422,1925150),(1423,16711958696),(1424,136901278662824),(1425,12081045558),(1426,127557913092262),(1427,2474746143328497263843946761764886),(1428,128646484713515),(1429,1008905284121591904),(1430,85768014356507),(1431,16711876792),(1432,98967925956662),(1433,702611573541429275),(1434,1013428127618662560),(1435,117657945194519),(1436,117657944973335),(1437,1008885483583037465),(1438,2231290379322260624283360104275982),(1439,54408008319304680359378960),(1440,12987052816779059003417),(1441,133056611344431),(1442,2231305244274544438639662979080209),(1443,264948488215770193770485899281),(1444,127557241798801),(1445,1094495120403939478),(1446,1094502817254269129),(1447,1094495120404390089),(1448,1094502817254269082),(1449,93696104843579114092019743),(1450,86441664356074460052430873),(1451,7969961829223145488518),(1452,8265069139324829949967),(1453,3200331180834128434107730228730872021599338518),(1454,41875225666782005104206695762565955729),(1455,91277957912325089730568206),(1456,12081062027),(1457,8744693534779314937998),(1458,963817602411536399),(1459,8670956120623251374158),(1460,7626502961406481643262226473656376),(1461,986402681496150155),(1462,963137300016918435382201303046),(1463,16712106168),(1464,1121530462734844057),(1465,1022440824364204174),(1466,129757473013905),(1467,57493877713855375860888194889378390047),(1468,129206979223647),(1469,40379884637282589141027519992980815932),(1470,1013397887625928849),(1471,136905506857049),(1472,8966135553199758000274),(1473,136905506955473),(1474,136905506955440),(1475,8301998650772515184667),(1476,136904298848432),(1477,11621872121846165585934),(1478,2474686722508953642401609564733454),(1480,963137299869344482792256454666),(1481,10588913033502492188701),(1482,930969599633477189226906132521),(1483,16980295775),(1484,1121520016502104240),(1485,1139547610829095128),(1486,9335016375533220200534),(1488,319900985953530831549528868622881735827470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c34189690fb1 0xc042b9823b16ee 0x1f844b4c7e50b42 0x1d0c3d5826d03c2) (w 0x1f2429887df0fb6 0x243a136c7810a66 0x2ce4375828700f6 0x5b40c281890e12)) (q (w 0x1f7c2e583990f2e 0x1f8c29987c90a62 0x86e47e821a921f 0x86c0db89d11615) (w 0x132451e85cb0f2e 0x14c43ef85330f92 0x14c0f7421b8476 0xe9c059854116c6))) (q (q (w 0x864375862f0472 0xc0410d807900f6 0x1f7c2e587db0f2e 0x243c29987c90a62) (w 0x1f9413682bb0e4a 0x1f843d587810e86 0x86629b803080a7 0x1f8410dc4c9132e)) (q (w 0x14c13f82d7046a 0x243c15885310fbe 0x1f9413682bb0e4a 0x14e3d587810e86) (w 0xb5c47ec2390dd5 0x18bc5d0827f02f2 0x8543f087e50ae6 0x243c02981e1042e)))) (q (q (q (w 0x9b415882bb0e4a 0x1d0c3f287970f56 0x14c43ef85cb0fb6 0x14e3c085330f92) (w 0x249c10bc2bb0e49 0x14c43ef87e5121e 0x2c0a136c5330f92 0xb5c340885916ee)) (q (w 0x1abc13b82b10c6a 0x1e5c13683010476 0x1f6c3d587e50b42 0x132429987c90b96) (w 0x9b63c085310fbe 0x1e5c48782170089 0x281c4b442178fca 0xc0416b82b104ae))) (q (q (w 0x9fc1438709042e 0x1f6c3cb87ab04da 0x14cc3e485310fbe 0x83c3f087e30f02) (w 0x14c112820d0422 0x1f82029c7810e86 0x1f2402984e506ae 0x1e0429885330fbe)) (q (w 0x6e40fb890280a7 0x87c11185b30376 0x4cc3ec8a2100f2 0xab411f811f026e) (w 0x1f743de82a90cb6 0x15ca106c5a10ec2 0x174c5bb820d03c2 0x235413182d6841f))))) (q (q (q (q (w 0x894264854d157e 0xaa410f80450476 0x22da022c7e50b42 0x1c2402281e1131a) (w 0x83c3e4808d053e 0x1a0430187810f2e 0x182c2f5861f1076 0x168442685ed0d82)) (q (w 0x1f943ed85d30732 0x288438d83d4808b 0x2c48d805b0ed6 0x83e264857313ee) (w 0x1eac3f2821196ee 0x23540038858842f 0xb5c14484c9136e 0x87c1118225036e))) (q (q (w 0x9da136c1850f02 0x1774180c2850372 0x5ac07580ef0bae 0x9b40f3829b052e) (w 0x1f24046829f0e12 0xae415a8725042e 0x1ef402282b10576 0x1e043cb87610fba)) (q (w 0x20ec34086030fc6 0x213430586370c3e 0x1f6c2e983990b42 0x2822022c7ab0fca) (w 0x13141f482ed122a 0x83419483390a06 0x1f942d082a90476 0x7a456081370fb2)))) (q (q (q (w 0x7dc3bf420d8fbe 0x175c34b85dd036a 0x88c0dd81b90f0a 0x8343e4808d0202) (w 0x1ef4560812f0266 0x7a432d87610fba 0x150210bc7e50fbe 0x8ac288817915ee)) (q (w 0x1a5c31281b50efe 0x8940dc85e30be2 0x1d843ee81010446 0x196c367892d0c3e) (w 0x168430585eb03d2 0x2da2136c2b90ba6 0x13142ee877f0396 0x8ec11f8abf0bae))) (q (q (w 0x89416b827f04ee 0xae415881e9043a 0x4bc11f89c68c4b 0x18960dc86248c5f) (w 0x175c37585dd0312 0x9b4040808700f6 0xaec15c87250c5e 0x1f7c0f4865b042e)) (q (w 0x1d843ee87bd008a 0x187c3f187810f2e 0x1ad430585eb0c6e 0x1b3c49685ed0d82) (w 0x1f6c2e985a1109a 0x1163d583990fca 0x85e111815f04f9 0x14c3a180450fc1)))))) (q (q (q (q (q (w 0x1f245bb8a20808b 0x1f6408f8079011a 0xa440a3426d826e 0x240e38482250d5f) (w 0x1f94136829f043e 0x84610887aa84db 0x88c487c26f02d5 0x8443e4808d124f)) (q (w 0x180c3c0826d138e 0x182c30f883b0d02 0x1f943cb85d30b42 0x1abc384426d8f56) (w 0x40414f89028d5f 0x174c10687c9011a 0x2ce2106c7df0fca 0x72416b827b0522))) (q (q (w 0x175c37585dd0312 0x894040808700f6 0x1f743de821d0446 0x271a481c7970ec2) (w 0x175c0998081121e 0x240c0dd81b90bba 0xac415d82b90e4a 0x24b432d826d041a)) (q (w 0x187c31b85eb0d82 0x17b4367862f0c06 0x1f743de883b0c16 0x16843c087970ec2) (w 0x8363f285d30f56 0x9b611181b714ed 0x5e43758239028d 0x9cc38481690522)))) (q (q (q (w 0x21f430182a9053e 0x1f942d086170c3a 0x180c14f86ae828f 0x89413882a90c7e) (w 0x16840a3821f0446 0x13945a441478fca 0x1bac3e482390c5f 0x51c357c08d00f6)) (q (w 0x1e5c10687ab0f02 0x76c5428700828f 0xb5c4cb82030ec6 0xa7c3848291030a) (w 0x187445d86030422 0x1e043cb826d0c2e 0x9b64e185610fca 0x1f2410786570f0d))) (q (q (w 0x270c2af826d011a 0x9b63cb878110d6 0xaba32bc12f16d9 0x6e42ee86571716) (w 0x9c60dd827504e2 0x9ce14c827302d5 0x2dbc58f854708d9 0x6d40e285030652)) (q (w 0x1e1432b86970bba 0x16843b087dd0f7a 0x240e09b87d9023e 0x3bc470817911f9) (w 0x89413982af1206 0x1c24148818505ae 0x21f44968603053e 0x9c411186170c3a))))) (q (q (q (q (w 0x1e043b087dd0f7a 0xae415887970b42 0x1abc15d8725056a 0xaec392826d0fbe) (w 0x1e0410681470562 0x5220a3c7ab0fca 0x1b040f487df03c2 0x174c1cc85a10bda)) (q (w 0x8945af41498fb6 0xa442eb82d70bba 0x1c2407580ef02da 0x1ef414f816b02ce) (w 0x1f22106c7610fba 0xa6c106808d0422 0x187c0a482b1056a 0x20ec30586030d02))) (q (q (w 0x1f942e985a10f2e 0x7a43ef81e303ce 0x1eac1cc87db028e 0x2a9c39b41498f02) (w 0x157c55582ed09d6 0x1f7c0a4886b1386 0x1eac0a381e103d2 0x1f6c1cc87810f2e)) (q (w 0x6e432b85dc828f 0x196c10b82b90376 0x18dc30f89c70552 0x5262d0860b0bd6) (w 0x14c02281470fc1 0x279c25140458e86 0x1662029c3a30992 0x14c3f041479222)))) (q (q (q (w 0x14c429987df0f92 0x14c254420d8f02 0x17442d0887d0d9e 0x83442687e50fc6) (w 0x254a029c7ab008a 0x87c11285b30a22 0x1b0431e85e70ba2 0x8462d082ad0c72)) (q (w 0x6541d28a6511f1 0x84403c807b0dd6 0x1b3c254887500a6 0x16843c082ad10fa) (w 0x1d0c0228b87041a 0x1f8c2e8884d0f56 0x6c410d40538fca 0x132455f88d505ae))) (q (q (w 0xaec392818d0562 0x17444e3823b00a6 0x21343f285a10fc6 0x1d0c0228b87041a) (w 0x189448042118f56 0x1f7c4938081010e 0x18dc35a892d0422 0x1b3c4e386030c3e)) (q (w 0x1ef441d860b0bda 0x1e043cb87610fba 0x1d0c5c3820d0b42 0xae43f185d1109a) (w 0xaec392818d056a 0x1143d587e500a6 0x84423a88748423 0x1eac02982bb0e4a))))))) (q (q (q (q (q (q (w 0x2dea029c0450fca 0x8ec0f487df0992 0x2e1c2e885a1138a 0x85e0758b908423) (w 0x85c0b5821304f9 0xad414b83010bba 0x182c30186370422 0x1d843ee87bd1076)) (q (w 0x17445c385a10f2e 0x15ca108c1e303ce 0x1f7c108826d96f2 0x213402981e103d2) (w 0x1d0c3f287810fc6 0x14e3d58045041a 0x87c108c2251709 0x9ce4f785f884e3))) (q (q (w 0x6541d2829b8472 0x1ec58c87c90dd6 0x179c138829f811a 0x1d8a251c7430c7a) (w 0xb5c2b081db045e 0x11441488b711522 0x180c0b586259672 0x255231cc2710c3a)) (q (w 0x1bac1d286af890e 0x18e4046807b0f92 0xac415d8725031a 0x2e1c2d084a3055a) (w 0xdbc1d244a38e86 0xaec31d436f832a 0x11d403d872504e2 0x12a443a836f0dd6)))) (q (q (q (w 0x1d0c5c385a10946 0x846108822084e3 0x79c0dd81b91201 0x1ef4108836f83c6) (w 0x8463cb87610fba 0x1d8c4ce822f1431 0x2a442b0855f09e2 0x2ce4228829116e2)) (q (w 0xaac31f860302d6 0x2a42251cb870b42 0x18ee228863989ca 0x1874301816b1672) (w 0x1f7c5c384a30422 0x26e410d421183d2 0x17fc2f2827d170a 0x1c940c6862502d6))) (q (q (w 0x84415882bb052e 0x1f7c3a18b870f2e 0x834029827103d2 0x1e043d587e5008a) (w 0xbb427587368423 0x270c2af8aab12aa 0xe9210dc79710d6 0x1bac0ca881912aa)) (q (w 0x1e4046807b0f92 0x128c13682108947 0x7840f487df0436 0x1f943c0805304e2) (w 0x1eac022820d0e86 0x10bc25940458fc2 0x14c40f4893080a7 0x8464aa8870841b))))) (q (q (q (q (w 0xfa210dc6af0985 0x295c48a886915fe 0x146c26489970a82 0x14c429987df0f92) (w 0x2a7a136c0450f02 0x6dc4e882ed0ac6 0x128e2648aa484e3 0x13242a6890509b5)) (q (w 0x4ec23f87d88c4b 0x1c9409287428d5f 0x1cda3f2c2c70e6f 0x1f9440cc2d7030a) (w 0x9ec13f82870e12 0x57e0af874290d7 0x874111822510d6 0x2e72435c1e91582))) (q (q (w 0x9b43f048f98582 0x1f9413f881891fb 0x8740af822504f6 0xd223f2c2ad0446) (w 0x27443ec81c107a6 0xca4176876308ca 0x22dc2b98aab0a46 0x1c243f281e10542)) (q (w 0xfa41dc855511da 0x8ec52f85530a9a 0x1b4440d883b0d02 0x187c43587df0992) (w 0x182c31b86cf10fa 0x85c3a143498baa 0x78c14085dd0a47 0xc0413b827d03ce)))) (q (q (q (w 0x1f743de83490552 0x18dc367887d0ec2 0x24ca1a4c5d50c16 0x1dfc288867d130e) (w 0x1abc2ef8695036a 0x189415687df0e6e 0x8ec11f826906de 0x6dc3b087dd0f7a)) (q (w 0x132448e47378376 0xaa43ef81e10fcb 0x21f41a48737041a 0x1b4440d86cf125a) (w 0x1eac47e87e10baa 0xe6402287810f2e 0xd263ed87e3109a 0x150452b847715b9))) (q (q (w 0x89411386eb0a36 0x21ae04087429033 0x23f60e284e70061 0x9ec43580151201) (w 0x21ae3b087dd0f7a 0x18b435a84cf0b0d 0x23f42f1869b10d6 0x1f74111821d1032)) (q (w 0x13242ea87810ec2 0xc361868797047a 0x46c08c818501c1 0x20840188319051a) (w 0x9ec270870901c6 0x206c2f2858711da 0x17543cb830d0c32 0xbb4553823b14be)))))) (q (q (q (q (q (w 0x1f22070c4c91362 0x4c045892105f6 0x2d9c4fb408b8f02 0x22c4808043010a) (w 0x1ef4111821d1032 0x1e5c3d587610fba 0x8ec1f482ed0f02 0x10e26480451362)) (q (w 0x2343e48343041d 0x10c30e860302d6 0xf4c070828504d6 0x15342a983e90aaa) (w 0x1e5c11d82a50546 0x1f6c1cc80450f02 0x1f7c3a184c90b8e 0x169c3ec87e10b4a))) (q (q (w 0x16c4fb40858f56 0x1f241a185731442 0x13243c08079011a 0x88c0f0891c8117) (w 0x16943ef84c90b8e 0x11fc39240e18fc2 0x298c1538125041f 0x9f414080ef01d6)) (q (w 0x21f42f2830104ee 0x21407086170c32 0x1e5c3b087dd0f7a 0x21343f180450f02) (w 0x1f643f087430116 0x1eac2d287df0b4e 0x13244d882710692 0x169c3ef87d90fc2)))) (q (q (q (w 0x1143d583490b4a 0x21c04085de810b 0x1142b5808481c3 0x7d40f1821c810b) (w 0x69c070874281d7 0x1d843ee87bd050a 0x271c0af822284d7 0x148a138c60b0c3e)) (q (w 0xa042ee827103ce 0x15ba138c27d0602 0x1f2428d85bb07de 0x14c4299826d0fbe) (w 0x21415880450f02 0x1f640248464854b 0x161c0e580431202 0x15342a985550772))) (q (q (w 0x1d843ee87bd0992 0x1b4440d883b0d02 0x9ec00a821d0476 0x1e0411187970c6e) (w 0x10e3d5860b0c3e 0x16ec48085551729 0x1dfc28185110092 0x38447680f68397)) (q (w 0x153434a85550bea 0x1f7c0e584c5036a 0x9ac13d80150086 0xa6414b8223043a) (w 0x1ef411d823d047e 0x24b415887610fba 0x1b4440d86370d9e 0x1754305861f01d6))))) (q (q (q (q (w 0x213415287e10fc6 0x1e041cc87db010a 0x10e02287ab0f2e 0x3ac021827104ed) (w 0x1e5c3b087dd0f7a 0x18dc30f80850f02 0x175442682a50c16 0x1eac1cc87db0fc6)) (q (w 0x1dfc02489d48087 0x7d40fc81010a02 0x3de1a985188093 0x1aac0da877f0a06) (w 0x1242ee85e30c1a 0xa5c13486250fbe 0x1ef411d823d047e 0x6dc2d487610fba))) (q (q (w 0x1f620e5c1b90376 0x27443a18137113e 0x1aac28c42698992 0x140c1a9804d0bc2) (w 0x1c92026c5a90efe 0x132135c12b0d5e 0x2f402485e115aa 0x9ac3b087bd04f2)) (q (w 0x1240978742809b 0xaf2024c7610f7a 0x181c2eb86430252 0x13414080490bba) (w 0x271c13487df04d6 0x16a43b087dd0f7a 0x18dc30f86cf125a 0x1f943ef40498c16)))) (q (q (q (w 0x72c02481e103d2 0x182c30f86cf125a 0x6ec0db86d11036 0x10c3f080498372) (w 0x1f8c42685d5054a 0x1143c087970f56 0x15ac04287db0732 0x5cc1074043808a)) (q (w 0x169c3ec87db053a 0x6dc4e8889e809b 0x13243a1808b009a 0x1f7c04280450f02) (w 0x1f842d387d90b4a 0x1502021c7ab0086 0x2ce43a1404d8a36 0x22e5c38742810b))) (q (q (w 0x72e30b887d055a 0x18dc156815f04f5 0x57e367860b10fa 0x1d8a107c8c30099) (w 0x8bc11a88f90ef6 0x1f7c134c51b041e 0x22cc13d426b8fc2 0x1d0c0b08163055a)) (q (w 0x7a40e5822302be 0x24b440d873682bf 0x1f8436786d110fa 0x1e5c135815f172e) (w 0x21f40458ac082bf 0x9cc1d2408b8c2e 0x1ec3e486eb032a 0x8943a18b19011a)))))))) (q (q (q (q (q (q (q (w 0x7a40458223043a 0x5861f585f88117 0x1d0c5c3829f1719 0x1f7c0f4808b04de) (w 0x1f840af85c304d2 0x9a43f0408b8f2e 0x2ce444487c882bf 0x88c13d8743011a)) (q (w 0x58e3cb861f0c6e 0x58e0b18b970c15 0x1f840b18b970091 0x1263cb808b052e) (w 0x64c0b1cb131115 0x38432282bc8397 0x180c07582230c1e 0x9ec31986350bce))) (q (q (w 0x1d843de87091672 0x21342d487430f2e 0xcd434740e18396 0x1f6415b816f1202) (w 0x1ef424484730e4a 0x9bc3a187610fba 0x1c2407081bb0372 0x1f7c02485c30396)) (q (w 0x22c14c829702be 0x8fc11e884d0fc6 0x72c38440498f2e 0x9b4024808b850e) (w 0x1e043cb87ab0fc2 0x1263f18043008a 0x1e5c5c38b39164d 0x72c3ef81e90e86)))) (q (q (q (w 0x1e5c3d5808b04d2 0x1f8c02180450f02 0x15ac3f08049109a 0x20f410f4049808a) (w 0x1242d2826a8117 0x10e3d580450086 0x1162d0813711b1 0x143c48d805b1441)) (q (w 0x4dc44780448093 0x14ac51b40458b42 0x2bf2070c5410a86 0x38607080eb875a) (w 0x14620afc1e90551 0xecc2a142699476 0x24b4281426b89ce 0x9c604686d484db))) (q (q (w 0xbb213bc92d0efd 0xcbc495429789e6 0x14fa14ec5330b4e 0x167c3f5429f952a) (w 0x18ac12142a58b3a 0xa9e2748b488487 0xc360b4883d0445 0xd26298859d1055)) (q (w 0x102a267c59f11b1 0x90a287c2d905ba 0x2722060c19b0182 0x171443b84b50802) (w 0xfdc1ff8a168487 0x167c2d842438486 0x100641c84c687ef 0x237228cc59f0fd9))))) (q (q (q (q (w 0x80442f41d583aa 0x14cc5584523840a 0x170e12d8b6e8adf 0x2032192c325007d) (w 0x14bc47245198a32 0x17e62ce87a48beb 0x115a2fac07d0be9 0x16542c983eb0642)) (q (w 0x18ae11b85428c4b 0x1cea316c3a709e2 0x3a437e45358a6a 0x5a2319c3f31672) (w 0x13941ab4645811a 0x1a6e0068a8286af 0xfe634083f908c1 0x13e2355c2510181))) (q (q (w 0xfe6415883b07f2 0x90e1fc85c50485 0x2a5a1fcc51b11d5 0xd841db46af89c2) (w 0x1c265c989ea876f 0x90a39bc83913d5 0x13e2121c1370b4e 0x27123b0c1370b4e)) (q (w 0x4b439147638476 0x16843f847818f96 0x1c7c2bc87308f2f 0x1f6626584da8f93) (w 0x17a445d835108c5 0xec05643518d9e 0x240078b3e8fb7 0x1f8e12d85f68fbb)))) (q (q (q (w 0x1e5a3f2c1370f21 0x244c40347978b4e 0x8de11b82a69033 0x44a153c8ff04f9) (w 0xe4c029483d8076 0x1314136861680a7 0x2022136c1b7043a 0xa9615287f10b46)) (q (w 0x21ae1f583f10229 0x34004800f0ca1 0x14fc102852c90ef 0x223e09d85de8a5b) (w 0x223a459c2ef1241 0x15842c9488f8272 0x23660db8ac68b27 0x12ea476c1e913d1))) (q (q (w 0x1a8e29881e90d46 0x76e0ed81fb0d35 0x29e20fdc1730e41 0x201247cc75d0b4a) (w 0x15c247ec7b50b4a 0x1cdc34148ff858a 0x201a39bc68d02e6 0x2c32481c8090ad6)) (q (w 0x1d14393808d02e6 0x1f42482c7ad0f96 0x2892487c7a90b4a 0xb045124911845e) (w 0x15e43cc4913858a 0x1694403491b8fde 0x5e436d49278f6e 0xb04335492b82e6)))))) (q (q (q (q (q (w 0x17dc5c04931858a 0x1cc42d687ee92a7 0x16b63db8807101e 0x1d3c4b4c1250d99) (w 0x26363db880f0e62 0x1ee24d8c5a10f65 0x1d424dcc5a50b3a 0x16943cf48d191a2)) (q (w 0x91c2a749c98f22 0x1e942bc880e93ab 0x24ac4e986dc93cf 0x1ea4046873c9257) (w 0x27a61ca86f493a7 0x26923cbc79710f1 0x169c3a2487982e6 0x16843bb4a078e7a))) (q (q (w 0x16844064a178eba 0x1eda51bc7b51433 0x1ca251dc7910af2 0x8d43254a6382e2) (w 0x1fb42d387b494cb 0x1c2c2d387049507 0x1e642d38790950b 0x3c5128952952b)) (q (w 0x34004876692a7 0x5cc37d4a97801e 0x5f438b4a9f82ee 0x15a20beca9f0dfa) (w 0x168c57d4a9f846a 0x15cc0ff8608954b 0x5e40c086fc83ff 0x1b740bb86d89563)))) (q (q (q (w 0x71c0df4ab19562 0x62411682d6958f 0x2b7615f8a228313 0x2a5a4d8c9b91361) (w 0x13e257bc2c3057e 0x23fa57dc56f156e 0x146c28548ff8366 0x26e44d8880895fb)) (q (w 0x62616181889363 0x26e63dc81370fe1 0x20a4443835d0a81 0x123a57fc3a70472) (w 0x8d44ee4b0386c2 0x1bb409b86e69617 0x2c9e0b4816500f6 0x29c259fc2eb08b5))) (q (q (w 0x26344034a718586 0x27a64f487d2931b 0x2d263dc81e91011 0x2b46343839515a1) (w 0x67a5afc3030835 0x23d20cfc00d0012 0x4dc3e548f58bda 0x5a40b2808d13a6)) (q (w 0x2d9e181883296c7 0xb5a585c1af1615 0xb5a5b4c18514e2 0x49c3d64b6d8592) (w 0xd0c4fb4b718e42 0x2694483872696ef 0x215e42b821e96f3 0x2dee38284270f55))))) (q (q (q (q (w 0x21e21bcc4a506f1 0x15ac47f48798942 0x2d4e2bd8b5291ff 0xc02025c1b10095) (w 0x175402943018af2 0x27fe2bd89fe80a7 0x166a0afc5a502bd 0x6cc2b8459b8b42)) (q (w 0x2b5e0ce8ad68ae3 0x145a106c5a50419 0xba45cc451789a2 0xdbe0cd836e9703) (w 0x22525bec18316f9 0x168c47644ab8956 0x1a8e2d386a2912b 0x21ca134c4d104d1))) (q (q (w 0x5cc05d44a18942 0x21ce0cd89008177 0x15ba369c5d30da5 0x174c1a4456f895a) (w 0x13ee2ce84fa8693 0x1122bfc5d50afd 0x127c02940458936 0xfde2e983f680a7)) (q (w 0x2b5a24fc4a51549 0x15ec25544a589a6 0x38611880e08957 0x112118c49b0da5) (w 0xe541bd40458ba6 0x126e37387a900fe 0x1b4e37b84290db1 0x1b6638785a50e09)))) (q (q (q (w 0x116626189ef08b1 0x1b6a476c12d0e65 0x5c44f5490182ea 0x1be43f8873300f6) (w 0x269c37e4aa58ea2 0x2b5e15f8b2a934f 0xb5a5c2c4490985 0x5bc4804b87857e)) (q (w 0xfd422c4901934e 0x1ef21fac9670986 0x10a4387450f8a1e 0x10943d749678fbe) (w 0x298c3a347ab8f56 0x472531c92b0dde 0x1bca587c4c3161e 0x5bc3944b8b80f6))) (q (q (w 0x35e06b85fc971f 0x2e4615d81250555 0x2e4e388816f0e5d 0xbb25cac61f0201) (w 0x107c5144b9785ca 0x1ed44b488049453 0x230455749698e5e 0x130a5ccc0791632)) (q (w 0xa6e58c8b990536 0x1c84373807b13d5 0x1c6c4f849eb8f5a 0x184c00081be9733) (w 0x60cd85ef0482 0x426684d10efd 0x88c0fa824f038e 0x7a408088951582))))))) (q (q (q (q (q (q (w 0x21f449685e7037f 0x4dc29885fd0c02 0x134611d88948483 0x269c38b817b0db9) (w 0x1eac3db417b9202 0x1ebc2d287f48f57 0x2cb458087449203 0x2e76096849e934f)) (q (w 0x9c24f5c9eb0e79 0xb5a5cfc08d0482 0x5440584ba18466 0xee44dd4151816a) (w 0x24452949bb88da 0x3640c1811294a7 0x2e9601d800c9747 0x56a5d3c3c50a9d))) (q (q (w 0x24340894ba98306 0x28a4230490d822e 0x38c41d86811056 0x17c4fd4a2989f2) (w 0x24740fe857093f7 0xfbc314457195fa 0x2eae48a8386923b 0x2eb606880d30aa5)) (q (w 0x1d025d7c5a10fad 0x123a5d8c74b093e 0xe9c1c54bb38e36 0x2dae1d38b6a976b) (w 0x129c3a284ad0f95 0x248c1eb8950894f 0x158c5d343d7800e 0x254602c838a9247)))) (q (q (q (w 0x12b63a684ad0fa5 0x283e4a582f9141d 0x69450a4ba785da 0x1036181840d144e) (w 0x2125dbc3c51415 0xd1c20640858c66 0x70a319c82f110e 0x137419388e30046)) (q (w 0xcdc5d3402389ce 0x12b41cc846f08e2 0x12b653e82ec864f 0xe64238846f129e) (w 0x25bc5754327864e 0x12a4441847305f6 0xe64237847105da 0xd6c4144327864e))) (q (q (w 0xe641d184a9910e 0x29f619384a710ea 0x18ca5d3c35b110d 0x129c53e8875097e) (w 0x219a53ec3270732 0x29f45d3cba7129e 0xc9c25388750732 0xc9c25383990746)) (q (w 0x1c7c3668790864f 0x14141c343998f3e 0x136c0e78788894f 0x25f20e7cb1f09ca) (w 0x15e43cf4789887a 0x1f5c24f87f090eb 0x23b43f84a7d9012 0x2ee6143870e91db))))) (q (q (q (q (w 0xae01580270835 0x1c8c393849f0e59 0x21f445d82ad0576 0xc9c5808b790bfa) (w 0x239403e86ec9777 0x1d2a5dec3270ec2 0x2efe3a28741104a 0x2f06193813708c1)) (q (w 0x130a5e1caeb0f19 0x120c4ce8bc5831a 0x1f2c5a386e8978f 0x2d1e3e687410fa2) (w 0x29e454b81e91679 0x2cf611a8225162a 0x2ac43868b3b0e8d 0xcbc596887a9563))) (q (q (w 0x15e43654bc9864e 0x1e540f485d10576 0x1f5c3ea87230f02 0x2f2e19389570fa2) (w 0xc9c09682bb10f5 0x2f3e14388f4979b 0x1cc437d87c90e3e 0xcbc5e64bd1864e)) (q (w 0x1e6448d8bce97a7 0x2f445e987ef0e16 0x2f4c3984bcf864e 0x2f3e5e785d10fde) (w 0x28b243ac875100d 0x125a3b1c3270ec6 0x296c26483670e36 0x130c1da86ec945b)))) (q (q (q (w 0x2e340b6829a97a3 0xee420b80e31776 0x7a431f86810212 0x1f4415d88db0d9a) (w 0x1f2c3a087230f02 0xa6e19387970fae 0x2c323c0c1e91791 0x2c0404686cd10fe)) (q (w 0x9d40004bbb864e 0x5ac11186cf038e 0x225404685d10202 0x17ac39587170e62) (w 0xad415c861f1072 0x1e0434188bb179a 0x2cb4197849f03d2 0x21d43b14001864e))) (q (q (w 0x1cb440382bb0ba2 0x1c5a000cb2d0002 0x26744ed42758d9a 0x1e5c00086cd8f12) (w 0x1e0646d89570536 0x2eec0b6817117a1 0x1e043a287eb0e4e 0x2ba23c0c29b11b6)) (q (w 0x236c5528789876a 0x23b424f86831072 0xa6c3c088090fe2 0x123a14dcbc7145a) (w 0x12da3c0c2e705d2 0xc9c1ca807f15a2 0x2b462b089e4912b 0x105c26a80f90ed5)))))) (q (q (q (q (q (w 0x19ec24f4bbb882a 0x13241b38bb29793 0xdc425d4bb394b6 0x1aec41c88bb0daa) (w 0x1aee193860b0d9e 0x2e62370c3610dc1 0x24b41dc8503098a 0x22b40f486cf177e)) (q (w 0xc9c3a587970e72 0x2f363a0874b065e 0x2c0e4ed897d1605 0x1b3a5e8c29b179a) (w 0x1fd424f88bb1162 0xc9c09b8bd58f9a 0x1f5444c8a2897af 0x1e5c5eb8137064e))) (q (q (w 0x127c33d82709453 0x1aec09b887511b6 0x1aee3cb8bd71452 0x6a514c32717a9) (w 0x226419389c703d2 0xf9c1f7854f0476 0x1ba411c86e1091e 0x22663cb87d10faa)) (q (w 0xf1c1f788590a9d 0x8e437082d7091e 0x127c1dc86f30e1e 0x1d8c45d82b11782) (w 0xc9c09b87970d9e 0x6fc0dc85e297ab 0xad415c86970446 0x6d430f85eb1252)))) (q (q (q (w 0x19fc43d819d099a 0x2340f486a30d06 0x21d446d832f093e 0x22645ea8327026e) (w 0x5b4514817702f2 0x6fe09b87970d76 0x1a0c41c82710035 0x4dc3e687f5093e)) (q (w 0x2d1c46d42b5864e 0x6fa266c2250472 0x1aee14d8bd11606 0xa6c35d8b031191) (w 0x6a35dc29b1766 0x2ecc44cc32712ae 0x123c1f38bba91b7 0x268437682390dc2))) (q (q (w 0x20ac1c78395159a 0xc9c3f387970bd2 0xfbc1e389d49453 0xb5c247828907ce) (w 0x1c2c37682390dc2 0x28a40b6817702f2 0x124c5858af71236 0x27563a287cb0fce)) (q (w 0x2752514c2390dc1 0x1f9c2e98bb31606 0x1aee14d88db0d76 0x29f445d89e70d9d) (w 0x2ecc19385070f2e 0x1aec3f88751026e 0x2c0a35dc29b11b6 0xa6c5d986bb0536))))) (q (q (q (q (w 0xaec09687628537 0x1d8e5e08bbe8d77 0x216246dc3d1048d 0x21f402249d5819a) (w 0xd841b489bc808b 0x164426a854a86d3 0x17ac268854c968f 0x127c3518683098a)) (q (w 0x236a268c137065e 0x16542a5854d0516 0x236e0c6821a8d47 0x6a5ddc7971795) (w 0x2682000c3270002 0x1fac0f48bcf09c2 0x28b44ab8bbb0002 0x10f425e841f0f2e))) (q (q (w 0xc9c14d801b087e 0x22c2000c29b13c2 0x12ec45d86cf13b6 0x1fd4197852f0e8e) (w 0xad24d0c3270f9a 0x111451487471562 0x1e5c3f389a11192 0xad61f5848f06c2)) (q (w 0xad42e981bf1799 0x1bb20dfc29b0002 0x246c4158179077e 0x107c3cb81bf0e8a) (w 0xfac247836706c2 0xa6c00082b50ba6 0x276a0dfc3271132 0x276c0df42b586c2)))) (q (q (q (w 0xfac000848f06c2 0x60008bb30536 0x2afc16b82391549 0xabc26282b10476) (w 0x6c5a485031582 0xc9c40488ed0f2e 0x19fc41c85eb1252 0x29f444c832f0d06)) (q (w 0x23b43f887d71012 0x10f425f89e1145a 0x1d420dfc0010536 0x14bc3cb89e714a2) (w 0x1f5c3f88809065e 0x42838bb3064e 0x2ecc15a4001837e 0xfac0df848f0002))) (q (q (w 0xbf401140018536 0xa6e1d884c2837f 0x20aa17fc2ff1085 0xc9c3f3891b159a) (w 0x12fe5ce87288763 0x1d1a421c3610a79 0x23263fa8aa10976 0x154a4d0c1bf0cf9)) (q (w 0x279e20b876b019a 0x26923b1c8450ec5 0x1c8c3a085c9017e 0x1d2a05fc3270f9e) (w 0x2fc24f8371161a 0x12d41a8831107b6 0x23243b18463096e 0x20ec45d860310de))))))))) (q (q (q (q (q (q (q (q (w 0xc9c59688450d9e 0xdc628d8a56817f 0x13241b38a4d0921 0xb9c522476394b6) (w 0x28a62d38bc09193 0x1d1a522c5651449 0x1fd43f387cd09a2 0x24142ea860494a3)) (q (w 0x181619387ef1236 0x21d444d84d11159 0x22645288605017e 0x134448140bf908a) (w 0x13462ea88cb0faa 0x216412382c105ad 0x1b842488923078e 0x5b4531817d0472))) (q (q (w 0x294430284d1017e 0x226442285a907e6 0x6fa05fc3270036 0x120444581bf933a) (w 0x1fba302c001017e 0x134652885d509a2 0x2bb2482c87f055d 0xb407e81c3030a)) (q (w 0xb1c4d08855130e 0x433e82e507a2 0x17543ea42e58c0a 0x175433546058f9a) (w 0x1cdc59549a19656 0x2abc43b8a9714f2 0x8e4266822f162a 0x222c266c42d0dc2)))) (q (q (q (w 0x15942da856305da 0xc9c000801b05ca 0x2afc0df88c8957f 0x6fe00082e50ac6) (w 0x7a440c85d50fe9 0x1f9a464c3270036 0x290a55fc7ef0baa 0x12342b18b970a8e)) (q (w 0xb9400081bf0cfa 0xb961178544837f 0x274420d802d1241 0xa6a560c4c905fa) (w 0x299c0df429b832a 0x133424841bf8002 0x13362b185b50aca 0x16ec11a822f1489))) (q (q (w 0x19f428d83711406 0x1052522c2c7091a 0x13ac26a82ed07ce 0x1a8c4898ad906ce) (w 0x6fc2ae859112e2 0x10ec44541bf8002 0x1a8e0f489388877 0x290c112826d09b9)) (q (w 0x19f40b08321062a 0x226c0f4832f1026 0x6c2e585a710ea 0x12fc3e6426d864e) (w 0x1b3c21d88bb0fea 0x22c225fc3270b4e 0x12fe44c84bf0876 0x9a40e283731655))))) (q (q (q (q (w 0x28d44948565053a 0xac415b82b30cfe 0xd9c096887b093e 0x1ca44648aa1069e) (w 0x1da43e687f50922 0x6c25f88130876 0x40df83eb0b52 0x16d4528429d864e)) (q (w 0xd3e193801b1266 0xd3a172c52905c9 0x123417688130912 0x40df83eb053a) (w 0xd3e2428a9c853b 0x124654e848d0ec5 0x40df829d069e 0x6c26680be853b))) (q (q (w 0x12bc05fc3270002 0x27e4558434f853a 0x169c20f826d1056 0x116c190881f1132) (w 0x9b619384af07d6 0x16d42b28b3d0a89 0x232c2688177011a 0x9b42ea86050e26)) (q (w 0x116c40f832105ca 0x12bc0df83eb0b52 0x6c44c834f053a 0x123441183270002) (w 0x9b60df834f0002 0xa7425787630001 0x123454e429d84da 0x6fc000826d053a)))) (q (q (q (w 0x6fc21d80be84db 0x5dc3a240bf8002 0x1fbc3f385d50762 0x2fc24688230e16) (w 0x1f2c42287eb0a5e 0x9b400081bf0876 0x6fc000843b0922 0x2fc2b58000817f)) (q (w 0x22ec346873c8003 0x1ea43d682a50d9e 0x226400087210f66 0x17443c88579064e) (w 0x2fe00087b90f6e 0x6fe391816f0e0d 0x124a05fca2d017d 0x2fe51680bf0d9a))) (q (q (w 0x1e041f589db08b5 0xa761ca89f484db 0xa72172c1af13b9 0x2f240b3429d864e) (w 0xd841364321864e 0x2c0c1f58445091e 0x131428984fc84db 0x123c1ec871b0b92)) (q (w 0x126c06182390dc2 0x1a1c330849f00a6 0x17b42e788bb125a 0x1e442bc89850d9e) (w 0xa941f98bc30f5e 0x14bc05f801b0f62 0x17443d487b3065e 0x1edc19380010f72)))))) (q (q (q (q (q (w 0x2f0c13640538002 0x1f342e987d684db 0x2fc1368052854b 0xa72029c0010f5a) (w 0x27845e3426d82f2 0x14c5d980bf053b 0x130c0b689ea80a7 0x6c03f837b071e)) (q (w 0x198414d83270dce 0x117c341867f1072 0x21141dc852f065e 0x12143d68b970f66) (w 0x10ec44584890902 0x222c21d8ac1064e 0x2fe00087a900a6 0x1ea439e89d30e6d))) (q (q (w 0x1ebc3d987ad0036 0x2fc00083270e42 0x1c140bb873c869f 0x107c411882b0763) (w 0x14bc41283b9172e 0x17543c885790f66 0x123424583270f6e 0x211405f87af069e)) (q (w 0x14c00087a90f5a 0x14a000c0530ad6 0x2fe05f80010ec6 0x2fa1a7c10502b5) (w 0x60008053148a 0x14e19388910c89 0x1d2a05fc3271301 0x15e4405445b95f2)))) (q (q (q (w 0x123e19386b888bf 0x5a20b2c32702c9 0xc9c2024169864e 0x124619384b8880b) (w 0x59a249c3270969 0xc9c0b54167864e 0x118e193846282d7 0x12da230c32708c1)) (q (w 0xc9c259449b864e 0x102619384088967 0x101a205c3270815 0xc9c2324407864e) (w 0xdee193837a88cb 0xdfa1bec32706f9 0xc9c472437f864e 0x12de19388e0896b))) (q (q (w 0x269225cc3271055 0xc9c32444bf864e 0x134619389ac899b 0x25fa27ec3270bd9) (w 0xc9c3054513864e 0x17b619386d08b93 0x20ea305c3270d9d 0xc9c2e74649864e)) (q (w 0x19fe1938a608b9f 0x13e2341c327138d 0xc9c00d44f9864e 0x1ae6193882c8037) (w 0x17a2084c3270211 0xc9c30745e9864e 0x1b361938b0c8c1f 0x2d6a367c3271389))))) (q (q (q (q (w 0xc9c5aa46d1864e 0x1d8e1938b408e6f 0x13ea40fc3271575 0xc9c10644fb864e) (w 0x133e19384ce841b 0x2e320a4c3270291 0xc9c2bf4825864e 0xd2619383488aff)) (q (w 0xd42121c3270485 0xc9c3654351864e 0x17d619385f48d97 0x215a35fc3270d7d) (w 0xc9c186482b864e 0x20b61938b78861b 0x23d241dc327164d 0xc9c57d4857864e))) (q (q (w 0x22461938b6290f7 0x732287c3270a1d 0xc9c3b041cd864e 0x191619386448ec3) (w 0x2032193c3271375 0x222c54548e18ad6 0x256a472c3a3151a 0x113454c84ef1736)) (q (w 0x51a226c3a311ca 0x13642a184cb05aa 0x16fc42882ef09ca 0x1f4c0ca86f500fa) (w 0x1d340c98711089a 0x51c20f8a8a828f 0x10f454541478ad6 0x5b40a342d58fc2)))) (q (q (q (w 0x51e547856b05aa 0x1e32428cb930e99 0xa2c3ba48e5875e 0x23d628f885e8eeb) (w 0x59c2fe887d12d2 0x288c0b88125045e 0x1dd43c587b50e9a 0x2674223872f0e02)) (q (w 0xed437a856b101a 0x6a223c14711ca 0x1bd422388e580fe 0x11343e98147076a) (w 0x18fc30186c4828f 0x12e2b5804a888f 0x21659c80850e75 0x222a226c8930815))) (q (q (w 0xb4443846c589de 0x1b8417642d189de 0x438d886705a6 0x51a449c953144a) (w 0x8bc37082ed140a 0x2b4416887011126 0x51e168895d028e 0x1ea43d987090e41)) (q (w 0x12f454642d18f5a 0x14ec2614147828e 0x22ec23044bd85a6 0x241c59947098bfa) (w 0x2d94375489382ca 0x24ce03e81688dd7 0x15b418181c306ed 0x2a044ac437788be))))))) (q (q (q (q (q (q (w 0xf5c013838b06b2 0x117c2b683030132 0x132c5138a148133 0xc0c19c83431502) (w 0x15b422f80050132 0xf5e26589208133 0xc0c2068a810676 0x24e41a383d69273)) (q (w 0x15b4181845f0132 0x1c042868a808133 0x15c443845f06ee 0x26451984cb1282) (w 0x10321a3c56d000a 0x10dc5d5402b8056 0x15b404c830308be 0xddc1a3802a86ef))) (q (q (w 0x2662b680991282 0x15b41a3c4450c71 0xe5424d437788be 0xf5e04c87d30b7e) (w 0x1a1c1eb82d50fed 0x1f40ba81690bf6 0x2643e9857b08be 0x2661bb871101ca)) (q (w 0x288c28f84cb163d 0xeb41768a810eea 0x8e44fc826b10be 0x15ac02580990dea) (w 0x1d342b6845f09ca 0x266048838a8097 0x1e8216ac1610985 0x2341be404b8096)))) (q (q (q (w 0xf5e1c8849a86ef 0x59a22fc8c706f9 0x22c0b4450d824a 0x8222b6c07b0117) (w 0x22e424d406780ce 0x283410189928eeb 0x1a1c29984fc8407 0xe3c1d384b30fa6)) (q (w 0x21bc25948c78096 0x24e62ea84250c92 0xafc0a7892f1445 0x8cc511414f8586) (w 0x41406e80ad0312 0x41c5b441038206 0x15411c80ad0076 0x19637a871100ca))) (q (q (w 0x474497c2891445 0x2b4409822d0466 0x24ba057c103015e 0x8e416b892f851a) (w 0x840a780af00de 0x32c032864f004e 0x19639786f50e22 0x24bc057c15905ad)) (q (w 0x53e397823900de 0xafc51182330fb5 0x53c081815b0586 0x204c08e41038e5e) (w 0x1f6e06f80ea829f 0xec0ac80b7029e 0x24bc16b82bf1446 0x288c06e884882b3))))) (q (q (q (q (w 0x5660ac80a50466 0x1bc161834f0311 0x1cbc032810302b2 0x5e40b987110dea) (w 0x1960b6874d02ee 0x434081c0eb016d 0xb0c0c4815b07e2 0x40a0acc22d00de)) (q (w 0x37451182330076 0x2b721a7c15901be 0xd3c089815b0076 0x288a1a7c159125e) (w 0x24bc06e81531742 0x2a45c38a229093 0xd3c42481130076 0x1cbc054c159125e))) (q (q (w 0x1d340bc81730dea 0x2da0acc06502da 0x10221a7c1151026 0xca4339838705de) (w 0x5ac3a9809b0bfe 0x47c059807900aa 0x1f840798425118e 0x19f420b87ed0a32)) (q (w 0xd401e81110d32 0x1e2c025835f069e 0x37c081409b8baa 0x202c04d835f821a) (w 0x8b403781890522 0x288a04dc7b50f42 0x24bc15f814d107a 0x1cbc04d892f1436)))) (q (q (q (w 0x5b40bc81730dea 0x1963a6815900ca 0x19438881770e99 0x8e41da827280cb) (w 0x53641c85c88137 0x26c1d5415982d6 0x1943fb816d0137 0x14661b7827a8757)) (q (w 0xeac37a81750e99 0x1d321d5c8510e22 0x8e437a878b82e2 0x130c3c6872f02c2) (w 0x1943fb816d1626 0x1e2c39748498756 0x21241da86f50f1a 0x1943fb816d1626))) (q (q (w 0x113c14d40658756 0x10619180408757 0xdf2341c1e90d05 0x18cc3f0478b9172) (w 0x25ba319c41f084a 0x2492424c31b062a 0x2384405485185f6 0xdea45cc5d50ba6)) (q (w 0x2bd43a7465f8cbe 0x19ee33d8464918f 0x170403e845f1265 0x238654988f288bf) (w 0x7ce0fc81f30559 0x29fa0fcc8711115 0x1b52260c88b0982 0x1eb233dc1370cf6)))))) (q (q (q (q (q (w 0x21a2438c82d1126 0xd6450148938a36 0x109c19345098a12 0x278c18984d8925f) (w 0x10a4073840689b3 0x254e33a840a9267 0x6760cc819d0a05 0x15024acc08d02d5)) (q (w 0x257c2e7495b874e 0x25a6589878c92bf 0x2d40a580270229 0x2da0a5c035016e) (w 0x1e7a4b8c071075a 0x164a4bfc7df0af6 0x24a42e745938516 0x184654386109303))) (q (q (w 0xe241c5833913d9 0xeac4454985906a 0x12042738ace934b 0x61c4b449ad9116) (w 0x26ee331864892d3 0x14bc2d1832f12bd 0x11a406983d492bf 0xc4c57849c587ce)) (q (w 0x1d3a4e3c8210992 0x5a439d48bf917e 0x27861cf844a93bb 0x11b44c383d31439) (w 0xfbc41a444b8896 0x69406880950a9e 0xe3422584691242 0x1a640a049e3870e)))) (q (q (q (w 0x112c4f18029130e 0x2782014c387071a 0xe341c3802900aa 0x108421186528053) (w 0x108e29988948843 0x1a62225c56b0f49 0x174c2f448959296 0x278e096846293c3)) (q (w 0xe241c583150c99 0x9a61a98268862b 0x1e824c0c9810a05 0x263a4f5c74d0956) (w 0x2e424c7c2050b72 0xf6c1e0487f90fe 0x2a2a205c4090816 0x2ef24f6c41f0ad6))) (q (q (w 0xed43e98a370a66 0x130c43381f912ba 0x1c443fb81931626 0x27b44058429084a) (w 0x6c032841f0096 0x64c0fc49ed8e9a 0x10a42e88711101a 0x22e43fb81471016)) (q (w 0x18ca4f6c41f13da 0x19424d8493071e 0x4dc4bd87ec8c67 0x217a4fac74d023e) (w 0x1a643974a1d8a36 0x6dc3f6812513a2 0x20e4111827102ce 0x19402585c90c3e))))) (q (q (q (q (w 0x7a43a6808d0a66 0x202a516c4f70996 0x1fb251ac5d1028e 0x1cbc23981250642) (w 0x1fdc51a880d0912 0x2340328a2d1172 0x29ea190c01b0e9a 0x2014260c88b0982)) (q (w 0x11fc39743218642 0x9c40b387ed024a 0x1fdc45c85c91072 0x14cc032804b0642) (w 0xc8600d874d011a 0x61405489e90935 0x59c08f81250e5e 0x39434388390e22))) (q (q (w 0x15bc27e85c901c6 0x1e84032804b0ba6 0x1d34046853306d6 0x2a6190880d0036) (w 0x1fb409284750e5d 0x172441c827102ce 0x203405487f7146a 0x12c299808d0642)) (q (w 0x2a600d874d00ca 0x1e3418a86711421 0xe8c0c6886702c2 0x288c06b816684e3) (w 0x8d411782cd00f2 0x219c0b08315059e 0x1d3409283a300ca 0x39414386d081af)))) (q (q (q (w 0x2e24388880b0e6e 0x49406b82d30326 0x12c138872f0576 0x1f4c00d87a10e9a) (w 0x12f206bc7b50152 0x12142a0853d153a 0x14c4402851b0746 0x1cbc072812509f2)) (q (w 0x203444484890e22 0x1d34032804b01ae 0x2a43e9801b0f42 0xf8440240d78f6a) (w 0x20ac112820f0a82 0x21cc3068081036a 0xdbc15682b70bba 0x9ec11e81b90376))) (q (q (w 0xe8c405828704f2 0x1dc43ff87c30ad6 0x39400d80650096 0x17f4496887d024a) (w 0x1c4439b85ff0bca 0x1d3405487d31112 0x2034244872f0f42 0x1ed406b85c1146a)) (q (w 0x1acc4fa8b4281af 0xbbc07989ed13d6 0xe9c460838b0fc2 0x19403c807b0dea) (w 0x1f4c00d87a10e9a 0x1fdc45c87b50152 0x214434c420f81ae 0x14c4402834304e3)))))))) (q (q (q (q (q (q (q (w 0x208c417864e856f 0x245444a8339068a 0x1f8448f83c3079e 0x38c07280f30e22) (w 0x1fb439782b7096a 0x12c08f8137024a 0x2a2a15bc74d00ca 0x2eac20f880b13e6)) (q (w 0x24dc1f384930c66 0x27b2190c0650686 0xdbe3f084ab01e6 0x24545d5888705de) (w 0xf0e3d0874d00ca 0x194177830306dd 0x126a1b7c7a10e9a 0x1a1c45c8387071e))) (q (q (w 0x1943a681670bf6 0xca425d43cf86de 0x59c2fe88bb079e 0x1e8405487d3056e) (w 0x6c45c80650e9a 0x61406f8114879f 0x2b7c0138141003e 0x124404a802b13ca)) (q (w 0xe3c1d383eb07de 0x245c4b783c300aa 0xf3c3f683430642 0x1924298880506de) (w 0x59c2fd86030d0e 0x1fdc45c820f056e 0x6c05487d301ae 0x1d34032804b0f42)))) (q (q (q (w 0x139c44f401f8f6a 0x23f45418a3710b6 0x47438840a9803e 0x1fdc2aa82650d26) (w 0x2bf44058a25063e 0x21a440984730b76 0x23fc2b58235071e 0x2a0c03280a90a36)) (q (w 0x7c47e87b51432 0xb3c16682d30f42 0x146028807680cb 0x15c4434842d1225) (w 0x2a450e851b06e2 0x23f43da8a1900ca 0xd0c024401f803e 0x1960c18ae48093))) (q (q (w 0x251a054c07b1055 0x35e08981170646 0x25e0758915012d 0xdfa0a0c8351279) (w 0x1ec25b420f811a 0xade0c780b684cb 0xc86079844d0edd 0xdf20b0c81302c1)) (q (w 0x39c0b4436f87f6 0x5360a686d481cf 0x1eba1e1c5a70fcd 0xf3e40c88c90baa) (w 0xf86302856b0549 0x80a1fdc5d30ea1 0x267422b444d9706 0x2cbc4c983ed11ce))))) (q (q (q (q (w 0x3a4204445796de 0xe341ac838a896f 0x12f643f84be8977 0x1bec392807b01cd) (w 0x1dda073c7170db6 0x39a2b8c66b0ba2 0x1b4c37540e78a1a 0x39c59b460580f6)) (q (w 0x292c04a40e782d2 0x1bbc2ea86f6812b 0x2a609280a88c1b 0x221423986d71115) (w 0x193e2e887d48c67 0x2b3a338c4f1053d 0x10942494297852e 0x158c1e4854e8d27))) (q (q (w 0x26604c88168da7 0x1b6e37385a50de5 0x1ec046890f130a 0x2112375c84500f2) (w 0x1cb237ac9b108e6 0x2bca388c7210b4a 0xa3416b472582e6 0x11fc4d8472f8466)) (q (w 0x1c963928711108a 0x211439284731201 0x63c39747259362 0xdde29983768e5f) (w 0x124a3b8c5771265 0x169c4f147a18ba6 0x83e299820e8f6b 0xbfa2d1c5a31381)))) (q (q (q (w 0x169c33d42ff85ce 0xc862bd83208cf7 0x73225ec5a10979 0x175424741cd8ba6) (w 0x1f0e2bb8938891f 0x5020a5c1830295 0x1404c414185d2 0x1aee2cf86ba8133)) (q (w 0x222d1c52f0b45 0x1e7a3e9c28d0512 0x5c35545f98bf2 0x11c5a989ff0b12) (w 0x17142de86408d57 0x1f042d287a68c83 0x1fb62aa848e8fc3 0x1714493854f050e))) (q (q (w 0x109c4e4872511fa 0xee443187f78772 0xa4423d86108fff 0x184642289b111fa) (w 0x1a1c33787ff0d11 0x23f42de84270922 0x2bcc4e489b10e4a 0x2016375801a8fff)) (q (w 0x1a241dc854f0ac6 0x1a1c41c866f0ede 0x249c21284910d22 0xe3c3ff86d90c22) (w 0x26c439288fd0b7a 0x1bd448089c915e6 0x11a423383268fff 0x23f42e285bd0a9e)))))) (q (q (q (q (q (w 0x10943f684250e4a 0x3cc42287250b8a 0x1bd448089c915e6 0x119c49747ed84fe) (w 0xa442a786d908d2 0x16f43f689270aba 0x3cc42288fd0b8a 0x272457986f51202)) (q (w 0x1892233c7251362 0x26c447e855d0c22 0x20e4402876e88d3 0x153c1dc86890cee) (w 0x109447e88450da6 0x2bcc2338469124e 0xfcc39289b11392 0x15022aec6f51202))) (q (q (w 0x23e2166c5b7059a 0xb3416b8235045e 0x119c2ae88fd0aca 0x6f2166c9b10ffe) (w 0x185413e86db00f6 0x1b642ef80c1031e 0x1fdc00c8281050a 0x48c09086ab0eb6)) (q (w 0x1dbc25f86890812 0x18dc337881b098e 0x1a44343868b1072 0x11a449384250926) (w 0x11fc480871108ce 0x1c942e285bd08e6 0x211416683f31362 0x272457980f30fc2)))) (q (q (q (w 0x10c43289b08243 0x2802091c8fd0242 0x11ec41141bd906a 0x17fc40d86410db2) (w 0x107c57986eb02ce 0x153c2aa89c90036 0x1c9442283cd0246 0x48402189b11246)) (q (w 0x218c493428191fa 0x48402189b1079a 0xa0442282cd91fa 0x145b38a268503) (w 0x28cc50a8a4b0606 0x2054356838887e7 0x11a62a3841488cf 0x24022a3c5471415))) (q (q (w 0xb3439285c5091e 0x48c4d88473083e 0x21141e6854f0aaa 0x123e47e81210086) (w 0x123c4e482870db1 0x48c16689791046 0xa0408f8845079a 0x48647e81210086)) (q (w 0x201a091c2b91061 0xa0639887ef0d1a 0xb363f785d10fe1 0x123e37c85d10ded) (w 0x15763db85d10f71 0x1cc22dbc65f08c5 0xb3409688ed0ba2 0x1fec2d087ae8c23))))) (q (q (q (q (w 0x148e29182c88c2b 0x2d1a312c9d50a9d 0xb4439e46418abe 0x5f45c7870c85a3) (w 0x15040ed853c8cbf 0x76e555851d0a12 0x1fe414380e50999 0x29f233bc7470e1a)) (q (w 0xfa346c7511372 0x46608c8117031e 0xc2426f802d0831 0x15e414385128833) (w 0x1f2c09b87a889bf 0x22c433b46ab8e82 0x2d840f746778f36 0x1b345b881668d5b))) (q (q (w 0x1b6602a81428d9b 0x3021fdc3fb0e8d 0x169c0a6424d849a 0x169e3018166829b) (w 0xdea1f6c3ed0ae9 0x3e45d146a58d4a 0x14e07280528dd7 0x92388cb590e8d)) (q (w 0x9605980b10306 0x28da058c5310d05 0x147c50b41838ad6 0x2e042cc8a9903ae) (w 0x13bc173895512c6 0x1a0e2b589b10f2e 0xdf2392c7830f49 0x1a1c32e88e514d2)))) (q (q (q (w 0x260c3eb837d8936 0x26c40c185c70b7a 0x18ac50b465d8df2 0x13bc17480e10766) (w 0x1ea41ca837c8c57 0x16f432e85a10dce 0xdf64d881830b8e 0x166232eca871521)) (q (w 0x212448a8543059e 0x2ac41be84ef05d2 0x1a0c30a862b0cba 0x26c43cb84ef05ce) (w 0x60c27785930ad6 0xfac40986e286fb 0x12641b3884289df 0x16444ae86990abe))) (q (q (w 0x13943cb818309de 0x1ea20c1c56b06fa 0x15844e1437d975e 0x168437c462b8992) (w 0x25444a546838dce 0x2bca17cc2f9122a 0xeac4ae46e3963a 0x121c1da8b348757)) (q (w 0x1fb60a388be8f07 0x164400085470279 0x2c5c44e88ad09de 0x1aec2988738827b) (w 0x1d143f6813d0e7a 0x1c5c445875112ba 0x1ada09eca470f1a 0x150c2a084e10a22))))))) (q (w 0x4f609e874c8a8f 0xdea2c8c28905ad 0x97408a46b7865e 0x2cb4390411b8236) (w 0x2c045b8425d824e 0x1bcc0b8872c8e9b 0x14602880b48fdb 0x384c70902c9)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605294268622),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,46),(14,127242025229758921382625287),(15,242),(17,118761216090310),(18,515043206896254627164032450700),(20,1094495119867461830),(21,972895730904719498),(24,15571108008),(27,65289927187896921448718471),(32,977373488317800582),(33,1753174),(34,1032515439619671655611281924127),(36,1058470171944542347),(37,1982583),(38,139103993200816),(39,126033247002113479417102347),(40,4219246330294658346999938901188744),(41,2393519944684095028252201565020185),(46,114363102093451),(50,65289410557456870878118033),(51,71333560125763489681776779),(66,14362542103),(69,272361317486802147735217815566),(74,124254478786698),(75,14228791439),(76,114363102445707),(77,123705796829329),(84,2231211147835163439993893148663825),(85,1450038),(87,828759099198120077),(88,316949526648469115558536011802),(93,2535548817783202240660741470543901),(95,38690127764707353998016538),(96,19949416080169151672434694),(98,534854176828936409132123234440),(107,7527100332376132337812),(112,136903426154641),(115,5801299032134907307719703222542350),(117,14228791441),(123,1639378441399263276),(128,11142315338119512449038),(129,7822212208757929246856),(132,1558295504352665629),(140,534850550051423518200377278598),(141,7969808679346279465096),(144,15704932475),(145,940873120095352198417707655213),(158,15101132830),(160,113812943544462),(163,16711950465),(164,11693407055853687609605208276125465695437935886367),(165,534852967607865303783185719431),(166,316948317427429538154762461198),(167,7711567773113227837576),(168,62871116281940435107168392),(171,12684796050),(172,316949526648482610962644516878),(175,11585037196439035723823),(176,1777840),(177,139103321718937),(178,1288047087694594070),(179,1288047087694594062),(180,1288047087694561294),(181,1288046537603203086),(189,85772108693537),(190,85772108308513),(193,2039931),(196,101166680875153),(206,13355992209000575352867),(207,98967590600871),(208,94018043199622),(209,98416425255046),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,2900067),(222,968390482009923719),(223,7600761203478323535903),(225,11275657350),(229,16980385945),(230,37783433390982035835158560),(231,138555177124066),(234,133604488110110),(237,8670987648019868524724),(245,896305464738879200474060775435),(246,16912441374),(247,11544125578),(249,11585104777371481120794),(252,139103322177696),(253,702614872076328991),(255,133606435012781),(257,16711811245),(262,38689980141187678482087983),(263,12322780866295170981919),(264,1121520015965233312),(267,117570471175457090184601610),(268,130307295944872),(269,1121520016233332893),(280,37783285817036593588559932),(283,13892919441),(288,710609924673056132605642268686),(289,316945899096174978374939443231),(291,12081062034),(292,16241819827),(294,19949416102687149809287174),(302,85768014127131),(304,116009685147786),(306,272361317486784133336708333585),(308,37480722136060135406370850),(309,13490323601),(310,38689684948256949222498321),(312,120410416431261),(313,1013429227130060960),(314,777473497390351719200727482394),(315,15385071005063971299375),(320,856729469220357354223823347743),(331,1013426478082556073),(333,123709555286161),(334,15101255837),(335,9298280537012527562924),(338,1135030265225158734),(339,2393596696664114799487050347364366),(346,138555177124045),(347,7674638252319962136712),(358,1135043460169998426),(360,70730204155699233122680846),(362,123709018210464),(368,113808983597127),(370,138554170015913),(378,1468216364308684806),(379,1121529913650372809),(380,968390482010382475),(383,118210990121095),(384,11437526291494759424041),(387,12685041810),(390,272361015070861788942319140878),(391,53199119357155448965939336),(394,119310971953294),(398,136904298897592),(400,26297162157928485549760526),(402,1049431081818857606),(403,36391713812676231738160647366114541590),(405,900812294585450633),(408,65288783476248604570755208),(411,123709756743895),(419,16711868569),(420,37783285776497049512304672),(421,1094505017351413986),(423,435803256506617749804300730504),(424,2596450522304369846279297107755034),(427,136905507037391),(431,458091013175318998247556653196),(434,435806883542358030672054009992),(436,8597106073040023912593),(439,826979915844452123267624984590),(440,139103993143472),(441,15839396013),(443,12322785372643577421855),(444,12322906976431257542726),(445,12322920481182758551566),(446,138552290533454),(447,12322920480632667160590),(460,94909310618605151255388186),(466,1013428677307007121),(469,123709756219537),(472,83569393745953),(475,1008921229322158224),(477,1139547609621012695),(479,15839395985),(480,1522266157712302098),(481,1008926171553595451),(483,118211795427475),(485,13960323245),(487,1117021365481775147),(491,12987084341975443939360),(494,139104597016749),(496,123159127793742),(497,309514329630138465305336471574),(500,133605831123122),(502,1135043461982658740),(505,124259244081359),(506,5030617005654120920731282910216344),(507,14020088509750865256508),(508,1139541012885921888),(509,138553498542110),(512,15975272211238770434074),(514,12618104419557713788998),(515,12618104419557713788950),(516,12618104419557713690646),(517,846853145456794517391634776082),(518,972895730904678534),(524,1017932277471658119),(528,123314123386405015691821122),(529,38689205251843488890486801),(534,1933481),(536,12416606363),(541,139103322185943),(547,11621804568401846419473),(548,123709622419609),(549,16711122998),(550,136905506955437),(555,1121513967308898456),(556,74961702814824861019668632),(557,1053962164874338334),(559,319412711566921236721759862801),(560,1558312547387064346),(561,1558312547386998810),(562,12765696388194831515674),(563,1067469673812541582),(564,9039999095636198351046),(583,1135043455203942416),(584,12987084341976047943712),(585,1585337444088872992),(586,1094495120471548054),(589,1585337444088807456),(590,12987043809579334107159),(591,1558304301049831450),(592,38689205256323997699883030),(593,139104933011691),(594,4612231018310374096936),(595,8744815161659289624774),(596,1053962174002233551),(597,26599578080272879938953242),(598,8966104026902922166476),(601,1585337444088873040),(602,316949526648482611512735875086),(603,103367511405016790554042393),(604,38690127764707354400718880),(605,113813212414094),(606,37781108803955435071840278),(607,10551803340134145040406),(608,16980467937),(611,10551929453568162258970),(613,16242262243),(614,316949526648482624708486250518),(615,1032515441575166157706720935962),(616,316949526759163106193173790745),(619,936862533759066254),(620,1044959372726902990),(623,316949526759190140437536366617),(625,36272091504896278249619508),(631,15571034312),(636,316949526648482611512735907862),(637,7708172342585058639871938595741722),(638,1860057023036440686),(643,138555109933185),(644,8707921672962785812686),(645,129758144512172),(646,10551803340134145040398),(647,1540348728224276502),(649,316949526759199150936802656312),(651,32947139636544433371283490),(652,421969743123305908487784679338599533338646),(657,1135044007980073116),(658,1121520016837714127),(662,1135035764528619696),(666,113253321924623),(675,4219176991143614365230036650197048),(683,13288915049),(685,136903694557337),(686,138555109154874),(692,13960085673),(693,2072825),(694,272361317486802147735217815569),(695,316949526648343008170691780630),(696,9298276004824792498305),(697,133606435012778),(703,7708187196958725082319566899257424),(712,846776247560437913),(713,136905507012789),(717,14020102025498287628317),(721,13355924648408021327914),(723,1932061834408574990),(726,777502516148493557004636192815),(731,302090618403339942198694330382),(737,136901547172019),(740,1945625415956480110),(742,133605831139541),(743,1909596618937516142),(747,14351864145614343323654),(748,936862532081139847),(749,14499438098204019736582),(750,14315123789751604543522),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3449143),(755,3481903),(756,38690127764707354400653344),(757,3547451),(758,1891582220428034158),(759,14499591230488700059682),(760,14647165183078376472610),(762,2596450522304259084717622877667345),(763,98968060395688),(764,138554169581622),(765,3383583),(769,3514655),(770,614082942625356764696279244815),(771,14794739135668052885538),(772,133606502392010),(773,1873567821918552174),(774,1117015862554927120),(775,10551785325185745502233),(776,76171477202652687275352091),(778,138553498493024),(781,1013428677307007133),(783,3547439),(786,1099011913835552919),(788,1135043461982617785),(789,136905507037365),(790,136903090577553),(791,136903090634897),(792,2393596696664114803993399022370838),(793,139103322103968),(795,3547447),(796,16711876761),(797,16711950489),(800,9187573042178359443655),(802,10551893420373096783894),(803,80273610948638),(804,1927611017446998126),(805,139103992938665),(806,14564286664),(807,1117005965943611470),(808,702641815480746012),(809,15052993570294320398402),(811,117570471193471488694116358),(812,86441553801713007995387935),(813,11585118260682304167978),(814,136904768585881),(815,1008892088638775327),(816,3481935),(817,3514703),(819,130307900211400),(821,1116991675178483832),(823,3383639),(824,9298280510623711592617),(825,3449175),(826,3514711),(827,614085964939833761821348331570),(828,3383643),(829,27506087995559712257204238),(830,16980181149),(831,67963555881682433734205539306254295058),(832,3514715),(833,138548129783824),(834,1053922586415644778),(836,12617969311018801094687),(838,12766281934770598953084),(839,3357640720225304567830),(841,12987084355170791514144),(844,14698479773),(845,98967590625448),(846,127558517186767),(847,32644945066125572801159182),(849,896337199484379458005610487855),(850,13392831637457912545294),(853,119860592492571),(854,98968060395691),(855,11812020305),(856,1116976276444995642),(857,316949526353235657380768178207),(859,100949364703452945466384398),(860,316949526648482647250689458208),(861,601677549331139985397229510685),(862,114363102478407),(863,292170776262191395368325029902),(865,3416445),(866,139104932929761),(869,316949526648482626907777875994),(870,10552519480644684996622),(871,316949526648482626907777941530),(872,390665427347916058340759913963029447000086),(873,1139544311086096562),(874,10551947470165694996494),(875,1139530567056482505),(876,119857170497679),(877,128652525133840),(880,1679536),(881,1007646),(885,64986551913254707258335368),(890,15705317499),(895,810742502202212376),(896,16711876777),(900,36875595174980368677945366),(904,1008919572671488015),(909,16309305557),(910,968387729405624455),(914,16912441398),(919,103365435662481),(923,10551803352778528759833),(934,119857236664347),(937,3357640720225237385230),(938,139102919516359),(940,80273610948662),(942,98967590600762),(943,927821796849270862),(944,316948317427429538154762461206),(945,1585333595798110233),(947,981864992377716826),(949,133605831098514),(951,10551929453568162258958),(952,12618117929806504124441),(953,1135035764528775372),(954,1508776250423509024),(955,1135006073687965820),(957,1139544312226742453),(959,13355929156955920621615),(960,138553499271369),(961,1013428124397052049),(962,123615100291544634567647238),(963,1058462474557808840),(964,15101264017),(965,13023896755983721480206),(966,15101132957),(967,139101979672721),(971,16913219707),(976,1585335794821431328),(981,1117015867252219962),(986,1558295503815794717),(993,4501550550019692224592),(996,136349911801884),(1001,101716369547399),(1004,133056612335782),(1005,941338644052091025),(1006,810742502202146832),(1008,15704481859),(1009,134702188298408),(1010,50031403196443),(1014,8633778867209890963487),(1032,1094495120471548102),(1033,1777873),(1034,113813011112078),(1035,936862535235272838),(1036,136355146301483),(1037,3449209),(1038,1008859099196284955),(1039,318540520065241514434565715447331659440142),(1040,133606435258566),(1041,119311441690777),(1042,302075505649831975439258796046),(1043,118211392749710),(1044,8634058129426297249996),(1046,86446239585456102966550550),(1047,972895730972352647),(1049,977397681265098894),(1050,116562259992721),(1051,954876934080757899),(1052,3547423),(1053,86446239531406310368337942),(1054,55616823422429918951276689),(1055,1067467474789310662),(1056,8966090515553747280019),(1058,15705260155),(1059,36573216146123571549315086),(1061,16643973207),(1062,16644751479),(1063,1094498968963571890),(1064,13893189833),(1065,11142328875306673487886),(1066,118211527385238),(1067,316949526759199147637865119800),(1068,12416606354),(1070,7490080713748104462364),(1071,16712040624),(1072,1121523864993988761),(1073,1139547611231568050),(1075,123709555335328),(1076,1139540462124204220),(1077,959354691829022856),(1078,103914385932318),(1079,3514721),(1080,10552519480644684996630),(1081,2028404386284037923462673126735878),(1082,136355146293354),(1083,810742502202245148),(1084,10551974491763392094230),(1085,34230785264309280036341787332559757334),(1086,3416379),(1088,1008886590141939808),(1089,123709756678351),(1091,118211460325578),(1092,139103322103961),(1093,16980385992),(1094,1094498968963571858),(1095,122407096840672632358789126),(1096,86446239810629487265308694),(1097,1139539912368390332),(1099,10588962553855329320982),(1100,15705161839),(1101,136353267245134),(1102,14362271774),(1103,16980336840),(1104,1117015867252219958),(1105,98967590600758),(1106,1121530462063755417),(1107,14315123807345938333762),(1108,123709622001783),(1109,136347428249630),(1111,118211594518678),(1112,136354475204704),(1113,15167701063),(1114,963853886832238615),(1115,133606502391978),(1117,3416411),(1118,2842967),(1119,138555109154846),(1121,16980386001),(1122,1139547611231748312),(1123,139099764621342),(1125,136354475286558),(1126,14563532854),(1127,136354475286582),(1128,1135030261869674529),(1129,954877484105007302),(1130,9298276039463032750258),(1131,124256894943367),(1132,15167184935),(1133,136904298856605),(1134,128656685785118),(1135,133606435135701),(1136,76473192180281568256450764),(1137,13960028327),(1139,14564270256),(1140,133605831155925),(1141,128657893744736),(1143,136351858401432),(1144,6494024117452704669832),(1145,8634058125577939419334),(1146,136904969683117),(1147,113812742193233),(1149,11812053073),(1152,128657893843040),(1153,128651182932074),(1154,10588980569902770634778),(1155,10551947470165694996502),(1156,91277958146518317667762190),(1157,8264825958692135837751),(1158,455612715245090992391564951686),(1159,128656685883470),(1160,124806650798248),(1162,14228791503),(1164,8707872122370828664976),(1165,136354072551514),(1166,138555110105273),(1168,15168225414),(1169,1139544310817661106),(1170,113813011112134),(1171,136355146326136),(1172,3481963),(1173,85771571437601),(1174,3416427),(1176,1139547057851531384),(1178,118211594018951),(1181,15570952337),(1183,1094495120404332698),(1184,118211393175694),(1185,129206576586928),(1186,118211594215559),(1188,118211594559638),(1190,62871485144761566481203340),(1191,123709622509772),(1193,15827837887833084313622),(1194,136904298930380),(1195,128656685785135),(1196,10551893420373029634070),(1197,129756265054353),(1198,15101288648),(1199,38689980145717118780432426),(1200,123708951314630),(1201,15101288657),(1202,123709555318944),(1203,8634040080387332194393),(1204,15100780697),(1205,129207784546506),(1206,133605831172309),(1208,7563957791726800871560),(1209,118211594494102),(1210,79168461332495),(1211,8966176093292985958600),(1212,120410617782426),(1213,1058466322848104590),(1214,136905506881749),(1215,128657222721642),(1216,316949526648482652748918636586),(1218,986404880519405710),(1219,14027399334),(1220,134156727967954),(1221,10588980570453130428442),(1222,94909975115782900746747951),(1223,15906717885),(1224,15839592617),(1225,16711811248),(1226,12765709902292852490266),(1227,133606502391985),(1228,16617114724944771795730637837180223498),(1229,2028466291749516060052333485178886),(1230,15101231313),(1231,492749140259787098854652861109890529427490),(1232,9150593965844059193473),(1233,316941969755170267668999782422),(1234,139103321661585),(1235,119857236893723),(1236,515043509127709532471063355532),(1237,118211594543254),(1238,16980385968),(1239,1044949476652400784),(1240,16913350779),(1241,1139539913509298381),(1242,103915124400182),(1243,1017931177355690118),(1244,1135026961186545691),(1245,1508776252101541998),(1246,70427603630808318149271692),(1247,5838848023),(1249,1121530463943221474),(1250,14363025563),(1251,8966176093292650397874),(1252,15704481846),(1253,85222352937094),(1254,118761685926023),(1255,114363102478471),(1256,15168250022),(1257,113253590360079),(1258,12416606359),(1259,8966176085046648750284),(1260,101716369547318),(1261,138555177124048),(1262,1288059182389575694),(1263,136904366031017),(1264,37783433399996382519623712),(1266,16712106200),(1267,1094498968762245330),(1271,123709354016928),(1272,9298276039463033012434),(1273,1139531116476752071),(1275,129207784521866),(1276,15570960529),(1277,114363102224523),(1278,1121530461929537689),(1279,11437373169657520209951),(1280,968388282986668167),(1281,8707921672962785788108),(1282,136905506955477),(1283,14630739998),(1284,138554170278089),(1285,118761685926095),(1286,16712040656),(1287,986407080080040137),(1289,986407629298909323),(1290,124259244040358),(1293,103366442352785),(1295,9335110971468910543052),(1296,986402131404865678),(1298,124806650757288),(1300,1558295504352665631),(1301,129208186962093),(1303,9298276039463636992210),(1304,129758144512205),(1305,124259244040326),(1308,127557778923686),(1309,16643973178),(1310,129207784562893),(1311,8929206035155875692742),(1312,15168250054),(1313,15168364745),(1316,11275657359),(1317,15167774855),(1318,1139544311555875029),(1319,118761685852310),(1321,1058460275534078091),(1322,15839338695),(1323,15839338672),(1324,868382),(1325,1094504467595477198),(1326,1121529913046376658),(1327,1139544311555596466),(1329,123155772473377),(1330,16980467881),(1333,136903627759821),(1334,129207784661197),(1335,118761685434503),(1336,103915124400267),(1337,1058460275534569670),(1338,139103993274569),(1339,16711958694),(1340,1053941280395296874),(1344,136903762043084),(1346,119856968982552),(1347,136903761952921),(1348,114363102503054),(1354,14630740022),(1355,981883686357368922),(1357,136905507037400),(1358,139103993274572),(1359,1704105),(1361,127557308981417),(1362,86447494243329625943932975),(1363,133606435135689),(1364,138554170351817),(1365,129207784546474),(1366,79170139185167),(1367,113259361722383),(1368,123155504037921),(1369,927840490828922958),(1370,62871706577752443885592712),(1371,113260167282715),(1372,119861129699418),(1374,98967590600734),(1375,1117015867520983130),(1377,133606434980006),(1378,133606435258534),(1379,1324087980549529606),(1380,119861130453138),(1381,65289410570967669760229511),(1383,127558450053296),(1384,136905506881717),(1385,117661100073106),(1386,3342435),(1387,8264992619920727711840),(1388,1139547611231781052),(1389,2028466291749516073564784185065478),(1392,932325396946477086),(1393,15168250025),(1395,7969898747490334834833),(1396,123709555343505),(1397,138554170417353),(1398,103365435777184),(1399,7896134288640320413774),(1401,15704481822),(1403,981888633891168346),(1406,139103993348268),(1407,1053962174002225297),(1408,981870484633411611),(1410,127558516875431),(1411,15168225427),(1412,684613670324084766),(1413,16913350825),(1415,4564077006535383658608659358941318),(1416,103915124400158),(1417,123708548317337),(1418,12081045534),(1420,123709084262415),(1421,136901614207006),(1422,1925150),(1424,136901278662824),(1425,12081045558),(1426,127557913092262),(1428,128646484713515),(1429,1008905284121591904),(1430,85768014356507),(1431,16711876792),(1432,98967925956662),(1434,1013428127618662560),(1437,1008885483583037465),(1439,9150593986187239162008),(1442,2231305244274544438639662979080209),(1444,1135035757279698987),(1445,1094495120403939478),(1446,1094502817254269129),(1447,1094495120404390089),(1448,1094502817254269082),(1449,11437373169657520111647),(1451,7969961829223145488518),(1454,41875225666782005104206695762565955729),(1455,118761685901462),(1459,977399330868158606),(1460,6789194545029046280331),(1461,120410415964299),(1462,76169115848285464615452828),(1463,16712106168),(1465,1022440824364204174),(1466,129757473013905),(1467,1058470171944542346),(1469,963853889651286074),(1470,123705595469969),(1471,136905506857049),(1474,1013424279059169433),(1476,136904298848432),(1477,8633724803119682150415),(1482,15975362285431414972430),(1484,1135043461848514770),(1487,264946674384318917356229492767),(1490,6641602569793717756041),(1491,1013428127618687136),(1492,56825306493165181198278796),(1493,116562125734086),(1494,133605830647955),(1496,12766200854575619227674),(1498,113812742217870),(1499,1094493471136981199),(1500,8633760840166997958711),(1506,123709555343517),(1513,37782879876059936313393181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e623fbc1e90d95 0x8d414b47e58fca 0x1d3c21486fc8fff 0x202e0c98b12900b) (w 0x1032406c3a30715 0x20bc443838b00b2 0x20ae143871e881b 0x1bea418c93f0001)) (q (w 0xd8c4c9482b9056 0x10e420b436390be 0x23a45ab4843878a 0x2424c3c507d2) (w 0x11ec1ad885b910e 0x21fe414800090cb 0x21fc1e689450385 0xbf427384dd11c6))) (q (q (w 0x204c43282ed153a 0x76e53681da90cb 0x3aa442cb0b1221 0x22564ed816112fa) (w 0x24d2456c4250d71 0x28c450f48b9879a 0x77c19248c18a36 0x237c55382ec864b)) (q (w 0x23962cf87c29193 0x6061ca81810d71 0x27da1adc35b139d 0xd841ad433b8676) (w 0x176601385d886b7 0x82603983670411 0x240a1e1c3c30f5d 0x1512474c5d50ba6)))) (q (q (q (w 0x182476c36106ce 0x17419e806913f6 0x12144aa405d8122 0x2484209876a80c3) (w 0xc4c2348a4280d3 0xbb417b877305da 0x2a044be89e5118a 0x2c8217bc4e506c6)) (q (w 0x2cbc56881d7045e 0x110427284ee83af 0x10c02582f703ae 0xfac43241d78af6) (w 0x204c34c885a8627 0x24b44c685030652 0x1ec080861710fa 0xc4c11c8aa90dee))) (q (q (w 0x15ec02185c50b96 0x201c26282250e9e 0x13240eb88190036 0x9da189c5790096) (w 0x4042dd86170a22 0x1bdc335807b0aca 0x8d411789310036 0x21fa13bc2250472)) (q (w 0x14dc29c84dd0eaa 0x9dc3a7433d86ce 0x12c2648807098a 0x246a13bc57903ae) (w 0x1e3434c88b1168a 0x12b43c044698b96 0x11a417382e915d6 0x2634025857b0086))))) (q (q (q (q (w 0x1ec080861710fa 0x75c2bc88070e9e 0x6c40c82390dee 0x12c264831304ee) (w 0x9de112857903ae 0xc4e1e6889f1731 0x28cc1e283eb0831 0x12c189800107e6)) (q (w 0x10c13b8a4303ae 0xb438e42778af6 0xc4e50a8a331492 0xc4a20cc4bb05d9) (w 0x1932234c69d09d2 0xe1c20684a9154e 0x2eda254c0010606 0x425489151026))) (q (q (w 0x193613b81608a07 0x20444f384d50a85 0x140c1e682770c9a 0x1936025857b0086) (w 0x38c3e481250941 0x258c4a486991162 0x16fc326838f169e 0x75c28183cd0e9e)) (q (w 0x12c2bd80430af2 0x22c40b987c88943 0x10c5a789630d32 0x1a62326c04b0af6) (w 0x1cc437b866b84d6 0xb54458817302f2 0x140c250816d0c9a 0x15e40eb874f04ee)))) (q (q (q (w 0x12e025857b0086 0x157c20b86250b29 0x166213bc3c503af 0x1062250c4f11546) (w 0xb0c00744198606 0x75c1764625857e 0x13544f341d79502 0x33420e464d882a)) (q (w 0x1a762a5854f09aa 0x193634e858d0c99 0x14a3b9c18b0f05 0xa1c44b485b850e) (w 0x582307c0e50c1e 0x25721d2c3a50472 0x21fe0c988659626 0x846238821112b9))) (q (q (w 0x1912024c04916ed 0x9cc433489781ca 0x6460c883a491f3 0xdea47ec0f30619) (w 0x1dd623683290eea 0x59c2fd86870935 0x9ea3bac775023e 0x10a425b48ff850e)) (q (w 0xdc61b88892896f 0x136610184e509b1 0x132449c38f1325 0xb84248404d86e2) (w 0x17ec33986870812 0xe5c53942e18bfe 0xe8c53b845886e3 0x11660c98b84872f)))))) (q (q (q (q (q (w 0x5aa456c5771159 0x6a481c241026e 0x140c00f49118a62 0x245e2bc87029227) (w 0x2674254c4a9003d 0xbe248dc337086a 0xc0c20642f985d2 0x140a497c3a3123f)) (q (w 0x8c4ae49319022 0x10541f38931147e 0xbf44ae84a89263 0xde2254c91b1262) (w 0x1c2c48b852f1376 0x1c1c387859d12ba 0x13242e643798ba2 0x1c4c20a82ef06f2))) (q (q (w 0xebc00f897d078a 0x24bc254838f133a 0x140a1bcc91b0e2a 0x7c1bc84a988e6) (w 0x167636288c486f3 0x1b160008b4f12b9 0x275a05ac2390169 0x7a48bc4c914da)) (q (w 0xe44259491b9586 0x12ec038894c9263 0x7a40a449338736 0x2d2c00f49378a62) (w 0x19ae11c866a9273 0x11f423c8a810959 0x213e427801e927b 0x25162ea856b0e25)))) (q (q (q (w 0x1bf432f866b1561 0x24fe49f801e928f 0x25162e989450e29 0x1e52022c045003d) (w 0x1c3203ec6e500fa 0x5e43fc4945928a 0x1d1a4a4c74f0dee 0xfe61fc86ef0ada)) (q (w 0xf3a470c47311c1 0x22243e843cf8ad6 0xa1c204870f05e6 0x16722c1c57b0b06) (w 0x2d4c2c1881900c2 0x5ac2ff85e50ce6 0x10c07982a1003e 0x6ec04383cf03d2))) (q (q (w 0x122439642a18036 0x9f22c1c16b024a 0x160c2ff85e50542 0x3cc2bd80870376) (w 0xf3c00d81e90086 0x2d4c0e482208543 0x179c2ff85e50372 0x11cc1e741c98c02)) (q (w 0xef408482bc8b07 0x69c30385df0c86 0x1fac09b82ab04a6 0x16a443989ff0b06) (w 0x1ff40f381e30332 0x16f400d81e90f82 0x17942fe88bb10fa 0x222438741098bfe))))) (q (q (q (q (w 0x2d4c04682830fa2 0x179408481b90392 0x170400d81e90bfe 0x6543194109879e) (w 0x23403d87d10de6 0xa1c28c860e834f 0x267410d41c9824a 0x51c3fa421b8906)) (q (w 0x10ec0fc425391d2 0x17fc2f281c88507 0x1cb43a5873701ca 0x1ff43cf85bf031a) (w 0x72647487f50f82 0x4dc150810902d5 0x23a43fa879f034e 0x1fac074874b0086))) (q (q (w 0x72414184730086 0x42647487f50f3e 0x2d2408481cb0e1d 0x1ecc12988190ba2) (w 0x125a084c8e90fea 0xc744b2821112d2 0x58c2ae829108a2 0x2d220b1c10903d2)) (q (w 0x7a41e787af0ba6 0x51c2ae41a78212 0x72608481e9034e 0x1224168816f0e41) (w 0x18cc4e9873d08e6 0x69c0b187050392 0x1f5a0b1c10903d2 0x174c3bb41c98c9e)))) (q (q (q (w 0x3941bc41cb9656 0x157416989ac8423 0x4240f481a7028e 0x1744389410982c6) (w 0x141c0c981638e2a 0x1be42e986ee834f 0xa8647487f484a7 0xaf63cd85d30f49)) (q (w 0x141c0e5828b0b85 0x2512168c22f046a 0x232c29380e501ae 0x15ac46782d30b76) (w 0xb4412c825b01c6 0x233c07988ca863b 0x268412a831c877b 0x8d411782d10ad6))) (q (q (w 0x17042df8630863b 0x232c4a4856c879f 0x15ac08485c10dee 0x35c1228ad28877) (w 0x136c26e8ab10996 0x16ec29b852707f2 0x96412d825505a6 0x233c11d83cf036e)) (q (w 0x268418e843b0baa 0xb4411a822f0ad6 0x96611282390212 0x16ec29b833d0fb1) (w 0xc741e781b704b2 0x15ac46789a104b6 0x89411d810905a2 0x222a12cc22f046a))))))) (q (q (q (q (q (q (w 0xb461e781b7164a 0xb4414184590109 0x16ec29c85370986 0x2ac2fb848504b6) (w 0x89411d810905a6 0xa0e12c822f046a 0xb463d285d10f45 0x22fc247856d01ca)) (q (w 0x17040b68147034e 0x20ac35f86fa85a7 0x219423a817b131a 0xabc0928137059a) (w 0x1ec10f861710fa 0x16f445f848f0aba 0x42416985c10b7e 0x96414180ab028e))) (q (q (w 0x966112823b0472 0x26b2054c1710151 0x2414366428384b2 0x21c218ec5bd0e9a) (w 0x261c0b6889f0cfa 0x9f413f81b705ae 0x1a9c41c863704f2 0x10c54f84ff01e6)) (q (w 0x144445785f7098a 0x16f42dd83dd0a96 0x33411d85c10b7e 0x1f8a19ec24701aa) (w 0xbb452b852915c6 0x96419e85490ac6 0x15ac46588cf0542 0x150219ec2830212)))) (q (q (q (w 0xf3e173852710d2 0x140c35384010085 0x1c6c3a684c509fe 0x16f4176889f0cfa) (w 0x6dc4c343dd8b82 0x233c2e085bf054e 0xef442a804287f3 0xe7c55783f901c6)) (q (w 0x139c2a143f98766 0x5b428883dd07f2 0x95412d82d70b76 0x96411d83cf067a) (w 0x15ac46588cf0542 0x96e00f82830212 0x69c03d86bf05a1 0x5b42df88bf091e))) (q (q (w 0x94a141c147032a 0x23403d82a50c5e 0xaf428385bf0d7e 0xcf444a8b3a867b) (w 0x9541488249128a 0xfec283823b04fe 0x132a19ec25904b6 0xcf40e78b6f0a92)) (q (w 0xe5a19ec25b0a0e 0x135c0ca81910626 0x1ec0e4848f16e6 0x2c2c4c988bf011a) (w 0x64603c8b191412 0x9ce0ca827315d1 0x1e3422c817b0639 0x8ec575836712ba))))) (q (q (q (q (w 0x9cc2a0855d117e 0x16dc19787ec8627 0x1e34166831d1602 0x22fc2e085bd12c6) (w 0xed41d7838f0aba 0x8ec18983a30392 0x96c19e8191028e 0x39a12cc10904b2)) (q (w 0x39a12dc16d0326 0x112408a40e782f6 0x152434e825b01ce 0x7241bb82ef1242) (w 0xe3c1d483a31632 0x14b45ba8541064a 0x18fc45f86610c06 0x35406382a90c7a))) (q (q (w 0x9242ae8007019a 0x15c410282c3060e 0xac411d81090b7a 0x2c2c0a3825904ae) (w 0x8d40a3857081ab 0x96412b80d50402 0x39e11a800e81ab 0x39c2fb88c30ad1)) (q (w 0x95c06a82c5060e 0x39c2b440d584b2 0xb142b583071342 0x39e06a825904ae) (w 0x18b44ad82050395 0x1ec15282530472 0x80628383fb011a 0x1ec1f083a70c19)))) (q (q (q (w 0x15ac07388cb011a 0x35412c82570402 0x1ebc2ea87b681cf 0x2d2c3b780428403) (w 0xaa431f8603103e 0x8ec12c82b10212 0xa3441e42538b7a 0x94c0b6865f14c6)) (q (w 0x33406880c70402 0x9244d088cf1196 0xb1c162856b060e 0x39c06a825904ae) (w 0x39e2918506818f 0x39c1618b0b0395 0x35412c8257018e 0x73c2c984ca818f))) (q (q (w 0x2dfc20440d589ca 0x13744c382ef05da 0x18dc3398b53036e 0x115c35386a104fe) (w 0x197427f8043010a 0x132c1b1851105ee 0x221429f8543098a 0x16f427281cf01aa)) (q (w 0xaf41fd85c10b7e 0x39e08482a10a0e 0x5c42234201828e 0x1cc445f898d024a) (w 0x9262ae8571057e 0x26745e9846f0599 0x81416185410e62 0x123c08481c90492)))))) (q (q (q (q (q (w 0x201c0738b0b0aba 0x23e2124c2010ba2 0x39c12482538746 0x49407288248493) (w 0x1cc412cc8bf00f6 0x1744124818d034e 0xb4415881090b7a 0x39c100855d091e)) (q (w 0x69c12c87328493 0x96616885bd031a 0x4940b8898b0a19 0x1ccc45f825b80f6) (w 0x15c2152c55d0b7a 0x92415282bf0586 0x424100848f1616 0x263c5ba42498562))) (q (q (w 0x13fa124c0e70492 0x267c40442bd95aa 0x16f44c685d11006 0xc4e0cd81090b82) (w 0x18c1898269009d 0xa0c4398299049e 0x200c3e382590e66 0x24b44c685d1050e)) (q (w 0x65c0dd85fd10fa 0x8a4072830d02d2 0xb442ae88bf044e 0x51c0d382d3091e) (w 0x17040b6818d032a 0x69e07381910212 0x1aa418980f7009d 0x21cc2f8892d00c6)))) (q (q (q (w 0x7d415982af0bfa 0x49405481710a1a 0x200c3e38733054a 0x17042de898d0ba2) (w 0x157407381910212 0x6e40dd8197117e 0x1744140404f85a2 0xe8c0e4895d154a)) (q (w 0x1a040738aeb117e 0xb54027863f0c06 0x1e3424780e7034e 0x10a027c0e715d6) (w 0x7c5a9895d0a06 0x13c11186190bca 0x64408485c115d6 0xb4412482d704fe))) (q (q (w 0x69c16a83b5117e 0x13e073814701ce 0x201a031c3a30711 0x7a07bc8090ba2) (w 0x184424f41918aa6 0x22ec4ae878d059a 0x170403f821f0c2e 0x8e42478109044a)) (q (w 0x8042ae80f7009e 0x2a9207bc0e715d6 0x21f430185ad0ba2 0x1e410f86170c3a) (w 0x219c4ae878d062a 0x2bac07b81c90746 0x89411c82d30402 0x4242e080e7009e))))) (q (q (q (q (w 0x39e24288e0809f 0x8944d640f7809e 0x2abc3a080e50116 0x17040fc829b02da) (w 0x116438387951116 0x1d02045c8c3090a 0x89411c86e90152 0x1c8c04587a902c2)) (q (w 0x122408485c101ee 0x2682045c04f1186 0x268207bc2c50582 0x24ec4d741a786e6) (w 0xbb448a84e705f6 0x16ec2a7852707ce 0x159448a81a683f3 0x7c0fc85b507de))) (q (q (w 0x22c1f080c701ee 0x7e20d3c04f0ad6 0x7c216898f0b6a 0x31c04583e1034e) (w 0x295c434408b809e 0x23446541a78a82 0x8064c7842c83f3 0x17042de86a50a01)) (q (w 0xef40b6830c8493 0x2d3c0db8aed0086 0x1b4c46582ed130e 0x7e4124832f157e) (w 0x22c06381090b82 0x10b429385110542 0x13c2b58569071e 0x80600f8201046a)))) (q (q (q (w 0x6dc4658a6311f9 0x10c46785c1130e 0xecc23f801f169e 0x9241978abf113e) (w 0xa840458109071e 0x7a124c04f0ad6 0x1314018424f8aca 0x87c30b892d09fe)) (q (w 0x16f42738543044a 0x80415081090b82 0x8bc1e742498492 0xfa452f82ed1342) (w 0x153a12cc56b01ee 0xf3c17683ef07ce 0x1a9c30f821f044a 0x7c12c84c509fe))) (q (q (w 0x4242e085bd0492 0x80407b82a1018e 0x7a124c04f0ad6 0x8bc4d082598ef6) (w 0x7e4124851104d3 0x15ac045820101ee 0x92428881a7009e 0x15ac10080f703f2)) (q (w 0x2af20fcc08b009e 0x1f7443b875d0152 0x69c1128239045e 0x2a62e0877b0912) (w 0x1a7c1978473152d 0x29e43ee875d00fe 0x32416782668403 0x1204000854f07aa)))))))) (q (q (q (q (q (q (q (w 0x8e4100856508e6 0x14a428880c7044a 0x22c1b581f90152 0x7e2054c04f0212) (w 0x7c054804f135a 0x31e11c8b748153 0x3263a28b2d1761 0x1f7407289a50dfd)) (q (w 0x234092825b104a 0x1d7445185bd157a 0xb1c16282c110ee 0x13c08480a90562) (w 0x1512045c1f90116 0x263c445899d09e6 0x22c11a81f90902 0x120414b40a9809e))) (q (q (w 0x22c0548235079e 0xaa2027c04f03f2 0x5d4132408b90e6 0x8e424780a981ca) (w 0x42616885c1044a 0xbcc2a783c50085 0x95c1318873003e 0x20042f282d704fa)) (q (w 0x17fc13f82d903ce 0x14c22f830d10b6 0x5d41148227112e 0x2c640e4848f0152) (w 0xe3c1d183b5133a 0x22fc072810905aa 0xb442e085bf0aba 0x7a029c14702c6)))) (q (q (q (w 0xbbc56141098ae6 0x4c01981c3003a 0x15740f38873003e 0x9ec14387c51002) (w 0xc342ff85e504fa 0x3940b48229044e 0x123c45f80a900f6 0x58c029816d032a)) (q (w 0x13c2e085bf05a2 0x13040274013828e 0x7a009c013003b 0x1324285403394b6) (w 0xed416a4053803e 0x237c00f40a98472 0x7e64e3801e832b 0xd2a100c8c9003d))) (q (q (w 0x13c00f8ac50992 0x13c0298013036e 0x289457e40138366 0xb140264249809e) (w 0x4c0278249045e 0xca40ff801e8493 0x225c300866106f6 0x170416b816d117e)) (q (w 0xe3c14a816305a2 0x15041d181c900fe 0x147c063848f045e 0x92402780130ae2) (w 0x22dc00f407f828e 0x147c03f81fd018f 0x13c00982490ae2 0x1fe2168013828e))))) (q (q (q (q (w 0x7a0fec3b504e5 0x25dc00f41ff9042 0x15a427483a30493 0x1fc28e829705d2) (w 0x96e0278013046a 0x137406781c101f9 0x117c177841b082a 0x13a4497838f0392)) (q (w 0xa5c12d84350ad2 0x1fc07281750a3a 0x8d40fe848f117e 0x13c0a382d102c6) (w 0x2994027407f8026 0x7a009c07f0026 0x14c027407f932e 0x15041d1803282c7))) (q (q (w 0x64c4328163045e 0x2c3a0b1c013009e 0xa2408b811d0042 0x2db2010c1930ae2) (w 0xfc401081b1051a 0x116417683b50a72 0x14742248b1312d2 0x64c00e81630a3e)) (q (w 0x4e0a3804f0026 0x7a00ec22f11e9 0x286c558402190c6 0x158400f414782da) (w 0x7061178a2a82c7 0x726147828b0395 0x13c27281c1165e 0x72a0fec0130ad6)))) (q (q (q (w 0x70414f823502c6 0x13c0fe858f0b1a 0x2dba0e0c0130ad6 0x704009856b0392) (w 0x13200ec04f003a 0x299407b851b04d2 0x4c00e8507009e 0x762a7801e8027)) (q (w 0x22d2009c0130035 0x169c324404d8422 0x80c5688b20809f 0x14cc046804e81ef) (w 0xcac08b404f8026 0x6c419880dd063e 0x7260ea801e8383 0x6640cd8197054d))) (q (q (w 0x28bc2b38988832f 0x72e584874e8333 0x7a0eac3cd003d 0x153400f41fd848a) (w 0x8462a8801e8407 0x1242122c4c9003d 0x4c249425b8026 0x99e009858884cb)) (q (w 0x1612134c0130b15 0x4c2c342738026 0xa0e1e2801e8503 0x7a14ac3c9003d) (w 0xf4400f429787a6 0xa9600985b28543 0x126a153c0130b5d 0x4c25942b38026)))))) (q (q (q (q (q (w 0xb4600985b0859b 0x12d2169c55f003d 0x4c25c42d58026 0xc4e4b6801e861b) (w 0x133218ec9f1003d 0x4c268431f8026 0xcbe00989a28657 0x7a19ec0130d65)) (q (w 0x25f400f434b945e 0xdde502801e86e7 0x13f21bdca4d003d 0x4c28943978026) (w 0xebe00985c88753 0x182a1d9c0130bd9 0x4c32443bd8026 0xf2600985ce878b))) (q (q (w 0x7a1e6c71b003d 0x4c27c43cf87d2 0xf4e54d801e87a3 0x7a1eec609003d) (w 0x210400f43e19022 0xfe6446801e87d3 0x1ae21fdc9c3003d 0x235400f44018026)) (q (w 0x111e00985e88877 0x7a22bcad9003d 0x1dac00f445f8b9a 0x121600986ce8903) (w 0x7a247c0130da1 0x2d3c00f449196a2 0x126e5a6801e8927 0x832259c01309f5)))) (q (q (q (w 0x133c00f420d8026 0x128c00f44b58026 0xd5e1ab801e8947 0x90a0a4c0130291) (w 0x4c2b742438026 0xd4600983508973 0x17d2260c0130d95 0x262400f44c98026)) (q (w 0x133600988568997 0x21ea267c0130b35 0x248c00f44d18026 0x13ce009876089af) (w 0x7a193c013064d 0x4c21144f9975a 0x6000801e8847 0x7a27dcad1003d))) (q (q (w 0x4c13644ad895a 0x2fe00980be84db 0x13f600f80130d75 0x7a1ebc01307ad) (w 0x2b1400f4503918a 0x144e2c9801e8a0f 0x7a28cc0131301 0x4c4af40298052)) (q (w 0x14e600986928a47 0x7a0acc01302b1 0x1b4c00f444d889a 0x48e00981228a8b) (w 0x7a2a4c641003d 0x20c400f454b94ba 0x151e00985468a9b 0x137a058c0130161))))) (q (q (q (q (w 0x4c33b44df8026 0x536009814c8a9f 0x7a2a8c0130fed 0x75c00f45538d3a) (w 0x1a6034801e83af 0x7a13bc277003d 0x125400f455d9092 0x157e421801e892b)) (q (w 0x60217bc2f7003d 0x193400f41818026 0x158e45c801e8ac3 0xb822b2c0130ee9) (w 0x4c45642e18026 0x12a6254801e8acf 0x7a2b4c59d003d 0x245c00f456d8d8a))) (q (q (w 0x15c600989308adf 0x7a009c013126d 0x3dc00f4573927a 0x6660cc801e81ef) (w 0xab200fc62b003d 0x168409682bb0966 0x1ea429787b2825b 0x1f9c21287ee855b)) (q (w 0x1360c9804c8967 0x1d2a2c1c07911ed 0xea22c2c72d02e6 0x161e00e884d0aaa) (w 0x1b922c4c2e7167d 0x2ac16b458b934a 0x5dc38182910b1b 0xec4b88a868b1f)))) (q (q (q (w 0x1c0414882d7136a 0x1cec0b9871f136a 0x164e0b6829105ae 0x1cea2cdc1770e75) (w 0x1e6c244871f02de 0x1e6a2cec7030b36 0x1cec0b981710b16 0x5e439d458b8b3a)) (q (w 0x162c38f84890f36 0xc3c04b82b68b4f 0xa244ec8b3100de 0x1b9401e82c70b1a) (w 0x1c7c245867d0b4e 0x25e0b6859d0b16 0x1c7c3cd81730e75 0x5c41da86e48b17))) (q (q (w 0x1c7c0b6858b0986 0xd2c1cc459d8e76 0x11441f587790f4a 0x17ac09380bf0772) (w 0x167446688a9075e 0x1b941d587990b3e 0x1cec0b7870302e2 0x25c3d2858b0e3e)) (q (w 0xbac1f880d6824f 0x2d60b680b48757 0x49c0b6815305ad 0x162e15f8b3088a3) (w 0x2d43ed816d029d 0x1f6c09340b5824e 0x32c01387588b3b 0x16740a745a780aa))))))) (q (q (q (q (q (q (w 0x121c224459d82da 0x2dc2c58ba88893 0x2ba2c5c12702da 0x1d64065858b014a) (w 0x44c013859d024e 0x3fa052c0b502da 0x24402c80550a9a 0x44c01380a50016)) (q (w 0x2da052c0b502da 0x2942ce816d08a2 0x49c05280dd1662 0xa24598834e814b) (w 0x1bc087810b02da 0x2be052812713b2 0x294093806f13b1 0x2b42d3815a816b))) (q (q (w 0xa241468b31136a 0x294082812702da 0x2cc408140a5816a 0x29408a811b01be) (w 0x49c0b680af016a 0x1d6402b8208814b 0x56c06f80d905da 0x49c4da812702da)) (q (w 0x37415f8ba8815f 0x2be09380af1146 0xa2400e83ef0ae9 0x34c06889b505ae) (w 0x5b405780550eb2 0xd401e8127012e 0x29405180a70076 0x294053879b0b26)))) (q (q (q (w 0x49a051c12716fa 0x26d409340a796fa 0x1632057c0a50076 0x294057816d020e) (w 0xfbc218801c816b 0x8b4059836105da 0x1152081c16d13b2 0x271408181190756)) (q (w 0x40e0b6812702b6 0x157c17688351511 0xec01a81030002 0x1e6c39d858f0146) (w 0x1a6405380af02da 0x2d4052803d024e 0x1bc4ec80d68147 0x49c0b680a300e2))) (q (q (w 0x2cc416b40a3816a 0x49c0b680dd021a 0x28e05280af0146 0x1cec0bc89690f35) (w 0x28e09380a30dca 0x228a052c23b0039 0x2cc405b806f0ffe 0x121c1f588130646)) (q (w 0x29e093816d0f1a 0x1c0c37281750e75 0x1b92053c0a70146 0x28c38181750f12) (w 0x29e05380af8e76 0x1c0c053859b0f35 0x166c38140a78146 0x11d405ac79b0146))))) (q (q (q (q (w 0x23340574103824e 0xee43b88675078a 0x1e0c00e8043109a 0x9540ba86e5016a) (w 0x163414587a304be 0x1cec0b68127057e 0x167c05380a30e06 0x25c3d281030f32)) (q (w 0x1cec04284f2812f 0x62c04d40a3812e 0x28e05187908137 0x28e05184750f31) (w 0x1e34243839d1669 0x28e05180a7831a 0x23343c6839d1789 0x28c053884c815f))) (q (q (w 0x149430d40a3815e 0x2c8a057c18d11b6 0xddc2728acf0a26 0x40e23a8000816b) (w 0x2d4051c9690145 0x1e7a081c1030217 0x13241dc84830696 0x25a43818085108e)) (q (w 0x1f40818043109a 0x16a42d0809b0dca 0x1e8c3c8873b012e 0x1f60858795016a) (w 0x1f603e84890f49 0x28ea04dc59f088d 0x124c29e40b58096 0x155414041038936)))) (q (q (q (w 0x14a411781a68217 0x1f0a08dc2c50233 0x29545204127872a 0x82627082688317) (w 0xb1611c826b0cf9 0x35c144828d001d 0x3640ad80cb0647 0x46c1628ab100ea)) (q (w 0x2c0b6848d058e 0xbb401e82b686ef 0x721cec23901d6 0x2c00381a3019e) (w 0xeac06d83228757 0x2c03b839d07de 0x149c1b085408863 0x68c00e43618472))) (q (q (w 0x36c1f383ef0646 0x10c432f4323873a 0x46c0b68a6306c2 0xc8c0be443186ee) (w 0xd8403b84310e8e 0x2c1bb8a630236 0x472191c16d000e 0x321bbc7d3006a)) (q (w 0x2e92218c289051a 0x10c416b811d0582 0xfac1f883770c8e 0xe7401e805086ef) (w 0x5f41bb80eb05da 0xd8411c83230e8e 0xf608d816d14c6 0x14fc00681df0239)))))) (q (q (q (q (q (w 0x16e40ab82c102c2 0x1942028c43105ae 0xd920b0c88102e6 0xd41ce886b004e) (w 0x197c028807702c2 0x8e41b0811b007a 0xd6191816d14c6 0x6940d385b50405)) (q (w 0x8e416b87d310b2 0x22040bc8010807b 0x2411a82d68023 0x56c06e80110fa6) (w 0x5b40a1803d00ea 0xb1c246847f0646 0x201ec11b006a 0x37406b80ff05f2))) (q (q (w 0x1441768235001a 0x5b401e80050862 0x123423f848b0646 0x2ac201ec11b006a) (w 0xf403ac035058a 0x1de07d8880807b 0xc6407f88170001 0xcc406b81c10072)) (q (w 0x8e458a80dd0512 0x1f4c323403985da 0x49a028c05105ae 0x1b5c021874111ba) (w 0xe436e8a750886 0x1d3c50380510472 0x15ac16380750236 0x5b401e874705da)))) (q (q (q (w 0x123423f848b0646 0x27c0804035806a 0xf60be87468073 0x14639381730fcd) (w 0x213c27c80cd1271 0x1554052407587f2 0xaec0e682ab013f 0x1e9404b87910e4a)) (q (w 0x22bc23e847b0e3e 0x47c39d816501c6 0x1a442f5883903aa 0x25c19b879b04ca) (w 0x27e437240a5883e 0xca439d826d019b 0x23340528491127e 0x1e5419b879b1026))) (q (q (w 0x24e407189dc814b 0x994348883908d6 0x107c04b83370f36 0x59c39d412780f2) (w 0x1e4093893f023e 0x1a4441c8813062a 0x25c19b879b04ca 0x1d2052c0a5083e)) (q (w 0x12fc39d4127848a 0x25c16886c91072 0xaec2fc849501c6 0x227c3d286990e3e) (w 0x58605283e105fa 0x7411d80bb0e75 0x1e743c881610aaa 0x1c7c0ea87930eae))))) (q (q (q (q (w 0x1e944ae879b0d32 0x2941f082fd113e 0x74445140a5824e 0x13ec53b84d9165e) (w 0x10c04b85388177 0x62c1764161814a 0x914536851b08ee 0x138417482488317)) (q (w 0x15540c58273063a 0x206c20283b90996 0x584343868b0cde 0x2ec3d1884d1142) (w 0x29402182450ade 0x21205dc4af06d6 0x2ec3cd80a510fe 0xa5458384808177))) (q (q (w 0x7fc53684e705da 0x2ee05d82ef048a 0xf220b0caef0f99 0x244452c41cd8cc2) (w 0xbe441b8baa83bf 0x261c14a82ec84db 0x9ce01385d90976 0x2e2a162c9530789)) (q (w 0x9ca17cc01b1222 0x33c07f802f005a 0x141a6838c84e7 0xb448d8027005e) (w 0xf5417580ff005e 0x1bb2067c0cf04e6 0x1d34230427382f2 0x460088646862b)))) (q (q (q (w 0xc763a281770e15 0x98401589870831 0xae209840f081a 0x33c209828304d9) (w 0xc8e48a85d884c3 0x33c14182610055 0x104421c88328057 0x1e441f187a4819f)) (q (w 0x1cec04b879b0f32 0x3fc0158a0a84c3 0x10e41364361800a 0x3f407f83610822) (w 0x13c4430426d800a 0x150c28e81f886c3 0xb5c16389910a5a 0x13a40c2828d046a))) (q (q (w 0x20fcc1b1048e 0x1b41b2c15b027e 0x1419283311046 0x13bc198406d81ba) (w 0x2198c005007e 0x110c08e831907c2 0x3406e806d0662 0x6145b48239045e)) (q (w 0x1ac1b2406d94e2 0x29c403681050862 0x3f40c2826d03f2 0x2035c00501fe) (w 0x3ec0d28859109e 0x27140ad406d80d6 0x24643148207003a 0x246207ec6e108f2))))))))) (q (q (q (q (q (q (q (q (w 0x50a039c073040e 0x25a4039815b01fa 0xb0c08c830f13aa 0x1b407f80270fa6) (w 0x41c082818500d6 0x3fa036c2cf0522 0x240cf8a25142a 0x3ec0d540738512)) (q (w 0x246c23c834c81fb 0x9c19184bb071a 0x3f407f802d005e 0xbe035806d00e6) (w 0x31a036ca3d03b5 0x1ce28e842d0d36 0x1cc1e5835907b9 0x6cc02940738a3a))) (q (q (w 0x1e32039c51d00e6 0x2214370410585ce 0x3a447f4119891a 0xdb407a840881d3) (w 0xe4c05f846315b6 0x15ec1e286810cea 0x6dc177855681eb 0xa1c07484b7099a)) (q (w 0x19d41d786370dfa 0x14e20a1c579078a 0x50a0edc74714c6 0x50e2be8743100a) (w 0x73c42f80d51109 0x81e0f4851883f3 0xb7c16d801b1222 0x9b63d384f70fc2)))) (q (q (q (w 0x221c2a0835d1045 0xac5af42df923e 0x12c136430f9416 0x2a04187426d8f4e) (w 0x802198ca6b0647 0x143a1a6c245147a 0x4dc0798465117a 0x12418787bf0f7a)) (q (w 0x12c16e82db069a 0xb7613687c1048a 0x1eec29981cd041d 0x1df416d82d905ba) (w 0x46c57e41cd8096 0x7342d087c7041f 0x1e9c13687c1048a 0x141c1c088e2839b))) (q (q (w 0x4242748ae30616 0x235c35685f71242 0x147c28d82450876 0x7360e6873e84db) (w 0x122085c4e10215 0x9142344049848a 0xb6e1b8894e85b3 0x27da16ec9cb12f1)) (q (w 0xd342b7430b867e 0x7343c9433f87a6 0xc3c21a8832839b 0x1c24043598606) (w 0x9141e6435d848a 0xf541ac800086cb 0x914525835d06ca 0x9144904007800e))))) (q (q (q (q (w 0x9142404007800e 0xcc17d878686bb 0x9141e683dd000e 0x2b3a019c3650cce) (w 0x9144e88317160a 0x1e0198365000e 0xce041813502cd 0x2802041c4e709b9)) (q (w 0x262c0b24317874e 0x2d4c023824c86db 0x18dc263876f04fa 0x10a126c1cd1072) (w 0xdc61778303067a 0x80a1bbc2450875 0x48412285070216 0x9e413d823b036e))) (q (q (w 0x42e2f2881b0af2 0x7544b9889f1361 0x8045274381908a 0xf2c029439385da) (w 0x91428e85090a3a 0x8045b3841d03aa 0x29bc1848a4b032a 0x14845184053848a)) (q (w 0x656122837b0726 0x2c150855d0695 0xa0c20b434b848a 0xf721bdc2010726) (w 0xd2c0d0805f0a3a 0x9141bd8aab00a6 0xdec1a0896a80bf 0x6bc3564341848a)))) (q (q (q (w 0x64428381fd0386 0xd040d082a10ac2 0xdec555805300be 0x132a02fc195048a) (w 0x96a0cac199049e 0x66633283af06de 0x26620d0c42704b5 0x104c0c841c3839a)) (q (w 0x7fe02f824503fe 0x246a127c83514a5 0xb6029802d0612 0x1b0c00e855505a1) (w 0x12fc25e85fd0476 0xaa2029c2bb01e6 0x112430d42a98562 0x19f42ba4187830e))) (q (q (w 0x1a1c132430987de 0xa1b7c5fb0683 0x7342f04003839a 0xe4e0e688a686f7) (w 0x175a1cec1cd0ca5 0x7342ed43cb839a 0xf4e0e6867e879b 0x1e121eac1cd09c5)) (q (w 0x7340a443dd839a 0x85e0e682168293 0x195a1f1c1cd10e5 0x73406043f1839a) (w 0xfe60e6888e8183 0x22a206c1cd0841 0x734009408b839a 0xea404f831e8027)))))) (q (q (q (q (q (w 0x1ae005806a813f 0x1ada01ec65f0079 0x456441cd8a5e 0x10462bb84b6881f) (w 0x352074c57701d1 0x244442940d58ad6 0x107617d80988827 0x10861818a13061d)) (q (w 0x10c614a88130a91 0x298a21ac3451441 0x1852224c47308fe 0x114634181ed02f2) (w 0x10764ae88830839 0xd1420e827114c5 0x24fa138c4350122 0xc843cf4455868a))) (q (q (w 0x76a230c91103be 0x10144c688a101e6 0xb1433a886f0bd6 0x10c42583c5075e) (w 0xbb41b38461141a 0xbbc1c182fb0d32 0x24403c801b0052 0x10c20e8271086a)) (q (w 0x11b41f383b908aa 0xf9c01489f3068a 0x2492014c34508da 0x2bcc44f832105de) (w 0x1e401489b11392 0x11540218271086a 0x4241a2846d0772 0xa61a2843500ae)))) (q (q (q (w 0x15e3a389e10ea1 0xd145b5806314c5 0x18e0148055027e 0x154415d889f0ea1) (w 0x4240ef8a5915e6 0x6c44e87170e7a 0x250409f805b023e 0xd140148055102a)) (q (w 0xd1448a83888123 0x1cb20edc02900aa 0x2c43cf880900a6 0x1ebc1a487b880a7) (w 0x165c02987ab0f66 0xfbc00e823b10b2 0x120426a895d1026 0x2c0ed8295113e))) (q (q (w 0x205409f811f0036 0x25040218389071a 0x424048806300aa 0x14e014805b068a) (w 0xe3442684311229 0xd1402a89410712 0x109448041db8052 0x60c49383a30956)) (q (w 0x4240ed80531392 0x10c1c4805b023e 0xd141c682ef1282 0x244031802900aa) (w 0x14e1ba84088053 0x16e1d682391285 0x7aa031c8830985 0x7cc15240918666))))) (q (q (q (q (w 0x21bc13241db8572 0x3020f5c2790c6a 0x3d44724017802e 0x3d6299801a8183) (w 0x141a0f9c3cb0bb9 0x77a138c1dd03a2 0xac0ca427982ee 0x5b406e8289121a)) (q (w 0xa343ee41959562 0xb6413642c58512 0x192c216828d053e 0x6c40d7823509d2) (w 0x1ba448886f31562 0x1f72136c01b0a66 0x1fa14fc2c3057e 0x35a03fc2450432))) (q (q (w 0x135440b8a730bb2 0x86629d85370a16 0xc861cf84ef0381 0x141432e89cf0329) (w 0xc4190853d0a3a 0x8bc3ee80dd0432 0xa7c558816d05ae 0x15041b28914832b)) (q (w 0x65416782c50a3e 0x5e437986e904da 0x2444558853303be 0x65649584af0036) (w 0x77e1498a870239 0xe4a136c391088d 0xcc10b830d0856 0x1da019c3c50c06)))) (q (q (q (w 0x7ec39e407781f2 0x1c4c0bb874e83f7 0xa7e25780348527 0x13843b1838f13f1) (w 0x7b41cb84cd0d0e 0x12bc5588279053e 0x22ac14981cb050e 0x7ca13cc09702ee)) (q (w 0xfa457041f383ce 0x2dc05989a90082 0x10dc13b42939402 0x8b4149883504ef) (w 0x2ac41478b1b00de 0x13d4176429382da 0x16542cc8abd05a6 0x7214fca8109f6))) (q (q (w 0x28e20b1c1fd02c6 0x8cc05b89bd03a6 0x2b841508163157a 0xa7c1cd80711266) (w 0x2ac40be82930312 0x9e40bb84af02da 0x74e2b9800082c7 0x58e13c816302fa)) (q (w 0x7f6119828f05ad 0xa2c0a3c2bf028d 0x19c213cc4af02fa 0x8cc14781fd058e) (w 0x2ac40b682790dfe 0x7f6257816302fa 0x2ac40fe827701c1 0x23bc0c440e1895e))))))) (q (q (q (q (q (q (w 0x244416c870e83fb 0xef413cc0f50e0e 0xac41638715008a 0x8cc16b8705150a) (w 0x51c37f40458e16 0x25c3898579008a 0x7f40b689470dfa 0x12bc0be8ab101c2)) (q (w 0x251c542404582c6 0x2fa0a3c4af02c6 0x95400e42938772 0x77449d429f84be) (w 0x28a41dc829f0dfe 0x5f40fe86fd0e0a 0x251c38580451562 0x9e41e28681095e))) (q (q (w 0x58c07087130af2 0x251c0008147012e 0x1c32022c4af02c6 0xe8c5d340e186f2) (w 0x78c0f383e2828f 0xebc2f582ab0982 0x5ee14e817a82c7 0xee40ea8a290fcd)) (q (w 0x4841e2829f0d02 0x9543d7874711d6 0x9e6122820282fb 0xc0c1d384a71465) (w 0x14cc3e6831712b6 0x9e40be429d8036 0xafc16b825f04aa 0x5f645881fd1656)))) (q (q (q (w 0x7f616b818915ad 0x1042818a0f0f01 0x20d405b89bd1352 0x1bc0e98277037a) (w 0x5f40fe828b1656 0x22a020c04502da 0x24410f81f70532 0x1f3438884ff12b2)) (q (w 0x6ec26d8a39098a 0x18dc2f5892904f6 0xebc1e486030c3e 0x24040f4854f078a) (w 0x1d1c07287f30f5e 0x6c45887f501c2 0x7740e8828f11d6 0xb92045c1c504fe))) (q (q (w 0x5b404582d7058e 0x22e0208045012e 0x2462a7823b06ed 0x68a0bec4ed03fd) (w 0xb402f817d00d6 0xb1c0d880450122 0x185414e816d05ae 0x1140b682d7058e)) (q (w 0x22c138808b0082 0x10611c87730082 0x23b2018c2450061 0x8e41da8b3506d2) (w 0xf60b68041007a 0xf601e817b1561 0x10fc261830f0ad9 0x6a2020c16d007a))))) (q (q (q (q (w 0x562022c0fb00d6 0x55c089408b842e 0xec14686eb008a 0x1160b6803d0e5e) (w 0x24615f82c30eed 0xb0c0bdca2500e9 0x5ea0bec045057e 0x5f416b8289008a)) (q (w 0x1a620bdc03d02da 0x2da0d1c1ab05fe 0x56c34c810d10aa 0x1bc0d1806b027e) (w 0x5f416b803d02f6 0x110c573413f82da 0x4fc07c80d90d32 0x44420b413f807a))) (q (q (w 0x1bc5d4834f01a6 0x3e07c80d9001e 0x1c45ae86d90049 0x103c176867d106a) (w 0x105c20d806507ce 0x4444098ab4804b 0x2da012c0251046 0x105c0aa840f106a)) (q (w 0x9406f810f021a 0xbc16b8289001e 0x10416b8289001e 0x4fc022816d007a) (w 0x1204015875e801f 0x17f400d816b011a 0x2451280e3096a 0x80a012c75d026e)))) (q (q (q (w 0x19e436083f70aaa 0xae3ae8a251452 0x105c22283ed0421 0x2cac012802b0772) (w 0x2bdc1838091144a 0xb0c5888a710c4a 0x3c15882c7057e 0x114020803d027e)) (q (w 0x5cc595400f8472 0x1fd2012c877157a 0x1da40098485053a 0xae2d0801b0fe6) (w 0xac11d82a10039 0x4942d482bb0aea 0xac08d87fa8057 0xa444588097078e))) (q (q (w 0xf40b6822d05ae 0x23aa015c1730f5e 0x247400e4045853a 0x11427e87e703aa) (w 0xac42c811b11a2 0xa440b988b10f5e 0x1cbc012822d05ae 0xf40b68041001e)) (q (w 0x144447880668057 0x12c42bf810701fa 0x18a41d482810abe 0x9fc0b6801d0aaa) (w 0x1b0435a86870b52 0x7ca022c859072e 0x524180855901de 0x107c11d83a9013e)))))) (q (q (q (q (q (w 0x3e42ba8417003a 0x25c02280b9078e 0xb5c148827f03e2 0x16a401e816d045a) (w 0x19e2d083af0c6e 0xee40ea831500a1 0x16841e2868100ce 0x1cc439587190e52)) (q (w 0x8b416b82910f92 0x940b687210036 0x3c020803d0e5e 0x46c39940518056) (w 0xf4397802500a2 0x146015800f0082 0x1c8c033c51f12b5 0x14429885330b0a))) (q (q (w 0x8b401587290036 0x3c01e872f004a 0x19c3a0402b8082 0x6c48885330e96) (w 0x1d541f04051845a 0x1142a9853e80cf 0xb440ea85110aaa 0x13f43608745099e)) (q (w 0x23440f682bb072e 0x1d3c02881fb0236 0xac3a387171156 0x9411682d70522) (w 0xf404b816d0e5e 0xc1a015c00f0082 0x31408e84d701b6 0x1143c78822808b)))) (q (q (q (w 0x117c26a8414808b 0x150407584390506 0x8e401582050a7e 0xa340224051807a) (w 0x14401282c90076 0xf40b6802b0472 0xe5a012c041001e 0xb7c12286c112ae)) (q (w 0x3ac2a08511054a 0x740ea82830f2e 0x234445280b50406 0xb0413182570036) (w 0x5b411c82d70562 0xa24020800f012e 0xf0a007c03d004a 0x22a012c6150892))) (q (q (w 0x6e40dd85dd07e2 0x87c11081e703c6 0x29ca015c3af0c3e 0xc0c10c88230642) (w 0x14cc47587cd061e 0x12c03d80250056 0x1fcc3a387af0dde 0x37412580970ed2)) (q (w 0xb5c0d9801b044a 0x298c0b68289057e 0x9601e8041001e 0x1b7c373804b0055) (w 0x2962022c1790de2 0x12c1d7861f0202 0x92c04b80450e7a 0x209c067830e808b))))) (q (q (q (q (w 0x3e403581ac80a3 0xa240e08117105e 0x1c74486408b81ba 0x1e4557808b019e) (w 0xa240d8801b01ba 0x1a0c0bc81ec8117 0x6540458045006a 0xb5c112801b004a)) (q (w 0x1040078a63057e 0x960b6803d0512 0xf407c806b0021 0x116020800f14c6) (w 0x22e22180fb1595 0x454048c3190835 0x1a64221808b008a 0x3c531803d02da))) (q (q (w 0x110c048408b8082 0x76447680d68123 0xc94048803f051a 0x114007803d02da) (w 0xd9c4098540807f 0x5b401f81151046 0x44c167803d008a 0xf40b68045007e)) (q (w 0xd6c411841a807f 0xfc00080fb060a 0x29ba01fc03d0116 0x22e07d82d7021e) (w 0xdc40d841f04cd 0xb2c16880090d8e 0x5b404582b10586 0x298c01e803f004a)))) (q (q (q (w 0x25c2bc8041001e 0x11442a83b6806f 0x37c2a38915006e 0xf401f80970af2) (w 0xde020800f14c6 0x2c543ee81791655 0x42022c235045e 0xda004c009001a)) (q (w 0x1040078025008a 0x23ac16c87cc801b 0x1cc08c40118a66 0xbb201bca5705da) (w 0x289420d852b05fa 0xb5c146802f021e 0xdc28882a50562 0x6541cb86c10876))) (q (q (w 0x91c04b857901be 0xfc06c816d008a 0x1040078a63007a 0xbe2d4857d004a) (w 0x58a008c0110035 0x1dfc0dd85ab07e2 0x12941bb87f51212 0xebc30f85a90afa)) (q (w 0x17742bc83c91252 0x89c3b484d30ab2 0x1ec008802b0452 0x1da43a386ef0f5e) (w 0x342698559005e 0x15e406c82470036 0x298c01e803f012e 0x360128041001e)))))))) (q (q (q (q (q (q (w 0x3413f815705ad 0xfc06c85a908a2 0x298c012804502da 0x3601e8041001e) (w 0x46c16b828d0011 0x114531816d058e 0x1be40bc87508023 0xb0c004402b8ff6)) (q (w 0x2524148836105ae 0x114008802b001a 0xfc06c802502da 0x1040078a63007a) (w 0x1ebc5ca83ae8013 0xe02006c7f51202 0x186c000400f80be 0x53a012c94f0023))) (q (q (w 0x9c07f402b81b2 0x9c3ed8112804f 0x2405680b70056 0x29e414682330076) (w 0xae0b682c3057e 0xc6c17683e50039 0x24183802702a2 0xb0c15f8a790466)) (q (w 0x44c0ef83ed0756 0xac0a98071023a 0xb0c53c828d0076 0x9e0b682c7057e) (w 0x1bc53c82891435 0xae013872f02da 0xbe013816d1435 0xde4098111056d)))) (q (q (q (w 0x2cc0a580550d09 0x155442c801c8077 0xb34345881b04ce 0x271401b803b071e) (w 0xac4bf816d1752 0xa44403842504fe 0x29e411680090086 0x9c397802f0512)) (q (w 0xa2453c822d06be 0x9c397816d005e 0x194184402f8056 0x29e41168037003a) (w 0x271439782910512 0x3440658a1b1752 0xac01780d91752 0x9e004816d004e))) (q (q (w 0x9c38781770e95 0x1bcc0bc874a804f 0x201a013c585004e 0x1f7c015c4250c72) (w 0x25fc1a38874805f 0x3e40358684806f 0xca01dc417139a 0xe5c34384f307ae)) (q (w 0xdc013830c8067 0x38c25f872c807b 0x1fac0ea84950076 0x10bc18787d10066) (w 0xf14301803d083e 0x1e7c01387fd0eda 0xd1c40380370e96 0x3e40d240338f66))))) (q (q (q (q (w 0x26ac21085630077 0x75400d895700a2 0xce019891300ea 0x26c444f844300cd) (w 0x1962019c033108a 0x1f7c01387b306de 0x1fac3a5879f0066 0xf420f802a807b)) (q (w 0xbd2015c0330fbe 0xf04171801b0c8a 0xf3400186550cd2 0x102402380190186) (w 0x19bc3b784c7080e 0x99434886871072 0x3cc01b80270eda 0x1d2c3cf80330fbe))) (q (q (w 0xba00cc02b08ba 0x6600c841f0066 0xa1c20086af0999 0x24541f583728057) (w 0x73c06a88851326 0xba4256402f8ad6 0x1d2a019ca8103ae 0x9c1e28603112e)) (q (w 0x1f4400c870f0f3e 0x60c00d802f12ae 0xbe3cf87b30096 0x1d2a01bc4330681) (w 0x64387879f01ca 0x48411d81ea807b 0x104201fc433050e 0x28e426e87df05de)))) (q (q (q (w 0x9ec13481b709c2 0x1a2c31b866f1036 0x9944ab86910d0e 0x10cc143801b061a) (w 0x201c43a803d007e 0x1e7c00c870f005e 0xff41e94019804e 0x13ac44f403d81da)) (q (w 0x914460403f8a06 0xb5433a80528083 0x1fd2022c401078a 0x20743f34051805e) (w 0x15641c816880a7 0x1e6c032c2430f21 0x10c2bd85cb1572 0x1ae1c78a0880cf))) (q (q (w 0x1e52037c6990566 0x662038c0f30176 0x22e2fd88390d0e 0x96a048c3b90321) (w 0x2b61ff84030f16 0xf6331803d0819 0x10a059c1351335 0x2de07180f300be)) (q (w 0x2e603c8bb505f1 0xea061c2410da9 0x19ec1dc89ab126a 0x1624194807907e6) (w 0x221c04c838b05d6 0xee181830f1052 0x1eaa04cc2ef0815 0xb6a062c41f061e)))))) (q (q (q (q (q (w 0x31a065c30f0606 0x17419d40c78a22 0xf5c206405d8736 0xf44044868707ba) (w 0x168416a8045072e 0x33e12283128113 0x34617d83a1070d 0x34e3db85390f5d)) (q (w 0x155427f84c50405 0x16940f281230a2a 0x21342bc80a481ab 0xbec1cf802281af) (w 0xc3c20f830c8047 0x36e212830c81b3 0x12b206ec0d90086 0x37e2378471066e))) (q (q (w 0x13fa075c4750e59 0x1e6a077c1e503ee 0x47c19340f980fa 0x168440740fb82ca) (w 0x147c0cf40fd8f6e 0x1b41008a0313be 0x139400f82450a0e 0x1b625080f6803f)) (q (w 0x12b207bc3bb007d 0x3fe17382e90882 0x22e056808b02d1 0x259401283e7092d) (w 0x96071804d082e 0x94438818d0021 0x96448801a8023 0x3cc056c3c50c06)))) (q (q (q (w 0x21140008043109a 0x2e7c00d4107800e 0x1e44087c79f021b 0x41c088c7990f2a) (w 0xa6c4ae4107800e 0x45606f81068227 0x1c5208bc47509a1 0x3f408582871016)) (q (w 0x19142ff847312ba 0x46602180f30036 0x1c1208ec47306f9 0x3f4085828710fe) (w 0x4642ff85a90b42 0x3cc08b811d0c8a 0x41c00d81150086 0x11cc39240fd816a))) (q (q (w 0x35c38f8125009e 0x1e8c3ca879100fa 0x35e083801b01fa 0x4621e85690021) (w 0x4402180f30049 0x35c0c183c50c06 0x1f4409687228023 0x15ec0008042804b)) (q (w 0x4600381110022 0xce0ea84710065 0x3f6079857b022d 0x15540f080c7054d) (w 0x91403883fb06da 0x4940c183990576 0x14342fe86c310fa 0x112c3c8871f0a6a))))) (q (q (q (w 0xcc02180fd00fa 0x4406b81830036 0x15ec0c180ac8023 0xce000804301e6) (w 0x12e400d4071816a 0x104422407d908a 0x1f2c04480450fe2 0x1d943f487e70966)) (q (w 0x1043cb408989e6 0x1ebc3d4804500fa 0x10c07980890f56 0x4401980710002) (w 0xe3c20f806c8003 0x1e6c3d282610f42 0xcc251810e8067 0x241c2fd86870f2a))) (q (q (w 0x1a2019c7910f32 0x914016805f0696 0x213408680190082 0x1e543cc879b0066) (w 0x17c087402d8f22 0x19c3c887950f32 0x44000802d01c6 0xb4027801a805b)) (q (w 0x454a87950fca 0xe5427280cc8003 0x13a016c795071e 0x47c007801b016a) (w 0x3cc02180011272 0x3381c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,981897975846666271),(1,1805962143481282566),(3,15772426458),(4,1761313),(6,579423642585383438020818362382),(7,14429634683),(8,1013423173238259743),(9,20771581023421935140757281818489929759),(11,17531343075500812111306762),(12,15704342625),(13,46),(14,16376283314),(15,136904970027214),(16,139104932741298),(17,14497210569),(18,63145348291003441873324978191420997691),(19,128649974784033),(20,14698537099),(21,29245490660856951585136728739225534489),(22,1121509563423137846),(23,136904902000737),(24,15772483752),(25,614080523223898280577844109335),(26,16980377633),(27,1855549573439946777),(28,747748125482682656079890096145),(29,337598992448247222607490229809003490443295),(30,4783659585943581438205962158848239722333200407),(31,139104932815064),(33,1753174),(34,20273120532429326299821212253540311062),(36,15772377295),(37,7986438199),(38,1013398430535639063),(39,36876591285657796515979290),(40,136904902967402),(41,1008926169741123611),(42,1950076232918024206),(43,623989484147267117002610966558),(45,15772262545),(46,1058470171139219601),(47,15772344470),(48,139104932864217),(49,1013430327178813600),(50,33249039117628000428097567),(53,138554170220625),(54,16711876816),(55,106394770339063236852981792),(57,1925325),(58,15168397527),(59,8265109703064537874528),(63,15772033192),(65,13490503846),(66,14362542103),(69,20273140814838929914566622855980900366),(72,15168061523),(74,124254478786698),(75,442401),(76,846853148445293159772556804114),(77,37783285790007848596013088),(79,4259608110710796392204267426340886),(81,1117016416538828854),(82,14698602550),(83,123709488226461),(84,15100805265),(85,1450038),(87,136904298848413),(88,36876591411765184360210458),(89,16617195862012035563948715911994892294),(90,16643973175),(91,129196307505175),(92,8634008580478036336655),(93,1058466314257350679),(95,4501537039220407418906),(96,11419342051819733919635328583034151199612653027354),(97,264946673646426632560413237262),(98,1117015866782457914),(100,104580717454789898616135710),(101,129207717519567),(103,15772377301),(104,113813011112081),(105,12987624843750253477920),(106,940943844211168033537987665965),(108,64987400305836867002834976),(109,36876702141797263219548192),(110,62566412715611478402277408),(111,15101288663),(112,118207701319704),(115,1139539363686383823),(116,11437526309087280939033),(117,1053966022560530460),(119,896305464738879200473054060589),(122,909391),(123,139104932815063),(124,10536878134),(125,47524343197177384934170924370719137814),(127,136903896260809),(128,11142315338119512449038),(129,129757070680265),(130,15101173917),(132,15772237994),(137,123709756735633),(141,2072749),(147,15772377303),(150,940939013525403961419945697309),(158,15101132830),(160,113812943544462),(161,64683139709086750925578270),(163,123709488226464),(166,35667370372187780586659854),(172,36876591425260588468715534),(175,11585037196439035723823),(176,8265105228602035347534),(179,1288047087694594062),(180,1288047087694561294),(192,302093036956032012399809863697),(193,2039931),(195,123708950945945),(196,101166680875153),(197,16980467931),(200,15168323762),(202,79172287078433),(203,35667370210051597132808206),(206,13355992209000575352867),(208,12986944724889504055321),(211,139104060145840),(218,2900067),(223,7600761203478323535903),(225,2028456387322359838346022978994186),(228,13825335326),(229,1116976276981882910),(230,12322906976431257542670),(231,138555177124066),(234,14698602707),(235,1121514518809772232),(237,114859537981685088785899546),(247,11544125578),(252,138555177140458),(253,85768417001505),(259,302093036956077053893306441775),(260,13873000948671133188152),(262,4353913519544891490351),(263,16980467938),(269,136904298463389),(280,37783285817036593588559932),(283,13892919441),(290,1925347),(292,1058473470143873224),(294,71946858811610900807382165356963610630),(295,1058462474557333643),(297,123708951101600),(300,139104060145845),(301,1585320401054597152),(302,85768014127131),(306,193520556769312),(309,13490323601),(310,36876591425296875909652512),(313,8043428987816059871263),(314,777473497390351719200727482394),(329,7785075503138538741786),(330,14698586323),(331,14698569875),(336,14430134419),(338,1711436586065690684),(340,11585406525693340565546),(342,128656685785146),(345,193520556703776),(346,138555177124045),(350,123323789592901176462762026),(360,1711436586065756220),(361,16712114389),(362,36876591425261138560073742),(364,15772344527),(366,8080619772916675043462),(367,968388282986922137),(368,5821564106345514023924948718059542),(379,16711868592),(389,1058470171944525962),(390,4501537039220810121248),(391,14497276111),(393,15168397525),(398,981868288160776225),(399,36876591425274334310449174),(401,136903627759820),(405,36876702105755818997989401),(407,29319698112917294823981078),(408,16711868623),(414,36876296178307006592376863),(415,136904970035414),(422,15772360911),(424,302093036956032014048943144986),(427,16712032463),(428,123709488226446),(430,15772303506),(433,16711786672),(434,1925333),(440,62569253518698029777346591),(445,1841990940500246534),(446,138552290533454),(447,12322920480632667160590),(459,227057339383918),(462,1837523629186318408),(466,123708950970513),(471,237502699847790),(472,83569393745953),(473,230905630081134),(478,228706606825582),(479,15839395985),(482,235303676592238),(486,1769933346462318598),(487,15168348338),(488,36876591425261138560106518),(490,4427745545031283966004),(494,15089702383366206349318),(497,247605841542286926641138581510),(504,14351832620417824284678),(506,5030617005654120920731282910216344),(508,14942272559708702466054),(512,36876591425296876513656864),(516,12618104419557713690646),(517,846853145456794517391634776082),(518,15052993577442018517068),(521,1360145914559447054),(524,968390482010374286),(529,3579024175355299889169),(550,16711950509),(555,139104932954300),(556,123709018439833),(557,1053962164874338334),(561,1558312547386998810),(563,1067469673812541582),(578,36876591425276533602140186),(583,47688529094927487779827796682612097046),(586,120411020517526),(590,12987043809579334107159),(591,1558304301049831450),(596,16980386007),(598,986407080080081100),(601,9150593986729276547159),(604,36876591285657796515979286),(606,37781108803955435071840278),(607,10551803340134145040406),(611,10551929453568162258970),(614,36876702141797263689318456),(615,1711436585125765149),(616,4178562652521092571248287256141846),(623,36876702132790063360565273),(633,35667370372187780586659862),(637,16711876789),(643,15772483750),(646,10551803340134145040398),(649,16712007861),(651,32947139636544433371283490),(652,36876591425302374742835242),(657,4353918048985189834794),(666,113253321924623),(668,1585333595798167584),(674,139102919499954),(677,136904366006482),(680,302093036956077033001578782746),(683,13288915049),(685,136903694557337),(690,4442367671265254750643910667919374),(691,36876702105761318703857696),(692,139104932864216),(693,2072825),(696,1585320401054589005),(705,113812741693455),(707,5030567483517601528060529791926328),(710,103366442352694),(712,846776247560437913),(721,13355924648408021327914),(753,15089887040847405711394),(754,3449143),(755,3481903),(757,3547451),(759,14499591230488700059682),(765,3383583),(769,3514655),(770,614082942625356764696279244815),(783,3547439),(793,139103322103968),(795,3547447),(796,16711876761),(797,16711950489),(802,10551893420373096783894),(812,86441553801713007995387935),(813,11585118260682304167978),(814,136904768585881),(817,3514703),(821,14698127505),(825,3449175),(826,3514711),(832,3514715),(836,12617969311018801094687),(838,12766281934770598953084),(839,3357640720225304567830),(844,14698479773),(849,896337199484379458005610487855),(853,119860592492571),(856,1116976276444995642),(862,114363102478407),(865,3416445),(870,10552519480644684996622),(877,128652525133840),(880,1679536),(881,1007646),(890,15705317499),(896,16711876777),(900,36875595174980368677945366),(904,1008919572671488015),(914,16912441398),(934,119857236664347),(937,3357640720225237385230),(942,98967590600762),(947,981864992377716826),(951,10551929453568162258958),(959,13355929156955920621615),(966,15101132957),(971,16913219707),(976,1585335794821431328),(981,1117015867252219962),(986,1558295503815794717),(993,4501550550019692224592),(1014,8633778867209890963487),(1029,15101141145),(1030,123708951281806),(1037,3449209),(1043,118211392749710),(1046,86446239585456102966550550),(1052,3547423),(1053,86446239531406310368337942),(1055,1067467474789310662),(1058,15705260155),(1062,16644751479),(1064,13893189833),(1070,7490080713748104462364),(1075,123709555335328),(1078,103914385932318),(1079,3514721),(1084,10551974491763392094230),(1086,3416379),(1087,15101288601),(1091,118211460325578),(1092,139103322103961),(1093,16980385992),(1096,86446239810629487265308694),(1097,16711549009),(1100,15705161839),(1101,136353267245134),(1103,16980336840),(1104,1117015867252219958),(1108,123709622001783),(1109,136347428249630),(1112,136354475204704),(1113,15167701063),(1117,3416411),(1123,139099764621342),(1129,954877484105007302),(1132,15167184935),(1134,128656685785118),(1138,37783396470472290853380176),(1139,14564270256),(1141,128657893744736),(1145,8634058125577939419334),(1149,11812053073),(1152,128657893843040),(1153,264946673646426632560346054670),(1155,10551947470165694996502),(1156,91277958146518317667762190),(1157,8264825958692135837751),(1159,128656685883470),(1160,909419),(1165,15772205222),(1168,15168225414),(1173,85771571437601),(1174,3416427),(1178,118211594018951),(1183,120410953302170),(1195,128656685785135),(1196,10551893420373029634070),(1197,129756265054353),(1198,15101288648),(1200,123708951314630),(1203,8634040080387332194393),(1204,15100780697),(1210,79168461332495),(1212,120410617782426),(1213,1058466322848104590),(1218,986404880519405710),(1225,16711811248),(1226,12765709902292852490266),(1235,119857236893723),(1237,118211594543254),(1240,16913350779),(1241,1139539913509298381),(1242,103915124400182),(1243,1017931177355690118),(1244,1135026961186545691),(1247,5838848023),(1252,15704481846),(1256,15168250022),(1257,113253590360079),(1271,123709354016928),(1275,129207784521866),(1276,15570960529),(1278,1121530461929537689),(1281,8707921672962785788108),(1284,138554170278089),(1296,986402131404865678),(1309,16643973178),(1310,129207784562893),(1316,11275657359),(1317,15167774855),(1334,129207784661197),(1340,1053941280395296874),(1354,14630740022),(1355,981883686357368922),(1359,1704105),(1366,79170139185167),(1367,113259361722383),(1369,927840490828922958),(1371,113260167282715),(1379,1324087980549529606),(1386,3342435),(1392,932325396946477086),(1393,15168250025),(1397,138554170417353),(1401,15704481822),(1403,981888633891168346),(1407,1053962174002225297),(1413,16913350825),(1416,103915124400158),(1418,12081045534),(1422,1925150),(1424,136901278662824),(1428,128646484713515),(1459,977399330868158606),(1469,963853889651286074),(1476,136904298848432),(1500,8633760840166997958711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xcc3e6889b0619 0x10c0078495083e 0x400880e301e6 0x6c05a84b8801f) (w 0x644804033801e 0x88c151827c8083 0x1418540678b8a 0x6dc4e889b705da)) (q (w 0x914067807500ce 0x1600d85a50082 0x1b6c11c826b113d 0x159412283951362) (w 0x10a033c1d500ea 0x143d7806701a6 0x17ec2f285e70d0e 0x191404685ff0c02))) (q (q (w 0x400880330036 0x11e42564005801e 0x7541868979083e 0x47c55b80db0086) (w 0x62c487403387a2 0x1f3444d803306fa 0x4400780050faa 0xad40eb40058002)) (q (w 0x10c0ea80f701fe 0x1400080b701e6 0x75c12282b4801f 0x75403a80f701fe) (w 0xb542bd80430067 0x6c0c1808d001e 0x1252007c0050002 0x3940218707088a)))) (q (q (q (w 0x2aca033c0e301e6 0x13ec2ad82910312 0x134420f8161155e 0x10c2bd830d05aa) (w 0x3c3e680670066 0x4400281830036 0xf7415e40058002 0x15040278b290a22)) (q (w 0xe3c49689bf0156 0x27243cf8567077a 0x443cd80bb01e2 0x10c3ab87910f2a) (w 0x14052884d0f46 0x62c4e4400f8002 0x228400780450e4a 0x1e54008879b109a))) (q (q (w 0x400280a50086 0x12e4136803c801f 0x14d404583c50802 0x3c0c1802d0036) (w 0x1e743ab80a50086 0x4002879b0f2a 0xe3c20040018022 0xd6420f838b00a6)) (q (w 0x1002002c30f0606 0x3e1b882d50b06 0x44c03181930c09 0x10dc20c4011883e) (w 0x64c031402d861e 0x40456389088067 0x26d40c2858c807b 0x113c4ae40458522))))) (q (q (q (q (w 0x13e06d879b0066 0x1c7c3d2812d0f3d 0x1e6c0518889000e 0x17ac027879901b6) (w 0xf141d786c10d02 0x1e8c3c88001072e 0x2a5402489c8809f 0x2134027808480c7)) (q (w 0x13e00080630086 0x1e7c03c80c30035 0x29402f88270f32 0x1e4400080e3009e) (w 0x1c7c06d80f8809f 0x10c42683d1024a 0xea02fc7a30f22 0x12bc12d838f05b2))) (q (q (w 0x6a01dc30f083e 0x32c03c879f1206 0x1a1c01d88b106b2 0x1e6427989070bf6) (w 0x18c027805f014a 0x42201dc7910002 0x7bc32e802f0672 0x184c0d784ed007a)) (q (w 0x4cc38f83cd008a 0x1d5c3c881670a1a 0xf1430180010052 0xec0c183af0c3e) (w 0xf616989fc805f 0x13e03c898512e9 0x143401780f90e3d 0x60c3c883c50c06)))) (q (q (q (w 0xec148803d009e 0x114c34c402f8002 0x11601d80450e02 0x12743cd88a90065) (w 0x1c7c28685fb0d0e 0x26fc027802f008a 0x3b407887910002 0x214148803d0086)) (q (w 0x1943cc402f8076 0x214017863b0f36 0x4198803b0086 0xaec168402f8076) (w 0xfc2ca87a50aaa 0xf420f8264807b 0x17f42fd86c30d0e 0xa44022871f10f2))) (q (q (w 0x1e4401d8183005e 0xfe44981a0807b 0x20e40b48479009d 0xcba01fc03f0d22) (w 0xfc38f81251126 0x1e4401e8703084e 0xec0558043005e 0x2e243cd403d8002)) (q (w 0xec00080ab007a 0x1e640328042807b 0x1e940308568807f 0x1c38f879f025a) (w 0x1b0c01f879b015e 0x241c2fe887d1176 0x1e44000803d0f32 0xec198802f0076)))))) (q (q (q (q (q (w 0xc4c4c2402f8002 0x37428c86f7098a 0xca400c85a503d2 0x1ec08f8a2112f6) (w 0x43b784c700f2 0xee4268043005e 0xf142d280490081 0x400d803b0c06)) (q (w 0x34a01dc4af109a 0x227a01ec5fb0d0e 0xd0c37389b10282 0x1dbc07d807900f6) (w 0x12bc01e403f81e6 0x1edc06280db007e 0x4257801b0076 0xee0178043109a))) (q (q (w 0x24043fa81b5040d 0xf744bd83290d2e 0x1e4043811f1442 0xf63b4876f098e) (w 0x180c1e280491201 0xbc000801b007a 0xf601d884d0086 0x25ec37a83711019)) (q (w 0x131c03c8011023e 0x10c01780010ede 0x12437a40118036 0x40088603078a) (w 0xf43d74011909a 0x62008c03b0022 0x27a01dc0d90b4a 0x1fe448080771216)))) (q (q (q (w 0x37c014802f0076 0x1d4122830f083e 0x40ea89ab01c6 0x1e402a403b8022) (w 0xfac1328b670d22 0x26ac071830f083e 0xec3d7403d83aa 0x4406f803d1162)) (q (w 0x122c17640118002 0x20b441d80790282 0x26cc01780f30ede 0x1e5c00d8001048a) (w 0x22cc204403b908a 0x17fc17086731496 0x3c42282450076 0xbc0798001084a))) (q (q (w 0x6dc2ab84cc8077 0x10a4074828706e2 0x17943a681870e16 0x1c42283b307a2) (w 0x13cc3f7803b0fce 0x3cc42680110002 0x83a01dc02f0086 0x3c4228797048a)) (q (w 0x3cc4268001084a 0xec3db802f0086 0x94400b403f8022 0x1ac419584df01d2) (w 0x11c12e81870e0a 0xecc16a83d10bca 0xfc3d78007108a 0x3cc01d87b70f5a))))) (q (q (q (q (w 0xbc0008043109a 0x1a8c00d40178022 0x1640a687671496 0x221c03c82a10652) (w 0xe3c41389ab0032 0x100449680e3016e 0x4401783bd001e 0x400b830f083e)) (q (w 0xfe16c88448077 0x1e421f814d0fcd 0x38c072882701c2 0x1e40024045861e) (w 0xec02282d507a2 0x4400b803f005e 0x1601780b50002 0x400b803f01b1))) (q (q (w 0xee0028a3b0022 0xd6405380790d99 0xf14301803b0f5e 0x5c01f80051476) (w 0x2b52002c0010022 0x7a40ce851906f6 0x2172008c3bd125a 0x4940088051015e)) (q (w 0x5e194836b025e 0x146414a84c50a95 0x1b9c3d98213130a 0x25ec1948017049a) (w 0x21c03d811f1442 0xf441d78079008e 0x4079857b05aa 0x6c22e8183005e)))) (q (q (q (w 0x24d416e4017800a 0x754222802d1356 0x10c18780ff0646 0x5e0028001002e) (w 0xa440c4883b0035 0xee3858a97005b 0x4dc5bd802d0eb9 0x109c27d87010076)) (q (w 0x2bc029800f083e 0xf441e2874d0c06 0x402180f30af6 0x5c0028183005e) (w 0x3c1988004801f 0x2ee440340018002 0x3e48880ea800b 0x116426e80050411))) (q (q (w 0x25841c583391492 0x1e7c2e5840905de 0x1fd41d18a9f100e 0x16339881b0032) (w 0x1fd420f803312cd 0x12fc00740178032 0x3cc00b80050bfe 0x1e7c00c88070fea)) (q (w 0x10c00080491222 0x244402487b2800b 0x23aa002c001000a 0x1d406f8245007a) (w 0xc2002c001000a 0xbb4007c4e715c6 0x5e12280cf14da 0x4002801b12ae))))))) (q (q (q (q (q (q (w 0xb61b282ec800b 0x9141a68023147a 0x44888019005f 0xabc10a827c8063) (w 0x17fc43e85e50067 0x172c2e388910bfa 0xee29986ab0f52 0xec11d80910e11)) (q (w 0x1f2c3558245016e 0x171c29989570f2a 0x1400080310036 0x1e6c003879e8063) (w 0x25a40c683f48077 0xa1428b403d8746 0x76c11e848f06a6 0x12f415d84cf0d1e))) (q (q (w 0x21f409b876d1012 0xfe39685fd0d86 0x1962022c3a301cd 0x10c01e80f3007e) (w 0xfe3f588070f66 0x2e402683290ea5 0xfc1818147110e 0x1ecc3f583a3008a)) (q (w 0x6c2e585c711d6 0xc400089110076 0x8ec019403f800a 0x17fc1e7887d0bca) (w 0x241c01182ed0bfa 0x1f9c02987af147a 0x91400380b7069a 0x6c488803b007e)))) (q (q (q (w 0x1400085cb0b8e 0x3d43e640338062 0x22ec43e80248077 0x1c44c40258d86) (w 0x1401880330076 0x113453c40058002 0x24441ab80511616 0x427285130ad6)) (q (w 0x49c19f4031800a 0xc400d8957003e 0x32000c001000a 0x1c82002c101004e) (w 0x5d40b88705030e 0xaa416b400d8dce 0x23aa018c2250416 0xc72019c911004e))) (q (q (w 0x14c54b8af70b22 0x1eaa01fc16d026e 0x1c82026c41f0c72 0x21fc382816f08ea) (w 0x5b41d2800c809f 0x9e01387f4801b 0x42020c5a50081 0xe1449040518652)) (q (w 0xbb44fb81410126 0x14a02ac05d049e 0xd7202cc13704e6 0xca41dc89f70016) (w 0x9143eb8995017e 0x2e3e583c50d02 0x1a6414a86e10931 0x44194885108da))))) (q (q (q (q (w 0x1448482250376 0x47c0ae8133025e 0x15ec1d7861f004e 0xe3202ec0090086) (w 0xc19486690132 0x2040cd823f0022 0x5640588079010e 0x15ec1e2867501e6)) (q (w 0x89447380228007 0x57402e8005113e 0x9c00d845d0006 0x15ec02083af0c3e) (w 0x404b80090086 0xfc0f883e280bb 0x8e400981c70376 0x65c00289090fd2))) (q (q (w 0x4cc3a680591372 0x9c079815d026e 0x15ec02083af0c3e 0x4e04b80090086) (w 0xdc4378840d0ddd 0xcb41c4838d074e 0x8fc008837b0652 0x21c040807b0336)) (q (w 0x564058800300f2 0x4a001c0f30af6 0x8e411b803f0236 0x174001874d00b2) (w 0x6c04b80090086 0xe00080270082 0x1b84177808305d9 0x19b4236840b052a)))) (q (q (q (w 0x6ec00883dd0652 0x144848225036e 0x574099812f032e 0x19d401380f3023e) (w 0x15ec1d7861f078a 0x4e22e80090086 0x8e413586990e45 0x25643888aaf02e6)) (q (w 0x6c079801302b2 0x15ec02083c50c06 0x404b80090086 0x6d407740138006) (w 0x188434b822b00b3 0x71c0dd83f107ba 0x65c002890902f2 0x9c079815d00a6))) (q (q (w 0xef449683af0c3e 0x1600480430af6 0x1f5434483b90b0d 0xcb413f8291081a) (w 0x441bd82d70e0e 0x1f3c3e581770472 0xac40cd823b047e 0x1c4455780870102)) (q (w 0x5642a880b112b2 0x19d40018013000a 0x10401383c50c06 0x25c079857b02da) (w 0x6c00080090086 0x16122800e8007 0x9140678a6d05d9 0x4dc1588484801f)))))) (q (q (q (q (q (w 0xdc403f84b305ae 0x6dc283891b09d2 0x8ec18f827d04fe 0xd5c51e82ed079e) (w 0xecc2f280f302da 0x83c002800f0f2e 0x10c2bd8003048a 0x4600080970012)) (q (w 0xfc039851f1405 0x2c38840138e9a 0x1fc009815912b2 0x180c008824909d2) (w 0x140078797078a 0x6c0018245041e 0x10c04b80f30af6 0xca001c0010012))) (q (q (w 0x2e0008003005e 0xec0ca805b0059 0x401980050016 0x20fc47940038006) (w 0x2562002c3a712b6 0x15c417882f30166 0xbbc34480050f52 0xcf434386030cea)) (q (w 0x1eb44228397078a 0xcc02682390cd6 0x10c04b80f30af6 0x7ec3ad87b10012) (w 0x1ebc0bc86e70762 0x1600d80030002 0x2e122836500a9 0x4c41c883d90385)))) (q (q (q (w 0x2394176833d026a 0x1edc02d85330182 0x1e5c005801f0f52 0x9ac3dc800f0f5a) (w 0x9140268239041e 0x24021801b000a 0x1b9c3ad87b1012e 0x43d783b102f2)) (q (w 0x25640df40038006 0x24443f640058e9a 0x8e4469878d06e2 0x94c4f78a09083e) (w 0x5b41d188670c66 0x2bac4ae400b812e 0x1f2a008c473001f 0x1d343468959004a))) (q (q (w 0x3cc40589691116 0xf143408603077a 0x10c2bd801b12ae 0x1bd40058011012e) (w 0x4e00080090006 0x1e3400fc48915d5 0x180c0088013000a 0x6c0058957078a)) (q (w 0x10c04b80f30af6 0xc37a80010012 0x1400b8006800b 0x7c17640058006) (w 0x1d341c7810513de 0x1eb44e98959039a 0x198c00d87b30f52 0x211415683c50c06))))) (q (q (q (q (w 0x14027800d000e 0x25c2bd80f30006 0x40b680090086 0xe00c87f48003) (w 0x63410d80a70079 0x23c1e685f2800b 0x1cf2005c015000f 0x458e400d8002)) (q (w 0x11c05e800a8023 0x17bc311822a8027 0x14200bc65b002b 0xbb438b80d10256) (w 0x1d4423d847f08ee 0x9bc0af81f5002e 0x104c48481c70376 0x187c1b580bd0026))) (q (q (w 0x1d2404e83af0bd6 0x6c0f480010e6a 0xc7c13f80308033 0x5a00fc3af0bd6) (w 0x71c00f823b01aa 0x17ac30f84131212 0x24b41cb86c1075e 0x439a8749077a)) (q (w 0x23a00bc01b03d2 0x6e40dd85ef0be6 0x18dc0af827d0572 0x962f581e90cb6) (w 0x5c03c84791309 0x34000847f0ea2 0x1a5c02c4017813a 0x6ec00f837b07c6)))) (q (q (q (w 0x187c2098909038e 0x1d241de892d075e 0x9e00d80010e6a 0x1d2401284770ea1) (w 0xfbc00e40258e6a 0x2614012823b052a 0x4ac094802700f2 0x6c00c80170e2e)) (q (w 0xdac04e800d075e 0x8aa00bc0010e96 0xfe40af862703ea 0x24240e381bb04de) (w 0x187c1b580130826 0x1d2c39a83af0bd6 0x162009c01b0002 0x7c1fc83e30d2a))) (q (q (w 0x104c48481c70376 0xef449683af0c3e 0x4ec00087350e92 0xc441ea40198036) (w 0xa942c083df06aa 0x21b43d0809b0462 0xa6411e827f05ae 0x87413e827b044a)) (q (w 0x4c00c80070376 0x4e409d801b03d2 0x1d2c00b8745134e 0x187c1e2886f0022) (w 0xe5c36083af0c6e 0x1cd41b5809d001a 0x52003c0010e8e 0x104c48481f5038e)))))))) (q (q (q (q (q (q (w 0x187c2a2898500f2 0x1d2400d809d075e 0x1cf411e823b0e6a 0xe9c16f400d8002) (w 0xdc02186fd0472 0xe5c1e2886f0a72 0x14440fc40138002 0xa5c5708984802b)) (q (w 0x1dfc2628191079e 0x34009874f002a 0x1d1c05885510476 0xef449680010e7a) (w 0x4400d8003000e 0x2c19a8462801b 0x1d1439a826f1212 0x14e4021400b847e))) (q (q (w 0x2bfc3a787470027 0xa4c01040178002 0x1d141e2886f002e 0x6e448440178002) (w 0xe241ce80790bc6 0xca41c7831107b6 0x1e8404d82b9017e 0x8f400b8751132a)) (q (w 0xd4405885510476 0x1cd439e87470e8a 0x21bc34080010e92 0xc1d7861f078a) (w 0x44003800d0036 0xc3420f8022800f 0x254510400d913e 0x1dfc28084c50652)))) (q (q (q (w 0x7a406e874f002a 0x24b408f800d0036 0xc39e8029077a 0x1c00087470022) (w 0xca404a8466801b 0x14443bf8501098a 0x3743a7401783d2 0x151400b84570033)) (q (w 0x2c42a8823b0562 0xa41de892d0036 0x73a00bc0010e7a 0x5600a877f098a) (w 0x6c06e801d8e9e 0x44001800d002e 0x24b4000873d0e8e 0x62003c007077a))) (q (q (w 0x1d3a006c0010ad6 0x107c1c780dd00da 0x343a887a10136 0x21bc00087470e8a) (w 0x1b8a003c007078a 0xcc4021400d8002 0x5e00088ab0af6 0x1c00889110005)) (q (w 0x682003c00d002e 0x1cea006c043071e 0x227a003c001000e 0x13143bf85110206) (w 0x4c1de892d00ea 0x21bc39c856b0e9e 0x2bcc39e804b078a 0x9d2009c0010392))))) (q (q (q (q (w 0xca449f806f023e 0x7a403a84c50a32 0x17ac1e2886f0e7a 0x43a88af3075e) (w 0x10c06d801c802f 0x24b439c8013002e 0x72439e804b077a 0x69a009c00115e6)) (q (w 0x5e1638259162a 0x108c1c783bf0db9 0x1c5c00b87510136 0x116c29187b50a22) (w 0xf1434080130e8a 0xc57981e90096 0x1cf43a387410022 0x1c00087390392))) (q (q (w 0x15a003c0010e76 0x4e0c786dd072a 0x5e00080dd118d 0x63c37e81cb0055) (w 0xaca00ec8ab0472 0x1d0400e86dd072a 0x1c1e2886f002e 0x46c463856b1156)) (q (w 0x4400189110002 0x7e0008af2802f 0x1cf402580110032 0x68437e40198002) (w 0x264c1b1838f0cba 0xcc42898043162a 0xf14437801909ca 0x1cf40258011003e)))) (q (q (q (w 0x4400189110002 0x72c0c086dc8033 0x7637e874f003a 0x2c544c982f70019) (w 0x1bf400e84e50a26 0x1d041e2801310de 0x1cf4025801911ba 0x7c00b80070002)) (q (w 0x1e00087470022 0x832004c0090085 0x1a006c0b1028a 0x1ac3e14013806a) (w 0xcc3a787470d32 0x23ec3e140178012 0x1c5c49584cf0472 0x1d1c0098751002e))) (q (q (w 0x15ec01983970d82 0x44579874f0012 0x4e00080070e7a 0x324204838f0d79) (w 0x127c00583290f86 0x269c0bf87b5001a 0xebc30f80030e2e 0xef445d83b30ce6)) (q (w 0x1d1c212857b0066 0x1332005c7450012 0x27e416b84e104fe 0x28401c400d8472) (w 0x2c2c588800d0dba 0xd43a888e5071e 0x109400987450016 0x1d1c39e816d0e9e)))))) (q (q (q (w 0xcc1d7861f0006 0x40088af30036 0x2e00380090af6 0x1cf4001856b0029) (w 0x6c01983bd125a 0x15ec000801115e6 0x1cec00580070012 0x1e23980038002)) (q (w 0x1c0018049001d 0x1a042f5812c800f 0xf141d787170d82 0x1d440258005072e) (w 0x1cf43a58745008a 0xbc00f80070002 0x131446c40058006 0x7a42d1890906fe))) (q (q (w 0x6c3a2845b155a 0xf1433184730152 0xef449683af0c3e 0x1cf400186f51156) (w 0x43a080110e96 0x12a40a14005800a 0x43a780050326 0x1600180110dea)) (q (w 0xc57580010279 0x2c82002c011000a 0x2c2c272844d0a26 0x1400180110ad6) (w 0x4488874a8007 0x1cec0008b1d0006 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h57 h95 h96 h97 h110 h114 h115 h120
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1113 82),Z2186,Z3464⟩,⟨Z314,Z1398,(R u110 Z2367 110),Z3739⟩,⟨Z565,(R u115 Z1782 115),Z2724,(R Z3922 u87 87)⟩,⟨Z795,Z1985,Z3087,(R Z4023 u87 87)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1154 u31 31),Z2224,Z3545⟩,⟨Z373,Z1464,(R u63 Z2392 63),Z3805⟩,⟨Z619,(R u98 Z1839 98),Z2787,(R Z3945 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2044,(R u63 Z3128 63),(R (R Z4047 u57 57) u91 91)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1259 u57 57),Z2257,Z3596⟩,⟨(R u1 Z423 1),(R u96 Z1539 96),(R u110 Z2476 110),Z3873⟩,⟨(R (R Z665 u79 79) u93 93),Z1888,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3969 u79 79)⟩,⟨(R u115 Z953 115),(R Z2089 u57 57),(R u63 Z3234 63),Z4093⟩⟩,⟨⟨Z244,(R u82 Z1331 82),(R Z2299 u46 46),Z3684⟩,⟨(R Z510 u66 66),(R u34 Z1719 34),Z2647,Z3899⟩,⟨Z739,(R u110 (R u98 Z1942 98) 110),Z2995,Z3995⟩,⟨Z1023,(R u34 Z2132 34),Z3327,(R Z4121 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,Z2195,Z3489⟩,⟨Z318,(R u96 Z1432 96),(R u110 Z2371 110),Z3759⟩,⟨Z600,(R u115 Z1792 115),(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨(R u96 Z817 96),(R (R Z2008 u111 111) u119 119),Z3094,(R Z4029 u87 87)⟩⟩,⟨⟨(R u65 Z126 65),Z1188,Z2233,Z3553⟩,⟨Z391,(R Z1469 u31 31),(R u63 Z2399 63),Z3813⟩,⟨Z624,Z1852,(R u120 Z2794 120),Z3952⟩,⟨(R u82 Z901 82),(R u120 Z2051 120),Z3177,(R Z4053 u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1283 u91 91) u93 93),Z2262,Z3620⟩,⟨(R u65 Z441 65),(R Z1551 u93 93),(R u115 Z2525 115),Z3879⟩,⟨(R Z695 u46 46),Z1898,Z2947,(R Z3973 u79 79)⟩,⟨(R u18 Z981 18),Z2096,(R u63 Z3239 63),Z4103⟩⟩,⟨⟨Z277,Z1343,(R u110 Z2309 110),Z3703⟩,⟨Z522,(R u98 Z1736 98),(R u120 (R u115 Z2680 115) 120),Z3906⟩,⟨(R Z749 u31 31),(R u110 (R u98 Z1949 98) 110),Z3003,Z3999⟩,⟨Z1038,(R u98 Z2151 98),Z3337,Z4125⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1139,Z2205,Z3496⟩,⟨Z330,(R u96 Z1439 96),(R u110 Z2377 110),Z3764⟩,⟨Z611,(R u34 Z1810 34),Z2753,(R Z3937 u57 57)⟩,⟨Z821,Z2013,(R (R Z3118 u123 123) u128 128),(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1224 120),Z2241,Z3575⟩,⟨Z402,Z1500,Z2453,Z3848⟩,⟨Z631,Z1867,(R u63 Z2821 63),Z3959⟩,⟨(R u82 Z907 82),Z2055,(R Z3200 u46 46),(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1297 18),Z2268,Z3639⟩,⟨(R u65 Z449 65),(R u96 (R u95 Z1638 95) 96),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨Z711,(R u34 Z1906 34),(R Z2962 u123 123),(R Z3980 u79 79)⟩,⟨(R u82 Z998 82),Z2106,(R u63 Z3265 63),Z4109⟩⟩,⟨⟨Z288,Z1356,(R u110 Z2357 110),Z3718⟩,⟨Z530,Z1751,(R u120 Z2691 120),Z3910⟩,⟨Z779,Z1962,(R Z3015 u114 114),(R Z4011 u57 57)⟩,⟨Z1076,(R u110 (R u98 Z2161 98) 110),Z3363,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1148,(R Z2220 u123 123),Z3539⟩,⟨(R (R Z351 u79 79) u87 87),Z1453,(R u110 Z2381 110),Z3794⟩,⟨Z615,(R u98 Z1829 98),(R Z2779 u56 56),Z3941⟩,⟨(R u18 (R u1 Z836 1) 18),(R u120 Z2040 120),(R (R Z3122 u123 123) u128 128),(R Z4040 u91 91)⟩⟩,⟨⟨Z176,(R u120 (R u96 Z1228 96) 120),Z2253,Z3589⟩,⟨Z406,Z1509,Z2460,Z3860⟩,⟨Z637,Z1880,(R u120 Z2901 120),(R (R Z3963 u79 79) u87 87)⟩,⟨Z922,Z2064,(R u110 Z3223 110),(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),Z2273,Z3661⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3895⟩,⟨(R u110 Z717 110),(R u98 Z1932 98),Z2978,(R Z3984 u91 91)⟩,⟨(R u82 Z1008 82),Z2117,Z3318,Z4114⟩⟩,⟨⟨Z300,(R Z1364 u31 31),(R u110 Z2362 110),Z3733⟩,⟨Z542,Z1777,Z2703,Z3917⟩,⟨Z786,Z1979,(R u63 Z3025 63),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u18 Z1094 18),Z2174,Z3456,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),Z2190,Z3465⟩,⟨Z315,Z1402,(R u110 Z2368 110),Z3741⟩,⟨Z593,(R u115 Z1789 115),Z2726,(R Z3923 u91 91)⟩,⟨Z814,Z1991,Z3090,(R Z4024 u87 87)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1155 u31 31),Z2228,Z3546⟩,⟨Z380,Z1465,(R u63 Z2394 63),Z3806⟩,⟨Z620,(R u98 Z1840 98),Z2788,Z3949⟩,⟨(R u82 (R u65 Z864 65) 82),(R u120 Z2045 120),(R u63 Z3138 63),(R Z4048 u91 91)⟩⟩,⟨⟨Z194,(R Z1260 u57 57),Z2258,Z3602⟩,⟨(R u1 Z424 1),(R u96 Z1540 96),(R (R Z2486 u111 111) u128 128),Z3874⟩,⟨(R (R Z670 u79 79) u93 93),Z1892,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3970 u79 79)⟩,⟨(R (R Z964 u87 87) u91 91),Z2091,(R u63 Z3235 63),(R Z4097 u57 57)⟩⟩,⟨⟨Z249,(R u82 Z1332 82),(R Z2300 u46 46),Z3686⟩,⟨Z512,(R u34 Z1720 34),(R (R Z2670 u51 51) u56 56),(R Z3900 u87 87)⟩,⟨Z742,(R u98 Z1943 98),Z2997,Z3996⟩,⟨Z1025,(R u34 Z2137 34),Z3328,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4165 u57 57),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1130,Z2196,Z3491⟩,⟨Z319,(R u96 Z1433 96),(R u110 Z2374 110),Z3760⟩,⟨Z601,(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨Z818,(R (R Z2009 u111 111) u119 119),Z3096,(R (R Z4031 u57 57) u87 87)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1208 u32 32) u56 56),Z2235,Z3560⟩,⟨Z398,(R Z1470 u31 31),(R u63 Z2401 63),Z3817⟩,⟨Z626,Z1854,(R u120 Z2795 120),Z3953⟩,⟨(R u82 Z902 82),Z2052,Z3195,(R Z4054 u93 93)⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2265,Z3632⟩,⟨(R u65 Z443 65),(R u96 (R u95 Z1633 95) 96),(R (R Z2539 u97 97) u114 114),Z3880⟩,⟨Z702,(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R u18 Z983 18),Z2100,(R u63 Z3241 63),Z4104⟩⟩,⟨⟨Z281,Z1344,(R u110 Z2311 110),Z3704⟩,⟨Z524,(R u98 Z1739 98),(R u115 Z2681 115),Z3907⟩,⟨(R Z750 u31 31),Z1958,Z3004,Z4000⟩,⟨Z1043,(R u110 (R u98 Z2154 98) 110),Z3339,Z4128⟩⟩⟩,⟨⟨⟨Z88,Z1141,Z2211,Z3500⟩,⟨Z333,Z1440,(R u110 Z2378 110),Z3765⟩,⟨Z612,(R u98 Z1826 98),Z2761,Z3938⟩,⟨(R u96 Z822 96),Z2016,(R (R Z3119 u123 123) u128 128),(R Z4036 u91 91)⟩⟩,⟨⟨Z146,(R u96 Z1225 96),Z2242,Z3577⟩,⟨Z403,Z1506,(R Z2456 u46 46),Z3854⟩,⟨Z632,Z1868,(R u63 Z2826 63),Z3960⟩,⟨(R u82 Z910 82),(R u120 Z2056 120),(R Z3201 u46 46),(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),Z2269,Z3641⟩,⟨(R u65 Z450 65),(R u96 (R u95 Z1640 95) 96),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z714,(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),(R Z3981 u87 87)⟩,⟨(R u82 Z999 82),Z2109,(R u63 Z3267 63),(R Z4111 u57 57)⟩⟩,⟨⟨Z293,Z1357,(R u110 Z2358 110),Z3719⟩,⟨Z531,Z1764,(R u120 Z2692 120),Z3913⟩,⟨Z781,Z1964,(R Z3016 u114 114),(R Z4012 u57 57)⟩,⟨(R u18 Z1083 18),Z2170,Z3384,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1150 u31 31),(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨(R (R Z352 u79 79) u87 87),Z1455,(R u63 Z2385 63),Z3800⟩,⟨Z616,(R u98 Z1836 98),(R u120 Z2781 120),Z3942⟩,⟨(R u18 (R u1 Z838 1) 18),Z2041,(R Z3123 u128 128),(R Z4041 u91 91)⟩⟩,⟨⟨Z184,Z1235,Z2254,Z3591⟩,⟨(R u1 Z408 1),Z1510,(R Z2461 u46 46),Z3861⟩,⟨Z638,Z1881,(R u120 Z2904 120),(R (R Z3964 u79 79) u91 91)⟩,⟨Z934,Z2065,(R (R Z3225 u125 125) u128 128),Z4079⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2275,Z3670⟩,⟨Z489,(R u34 (R u1 Z1666 1) 34),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3896⟩,⟨Z718,(R u110 (R u98 Z1936 98) 110),(R Z2989 u57 57),(R Z3985 u93 93)⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3319,Z4115⟩⟩,⟨⟨Z308,(R Z1366 u31 31),(R u110 Z2363 110),Z3735⟩,⟨Z547,(R u115 Z1778 115),Z2710,Z3918⟩,⟨Z788,Z1982,(R u63 Z3037 63),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z1103 82),Z2178,Z3460,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4159 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),Z2191,Z3467⟩,⟨Z316,Z1403,(R u110 Z2369 110),Z3756⟩,⟨Z594,Z1790,Z2732,(R Z3924 u93 93)⟩,⟨(R u96 Z815 96),Z1997,Z3092,(R Z4025 u87 87)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2229,Z3547⟩,⟨Z382,Z1466,(R u63 Z2396 63),Z3808⟩,⟨Z621,(R u98 Z1841 98),Z2789,Z3950⟩,⟨(R u82 (R u65 Z866 65) 82),Z2046,(R u63 Z3139 63),(R Z4049 u91 91)⟩⟩,⟨⟨(R u1 Z195 1),Z1271,Z2259,Z3603⟩,⟨(R u65 Z434 65),(R u96 Z1541 96),Z2488,Z3875⟩,⟨Z674,Z1893,(R (R u120 Z2911 120) u128 128),(R Z3971 u79 79)⟩,⟨Z970,Z2093,(R u63 Z3237 63),Z4099⟩⟩,⟨⟨Z275,(R u82 Z1334 82),Z2302,Z3688⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),(R u120 (R u115 Z2678 115) 120),(R Z3901 u91 91)⟩,⟨(R Z747 u31 31),(R u98 Z1944 98),Z2998,Z3997⟩,⟨Z1032,(R u98 Z2145 98),Z3333,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4166 u57 57),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1133,Z2198,Z3493⟩,⟨Z320,(R u96 Z1437 96),(R u110 Z2375 110),Z3762⟩,⟨Z605,Z1799,(R (R Z2750 u119 119) u125 125),Z3931⟩,⟨(R u96 Z819 96),(R (R Z2010 u111 111) u119 119),Z3111,(R Z4032 u87 87)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1222 96),Z2236,Z3572⟩,⟨Z400,(R Z1471 u31 31),(R u63 Z2402 63),Z3823⟩,⟨Z628,Z1860,(R Z2804 u114 114),Z3956⟩,⟨(R u82 Z903 82),(R u120 Z2053 120),(R Z3198 u46 46),(R Z4055 u93 93)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),Z2266,Z3633⟩,⟨(R u65 Z446 65),(R u96 (R u95 Z1634 95) 96),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z703,(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),(R (R Z3978 u57 57) u79 79)⟩,⟨(R u18 Z985 18),Z2102,(R u63 Z3242 63),Z4105⟩⟩,⟨⟨Z282,Z1349,(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨Z525,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u115 Z2682 115),Z3908⟩,⟨Z777,Z1959,Z3007,Z4007⟩,⟨Z1059,(R u98 Z2157 98),Z3341,(R Z4130 u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1142,(R (R Z2217 u111 111) u123 123),Z3505⟩,⟨(R (R Z347 u79 79) u87 87),(R Z1444 u91 91),(R u110 Z2379 110),Z3773⟩,⟨Z613,(R u98 Z1827 98),Z2762,Z3939⟩,⟨(R u96 Z823 96),Z2020,(R (R Z3120 u123 123) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨Z172,(R u120 (R u96 Z1226 96) 120),Z2250,Z3578⟩,⟨Z404,Z1507,(R Z2458 u46 46),Z3858⟩,⟨Z633,Z1872,(R u120 Z2897 120),(R Z3961 u79 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u120 Z2057 120),(R u110 Z3220 110),(R (R Z4062 u57 57) u93 93)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2270,Z3644⟩,⟨(R u65 Z452 65),(R u96 Z1649 96),(R u115 Z2623 115),Z3885⟩,⟨(R u110 Z715 110),(R u34 Z1917 34),Z2965,(R Z3982 u87 87)⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),(R u63 Z3270 63),Z4112⟩⟩,⟨⟨(R Z296 u66 66),Z1361,(R u110 Z2359 110),Z3722⟩,⟨Z532,(R Z1769 u51 51),Z2693,(R Z3915 u57 57)⟩,⟨Z782,Z1965,(R Z3017 u114 114),Z4014⟩,⟨(R u18 Z1087 18),Z2172,Z3428,Z4136⟩⟩⟩,⟨⟨⟨Z113,(R Z1151 u31 31),(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨Z353,Z1456,(R u63 Z2388 63),Z3801⟩,⟨Z617,(R u98 Z1837 98),(R u120 Z2782 120),(R Z3943 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2042,(R u63 Z3126 63),(R Z4042 u91 91)⟩⟩,⟨⟨Z185,Z1236,Z2255,Z3594⟩,⟨(R u1 Z417 1),(R Z1526 u32 32),(R u110 Z2472 110),Z3866⟩,⟨Z651,Z1882,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R Z3965 u79 79) u93 93)⟩,⟨(R Z940 u51 51),Z2077,(R u63 Z3232 63),Z4081⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1328 82),Z2276,Z3680⟩,⟨Z497,(R u34 (R u1 Z1668 1) 34),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3897 u79 79)⟩,⟨Z726,(R u98 Z1937 98),Z2992,(R Z3986 u93 93)⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3323,Z4116⟩⟩,⟨⟨Z309,(R Z1367 u31 31),(R u110 Z2364 110),Z3737⟩,⟨(R (R Z559 u79 79) u91 91),(R u115 Z1780 115),Z2721,(R Z3919 u79 79)⟩,⟨Z790,Z1983,Z3071,(R Z4020 u87 87)⟩,⟨(R u82 Z1107 82),Z2179,Z3462,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),Z2193,Z3488⟩,⟨Z317,Z1404,(R u110 Z2370 110),Z3758⟩,⟨Z599,(R u115 Z1791 115),Z2736,Z3928⟩,⟨Z816,(R (R Z2005 u111 111) u119 119),Z3093,(R Z4026 u87 87)⟩⟩,⟨⟨(R u65 Z125 65),Z1185,Z2230,Z3550⟩,⟨Z385,(R Z1468 u31 31),(R u63 Z2398 63),Z3809⟩,⟨Z622,Z1850,(R u120 Z2793 120),Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),(R u120 Z2047 120),(R u63 Z3140 63),(R Z4051 u93 93)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1282 u91 91) u93 93),Z2261,Z3613⟩,⟨(R u65 Z440 65),(R u96 Z1542 96),(R (R Z2512 u51 51) u57 57),Z3876⟩,⟨(R Z694 u46 46),Z1894,Z2946,(R Z3972 u79 79)⟩,⟨(R u18 Z971 18),Z2094,(R u63 Z3238 63),Z4101⟩⟩,⟨⟨Z276,Z1337,(R u110 Z2307 110),Z3697⟩,⟨Z519,(R u98 Z1735 98),(R u120 (R u115 Z2679 115) 120),(R Z3902 u93 93)⟩,⟨(R Z748 u31 31),(R u110 (R u98 Z1948 98) 110),Z3001,Z3998⟩,⟨Z1037,(R u110 (R u98 Z2148 98) 110),Z3335,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1136,Z2200,Z3495⟩,⟨Z322,(R u96 Z1438 96),(R u110 Z2376 110),Z3763⟩,⟨Z607,(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u96 Z820 96),Z2011,Z3113,(R Z4033 u87 87)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 (R u96 Z1223 96) 120),Z2240,Z3574⟩,⟨Z401,(R Z1473 u31 31),Z2435,Z3830⟩,⟨Z630,Z1866,(R u63 Z2820 63),(R Z3958 u57 57)⟩,⟨(R u82 Z906 82),(R u120 Z2054 120),Z3199,(R Z4056 u93 93)⟩⟩,⟨⟨Z218,(R u18 Z1293 18),Z2267,Z3637⟩,⟨(R u65 Z447 65),(R u96 (R u95 Z1637 95) 96),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z705,Z1905,(R (R Z2961 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨(R u82 Z997 82),Z2103,(R u63 (R Z3247 u31 31) 63),Z4106⟩⟩,⟨⟨Z287,Z1355,(R u110 Z2356 110),Z3716⟩,⟨Z529,Z1746,(R u120 Z2690 120),Z3909⟩,⟨Z778,Z1961,(R Z3012 u114 114),Z4008⟩,⟨(R (R Z1070 u87 87) u93 93),(R u110 (R u98 Z2160 98) 110),Z3343,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1145,(R (R Z2219 u111 111) u123 123),Z3538⟩,⟨(R (R Z350 u79 79) u87 87),Z1452,(R u110 Z2380 110),Z3774⟩,⟨Z614,(R u98 Z1828 98),(R Z2776 u56 56),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2039,(R Z3121 u123 123),(R Z4039 u91 91)⟩⟩,⟨⟨Z175,(R u120 Z1227 120),Z2252,Z3579⟩,⟨Z405,Z1508,(R Z2459 u46 46),Z3859⟩,⟨Z634,Z1875,(R u120 Z2898 120),(R Z3962 u79 79)⟩,⟨Z917,Z2059,Z3221,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),Z2271,Z3651⟩,⟨Z459,(R (R u96 Z1658 96) u128 128),(R u115 Z2630 115),Z3886⟩,⟨(R u110 Z716 110),(R u34 Z1918 34),Z2977,(R Z3983 u91 91)⟩,⟨(R u82 Z1007 82),(R Z2115 u97 97),Z3317,Z4113⟩⟩,⟨⟨(R Z298 u66 66),(R Z1363 u31 31),(R u110 Z2361 110),Z3724⟩,⟨Z534,(R Z1770 u51 51),Z2700,Z3916⟩,⟨Z784,Z1970,(R u63 Z3024 63),Z4016⟩,⟨(R u18 Z1089 18),Z2173,Z3452,(R Z4138 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1153 u31 31),Z2223,Z3543⟩,⟨Z362,Z1457,(R u63 Z2390 63),Z3803⟩,⟨Z618,(R u98 Z1838 98),(R u120 Z2783 120),(R Z3944 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u120 Z2043 120),(R u63 Z3127 63),(R Z4045 u91 91)⟩⟩,⟨⟨(R Z190 u66 66),Z1247,Z2256,Z3595⟩,⟨(R u1 Z421 1),(R u96 Z1538 96),(R u110 Z2474 110),Z3868⟩,⟨Z653,Z1886,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3967 u79 79)⟩,⟨(R Z941 u51 51),(R Z2088 u57 57),(R u63 Z3233 63),Z4083⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),(R Z2297 u46 46),Z3682⟩,⟨Z498,(R u34 (R u1 Z1669 1) 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3898⟩,⟨Z735,(R u98 Z1938 98),Z2994,Z3994⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3325,Z4119⟩⟩,⟨⟨Z310,Z1394,(R u110 Z2365 110),Z3738⟩,⟨(R (R Z564 u79 79) u91 91),Z1781,Z2722,Z3921⟩,⟨Z792,Z1984,Z3085,(R Z4022 u87 87)⟩,⟨(R u82 Z1109 82),Z2180,Z3463,(R Z4147 u57 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
