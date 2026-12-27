import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 97318524526737) (lf 119311441748119) (lf 3342661)) (node (lf 30238650343447) (lf 66524816023577) (lf 9298167940976811344028) (lf 113259361976336)) (node (lf 8117414157133615939724) (lf 12953526449) (lf 110016824868412175078228012) (lf 15704342563)) (node (lf 100617059377319) (lf 1504246261309030414) (lf 16980549821) (lf 13825253454))) (node (node (lf 1171471) (lf 102816619602099) (lf 53332287234073) (lf 3539291)) (node (lf 84628054252200188107210760) (lf 1414163272303001642) (lf 1859683) (lf 113259898847256)) (node (lf 53328528793629) (lf 127007486189767) (lf 132506789224625) (lf 16241770610)) (node (lf 11879653513) (lf 62128917192777) (lf 3293443) (lf 14362280022))) (node (node (lf 79724190736521) (lf 4094074901) (lf 121510733373595) (lf 3391851)) (node (lf 1269787) (lf 68723839311931) (lf 127008828350631) (lf 113260167282716)) (node (lf 53330676293649) (lf 15638077641) (lf 68727597867061) (lf 12214796342)) (node (lf 128655344107691) (lf 63228026200147) (lf 3522845) (lf 15033368672))) (node (node (lf 1466519) (lf 100617327796375) (lf 123709890978005) (lf 3187075)) (node (lf 14698143899) (lf 106115557138589) (lf 1630362445917470794) (lf 10603749406)) (node (lf 106113677861009) (lf 6241787981) (lf 13798705061769037660214) (lf 119859653066816)) (node (lf 97318524510351) (lf 14564368595) (lf 3211577) (lf 138554169589866)))) (node (node (node (lf 92919001391241) (lf 132503030849705) (lf 118761685926038) (lf 3408207)) (node (lf 10671562903) (lf 106115288719529) (lf 1843297) (lf 126453501706256)) (node (lf 1288047087694594070) (lf 680003) (lf 139104127639757) (lf 12483674170)) (node (lf 100067236446375) (lf 114363102478534) (lf 2072817) (lf 131955220676686))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 123709622509769) (lf 3473761)) (node (lf 119307817394325) (lf 103916399648939) (lf 133056343867619) (lf 15369175064)) (node (lf 35736342749201) (lf 126457663258823) (lf 7718330451) (lf 105565330604086)) (node (lf 15637749897) (lf 114912858316945) (lf 3514795) (lf 15369715802))) (node (node (lf 97316510998665) (lf 12685090997) (lf 120410617757850) (lf 3244397)) (node (lf 50031738724379) (lf 68723839311925) (lf 127008761233574) (lf 15369207836)) (node (lf 123705863954589) (lf 1663051) (lf 134706483601589) (lf 117660227125306)) (node (lf 3288702989) (lf 14430150867) (lf 3473695) (lf 15705350250))) (node (node (lf 1728691) (lf 828762948696850582) (lf 139103053766869) (lf 3416479)) (node (lf 51131384569877) (lf 9298023808194401697964) (lf 130307900334251) (lf 123155906297886)) (node (lf 352291) (lf 14832738507) (lf 8121032793) (lf 128655746220096)) (node (lf 96768768688270) (lf 16443449557) (lf 3522875) (lf 16241328242)))) (node (node (node (lf 1006739467) (lf 106114751766673) (lf 53332287348821) (lf 3162451)) (node (lf 118209782161559) (lf 106115288604825) (lf 1585320401323098144) (lf 9664659472)) (node (lf 87971601793174) (lf 1679561) (lf 9298226494919463764140) (lf 14362722390)) (node (lf 3288670217) (lf 1712209) (lf 1974465) (lf 119861129461846))) (node (node (lf 113810124972175) (lf 16308953267) (lf 123709622395033) (lf 3162467)) (node (lf 119309428072601) (lf 103366643826858) (lf 893029) (lf 133051108442136)) (node (lf 35736342732825) (lf 7047028807) (lf 134156727894226) (lf 119858981978166)) (node (lf 58827831861259) (lf 123709085573265) (lf 3211543) (lf 133055537627226))) (node (node (lf 7674638256168252850316) (lf 16443220149) (lf 68725987057755) (lf 3457393)) (node (lf 10404224882845128286218) (lf 106115557187765) (lf 66528037642281) (lf 133051376877596)) (node (lf 106113677910161) (lf 129206509478091) (lf 991319) (lf 126456320278586)) (node (lf 12684992683) (lf 14698602707) (lf 3195173) (lf 1876088))) (node (node (lf 12147957909) (lf 35737953558581) (lf 139103053766813) (lf 3383707)) (node (lf 103914386186389) (lf 1581121) (lf 129758144512170) (lf 131951999451166)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 66527500640313) (lf 138551351017536)) (node (lf 35737416605713) (lf 16443416725) (lf 3473729) (lf 35737416605713)))) (node (node (node (lf 112710479126669) (lf 8855301943827497320616) (lf 66526426882073) (lf 3359067)) (node (lf 118209782210711) (lf 864792845495894168) (lf 15101304993) (lf 11678187544)) (node (lf 1318945) (lf 125358554317000) (lf 1657386792527921200) (lf 1876142)) (node (lf 12416524455) (lf 62128917192783) (lf 3187075) (lf 126458199326806))) (node (node (lf 113260302041231) (lf 3557187605) (lf 1558296054712647754) (lf 3178857)) (node (lf 7969822190145161576596) (lf 1548349) (lf 1941733) (lf 11678220316)) (node (lf 53330676293661) (lf 14564270279) (lf 133605831098546) (lf 126456051843126)) (node (lf 129205167038635) (lf 123709085524113) (lf 3244315) (lf 126458870415456))) (node (node (lf 1269909) (lf 3825655831) (lf 68725987057749) (lf 3342709)) (node (lf 12550643867) (lf 139100906021045) (lf 128108608430249) (lf 11678236702)) (node (lf 106113677893785) (lf 128656686547147) (lf 942135) (lf 12483231802)) (node (lf 15906250925) (lf 5973385299) (lf 3309867) (lf 133056342933606))) (node (node (lf 117108525703317) (lf 35737953542169) (lf 139103053717661) (lf 11678122000)) (node (lf 121508719763613) (lf 1441187618913452064) (lf 68727060930667) (lf 1425443)) (node (lf 1482925) (lf 8707854109071898132620) (lf 1711436585662906428) (lf 983107)) (node (lf 62126769446953) (lf 5973401623) (lf 3178821) (lf 62126769446953))))) (node (node (node (node (lf 1006706695) (lf 132503030849709) (lf 119311441649815) (lf 3211591)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 9298167940976811278492) (lf 117657408552976)) (node (lf 8117414155484147122316) (lf 12953526433) (lf 110016824881924623227781164) (lf 16241279011)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 16980484317) (lf 15369617486))) (node (node (lf 17043571204107) (lf 12282405043) (lf 66526963769369) (lf 3318163)) (node (lf 119307817394327) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 117657945423896)) (node (lf 18144022437905) (lf 127008023060679) (lf 1085497268139327664) (lf 1425528)) (node (lf 15637815465) (lf 62128917192721) (lf 3326211) (lf 138552827412566))) (node (node (lf 114908697059469) (lf 12416622771) (lf 120960977617098) (lf 3457387)) (node (lf 17044376608779) (lf 68723570860085) (lf 127558852821190) (lf 117658213859356)) (node (lf 88521357631641) (lf 14027399305) (lf 112434528969722038816768052) (lf 138550679928886)) (node (lf 3288703019) (lf 12470512451469814947906) (lf 3359007) (lf 138553498501216))) (node (node (lf 1728663) (lf 828762948696850582) (lf 123709890977997) (lf 3219847)) (node (lf 14698373275) (lf 106115557073053) (lf 1630362445917470762) (lf 113260301500446)) (node (lf 123705863905425) (lf 5436448781) (lf 8121131113) (lf 123158187999296)) (node (lf 97318524477583) (lf 14832804051) (lf 3359035) (lf 133057014022256)))) (node (node (node (lf 110511187435657) (lf 106114751783057) (lf 118761685827734) (lf 3457359)) (node (lf 12282175639) (lf 106115288719513) (lf 53332555800657) (lf 128652524994576)) (node (lf 1288047087694594062) (lf 811075) (lf 139104127639725) (lf 12886327360)) (node (lf 126455515512999) (lf 114363102478478) (lf 2072801) (lf 133054732320846))) (node (node (lf 43432789794827) (lf 16308936883) (lf 123709622509721) (lf 3490145)) (node (lf 101715094446217) (lf 103916399648923) (lf 133056612303075) (lf 126454038577176)) (node (lf 53328528793617) (lf 126458200129735) (lf 134706483716307) (lf 12214362166)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 3547567) (lf 126458467762266))) (node (node (lf 114908697043081) (lf 12416622741) (lf 1810525) (lf 3285391)) (node (lf 50029859659787) (lf 68723839311917) (lf 1908841) (lf 126454307012636)) (node (lf 88521357598865) (lf 58829979639883) (lf 1135041811574325428) (lf 119859250413626)) (node (lf 7315267629) (lf 133605361361107) (lf 3490079) (lf 16108003440))) (node (node (lf 945853788618670228) (lf 101167352037526) (lf 121510733455517) (lf 3473789)) (node (lf 85837127663781805736280084) (lf 9298023808194401697948) (lf 130307900137643) (lf 15369224222)) (node (lf 417827) (lf 15906480331) (lf 8121032761) (lf 131954281152576)) (node (lf 96768768655502) (lf 14564368533) (lf 3350935) (lf 138554706460786)))) (node (node (node (lf 1812062219) (lf 132503030833297) (lf 53332287348809) (lf 3277139)) (node (lf 12282224791) (lf 864792845495992488) (lf 1585320401323032608) (lf 138548129792016)) (node (lf 87971601793166) (lf 1745097) (lf 9298240007367613317292) (lf 14631157850)) (node (lf 7046832169) (lf 53331750412365) (lf 1843393) (lf 123159664394326))) (node (node (lf 113811198713999) (lf 16308986035) (lf 1008925627905638600) (lf 3195235)) (node (lf 119309428007049) (lf 103366643826842) (lf 958565) (lf 10201530392)) (node (lf 53328528777241) (lf 5973352521) (lf 134156727894194) (lf 123157516910646)) (node (lf 10994736873683535806474) (lf 123709085556881) (lf 3277079) (lf 14630715482))) (node (node (lf 7674638256168252850312) (lf 9002857885867424759956) (lf 53332555816989) (lf 3482023)) (node (lf 10671595675) (lf 106115557187757) (lf 108807751456828358694338600) (lf 10469965852)) (node (lf 123705863954577) (lf 129207314784459) (lf 991287) (lf 128655343566906)) (node (lf 11611234445) (lf 16309215443) (lf 3260709) (lf 16913309820))) (node (node (lf 14295441557) (lf 35737953558553) (lf 123709890928797) (lf 83572547584016)) (node (lf 121506572230797) (lf 35738222010417) (lf 129758144315562) (lf 133051511095326)) (node (lf 1417385) (lf 14027432077) (lf 2072701) (lf 14362001475)) (node (lf 62126769446957) (lf 9003002018649834406036) (lf 3506497) (lf 62126769446957)))) (node (node (node (lf 112711552868493) (lf 8855301943827363070096) (lf 66526963769429) (lf 3391835)) (node (lf 1253401) (lf 864792845361676440) (lf 15101272273) (lf 100065759117336)) (node (lf 18144022470681) (lf 1630279) (lf 1657386792527724592) (lf 15436464230)) (node (lf 11342766217) (lf 53331750412305) (lf 3195139) (lf 128657222615126))) (node (node (lf 113261375783055) (lf 7852171315) (lf 1558296054712647706) (lf 3309929)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 2007269) (lf 100066027552796)) (node (lf 35736342700049) (lf 15638012103) (lf 2007157) (lf 128655075131446)) (node (lf 129205167055019) (lf 8265082710607389065360) (lf 3375389) (lf 128657893703776))) (node (node (lf 1466517) (lf 3691405335) (lf 53332555767837) (lf 3252619)) (node (lf 14698127515) (lf 103916399599773) (lf 1049465172316979368) (lf 100066161770526)) (node (lf 123705863938201) (lf 128657491853515) (lf 843863) (lf 138550948364346)) (node (lf 12684992653) (lf 7852433491) (lf 3162419) (lf 15436021862))) (node (node (lf 954862087519273109) (lf 66524816023605) (lf 139103053652125) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 1441187618913386528) (lf 62129722712141) (lf 12214255651)) (node (lf 1876141) (lf 1695823) (lf 1711436585126035516) (lf 117661569302606)) (node (lf 62125695639569) (lf 5839151127) (lf 3195205) (lf 62125695639569))))) (node (node (node (node (lf 1543626759) (lf 106114751783081) (lf 118211661586583) (lf 3342663)) (node (lf 47832447049751) (lf 106115288719541) (lf 9298154428528259072156) (lf 119856431841296)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 132507057873101) (lf 983075)) (node (lf 127005875314855) (lf 114912858300559) (lf 139104664395965) (lf 126457662455886))) (node (node (lf 17043571204103) (lf 133602945179827) (lf 123709622509781) (lf 3375457)) (node (lf 101715094462601) (lf 1414163272302936090) (lf 133606435250403) (lf 119856968712216)) (node (lf 35736342749209) (lf 127008023109831) (lf 1990771) (lf 16912859260)) (node (lf 12416524425) (lf 123709085573325) (lf 3350935) (lf 123159932829786))) (node (node (lf 97316511015049) (lf 12685058227) (lf 120960977617050) (lf 3506539)) (node (lf 32437673631771) (lf 68723570860077) (lf 127558852821158) (lf 119857237147676)) (node (lf 88521357631633) (lf 15638143177) (lf 139104664576213) (lf 105565599039546)) (node (lf 7315234859) (lf 120410953392339) (lf 3408159) (lf 15435874405))) (node (node (lf 1466523) (lf 101167352135846) (lf 139103322218715) (lf 3375485)) (node (lf 981886983952629915) (lf 139100905971869) (lf 1630362445917274154) (lf 117658348077086)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 8121131097) (lf 15369502784)) (node (lf 96218744414351) (lf 16443416787) (lf 3391803) (lf 16107110512)))) (node (node (node (lf 109962438246537) (lf 132504104607919) (lf 118211594469526) (lf 3490127)) (node (lf 14429659287) (lf 101717107875993) (lf 53332555800609) (lf 131951059927056)) (node (lf 1288047087694561294) (lf 696393) (lf 130307900154029) (lf 1425475)) (node (lf 126456052383911) (lf 114363102445710) (lf 2072769) (lf 13825409102))) (node (node (lf 43432789794823) (lf 12550856883) (lf 119311441666201) (lf 3514795)) (node (lf 119307280490633) (lf 103916399583387) (lf 827491) (lf 128653061865496)) (node (lf 53330676293663) (lf 1646665) (lf 134706483716275) (lf 113261912113206)) (node (lf 1400875) (lf 132505178595529) (lf 3383707) (lf 128657491050586))) (node (node (lf 6493974569610265067656) (lf 16443187381) (lf 53332555817045) (lf 3375473)) (node (lf 50031738740763) (lf 68723839311901) (lf 66528037642343) (lf 128653330300956)) (node (lf 106113677910169) (lf 58829174300683) (lf 991347) (lf 123157785346106)) (node (lf 7315365933) (lf 16309199059) (lf 3522847) (lf 16242221170))) (node (node (lf 1243039680132481045) (lf 100617260679318) (lf 139103053766861) (lf 3506557)) (node (lf 85837127663781805736280076) (lf 9298023808194401632412) (lf 129207851638955) (lf 126454441230366)) (node (lf 811043) (lf 13758980237) (lf 8120901689) (lf 133053792796736)) (node (lf 96218677297294) (lf 16443482325) (lf 3375425) (lf 16912449656)))) (node (node (node (lf 2885902347) (lf 106114751733905) (lf 66526963769431) (lf 3293523)) (node (lf 14429708439) (lf 864792845495992472) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 87971601760398) (lf 1745101) (lf 1974385) (lf 15033811040)) (node (lf 7046897705) (lf 53331750412361) (lf 138554573062336) (lf 14362124374))) (node (node (lf 113811198828687) (lf 1482805) (lf 1008925627771322520) (lf 3309923)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 1876195) (lf 138548666662936)) (node (lf 35736342732817) (lf 7047159881) (lf 134156727763122) (lf 12214640694)) (node (lf 102816082665643) (lf 132505178579089) (lf 3424537) (lf 138553095848026))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 68725718605909) (lf 3506545)) (node (lf 102815008792731) (lf 106115557187741) (lf 132506789404873) (lf 138548935098396)) (node (lf 123708011454623) (lf 129207314800843) (lf 942183) (lf 131953878499386)) (node (lf 15906218155) (lf 16309248211) (lf 3309861) (lf 128658296356966))) (node (node (lf 14295474325) (lf 66524816023607) (lf 123709890863261) (lf 85771570872336)) (node (lf 121508719730843) (lf 35737953509409) (lf 129207784521898) (lf 10604183582)) (node (lf 1482921) (lf 15906611405) (lf 1711436585663037532) (lf 15435874371)) (node (lf 62125695672337) (lf 1761367) (lf 3522881) (lf 62125695672337)))) (node (node (node (lf 112161729937549) (lf 1466419) (lf 53332287332377) (lf 3473755)) (node (lf 48932092846101) (lf 1531963) (lf 15101272225) (lf 102264782405656)) (node (lf 18144022470673) (lf 98531217821732469624815622) (lf 1657386792259289136) (lf 15704899690)) (node (lf 15637749927) (lf 62127843434513) (lf 3227907) (lf 131955757547606))) (node (node (lf 113261375897743) (lf 4094107701) (lf 1558296054712582170) (lf 3342697)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 1892455) (lf 102265050841116)) (node (lf 53328528744465) (lf 13490512009) (lf 68727597867123) (lf 131953610063926)) (node (lf 102266259734699) (lf 8855446076609772716176) (lf 3391773) (lf 131956428636256))) (node (node (lf 1728661) (lf 101717107957911) (lf 68725987057741) (lf 3342711)) (node (lf 120409073885339) (lf 139100906021037) (lf 1080992018976014504) (lf 102265185058846)) (node (lf 106113677893777) (lf 128657491869899) (lf 843831) (lf 113262583201856)) (node (lf 15906349229) (lf 5973385237) (lf 3309875) (lf 138553901154406))) (node (node (lf 1237015) (lf 35737953443865) (lf 9298167940976811344076) (lf 102264245534736)) (node (lf 8117288054694580748428) (lf 1441187618644951072) (lf 68727060930637) (lf 14362001443)) (node (lf 1876149) (lf 1504246261309063238) (lf 16980549869) (lf 119860592590926)) (node (lf 62126769446929) (lf 5839052823) (lf 3227973) (lf 62126769446929))))) (node (node (node (node (lf 4764852231) (lf 97318524493969) (lf 118761685926086) (lf 3359055)) (node (lf 10256777044238889312262) (lf 101717107974297) (lf 9298167940976408625308) (lf 123154966773776)) (node (lf 1302559) (lf 581699) (lf 132507057873069) (lf 12215238710)) (node (lf 127005875364007) (lf 113813078204559) (lf 1139544861982818492) (lf 128656685744206))) (node (node (lf 43431850270727) (lf 12550840499) (lf 119311441764505) (lf 3408225)) (node (lf 119309428007063) (lf 11584825526706189451290) (lf 128658297356515) (lf 123155503644696)) (node (lf 53328528793625) (lf 117661570236615) (lf 64329148424243) (lf 102266795671606)) (node (lf 15637881001) (lf 132505178595533) (lf 3482023) (lf 14630559834))) (node (node (lf 114908697059465) (lf 16443154611) (lf 120960977551514) (lf 3539307)) (node (lf 50029859676187) (lf 68723570860061) (lf 127558852591782) (lf 123155772080156)) (node (lf 106113677910173) (lf 14564270217) (lf 139104664576181) (lf 113262180548666)) (node (lf 4094042157) (lf 133605092925651) (lf 3440927) (lf 15436914790))) (node (node (lf 1728667) (lf 101167352135830) (lf 123709890977949) (lf 3391869)) (node (lf 1286173) (lf 139100905906333) (lf 1630361895557480490) (lf 119857371365406)) (node (lf 8265006124671490523280) (lf 14027432139) (lf 8121131065) (lf 126456722931776)) (node (lf 96768768688294) (lf 14832836821) (lf 3506491) (lf 138554572243056)))) (node (node (node (lf 109962438312073) (lf 132503030849681) (lf 1777753) (lf 3539279)) (node (lf 118208171548823) (lf 106115288703129) (lf 1585320401323098192) (lf 133050571571216)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 9298240007368016167084) (lf 13825851470)) (node (lf 3825606697) (lf 113813011087502) (lf 1974497) (lf 138552290541646))) (node (node (lf 96217938927759) (lf 133603213631667) (lf 123709622493337) (lf 3539297)) (node (lf 119309428007061) (lf 846779546229620890) (lf 860261) (lf 131951596797976)) (node (lf 18143888220177) (lf 5973286983) (lf 133605898215603) (lf 117659958689846)) (node (lf 58827831877675) (lf 114912858284177) (lf 3277077) (lf 131956025983066))) (node (node (lf 7674566190327676371080) (lf 12685058197) (lf 53332555817037) (lf 3408241)) (node (lf 50031738707979) (lf 68723570810909) (lf 66528037642313) (lf 131951865233436)) (node (lf 123705863954585) (lf 120410416455883) (lf 991335) (lf 15369453626)) (node (lf 11879686315) (lf 133605361377491) (lf 3178789) (lf 983141))) (node (node (lf 10537345173) (lf 1515577) (lf 121510733389981) (lf 3539325)) (node (lf 121506840682651) (lf 9298023808193998979228) (lf 129758144512202) (lf 128653464518686)) (node (lf 434221) (lf 14832771277) (lf 66528306077785) (lf 12885884992)) (node (lf 1450033) (lf 14832803989) (lf 3408193) (lf 1450033)))) (node (node (node (lf 95118293082253) (lf 132503030800529) (lf 53332287348761) (lf 3342675)) (node (lf 14429905047) (lf 833265998702641304) (lf 15101305049) (lf 86871619387416)) (node (lf 87421510402190) (lf 1876181) (lf 1657386792527921232) (lf 1425509)) (node (lf 11879653543) (lf 62127843434569) (lf 3162371) (lf 15369683030))) (node (node (lf 95668115996815) (lf 3825639475) (lf 1794139) (lf 3342691)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 1908965) (lf 86871887822876)) (node (lf 53328528777233) (lf 14027399367) (lf 1099011914909499570) (lf 15369420854)) (node (lf 129204361732267) (lf 132506252353737) (lf 3522841) (lf 15369764960))) (node (node (lf 1237141) (lf 3825655859) (lf 68725718605853) (lf 3539313)) (node (lf 120407194837147) (lf 103916399665309) (lf 132506789404841) (lf 10603487262)) (node (lf 88521223381137) (lf 119860593524939) (lf 942167) (lf 133053390143546)) (node (lf 12685025453) (lf 1744981) (lf 3326245) (lf 131956831289446))) (node (node (lf 99516339658901) (lf 66524279136281) (lf 139103322218653) (lf 86871082516496)) (node (lf 103914654638229) (lf 1441187618913452080) (lf 1941613) (lf 138549069316126)) (node (lf 1876137) (lf 14832738445) (lf 1711436585663037500) (lf 16241279043)) (node (lf 35737416572945) (lf 5973401683) (lf 3547567) (lf 35737416572945)))) (node (node (node (lf 112161730035853) (lf 11289920813158069854242) (lf 66526963769417) (lf 3490139)) (node (lf 84628054252200188107210772) (lf 33539064422427) (lf 1013430876934635680) (lf 105563317338136)) (node (lf 35736342749213) (lf 118211393167559) (lf 16175145137) (lf 16107552880)) (node (lf 12416589993) (lf 62128917192781) (lf 3260675) (lf 133055269191766))) (node (node (lf 1187857) (lf 3825639445) (lf 1558295504352788506) (lf 3359083)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 128108608643271) (lf 105563585773596)) (node (lf 53330676293657) (lf 14564335817) (lf 68727597867093) (lf 133053121708086)) (node (lf 128654538801323) (lf 1728595) (lf 3490077) (lf 133055940280416))) (node (node (lf 1269911) (lf 101717107859607) (lf 68725987057693) (lf 3449251)) (node (lf 12550660251) (lf 139100906021021) (lf 1925227) (lf 105563719991326)) (node (lf 123705863938193) (lf 6241755211) (lf 712759) (lf 117660629778496)) (node (lf 97318524510375) (lf 7852433429) (lf 3326259) (lf 15704457322))) (node (node (lf 17044108140551) (lf 66524816023593) (lf 8265136760400524181660) (lf 105562780467216)) (node (lf 8117414157133615939732) (lf 12953559217) (lf 68727060930605) (lf 14630469667)) (node (lf 125356406571176) (lf 1504246261309063182) (lf 16980549853) (lf 123159127523406)) (node (lf 106114751783085) (lf 119311441748167) (lf 3293509) (lf 106114751783085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14023f7c3cf080d 0x7f438545018962 0xe641be47f18cf2 0x1f943e0878d0fe7) (w 0x1f942a787d68feb 0x1fe619f83188fef 0x1fee1c783370715 0x101a3fec55b0f41)) (q (w 0x15743a047ff87a6 0x200e2a7871a9003 0x17b42e1c6710b85 0x1022403c109100b) (w 0x19c42f64809811a 0x203640282fa9017 0x1f943de84230d5d 0x20460668108901f))) (q (q (w 0x1ecc37a8759025a 0x1aae2a786aa9027 0x20563dc854f0f81 0x205e01983a90715) (w 0xbf42fac5ab0be9 0xbf42d485f29033 0x1294261481b8b96 0x207e1a287fe903b)) (q (w 0xc62410c3d30819 0x4b424a4823885a 0x209e0308538904b 0x1892414c3d3081a) (w 0x2094086882b8b86 0x20062a78800904b 0x20043ed85530e71 0x14ac20680971003)))) (q (q (q (w 0x178a414c829094a 0x188c2ea45e38ce2 0xc3c416c1710bfe 0x20c61928800905f) (w 0x20ce38d854f0e45 0x62a41ac19904cd 0x99c0cc817f036e 0xc94418809704da)) (q (w 0xc641a8857d09e6 0x1ee241bc4bb063e 0x14b441b48398a9e 0xc7c18c835109de) (w 0x15142be84bb1052 0x6dc388452d8a8e 0x1324261819d02fe 0x1e62414c4bb0642))) (q (q (w 0x151c41488378a9e 0xd4418c84f10f42 0x14b427784bb0a8a 0xd5422148298afa) (w 0x20a425288369077 0x99a296c52d0f42 0x67426e482984de 0x20f62a9873a906f)) (q (w 0x1fe241fc3cf0885 0x210e1c6884186ce 0x1f52422c0610819 0x14e442283250a9e) (w 0x211e296879b0fbe 0x211a424c6710c99 0x211e296879b07a6 0x10d4222831106b5))))) (q (q (q (q (w 0x1034203808d00be 0x1bbc0a088249097 0x10d41d4808f0d16 0x841c8833f0632) (w 0x1f4425838f0712 0xc94203840d081e 0x1e6c42384a70a56 0x162c25d852d0f76)) (q (w 0xc62296c5450afe 0x99a412c3a9075e 0x9b2423c08b0462 0x212e11885390982) (w 0x213629685510fbd 0x213e1c787fb0655 0x7b22e6c5ab0b99 0x6b415a48518376))) (q (q (w 0x21562ad87da90a7 0x1c8a42bc22f0561 0x6740bf81b70aa2 0xc6419084c30992) (w 0x12ec25284ef06a2 0x21662be85470a8a 0x216642c85510fb5 0x216e08a805f0225)) (q (w 0x1b7242cc55b10b1 0x1d6242ec6d90376 0x21523a8c7510a9e 0x15443f248558aa2) (w 0x21862a887c090bf 0x216427884a510a9 0x14b6426857d0a5a 0x14b4426c5510edd)))) (q (q (q (w 0x153c3b348558b1a 0xc7c40f84c310b3 0xd4418c88550ebe 0x15142be84bb09de) (w 0x163429687690ede 0x207c2528858903f 0x163429687690ede 0x153c2a887988a5b)) (q (w 0x207c3fe87da903f 0x207e066810a8ffb 0x15443884855825a 0x1d02432c72310c7) (w 0x1cba433c5510abe 0x21a643387a10aa6 0x992421c843071d 0x21ae0c284c7034e))) (q (q (w 0x21b609681290d0d 0xbf424a85710a39 0x15c62f686250c9a 0x1eaa437c1530229) (w 0x15342a787b1094a 0x176e33085da90e3 0x21ce0b8821f0b9e 0x14c243ac099022d)) (q (w 0x21de1e3840907d2 0x152a43cc2c105ed 0xb0c2bb487b849a 0xcfc205487d8a82) (w 0x178c2f6487f866e 0xb0417c82a11103 0xf844204883825a 0x221e0c384c4910b)))))) (q (q (q (q (q (w 0x222633386690c4d 0x452445c2df0565 0x23c088488d811e 0x44a447c6d90e22) (w 0xd43964891806a 0x18b431548938e0e 0x182a44bc5f3112b 0x18b4306460b8ca6)) (q (w 0x226641584928c1b 0x226e33386690bdd 0x19c430c489d85f6 0x179a450c625113f) (w 0x19a42f248a38b52 0x187a452c5c50bcb 0x227c33248a39146 0x16bc32585d2914f))) (q (q (w 0xe22036c06d02e2 0xd3c22345af864a 0x208e21388228ba7 0xa8a454c3a50631) (w 0x15443f648ab843a 0x154c39648ad8f46 0x157c37248af8f1a 0x157c3a148b18db6)) (q (w 0x22d60c3826c9167 0x1d0245bc46d0631 0x22e6399872f082a 0x172a333c6690ccd) (w 0x198c2e845a98b52 0x1e4a2e5c1710bc2 0x162c3a1486190c2 0x1e5e3cb817e9177)))) (q (q (q (w 0x5fa45ec5f9061d 0x15443ac47d38fa6 0x154437a48bf8e92 0x10ac43448c18dca) (w 0x1b6c2a986f49187 0x5c42d285d6918b 0xc3c11f882c8b4b 0xad403282b08baf)) (q (w 0x442463c1b5105b 0x232e06f88c98112 0x12d4466c4bb0a65 0x234644b82fa919f) (w 0x79a469c3d10811 0x6ec27948d58376 0x236601a811691af 0x236e3b7854d0ed9))) (q (q (w 0x237639485530edd 0x237e39985530f81 0x442470c4a509e1 0x61c0f548e381c2) (w 0x1196232844491cb 0x1894473c6710c0d 0x186a475c38111d3 0x129429c48ed8cd2)) (q (w 0x23c630585c891df 0x135c26348f38702 0xdc1c648f58306 0x23e60c384c691ef) (w 0x1d5a47dc18703d9 0x1c9247ec6d1057e 0x43247fc6b9059a 0x172c14149019036))))) (q (q (q (q (w 0x12ec29845cb8f9e 0xf242044903896a 0x99a483c427120b 0x242e0458909845a) (w 0xe3c19f83670779 0x169c32843bd871a 0x1c4420a8722921b 0x1f0c22b87a4921f)) (q (w 0x19c431f49118d8e 0xa640ba82949227 0xa661b3835a852b 0xa4a31fc80b0c7d) (w 0xd6248ac17302f2 0x245e222844906d2 0xbe248cc22d0565 0x244c332491b9136))) (q (q (w 0x247e0698110923b 0xaca288c4b90a21 0x442490c2430492 0x22041514147828e) (w 0x165a492c2f91247 0x42e789278cc2 0x14f437a492982e2 0x24b61a3800c9257)) (q (w 0x2495c92b0ded 0x193a2cbc5990b2e 0x73c0e045998cce 0x9cc13a86b2925f) (w 0x220644082a49263 0x24ce38382750e15 0x17a249ac3ad0631 0x12d425445ab8b56)))) (q (q (q (w 0x17a62f186648953 0x17c2424c8490c0d 0xbf42d3c6510b4e 0x11a445b46518a36) (w 0x24de0718444916f 0x7a249cc6530c85 0x7a249dc1d103ae 0x19a4320493d832e)) (q (w 0x17e433086108c83 0x24fe27c857a8c23 0xc6213bc2770edd 0x1034204831f084a) (w 0x102419c83289283 0xc7c2054943881a 0x93414d49458852 0x25261e78448928f))) (q (q (w 0x62a4a5c4f90a35 0xc941c7418b906a 0x25362318318906b 0xc624a7c4630885) (w 0x21fc204895187ce 0xce4204487f86de 0x25561b4844492a7 0x102a10dc1790435)) (q (w 0x10a418c4885910a 0x12740884957884a 0x256e0b9829a92b3 0x25324aec3e30631) (w 0x624262495f88c2 0x22a61d588a892c3 0x16b62d686650af5 0xc3c00089270bf1))))))) (q (q (q (q (q (q (w 0x1614128854a8bf3 0x249e117826c8b0b 0x129a4b1c22f056d 0x234424844a7896a) (w 0x120418a848291a3 0x120e1d184948903 0x10224b2c62d0ca9 0xfb42984967879e)) (q (w 0x25ae0a788ca92d3 0x11224a9c9530819 0x8bc29c495592aa 0x25be26084a892db) (w 0x17124b8c22304cd 0x229408549738cd2 0x25d616081290546 0x25de1a08337098d))) (q (q (w 0x110a452c8a50549 0xb3417c497986b2 0x16b62d6861892f7 0x23a4247497d8872) (w 0x13824bfc39906fe 0xcf4007498189f2 0x186e4b9861a9307 0x25ce066843d1022)) (q (w 0x10c6218842f0631 0x26161a580c70879 0x18724c3c0dd122d 0x139c21c86430ca6) (w 0x94415846438696 0x20ac24a4653848e 0xe6c4c5c10b1313 0x314084498d8052)))) (q (q (q (w 0x26460a2885a931f 0x1032007c00f00a9 0x114421e4993864a 0x14b62968534932b) (w 0x124249ec93d03d9 0x266621d89979142 0x13ba4cdc22f0e11 0x52c08a499d8a12)) (q (w 0x18ae4b2862a933f 0x14ca4b2c1f90a31 0x13444b249a1845e 0x1254474837c92cb) (w 0x269622986b89347 0x13124c4c9890211 0x12524d3c18509ae 0x49c34c49a9872a))) (q (q (w 0x26b631384909357 0x1a62300c601061d 0x226c2bd49af8122 0x26ce2c587249363) (w 0x4224dac1190221 0x17d44bd49b79056 0x123a4dcc4910c5e 0x145a4ddc5170c56)) (q (w 0x154c38349bd9092 0x27060308408937f 0x270e298853907d2 0x27164328833094a) (w 0x1b624e3c329080d 0xe224e4c6790062 0x25c13349cb8656 0x13d411981bc939b))))) (q (q (q (q (w 0x143441984a50a72 0x1c644e2831906d6 0x27464508492939f 0x14ca4e9c12d0db1) (w 0x6f427a49d580d2 0x143618c836b0a1a 0xc3a4ebc1850989 0x158c2ba45fd8bfa)) (q (w 0x276e312848e93b3 0x13224eec3c710c9 0x145a41bc4c3106e 0x159c2bb49df8996) (w 0x278e12882b293c3 0x19c03485330a96 0x273c18c850d0a12 0xf344198719094a))) (q (q (w 0xf3418c450d939e 0x2344d586d8879b 0x25c20649ab812a 0x253e1a9894e939f) (w 0x10d24f2c0cd0879 0x279e203840d0122 0x14c22ffc5ff061d 0x91c2a549e98942)) (q (w 0x1c2a4f5c5310a72 0x5044e449ed8b1a 0x23434c49c9825a 0x27be20784230812) (w 0x223c36c80d30d71 0xfd408c812d0272 0x27c62c48724911f 0x27ce1bf88e90925)))) (q (q (q (w 0x184418749f58052 0x23ae47584948c23 0x186230fc62d0c3d 0x25ec35c46199016) (w 0xfce03c83f29017 0x13ba4fbc425138d 0xa044d749f986ae 0xaca499c70b1266)) (q (w 0x13744b049af85aa 0x8cc0de823102e6 0x7440de49fb8a72 0x163c4fd49fd8552) (w 0x20cc47084a50e32 0xc9420349fb8a1a 0x2692500c86513ff 0x19402d848f0206))) (q (q (w 0x19c4312886513de 0x20dc18d87f30c0e 0x1c7c1cc87190e46 0x181e29c89fd0e1e) (w 0x1c4c303858913d5 0xd4c1b4835106da 0x27ec38a89c50632 0x129427783490e32)) (q (w 0x181e286883311c2 0x42a338c0290215 0x21ea479c02911e6 0x12ec2a5487b8976) (w 0x137625b84dc8a97 0x143a289c4b90a25 0x12dc26d450f8972 0x16161f6858489b7)))))) (q (q (q (q (q (w 0xc720d9c1690365 0x12bc269431d860e 0x150e259854289a7 0x140a10fc16b043d) (w 0xc241e145038962 0x128e0b684a28787 0x21ca483c08d120d 0x1c142e5416b82d6)) (q (w 0x16862d080008b97 0x22d1c5a30001 0x1674000459b8b36 0x62cf80008b3b) (w 0x5c22cfc5cf02e1 0x17540b845cf8ba2 0xc3e2fd830e82e3 0x16f22b0c65d0ac1))) (q (q (w 0x197c2da45bd8cd2 0x16fe31685be8b6b 0x17022dbc5f70b6d 0x198431845c18bee) (w 0x175633186328ba3 0x173a2cdc6630b35 0x198c18745cf8cc6 0x167632d859c861f)) (q (w 0x22fbc65b0bf9 0x188c30a40018c96 0x168631185a08bf7 0x177a2fec6230bfd) (w 0x17ac2d145df8bd6 0x12b418584a28b47 0x128e25a84aa8617 0x2632255c4bb0b09)))) (q (q (q (w 0x19c15944ad8256 0x152c0bc8251037a 0xc542c580690a66 0x23843038719079a) (w 0xf36419850d094a 0x12ee15185e90aed 0x6fa2c2c2bf05f1 0x17a615b82b303a2)) (q (w 0xa7c27245eb80ce 0x87c2d085dc853f 0x18561f189688bff 0x188e29983e50a71) (w 0xe0c316c8f10215 0x15ec48e89808c63 0x1c4c47f84a10696 0x112c23084730c2a))) (q (q (w 0x202a319c72509f2 0x127c33c812502be 0xe441ce86d90d32 0x1c1c1be80990122) (w 0x19142a985f50c1a 0x163c38f89810c8e 0x1c2c38e858b0e4a 0x192e39185931266)) (q (w 0x1b6406682c10975 0x1c1c4b680990e12 0x14c410e853b0aa6 0xc6c32584a10c46) (w 0xd2c43284070812 0x13e439189790e26 0x1c7c38786330e4a 0x162c2c9870b0b1e))))) (q (q (q (q (w 0xf3438e87190632 0x18ce21288648977 0x1c6418c89dd0976 0x27743198a008977) (w 0x1c6418c88330976 0x15ec453843c8977 0x18ce16384570192 0x20ba325c31b106d)) (q (w 0x261232dc4d1099e 0xefc4f4465d88ae 0xc6c25088368cbf 0x239c489837d09c2) (w 0xecc3f8851b0c9a 0x128427046618722 0xefc33289eb1226 0x11d447f897d0af6))) (q (q (w 0x15cc18a87190896 0x115c2d689848cc7 0x16b62b986b911fe 0x1fc4140839d0ca1) (w 0x56c0af86990cf2 0xbea328c1190e16 0x19bc0a985f50fe2 0x16b422b857b0db2)) (q (w 0x46432886b911fe 0x13e43308663093e 0x163c385871f0e46 0x20cc38c834b0b26) (w 0x15cc1e6871d0976 0xda42d788648b5b 0xefc4c94651874a 0x10ec43289330cc3)))) (q (q (q (w 0x19942fa889f12f6 0x115c063857b0cde 0x1c2c2b986b911fe 0xc9447b46638e46) (w 0x1b64331815f10ca 0x26c417d46638232 0x1fc435c88ff08ae 0x46433181530292)) (q (w 0x1c7c27c8651093e 0xe942c9858f0e16 0x12ec41985ad0e1e 0x16b62b983cd0e3a) (w 0x194649c84a11301 0x25ea2ccc5990aed 0x10ac34c82810262 0x15ec33785f510ca))) (q (q (w 0x164c3858457059a 0x16bc38746638e46 0x2682334c3490696 0x15dc25087070a76) (w 0x244c33389810aa6 0x13e417c85ed0bde 0x7540e983789017 0x8bc15881bf06ba)) (q (w 0x1c7421b880b0572 0x1401585fe9017 0x42408582a310fa 0x17bc2e185e30cce) (w 0x33416082f90bda 0x154c383880b0e12 0x149437c870d024a 0x1c8c140871f09f2)))))))) (q (q (q (q (q (q (q (w 0x17fe1bd871d0cd2 0x202e069809512b1 0x21ce15c80c10201 0x17d42e682f90216) (w 0x8425089810c8e 0xc941b6838d106e 0x4942ff870f0b5e 0xa04334880b0db2)) (q (w 0x1ae4432842b0d32 0x125c38587230cc6 0x1c642c9849b093a 0x13e42d684bb1066) (w 0x16b61e6871d0e3e 0x16b22ffc3bf0a69 0x18b41bf45ad8b1e 0x198e014839d0c5b))) (q (q (w 0x99a2d6c5ad1365 0x20a2405c2310126 0x19042704829843a 0xb0406e87089067) (w 0x23c64bd82f90d72 0x49435c80d70db1 0x23c614088f10262 0x1a6421580910811)) (q (w 0x154c2fa870711e2 0xd2425084e10c8e 0xf3c4aa844313d6 0x1c9438f84f910ca) (w 0x164c2c5858f0e16 0xf3438e87190e46 0x16b43898463062a 0xc6c1be43cd8976)))) (q (q (q (w 0x16b62a687208977 0x1c8a478c5f505f1 0x247639088f78a9a 0x25f2419c8330c11) (w 0x10ea4b4c4f90696 0x182c1c1498d8c36 0xb3444e8578934b 0x227609a853d08ae)) (q (w 0x13d44d9c1d50a25 0x27a603e840a93bb 0x11124f7c05f0811 0x22324fdc40900be) (w 0x13f441749fd829e 0x199c2bb44fd89fe 0x280627c851689ff 0x1472501c3bf0811))) (q (q (w 0x402502c2fd0b4e 0x1032503c10500b2 0x11542fe4a098636 0xc7418683c29417) (w 0x4c2d186050c2e 0x1fcc21c843d000e 0x13840e28502941b 0x1c640bf41c589ce)) (q (w 0x283e09c88d08a07 0x10e2308c6110785 0x284e1df8a118696 0x1fcc50ac0070639) (w 0x102250bc39906fe 0x11ec18c4a19811e 0xd2421c4a1b88f2 0x181c25283bf09de))))) (q (q (q (q (w 0x15a44de8a16943b 0x143438e834b0a9e 0x26f620a841f09ee 0xfce2a283c707e5) (w 0x5400385a30c09 0x285c3f9843d002b 0x133c1a584e512fe 0x13dc28689bb0e3a)) (q (w 0x287e1cc86f90e1a 0x18d450b830b1065 0x20ce18785fd0c06 0xdfc1be86031429) (w 0x285e20f848b061e 0x1a62510c13f05f1 0x1fc42b8488f911e 0x1a640ac81570e16))) (q (q (w 0x125422984230d72 0x101a511c1190926 0x10e4512c31b077e 0x18c2034a278fe6) (w 0x130a515c40b1453 0x223a516c32309aa 0x11444f8488f827e 0x129419184c293e3)) (q (w 0x28c618889f8945f 0x28b2519c34b0e39 0x28d62868a2d894a 0x28de51683d30c0d) (w 0x28561bf8a1506f9 0x24451cc3d30811 0x108c34c85530e0e 0x1c84391840f121e)))) (q (q (q (w 0x5450a4a3b91ee 0x13944bf843d0fe6 0x132c40e871d0696 0x287c4dd832d0646) (w 0xe6437c870d09ee 0x28c450e40158e36 0x25fa50fc437094a 0x287c38e834b141a)) (q (w 0x239c44f8913002a 0x21942a886250e36 0x1c341cc848f0a9e 0x1c84391837b0df2) (w 0x1c2a00aca3b11ee 0x28362c8888f911e 0x124250fc4a513d5 0xc3450a4a31941a))) (q (q (w 0x166c30986030786 0x10e400980070002 0x227c1be837f087a 0x184e247862511ce) (w 0x139c15c88530e11 0x1c9425085790582 0x16442c489eb0e16 0x189431389130cce)) (q (w 0x18441eb83db1462 0x10f421c80c1077e 0xd2c38687170e32 0x227c3908a370e3a) (w 0xe4c50684910c4a 0x1c741a58613072a 0x21942a8871b146e 0x28ec00a871f0a9e)))))) (q (q (q (q (q (w 0x1c8439186f90e1a 0x1294277401591ee 0xd241a5871d07b7 0x1c3438b871b142e) (w 0x184e20a844d089e 0x26f437cc3230815 0xc3c301848b081e 0x113c3868717083e)) (q (w 0x10fa429c71b089a 0xefc17c801910e6 0x1634204870b0fe2 0xfcc24687190632) (w 0x114439284230d32 0x114c35c87210896 0xd2c37c871f081e 0x145c28e81cb0a02))) (q (q (w 0x23b4314864d1446 0x182430588e70bea 0x1c7c42986130c1e 0x1c84245840f08a2) (w 0x1c5c20f85f70c92 0x1c6c226844f0e1a 0x182432081c48397 0x28dc38e834b142e)) (q (w 0x1c1c04881cb0a2a 0x15b42b4871b0616 0x192431a854f0aa6 0x108c2fb85fd0d32) (w 0x1c5c487841f082a 0x23dc39087230e1a 0x542268451089e 0x1c74517850c838b)))) (q (q (q (w 0xc3c3018a150696 0x13dc28b84cb099e 0x1c6c1fa870d0e2e 0xc4432587f28397) (w 0x129427789f90692 0x163444743f386f6 0x28541f98a328917 0x1c8c38c871b0396)) (q (w 0x1c7c1cc83f5086e 0x1c3438b830f0c06 0x225424584948397 0x15141e38530891b) (w 0x17de048840a8a03 0x277a307c9f10029 0x1c74473881d0c9a 0x1c6c3908833142a))) (q (q (w 0x1c5c18786030732 0x151c299430f8e1a 0x142c26c8503044a 0xd2c38e84a5103a) (w 0x1c841968323061e 0x1952187c4f70e36 0x20cc2678517091a 0xc3c286871d0696)) (q (w 0x1c84386871709ee 0x1c94226844f11ee 0x153c0e2801508a2 0x154c383855110ca) (w 0x183c38f83990e46 0x239c48681ca861f 0x122c24a86250c52 0x72e38f8399065a))))) (q (q (q (q (w 0x9bc499818504d5 0xb9c17282f90a06 0x279a246c70b0572 0x161c2a284d98a56) (w 0x268c18d8837091a 0x239c1f9871d0696 0x125431786250bea 0xc3c0e5858d0916)) (q (w 0x1c1c307871f0732 0x153c2a988650e36 0x114c39286b9038a 0x112c2278451089a) (w 0x10dc47b8721002a 0x5624487230e32 0x71622280630221 0x181a0e5c13913d9))) (q (q (w 0x13ba187c3cf145a 0x13a1f9c50506a6 0x9a41b680b10166 0x19e44208979086a) (w 0xfa425283390982 0x14d429c840d095a 0x19404b86d9007a 0x111406089ef01c2)) (q (w 0x1c1c39083cf0886 0x153c2a9854d0e36 0x1224391837b0e32 0x5438988650896) (w 0xd941af84e0807b 0xd961e789fa86bf 0x219401e840f0b5a 0x5438987230896)))) (q (q (q (w 0x10de2d2863c807b 0x1242286c323080d 0x183e2bc85ad9112 0xb0447f89870e11) (w 0x124431386670af2 0xf3c2c88a0d0e16 0x1242187c30f0ae6 0x18ba309c2f9112e)) (q (w 0x1c2c24882c111e2 0x8bc3848591141a 0xc3c29d85670a6a 0x154c383854f0e36) (w 0xc3e2a68721079e 0x18f638c89c5143d 0x1c7427c89d90a2d 0x189c48686670c7a))) (q (q (w 0x1c7c1cc848f0c52 0xf41bd8573061e 0x1c841e7854f0e36 0x1c4c43287230a9a) (w 0xd14203430f802a 0x18f63038323103a 0xc541a484bb13cd 0xdec4bc84430622)) (q (w 0x22dc19189ce8977 0x1894473863d0976 0x162438f8399091e 0x1c841e7830f0e4a) (w 0x154c2a6871b0e0e 0x1c8c38c88650a9e 0xf400a87130912 0x1c840488966807b))))))) (q (q (q (q (q (q (w 0x1a642a9854d0e0e 0xf4207890f0846 0x5639180150e26 0xf6264833b0989) (w 0x152a187c2bf141d 0xda44fc44bb84a2 0x422324c4a507b6 0x8cc15b464b9132)) (q (w 0x151c11485328cab 0x1c5e03282668e1b 0x21e2419c0c11155 0x10f2429c1f904fe) (w 0x1a42f54873853e 0x223e1918a2a8bd7 0x153c38d83230ffd 0x24741e684290e46))) (q (q (w 0x5438a87ff90ca 0x225e1178264802b 0xc6247bc98d0211 0x23fe237846b88d6) (w 0x13bc27a83751365 0xdfc424851a9267 0x35c0a281c49093 0x124c444857a838b)) (q (w 0x13ba444c45f058e 0xdbc3fc49878a0a 0x142418c47f987ce 0x26ce16082f8931b) (w 0xbea4dec0db0889 0xd4c4ce49c58582 0x2766116826c933b 0x2405e49df812e)))) (q (q (q (w 0xb94173850293df 0x140e48d857885cf 0x8c448dc3d50a71 0x239c44f8a2693e3) (w 0x20408449fb8c4a 0xdd41b58442941b 0x285e1ea89bc941f 0xaca511c45f0d72)) (q (w 0xe645004a27845e 0x27564ea8530945f 0x452518c3250985 0x1b6433c80311356) (w 0xc608c8127027a 0x1b62519c1d50379 0xf9441d4a37812a 0xc945154a3b87da))) (q (q (w 0x28fe03082b2947b 0x28de03e810d146d 0x227c21c83bf081a 0x124431786250b9a) (w 0x8441186990062 0x16bc1c6834906a2 0x543878719064a 0x543878a3d081e)) (q (w 0x261e1a889869483 0x20da039c07300d5 0xefc2064a438682 0xd2421c89ab148b) (w 0xc4c23f49ab8712 0x7cc0fc85a4948f 0x292e042810c9493 0x1c2a526c23702d5))))) (q (q (q (q (w 0x197c21c49d393a6 0xda44a8465f9302 0x26ec1c88668949f 0x15ec2b188731377) (w 0x227c48986670aea 0x21ce27c86250c4e 0x10b430e8651106d 0x1a6451e86691356)) (q (w 0x124424780310722 0x1c3c38c832510e6 0x2902328c71f002a 0x1c64252881d1486) (w 0x21ce00a870f064a 0x14ec2b189bb0cbd 0x227c48986670aea 0x197e27c86250c4e))) (q (q (w 0xc434c828b1399 0x1c1c117865f0922 0x194438485950aa6 0x1c9438f88730e3a) (w 0x1c3c38a891d0e46 0x25c4df4651802a 0xf3c384c9930cbf 0x247432888738e26)) (q (w 0x219400a870f0e46 0xc4c06d84868ca3 0x181c41d84490622 0x200a4d5c3cf06aa) (w 0x18f2328c7230ca2 0x25c330463d87a6 0x14d2330c6690872 0x151401888111336)))) (q (q (q (w 0x2644f386990db2 0x264c19f807d0122 0x19a6192871513fe 0x173444f866107a6) (w 0x1c3c48e862f0c4a 0x19862a98707002a 0x1c54330848b0921 0x1c8c31e871d10e6)) (q (w 0x54387891d0ca2 0x122e391880310ca 0x19461e980970811 0x19861ea80e30891) (w 0x1c6c38383250bed 0x108c34c854f0aa6 0x1c3c207890f0e37 0x1c8c38a848b002a))) (q (q (w 0x1c761a883888917 0x28c2439c3a71269 0x18ba487c9ff0a56 0xd6c2d748199032) (w 0x266e1e98992926b 0xc5421a8803011a 0x54387891d0622 0x287438949bb8e46)) (q (w 0x26ae4d58a35145a 0x24d41e78a371325 0xc941c680211356 0xc641e386069357) (w 0x26ac40146078e32 0x18bc31285cd113e 0x208c34c80310922 0x247438a87191376)))))) (q (q (q (q (q (w 0x1c8c00a870f0916 0x1c242534031881e 0x181c1e383e90a62 0xc41d383ad0632) (w 0x1c3c245891d0e32 0x2042018c723002a 0x13dc29143ad810a 0xc443246078af6)) (q (w 0x1c3c51e88028063 0x1c8c0188863002a 0x2572018c48b0b12 0x6c4273448b86d2) (w 0x114451187128e13 0xc422587150e4a 0xebc3f84725923a 0x19c02f8992875f))) (q (q (w 0x130c1a288368fe3 0x65e0cb818890c7 0x16ba4aec3710631 0xb9c2c3837106d6) (w 0x20dc4f3852f10d6 0x162438c8311062a 0xebc28d42e7864a 0x161c1e384f70632)) (q (w 0x1734486848d0cd2 0x125431786290bea 0x1c6417389350722 0x1c4c22986b90896) (w 0x1c8c2c687150062 0x1c3c48e863d0e3e 0xb9e3928589002a 0x243a1b8c4d9106d)))) (q (q (q (w 0xc4449a833f0682 0x1c64173854506e2 0x24742c4863d064a 0x26fc00a870f0e4a) (w 0x103c38d42e78e46 0x1c5400a870f05ce 0x1c8c40188650e46 0xc7c32f840c85cf)) (q (w 0x1fc42538501086a 0x20ec391834f1046 0xd941e78443088a 0x2474018844b0e32) (w 0x5438782e70e4a 0x18ac28e42e790ca 0x19e40a089ec86e3 0x4b44c886d8875f))) (q (q (w 0x1ae42c6870b1392 0xb9c392803108a6 0xebc00a870f0e2a 0x1c54389872505ce) (w 0x16340e289d2802b 0x1c9400a81cb0d72 0x1c54018844b05ce 0x1c941738715075e)) (q (w 0xc8418f87fc802b 0x71611982b28063 0x520e5c0930221 0x228c15240158ffe) (w 0xebe18f87ee85cf 0x1912246c21d04c9 0xdc424a44d98c1a 0x150429f84fc86e3))))) (q (q (q (q (w 0x18ae25288368b0f 0x15f42a581790a25 0x197e2a687408c7b 0x4fc36d80890d35) (w 0xb7c35d4669825a 0x19e622884530e86 0x125235cc83110d1 0x15e2387c2811032)) (q (w 0x8fc03647158896 0x63c0e4809d07ba 0xbe417d80ed01d6 0xafc31785f50b82) (w 0xefc50c88b880db 0x276207889f0876 0x7241b183dd0bad 0x72607680eb031e))) (q (q (w 0x17b42dd82f905f6 0x1bec39580c9013a 0x247a04ec3330e6a 0x4b435d86db0cd2) (w 0x232211fc1190272 0x50e0a183dd81a6 0x26e22ddc42b0815 0x14d439f45d788be)) (q (w 0x34c35d46698a76 0x46409b81110e33 0x1c9614087408e37 0xf4439f889d0e61) (w 0x102433d86bb07a6 0x4444ac81530292 0x1d0c2c98729012a 0x140a3ffc7410b16)))) (q (q (q (w 0x23c34d46698cd2 0x103c18d88ea9007 0xada40cc409081a 0x197c39f48318376) (w 0x1c6c40c83d310cb 0x224c017867b0736 0x1cbc38380950042 0x108c3a0471b90ce)) (q (w 0x219c3ff872e9147 0x1cf42c9872903fa 0x19ec38d87330b1e 0xe023ffc707005e) (w 0xc6c464c5ed11ce 0x1c9c2068135138a 0x34c06f80670d76 0x1cf40fe839d0ffe))) (q (q (w 0x162c2c787290e86 0x25438d87330b26 0x1c1c449802f0cf6 0x1c6e01088670e5e) (w 0x35e35d80d70e61 0x1d0445c84231005 0x129427a47ff8912 0x115c45d87329007)) (q (w 0x6b40f4489388a6 0x16ac383890f854a 0xafc0f780c1123b 0x1ca40a286bb0e4e) (w 0x1c6c02f811502a2 0x228c24849598cf6 0x224c06f89590c5e 0x1ccc08c80e10e62))))))))) (q (q (q (q (q (q (q (q (w 0x1aec0a5869b10de 0x1c6c02f8115028a 0x102439748a38cf6 0x224c187840f082e) (w 0x37c03387310e4e 0x1ca4437873301c2 0x1aec0a5869b02a2 0x1c6c02f8115028a)) (q (w 0x2472451c8a30cf6 0x1244187862f03de 0x1b4249430f857e 0x224c15f830f013a) (w 0x1aec0b387310e4e 0x1bec06980e101be 0xfc060871b0e6a 0x216c17884891146))) (q (q (w 0x114406b406d8e36 0x134427e409d88be 0x149c0b540d7899e 0xa9c07585790472) (w 0x37c3934167858e 0x1c1c0f481ad02ce 0x1cd40f781f503f6 0x18bc2d585c10e36)) (q (w 0x1cc421d86270cce 0x189444f80c101c2 0x164439e83a30926 0x16343a1809d1146) (w 0x35a0b3c06d0e52 0xf6c167873f0782 0x13342c387390af2 0x146c28e84f7099e)))) (q (q (q (w 0x1cec39a86fb0e56 0x59c28e84d11296 0x199c314890d0e82 0x10ec21e83490c4e) (w 0x227c06080e10e62 0x1cf41d184930c4a 0x1d0c04e88a30b22 0x1c6403687290b1a)) (q (w 0x2274140866880db 0x194033814f0d36 0x1aec44982cd10b6 0x1d0c3a0871b01a6) (w 0x163c39e81fd0b16 0x1ccc2c987291146 0x1b6070873100da 0x4dc39485930e65))) (q (q (w 0x1b406986bb026a 0x254434406d9146 0x1b638d806d022e 0x184a04ec5a71295) (w 0x271206bc4230502 0xc620b3c2c11102 0x205a0fac47508e6 0x1cdc0bf423986a2)) (q (w 0x65e0f18196854f 0x12941f483e10a61 0xb3e10181e883c7 0x63649e818d03d9) (w 0x7b2187c3e71299 0x7aa1e0c1eb125e 0x60c26243e1841e 0x13f603686da899b))))) (q (q (q (q (w 0x161e24888a10871 0xd5a2e0c2290561 0x18a627a84f106d6 0x1c1a334c8e906fd) (w 0x6844c147198416 0xa9a0d0c04f00a2 0x277238dc2e305c2 0x246a42dc3db094a)) (q (w 0x15bc2ba48818466 0x224e0c181e68adf 0x3f407f81db0039 0xa3c14882a6803b) (w 0x228e063810a913b 0x140a474c1370d6d 0xf9c222491b859a 0xce448ec9550632))) (q (q (w 0x702497c40d0812 0xa641c6493d82e6 0x2216442838c8533 0x14e2471c09511c5) (w 0x91c29c494d879e 0x27124acc3cf0a62 0x9aa04ec1fd013a 0xacc3a44983830e)) (q (w 0x6224c8c2b90582 0x62626184c9033a 0x13be27a8a3309dd 0x1a8a4d5c0950221) (w 0xc9426449b9812a 0x26fe19183189377 0x1f1a2ccc5990a31 0x272625a84b71462)))) (q (q (q (w 0xc9441a88851325 0x274e1a484e6910b 0x2472263c325098d 0x247620684090646) (w 0x10224eec40f0815 0x18c29a49e780d2 0x13c41b584f493db 0x28761ce851c86d7)) (q (w 0x19a61cc86690929 0x1d8c36f812b0cfd 0x28ce06f81109447 0x13c251ac45f0921) (w 0x21b45114a378a0e 0xdfa520c11900aa 0x231c0bf4a438732 0x1bac0bf4a518dd6))) (q (q (w 0x29560da817e94a7 0x21ea52bc76502fd 0xc9a52cc5330c46 0x1940e54a5b807a) (w 0x12942644a5d84da 0x298625284c494bf 0x14d2531c2490561 0x6640f34a6580ce)) (q (w 0x142c2784a67833e 0x298e1218a6294d3 0x29ae1cd83a30f11 0x29b622884530da9) (w 0xea537c14f0229 0x108c352403b830e 0x18dc1854a718f66 0xd2c1be46378b4a)))))) (q (q (q (q (q (w 0x29ce1a5837e86fb 0x250a53ac0d31355 0x37c4d54a7787a6 0x9b40f282b69357) (w 0x269430e4a79845a 0x26624d2c4390636 0xf2418c4a7b88a2 0x1b1422f87b494fb)) (q (w 0xdcc00f4a6d94da 0x18a2026c04d00a6 0x14ec2ff46298376 0xc4418984848bff) (w 0x2446536891094ff 0x1124536c0690565 0x29940e24a8181c6 0x2a0e27c86ee94cb))) (q (q (w 0x2a161d983b90631 0x124a1ddc3150775 0x7045334a878732 0x85c5294a8982e6) (w 0x2c05b42178426 0x2a361a5843c9517 0x1b62547c0dd0889 0xd1426e4a91836e)) (q (w 0x11443734a93834e 0xd1419c881c952b 0x13be0c184ee952f 0x2a6652981830db1) (w 0x294c26b84ef0989 0x13d442d81d50466 0x25820eac4a507b6 0x5cc0db84ef89ba)))) (q (q (q (w 0x2a6e19288c092c3 0x294a54ec2311189 0xf544fc4a919522 0x14e41e983270622) (w 0x2a6c25284eb153a 0x2a7e1ea8356953b 0x27ac123850b1531 0xf454f85310a72)) (q (w 0x13c454d86eb0626 0x2a662528a9d06d6 0x194030891d064d 0xc643118a9b0796) (w 0x1bac54e836b1532 0x2a741b58357094a 0x75254cca9b094a 0xf1c28085310a92))) (q (q (w 0x75625283150c46 0xf4c0ea898d13d5 0x2a641ed84a50dd6 0xc8c46041d59182) (w 0xc541ab41d583aa 0x141426a8318931b 0x18c13388c489ab 0x91c126854713d6)) (q (w 0x129437589d50a92 0x1294264819d1522 0x188a282c1d5103a 0x28dc26a8a530456) (w 0x2074264819d0dd6 0x129428284f103aa 0x27ac189862a946f 0x1a41158a530a16))))) (q (q (q (q (w 0x2074264819d0dd6 0x129428284f103aa 0x142c2a54a91946e 0x151c289450b94a6) (w 0x14cc311850b02f2 0x13c41b58a371522 0x2074264819d0a0a 0xe2a0eac4a503aa)) (q (w 0x992282c3b10066 0x151e135850b80c2 0xbae175817905d9 0x1a9a176c34109b9) (w 0x1f021a0c4150832 0x105e1a086b3082e 0x28de3c984230d45 0x2972548c4230d2d))) (q (q (w 0x28dc3d04a5d8126 0xd2c3f04417882e 0x2a6e25385389533 0x1bca54ec3430019) (w 0x15343768a9f83aa 0x6740f54aa18a9e 0xd6c3fd4aa38346 0x46c5064aa58622)) (q (w 0x129c0c1817e941b 0x5043744aa7896a 0x1cb2436c86d0cee 0xa9a554c73d0732) (w 0xc3a555c211042a 0xa2c44e430f8852 0x21b64368a22913b 0xb3a1a0c341146d)))) (q (q (q (w 0x12e426a42cf836e 0x27ae48189ea89ab 0x2902308c3090c21 0x8cc5324a23820e) (w 0x35e09f80d6946f 0x1b52520c44106b5 0x14ca36ac7c30242 0x20ba532c6230a96)) (q (w 0x225424841cd839a 0xa24142817e905f 0x2abe1a58632955b 0x189c558c667127d) (w 0x2ad606981ca9567 0x24c55bc23104d9 0x2aee552832a9573 0x137255ec1330d7d))) (q (q (w 0x1ba255fc4c5007a 0xc6c47c4ac18b26 0x1c5c0e544cb8996 0x6f427841cb8126) (w 0x10de21b84d29587 0x144a437c02f10dd 0x5fa562c4f106d6 0x296c2644ac78fa2)) (q (w 0x2364049871694b7 0xd2c21f47178126 0x2b2e1a584e69593 0x79a566c1bb1059) (w 0x2441334acf836e 0x2b4e1178a5895a3 0x2ab256ac47512ad 0x12d40bf4aad896a))))))) (q (q (q (q (q (q (w 0x2b66110817e95af 0x2b6e347839d0f15 0x2b763f3853d0fc5 0x2b7e36984570f65) (w 0x29b60718a6d126d 0x2a1a570c3cf0a61 0x14d43794ab39566 0xabe06c82ae95c7)) (q (w 0x1024206833912a1 0x2b9e02f82b695cb 0x13c2574c58f0dd1 0x992575cac503b2) (w 0x60436c4aed830e 0x15e236cc2d114a6 0x1b622ffc43b0bfe 0x294c144826505a6))) (q (q (w 0x1bd236cc2d305a2 0x8bc3798aef8a9a 0x81444946d98db2 0x1b6c2ae86ec95e3) (w 0x1b6636c88c495e7 0x2b5a57ac0991305 0x268257bca6314ce 0xfd44dc49e393c6)) (q (w 0x17ae2f585349373 0x207c57cc0c50d89 0xd2c3d24afb8216 0x33457c4afd8efe) (w 0x25ce1a5897295f3 0x1a8a57fc1ad03cd 0x1ada580c0850102 0x5fa581c0c9019a)))) (q (q (q (w 0x1f1c0bf4b058f6e 0x24be1e7892e960f 0xcee19d83450fdd 0xcfe19b833f0fdd) (w 0xfb4584c0610a69 0x2554497833b0632 0x29a219dc3cf088a 0x13b44b641b98372)) (q (w 0x38c33083d5056e 0x2c2e1f4887a94d3 0x2c36139812505f1 0x2c3e145808b04d5) (w 0x2c4611889ed04cd 0x19624f6c06113d9 0x8ec10f85430bbe 0xd0c023800c8477))) (q (q (w 0x177e4d888788687 0x27024d8c22f0a69 0x5e44ad49c180d2 0x2c4e173843c92b7) (w 0x1e4c3d084170e1d 0xe7c0e6470f8d46 0x4420e6c51d0a32 0x20b21cfc0d5147e)) (q (w 0x6ec2788ac503ba 0x19665248658958b 0x4e4372839f0d85 0xbf415c8119025a) (w 0x12f43fe439f85ee 0x117422c8600962b 0x142e2858982962f 0x29641324b19830e))))) (q (q (q (q (w 0x26a620f89a89637 0x1cba3cbc2250f2d 0x232c372472f956a 0x46409f812d0d46) (w 0x61c1188b1a9197 0x2c6e58a87990942 0x1cbe372872f0d85 0x15343cf8b1b0e21)) (q (w 0x2c6e2b987a110d2 0x14f629e85410c6d 0x150655f893d03cd 0x18de06c82270565) (w 0x61c55f81a30a81 0x142a2a0c869110e 0x221c0c38abf034e 0x2c543cc84a10a17))) (q (q (w 0x4e439747998b12 0x1c42397c119025a 0x2c6c3d188690f32 0x1a0c09586e48f33) (w 0x123a49ec033006a 0x142c3fe456f8ade 0x196a58ec5151637 0x21f428c81af0a7e)) (q (w 0x2434271835f0aee 0x17bc2f889130cce 0xb0443c85df0bda 0x2c74434435f89f2) (w 0x15ac2b385988a7f 0x14fe29f87108b33 0x1a0a32dc08b04d9 0x374361487d8066)))) (q (q (q (w 0x1e824c8c2cd1322 0x1ff258ec79f0a9a 0x1e6c58fcb1d094a 0x9bc4854b218a7e) (w 0xf5449b439f873e 0x15dc2b387a0926f 0x193c2fa866710f2 0x13e4160894b0cae)) (q (w 0x14742b484949647 0x17c42f9890d112a 0x15ac2b68370964b 0x154c3978b2505fa) (w 0x1e8c2c587930f42 0x16641af43719646 0x1e841afc2c109f2 0x1e6437e87950ee6))) (q (q (w 0x2c8e01983c08b33 0xe643bd8b27830e 0x21a438883a30d06 0x16643d1858b0f26) (w 0xdc626f874906e2 0x17d433389e105ed 0xbda2ccc6570c9e 0x158c2b585771136)) (q (w 0x215c15c85990a32 0x138c0d687a110d2 0x137c251879909f2 0x1c3c592839e8b33) (w 0x21a43c988cb0f42 0xe2c0d689d2873f 0x1c440c3803303da 0xe641d1877b0d06)))))) (q (q (q (q (q (w 0x1e4c434839f0722 0xdc42cc87a30b16 0x244c59084df094e 0xdc629f875f0f32) (w 0xb2c3c88a0b02e1 0x15dc4c883610592 0x1344267822f0aea 0xd7c28c87490ac6)) (q (w 0x1e543b984f91296 0x1e42164c7990dfa 0x112c1afc6c3142e 0x734248845b089a) (w 0x8f413f856b0ada 0x15c417d82fd0742 0x1e8c2c587930e5e 0x1e8443485530592))) (q (q (w 0x199459084df0946 0xdc42f686250c9a 0x1bf43ca87730a7e 0xbc08941cd8ebe) (w 0x114422f835e8593 0x14542a0435f8896 0xa7459084df0e22 0x196c4ad43618ffa)) (q (w 0x79c2a381c10462 0x128c2538869030e 0x1c440f7829d06c2 0xd8659084df039a) (w 0x1b0a1b8cb1b10d1 0xae416682b301b2 0xc9c189887a873f 0xa6c159886b0b02)))) (q (q (q (w 0x22c02f8033049a 0x2c644ec81eb13da 0x129c1198869030e 0xd843a483710946) (w 0x1c443418b2109be 0x1d7c0e681ef03fa 0x21f43bd41cd8a2a 0x19344a583990746)) (q (w 0x7ac0d684e31226 0xd8627c879903ce 0x8140ff879704c9 0x2c7c3cd83610602) (w 0x15340c3850b0f3e 0x1e4c28a88690ffa 0x1e842c687a30b26 0xd042414205839a))) (q (q (w 0x24f40198683161e 0xd063d085930f26 0xe6451784cb0701 0x225432683410ef6) (w 0x138c32289130c1a 0x6b4010879b09f2 0x142c0f381eb163e 0x14543cc8869030e)) (q (w 0x16343d185930f26 0x1ff410281ef039a 0x9bc24641cd8e22 0x8cc1cf4205830e) (w 0x16443af85890f46 0x19b42b6882e8683 0x184a1b0c5790a06 0xd861b085670aca))))) (q (q (q (q (w 0xd821b8c21d1105 0x1cbc2c487a306be 0x1d7c2c787930aa6 0x1e842a6879f0b22) (w 0x1d221afc1cd0f3a 0x1e7c1af82c10682 0x1e8c3af87a10a9a 0x7343ce85890b22)) (q (w 0xd060fe8a1c839b 0xd7e33388ed0bfd 0x165a1c0c02103d5 0xccc2fc439f8106) (w 0xd8c00883df000a 0x42424884930af2 0x199407680eb0216 0x178c2df85a9112a))) (q (q (w 0x31422f82a30bce 0x11443254011858e 0x95c15140eb819a 0x3341af40ed85f2) (w 0x2964133425788a2 0x334455825686c7 0xe861a589e484af 0x13ca1efc1b709e5)) (q (w 0xa820ecc1cf03b2 0x1f4408445b949a 0x132e00b8050891b 0x1462267c1a713ad) (w 0x92413244d18ad6 0x155c3f44265848a 0x11443d9453f8aa2 0xb6c15345418fda)))) (q (q (q (w 0x744177454785ae 0x522b2c2b3056e 0xfec4db456b83d6 0x23da1fdc9990922) (w 0xfee1fd83f707f2 0x1a322ccc4510af1 0x16fe53586810732 0x7a22fcc19f03d5)) (q (w 0x184e0da85ff8402 0x193e49887250d35 0x9de49882770d3d 0x195e103818103d5) (w 0x5fa32dc9030f99 0x1144342466d8f9a 0x2a5437b46858d26 0x1b3c16687e68dfb))) (q (q (w 0x1c462e688a28e1f 0x1b021fdc0cd07f5 0x1b4a392c77d0192 0x1462397c6bb0aa6) (w 0x84c2654519921a 0x132e06687268427 0x9aa3c9c01901f9 0x11441fd419b8336)) (q (w 0x1e5e2a6878a8f2b 0x21a3ccc28d13dd 0x17b4076479b8b62 0x3b62e285c30bca) (w 0x896143822515a1 0x3462ce85b901a1 0x167609c81410ce9 0x1f722dcc53f1639)))))))) (q (q (q (q (q (q (q (w 0x8a4159479f88a2 0xb6c16b8a528f47 0x1e1c27c8788905f 0x220e3fc80fc90fb) (w 0x1bb244dc079017d 0x1b02455c6f50a9e 0x76c07e48cb8272 0x66c05e48f785d2)) (q (w 0x24c609086be8337 0x5fa49ec4531309 0x156436d4991839e 0x155439c49b78de6) (w 0x1c4431049d38ab2 0x1cc2388c93d0242 0x19d24ebc7b30aa6 0x1bda4f7c1210256))) (q (q (w 0x207c37b46d58daa 0x154c3f64a0b8eb6 0x23a433b4a1d8e86 0x4844c748e993de) (w 0x1c9c2a9875893df 0x2a562a8878c94d7 0x2c3e09681270d3d 0x2c6e096813f0d2d)) (q (w 0x1cf458ec5530fc9 0x49c0908694963f 0x1a5c09986b69643 0x1f2c0bf41339642) (w 0x1a84211878c9643 0x1ecc0668758964b 0x1a7421187589653 0x1fb422f86d29657)))) (q (q (q (w 0x2c941cc880e88bf 0x203e24484910926 0x1e423bdca950ef5 0x1b0a3c8c7b30aa2) (w 0x1e72361c6d30aa2 0x21f42bd485f90be 0x28ec43d4a958f1e 0x282e50587b49477)) (q (w 0x1ed2592c4c10819 0x10d2596c75b019a 0x153c3ec4b2f862a 0x15543f447d98a9a) (w 0x2cce2a686909663 0x223c41b4b358d1e 0x12f419289c910c6 0x272618d8a44906f))) (q (q (w 0x29163ec8b310fb5 0x1f1a261c4b70985 0x15343f247c78a9e 0x1e5e3cb878c9663) (w 0x1f8c59bc5550fad 0xb540ae83049673 0x103419c843482bb 0xc944214b3b8812)) (q (w 0x27a619189e8967b 0x2e24b8c08b12e1 0x2cfe0488ad100b6 0x2d0616a81590609) (w 0x1e725a1c93f0f5d 0x322adc7d70ab6 0x1f7a05ec0bd0336 0xda4520419b8a9e))))) (q (q (q (q (w 0x26e604789b89483 0x18da19dc4b70675 0x8844f1463785ae 0x29a61198a6893c7) (w 0x14f221bc4af086d 0x8cc2f5416d82da 0x460908010895f 0x5b229ec4a50a61)) (q (w 0xb042ef416d8966 0x175e09c85d68bbf 0x1a421ddc3130775 0x1bca2f5c6830aa2) (w 0x1efa341c6e50aae 0x1b3a372c7c10a9a 0x263a5a2c6f10236 0x60446a4b478236))) (q (q (w 0x2d260c38abe91ab 0x1d263a484150e99 0x14da5a2cb450d5d 0x8c420684c11616) (w 0x2641e98a5d0ca2 0x143628683188a6f 0x280a0e5c5370395 0x17342464537881e)) (q (w 0x2d2e30a89ea9407 0x2a323a4c7490eb1 0x3242298a871142 0x2d3e0648a8c969b) (w 0x28fa5a8c22d1399 0x8c45224a3f80be 0x2d4c4e687fc96a7 0x273611889cc96a7)))) (q (q (q (w 0x2d4e00a8b1916a5 0x25c29a83e91675 0x2d561e986510462 0xa2c2c987fd148a) (w 0x25c4694b5796a6 0x2d662a881cc91a7 0x128c145859316aa 0x61c0f38aad036e)) (q (w 0x545ab8b490602 0x2d6e2c88b530512 0x230403e81270219 0x8c45aa8a5d04da) (w 0x13e427186470b9a 0x1fb43f286b30fbe 0x6b40db84a316b6 0x79c2508aad0042))) (q (q (w 0x2d5c0c38b4903d6 0x542c985910b1a 0xa2414583030602 0x2d54430430396a6) (w 0x2d240f381b70946 0xc0c5828b57030e 0xa14180828b0512 0x16442c9801516a6)) (q (w 0x2c3c58d86de8513 0x4f609e867e8517 0x249a180c9e314c9 0x267a0c5c22f0316) (w 0x16b42cc4303805e 0x1a413644e388a2 0x122414485948b5b 0x4f609e869e933f)))))) (q (q (q (q (q (w 0x2ab603781570169 0x103c20a84090399 0x24c649886de9693 0x2cea5a9c453150d) (w 0xf0c04383d70136 0x168c00086170b66 0x1734408881f000a 0x12444cc862f077e)) (q (w 0x14d21ebc0cd0912 0x2bc0354b57878e 0xf4c32889cd16aa 0x1ff404b87d90462) (w 0x55c07d4b558912 0x6ec11682b696b7 0x14b426f84a696bb 0x1ff44a187d90a72))) (q (q (w 0x267c032805f00ce 0x4b435b47d996aa 0x1b8a498c9310272 0x11124cfc75d025a) (w 0x4b43764b5f88e2 0x2d8e2a78b618ece 0x2d25b2c2df1231 0x24c2496c0b9125a)) (q (w 0x16ac4874b6781b2 0x2da6005804e921f 0x1c8a5b5c2bf01ad 0x2bc14d4b6d8fb2) (w 0x9b403581810496 0x8c41e989cd0ca2 0x2db43fe8a45012e 0x14b42ca424b8512)))) (q (q (q (w 0x291429c84a709be 0xa2424487fd1286 0x92c033805f00ca 0x2db60f480148497) (w 0xc025b7c54f0f55 0xadc0dd84a70b12 0x92c5228015045e 0x2dc616083608603)) (q (w 0x1d9c3ee8b7388a2 0xa242c487510a9e 0x18ba180c3010496 0xf5e24883d71406) (w 0x79a501c5890495 0x2dba5bac2090302 0xf3c3fe43018602 0x2dde1808a45088a))) (q (q (w 0xacc1ea84ab1361 0x2dc43ee4b79845e 0x1d445bdc54f0ece 0x2ddc2258b7916fb) (w 0x16241808a450512 0x1e7c3d543018496 0x14e23cfc54f16fa 0x129c5bbc06500ce)) (q (w 0xd5a5bcca450602 0x7a429184f3070a 0x136c1018507036e 0x604189831515ae) (w 0x9b429a824d10f6 0x17c0338b7704ce 0xc0400a858900ca 0xe165228b790496))))) (q (q (q (q (w 0x99c51d89430ff9 0x19402f80670a6a 0x29145bc83850b12 0x19ca180c24b0602) (w 0x11f21c2c141027e 0x4dc33f44db8c2a 0xbc09bc59d0d7e 0x46402f80d3022a)) (q (w 0xc041448b5516c6 0x4b43b24301802a 0xb0412b459d8dd6 0x25c4974a3b8bca) (w 0xbe441482a296ab 0x21aa414c5f30bce 0x67c52a486b845e 0x2d5a5bcc1eb03da))) (q (q (w 0xf1c4a045458a8a 0x21ea5abc3a51152 0xf4c29c4b7d884a 0x29f44a04b7f8462) (w 0x130c4314941928a 0x21d401d826c8987 0xee04c80671382 0x255a431c3c713fd)) (q (w 0x1f44c94875869e 0x10a43e883189383 0x16bc1aa84a294fb 0xda449a4b81906e) (w 0x122c4994b838b5e 0x272499c61513d6 0x19ec393809d873a 0x1cf43a1872d0e76)))) (q (q (q (w 0x2e1e09a8672970b 0xf2e18a83cb12f1 0x2e26098813b0ce9 0x1a5251cc0951471) (w 0xb3449f4b87970e 0x2e364df87ee9717 0x1d6a5c7c53b0a05 0x1af43a987551716)) (q (w 0x2e4e1ad838e9723 0xbda5cac7cb0631 0x7bc5b645a78b4e 0x2e1e5c48b86972f) (w 0x1ed25c4c2770e51 0x2e663f0878f151a 0x2aba5a1cb430f59 0x1bbc35b86f109f2))) (q (q (w 0x19d2557c6e70dc6 0x10ea33ac129023e 0x153c3c24b9b819a 0x186c5cd47858f1a) (w 0xa042ef4b9d9022 0x1e343ae86a103fa 0x177e43e87890d02 0x102a340c2c101ad)) (q (w 0x1a5a43ec0990652 0x1ba436f86f50d02 0x267e4cf877e8d03 0x20a25cfc12d0ec1) (w 0x1b9a5d0c07d0c3e 0x18645464b9f973e 0x199449f8b1e8c33 0x46c36f4ba3913e))))))) (q (q (q (q (q (q (w 0x1a5208dc6bf0d3e 0xb045a14ba5824a 0x20f43ef4ba78ec2 0xd2c14f8a8c907b) (w 0x121214fc913113e 0x192425283750c2a 0x2c3404088069753 0xc44189847c9757)) (q (w 0x1a9c09d8686975b 0xd843c64385870a 0x186c5464baf8efe 0x2ece5cf87a49763) (w 0x1924252837509b5 0xe6c44c867089b7 0x1ba45b986f49133 0x25cc5d08a8c96e7))) (q (q (w 0x2e8606687bb11be 0x96430f88290e81 0x25cc54689b300fa 0xd8451d87df0bde) (w 0x2dcc0668baf1742 0x84c5294b738582 0xdbc30583830042 0xc6c21c847d0c3a)) (q (w 0x102c3cc83bf07c6 0x231404882250812 0x120437786810696 0x2dcc4cf886d0232) (w 0x194446f42138896 0x112c5b98213025a 0x84c32888dc8427 0x3341738b9a8427)))) (q (q (q (w 0x1dba173c2c11156 0x6b4173868190b2 0x11f41ba836909e6 0x136c4e383bf07c6) (w 0x28e45d6844b0426 0x2dc43d942138b1e 0x84c3d28761173e 0x84e51c858f0896)) (q (w 0x84a173c4a11695 0x23943cf42138b22 0x5410787ed143a 0x18842e68a0b0042) (w 0x2264349829d1732 0x1ed40668771025a 0x112c3e1878f0dee 0x1f742a787ec89e7))) (q (q (w 0x28e42c784f309b6 0x2a52109c5910426 0x177a279c75d0582 0x1cb40e5814f02a6) (w 0x53e371878d0aa6 0x154c3ef809d0d21 0xa7446e8b1f170a 0x177e24c81ca813b)) (q (w 0x2e8c546409d813a 0x32409a868b0f33 0x240c28648598582 0xefc4b4883c8a1b) (w 0x1cbc23984750a1a 0x237458f82c110b2 0x53c04e81190396 0x26fa04ec44b0426))))) (q (q (q (q (w 0x240c203847308ea 0x25a431983bf0e5e 0xb0441e834b09f2 0x216622588dd163e) (w 0x216404e81530395 0x276109844b029e 0xb044b483bf0a19 0x1b7c377847308ea)) (q (w 0x53c04e8aaf0de2 0x152a04ec2130896 0x14d40b583ed046a 0x2e6c0d7821d077e) (w 0x227c42982a50546 0x19bc33285f50b56 0x1e3427982c10aa6 0x1e043c487870eba))) (q (q (w 0x53e06685250896 0x2740a7865110b1 0xf4c4f5409d8426 0x54e253814f8c2a) (w 0x61c134409d813a 0x87400a826f00fa 0xa8c08f897b131e 0x72e1608af90d8a)) (q (w 0x1a9409282811365 0x7d4191840b0122 0x1eac2ef86e70396 0x17342d589d70a9e) (w 0x2e9c3d9866f0bea 0x112c04e87a90ec2 0xc6c1be409d8426 0xefc332840711ce)))) (q (q (q (w 0x20f41cc8969127e 0xe820e5c8df163e 0x8d6462883d1746 0x276109809d0b29) (w 0xa2445743a18b26 0x15bc382843689e7 0x145c4a583350326 0x18943268665091e)) (q (w 0xe6425e84f9053e 0x2c7c41e82c3058a 0xa240e588df1002 0x84c22583a109e6) (w 0xa244eb4193813a 0x25f204ec09d0326 0x271a0c9c3bf0692 0x27453f8ba907a6))) (q (q (w 0x216c27b81928397 0x64e22586490a1a 0x11d40c986511001 0x2740c9c1cb08e6) (w 0x98453242c38426 0x144c01e840b02f2 0x7d432484a50646 0xb043b288dd0ece)) (q (w 0x153c0e584750586 0x64a0e5c213013a 0x84c0e5876f0582 0x28e45b04193813a) (w 0xa742a787b90f3e 0x4b43138a868397 0x200443e86f51476 0x1f043c687e50ede)))))) (q (q (q (q (q (w 0x64c5d684db0396 0x64e04e82130896 0x72e0be84b514c9 0x2002130c5930325) (w 0x984161c4db0512 0x520c9c09d0326 0x24cc01e8261830e 0x21c44eb854f0f56)) (q (w 0x2740c987b30f52 0x229c546409d8426 0x179412b4193927e 0x95e54186f08427) (w 0xb163eb855d0e79 0x27604e86511439 0xe8609689d113c9 0x27227bc11f1749))) (q (q (w 0x267c1b04517892e 0x1d74160877f0286 0x2e8437445df8f1a 0x237a30ac2c106c2) (w 0x83c57f4767847e 0xd2c00a8b13030e 0x1e0637487bb019a 0x15405989830029)) (q (w 0x8943c0812d042e 0x46443687670122 0x154c2ca82c10c2a 0x83c0598a22842f) (w 0x189400a84911306 0x2794256889f0cfe 0x1ca41a580cd0122 0x85c3b187690dbe)))) (q (q (q (w 0x85e2ca840f0aa6 0x1bd451d812d1359 0x85c256c76f0f82 0x112c2ef840f0286) (w 0x11f41bb836f0902 0x2eb41f3843509b6 0xd8210bc09d0a2e 0x1e941608143173e)) (q (w 0x10d410b87b30ec2 0xf9c5d684810896 0x1eca10bc517013a 0x50c21a437796de) (w 0x2d8c5bd447d87ce 0x112c23e84ad1072 0x2eb42408377081e 0x85e10b8517013a))) (q (q (w 0x237a23eca110ddd 0x23c48f44ad8512 0x13cc10b45df82b2 0x18562c8821689e7) (w 0x13e41cc829f13b5 0x185458f883d046a 0x10d42ef828909e6 0x85c2568bad07ce)) (q (w 0x27420785170902 0x85c14489d70896 0x1df41cc87ae846b 0x145c1618234853f) (w 0xd2c4c04217842e 0xb0e2a787dc846b 0x13ce096899713c9 0xd2c27981430ded))))) (q (q (q (w 0x1f0c3b8878f0fc2 0x136c16141438f6a 0x112c21a87ed0286 0xf9c5d68481081e) (w 0x27628b8217013a 0x27410b82891439 0x1df45ce86e2813b 0x66e0cd87d48287)) (q (w 0x20f210bc58b0139 0x227c4eb872f169e 0x237409c872e89e7 0x162404e451791be) (w 0x20f45a688de8bbf 0x1daa30acb1f0e5e 0x1d9e3b486bf169a 0x237c1a589fb150d))) (q (q (w 0x1aca3b4cb1f107a 0x194445747818aa6 0x1ba415f8ba08f0f 0x1ab23cfc7630d8e) (w 0x2a3436687df16d6 0x1b364078625113e 0x1f9415f856d05f1 0x17d43128a870d9e)) (w 0x10ec4cc8621113e 0x1b340488409077e 0x2c0c30a879f0ece 0xc2b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(7,515043509127709532471063355532),(8,2535548817783202240660741470543901),(10,174),(14,66498447071048940483936400),(24,13893181639),(29,571993588077155201457291780240),(30,127008761258150),(38,53199082463666751791022216),(54,12215115830),(57,7859258829188887683222),(78,76171292748756839694975035),(94,534850550051491076043279876240),(104,163425615864568328805763072006),(107,4464548965583463874585),(117,309514329630138465305336471574),(118,86742825904327642453377050),(141,7084261378817700397089),(153,711654513232846881),(155,864776900026572833),(158,7084234350619175419937),(161,4422075372648214174119228535472150),(163,869282149794267286),(167,1135040711928553687),(169,9298253516517362344151),(174,7121285486749087408273),(179,37781330205425513064038426),(181,34458075451054643992690728),(182,37783396502000237560561704),(184,14905419600110310195234),(196,1040455772025569454),(197,8966153550553756844182),(198,1035927981598785678),(201,309519165923766794971609792538),(203,100067437764751),(205,15705358442),(208,62871485144761566481203340),(217,1342130966025822218),(220,1139539913509134509),(226,133603280773274),(228,212523165492200682788326650029407069528578917757329434),(229,138554774429874),(230,1753174),(234,1094503917570736158),(236,129206173704365),(241,1094503917571219669),(250,1026944424931295389),(258,1040432130981044275),(265,1032515439619671655611281924127),(267,73450545571837270508027963),(269,8855301946026721869968),(271,1378164161762459699),(274,1094492919233421465),(282,109412398870107956041179215),(284,1058459725644292241),(285,4427745561524495106099),(287,819708462857895969),(293,131956831871073),(299,8855491084563197567006),(304,15503646887),(306,103916131229862),(315,105563317280823),(324,1581239),(325,864778000075071521),(330,105565532897432),(332,8634058125027915120782),(335,8855419053355559501905),(339,819754099772031030),(343,846779546229620893),(353,138553901154425),(354,131956831862896),(356,788217906391629969),(359,1085496714558021774),(371,1135040711592919139),(373,1135012671898730652),(374,131957033410728),(384,126456119107681),(385,788217356233130129),(389,194621209362531),(391,8412728729038447386839),(398,12027736550504451858438),(413,1094502817254269082),(415,1094495120404390089),(416,13577312602188029632529),(417,114910240563337),(431,1032515441575152628765896966170),(432,37783396411922745173442592),(433,9298253512116161364118),(434,1094495670428696791),(437,129207784546474),(440,443220316574990212290379595807),(443,15436824666),(446,12322906976431257542726),(448,96768768655375),(450,1008889889078911009),(463,117570471175457090184601610),(464,240188176272882659873069162527),(470,86441553801713007995387935),(471,8966104026902922125513),(477,1008923428546789520),(478,72543814295617704243101838),(480,1053944579131490446),(481,1522279351986061395),(485,8966171583096624423118),(486,133605763907758),(491,160892514518263157080669472403054007745395630876647434),(493,1094504467595583690),(494,87971601817753),(495,1062978718233125037),(496,1085463728604979342),(505,1085496717980950733),(509,29319845736439718850330655),(523,123159664853081),(536,1026944424662892697),(539,297137347494716228791800496162),(557,52174511276858908223245567086349860904),(559,1134992876058189917),(562,1139534415481421978),(565,8412710713539419504797),(574,856725235175516114528133308446),(576,1135030266232520860),(577,12987016787981636993041),(581,1026942225236975816),(582,10552217703737335218207),(593,16242262243),(595,15705358563),(596,16242229475),(597,16443482301),(598,15033966688),(599,1099011915446182062),(605,138554908508349),(609,1080990919330308294),(611,1044962121573064870),(613,6863008500583537827867),(614,1044962122311000233),(615,1040455771153162409),(616,13577348635934797013040),(617,13282196222757367775272),(618,8892398125847945208020),(620,2974031),(621,623995230714383416589069009102),(622,131957033337000),(625,37783211944481459865616416),(631,72544072590563283458965672),(633,1022609202653771719911024484411),(635,702645109115854879),(638,12214255646),(639,1878069771875745852),(640,1139544311555875029),(641,37783211921949166198521888),(642,1013423729169260689),(645,1080990919330029743),(646,73450766910246507417059532),(647,1135039063399415980),(648,1135037413930401964),(649,1135039063399170220),(651,1008911881862348833),(652,1914091971288039472),(662,9335146991469098057834),(667,118207567044691),(670,1099011915513651410),(671,1982551),(672,1135026960918650973),(673,13724918087124272185396),(674,1139544310817661106),(675,6973711533059362496566),(677,138554908508340),(685,131956832125040),(688,15053083658781287170102),(690,76169411027718040785748122),(693,11812520078),(695,7708187196958688130282974519984208),(696,1020099166546597742856454406176),(706,11806208973589243494429),(707,29319845736440270149992480),(715,1751936541212622854),(716,14020088509750865256508),(717,1769950939722104838),(718,1031429878388105249),(719,14315123789751604543522),(720,1823994135250550790),(721,1842008533760032774),(722,15089887040847405711394),(723,1661864000654606384),(724,3514655),(725,3547451),(726,116010759012502),(727,1040449725382910154),(730,3449113),(731,3547417),(732,1982678),(733,1013428126947156118),(734,3416349),(735,1080977169931051089),(736,1094478076094881962),(737,3383583),(741,36269877760486248263516184),(742,3547423),(743,14499591230488700059682),(744,3187043),(745,990912328437964954),(746,3219811),(747,4612122915974116999197),(749,3186995),(751,73451135867647629213679675),(753,3383611),(754,3416379),(756,1053945129088696474),(757,14362476560),(762,3547457),(763,972895730301067417),(764,833262149673730190),(765,3318099),(766,14942313105852063088706),(767,788225053955334286),(768,15052993570294320398402),(771,940907276197746886020248076348),(773,3481935),(774,3514703),(775,37783211944482009621430304),(776,34458075595187426402336840),(777,842269349196734606),(778,179610698154644816971678042333987874948404483941949472),(780,11843291631065303212058),(781,2842911),(783,3514715),(785,133605831123122),(788,8670987648019868377263),(789,73451099037217024275710150),(790,24181431311140196295327758),(792,23879015370781403396653070),(793,4612172457219889520669),(795,12550840477),(798,1103513866007642316),(799,2974017),(800,3416427),(801,32342381650910976496230442),(804,73450951463264434129682638),(805,29319845686869884500394006),(807,100065759207481),(808,133605160050871),(809,134702725243050),(810,133603213525146),(811,824254950418817166),(812,112736502093620529255030818),(813,15369650290),(814,104576695564619044209549341),(815,12214755382),(816,133605361270971),(817,34155069322960886986653713),(819,3416445),(820,34155733468823776722681870),(822,1089970077414260850),(824,10551893412126692425745),(826,702640711069343775),(828,57128644878783260614418486),(832,15436611648),(833,133055269552158),(834,9298140877039728304144),(853,126454038732824),(860,13893165238),(865,14362574876),(874,9298167906338033598497),(876,869298644481982494),(882,16242180192),(892,1040450275608436886),(894,9298140884736309698590),(900,13355924648406880313355),(902,1139544311555645621),(903,9298239962829606625341),(904,32342344752912628957028366),(906,1711489362825216060),(907,932346290217803935),(908,869294795520090166),(909,7121294492848293650486),(910,1058460275534569670),(914,8043708243427744768027),(919,12215091228),(932,1008923976758140986),(936,15436562490),(948,39881586512057158205022626006384107552),(957,14362984526),(960,10200997912),(962,15436726350),(963,1094493471136923726),(968,14631485530),(969,66498483964537087903039633),(970,37782510941182860168790047),(971,16242032718),(972,4868228952833580660737537942716442),(973,14462634693044667080710),(977,1094478076094881946),(995,15436914809),(1001,1135006073687965820),(1004,1080990366688026721),(1015,1094495120471548102),(1016,127008023109787),(1017,12322934001327489499206),(1018,100954161383896490955063366),(1019,16108011632),(1020,125359158403281),(1021,113813011112078),(1022,1884374),(1023,6715330998190666883126),(1024,1884342),(1025,1094503917571096746),(1026,2629919),(1027,1445673074652561430),(1028,118761685926041),(1029,133603012305055),(1030,1292568831210160160),(1031,106394327491067840591265824),(1032,10551947470165694996502),(1033,708167595791306944670606041110),(1034,15436873824),(1035,932357836364963985),(1036,532377691032703401500782886926),(1037,1292568830941724704),(1038,1094503917638443206),(1039,10551947470165694996494),(1040,133605092802710),(1041,1026940026482163865),(1042,1026937277300465809),(1043,133605831098519),(1044,1059731987518848873676346228762),(1045,2892063),(1046,12617998506),(1047,6973711525362110013470),(1048,1058448728716075162),(1049,1414228699687387195),(1050,1040449725315760270),(1051,1080990919330291919),(1052,126458870571104),(1053,1058466873409683663),(1054,15704965226),(1055,1094495670428688586),(1056,1026940026280878283),(1057,8412692695292820635790),(1058,118211594469555),(1059,133603012305049),(1060,34156139261164601313984526),(1061,8966158066798841749654),(1062,12885614656),(1063,1035945575932575886),(1064,1058448728514674830),(1066,86441775180659589822799886),(1067,1094478076094898346),(1069,76171292834334579537576138),(1070,1058439931279917086),(1071,16107880560),(1072,15034138720),(1073,8966158070098450620623),(1074,16241836086),(1075,1491031),(1076,1753270),(1077,8966158060200966676649),(1078,1008911880251637793),(1079,1013406134097330321),(1081,1085492868750647503),(1082,68917073739274662092333259),(1083,1094498968695120022),(1084,11806479192865622130736),(1085,138554908508345),(1087,8412710711340798976150),(1088,133605831172283),(1089,564566249851307184059699069068),(1090,8523422700980246069390),(1091,1044962122311065775),(1092,37782916796570231252451357),(1093,1139513522008596634),(1094,968361891486441614),(1095,127008090284233),(1096,932341340871843994),(1097,1040428282691272873),(1098,3514721),(1099,1094477526137757862),(1100,29319845682366284873023505),(1101,65289853400915678606860424),(1102,869296444452053046),(1103,3383643),(1104,2892123),(1105,10551947455322220896270),(1106,1292566082363932698),(1108,1026944424327389391),(1109,15436333086),(1110,16913186940),(1111,13825917006),(1112,117659959279646),(1113,138550679928919),(1114,1040432131183337622),(1115,1139536064883155144),(1116,1008923976489705526),(1117,123707272953910),(1118,14315123807345938333762),(1119,14362820666),(1120,14362591262),(1121,123709622239385),(1122,12215107614),(1123,103366643802285),(1124,1445699466153213966),(1125,7600761173241754034209),(1126,133606032556210),(1127,16309330098),(1128,29319845722916825407553568),(1129,120411020517559),(1130,8670811988390934077609),(1131,1062978718233223343),(1132,932341340804694166),(1133,16241918016),(1134,12886392896),(1135,15033876576),(1136,1094504467595583658),(1137,120410952958111),(1139,3383631),(1140,711654512695975969),(1141,29319698112943135964528654),(1142,3416411),(1143,1094503917571162290),(1144,1950094376806318112),(1145,24181431293125797785845777),(1146,1085494517078286505),(1147,41875144472763757057525538908229812372),(1148,1044962120432017583),(1149,1040432130981970062),(1150,8929061886975671803965),(1151,1026942225773822109),(1152,19647110820264355939139598),(1153,16309330130),(1154,118761685950614),(1155,14430150809),(1156,102816686727318),(1157,102816686727321),(1158,3481969),(1159,130872714015405558066536474),(1160,1135030266030686301),(1161,3383659),(1162,105565532897453),(1163,1053962723422486682),(1164,103366643867802),(1165,37783211921949165929889821),(1166,69823878784448976383066262),(1168,102816753819802),(1169,1445688469694595098),(1170,19647258443769736931311642),(1171,1094477526070509718),(1172,247607957051759260403119505414),(1173,1134993975368638494),(1174,55616786528941771532173456),(1175,8966144560948835467414),(1176,864778000343506977),(1178,70730683825120790760251596),(1179,133605428519099),(1180,3481963),(1181,103915594293390),(1182,104576031436796394391986205),(1183,14020088508102268911676),(1184,8412728725739107090582),(1185,1035946125889749142),(1186,1013428127551529110),(1187,1103487474238554264),(1188,1094495120404332698),(1190,1094498968963571890),(1191,1058469622188753101),(1192,1026942225639637192),(1193,118211594494102),(1194,120410617782426),(1195,1026944424662982860),(1196,1094498968963571893),(1197,105565532823704),(1198,1067478470241165512),(1199,1026944424931451080),(1200,594282251772298576948570202283),(1201,1094477526070542490),(1202,13577348635934797078569),(1203,1094495120471548054),(1204,309519165923766794971811274812),(1205,123707608785049),(1206,1094498968359362743),(1207,133056142303399),(1208,101167352160409),(1209,264946977058585753522872246294),(1210,309504657042854804172140847118),(1211,127007620407462),(1212,8634067138824709456076),(1213,11806479192865420607517),(1215,34155733486843123370377230),(1216,13356005721448725102666),(1217,1040432681274695830),(1218,104576031414278396255133725),(1219,1085496717980852429),(1220,29319698112917294823981078),(1221,29319698112917294823981070),(1222,119861063303371),(1223,10551803340134145040406),(1224,1026919682966642856),(1225,1040449725517127830),(1226,12765709902292852490266),(1228,29319845736440270149648410),(1229,1094501717474140310),(1230,1139539913509396685),(1231,8265069192108837552161),(1232,1099011914909311159),(1233,29319698112943136233275424),(1234,60147454136610015368790030),(1235,1085494518957400233),(1236,12987052816778052313120),(1237,118210050654367),(1239,869297544366366874),(1240,1099011913835569335),(1241,11806479192865622130720),(1242,87421510402081),(1243,133053122068510),(1244,118208171532312),(1245,1040455773166624934),(1246,120960977617053),(1248,1040449725517127703),(1249,1094498968695120082),(1250,11806479192865622065184),(1251,8486475169637500305608),(1252,118207566995527),(1253,8486466158589753508040),(1254,133605092688055),(1255,118211594469559),(1257,15436529779),(1258,16376553698),(1259,14631223386),(1260,102816619479190),(1262,118210788769881),(1263,118210050842790),(1264,14020088512500382269497),(1265,8966135536155247419546),(1267,118761685672086),(1268,1040450275608436759),(1269,1135040711928479954),(1270,16376553623),(1271,10551974491763392094230),(1272,133605831172279),(1273,29319845686895725909377038),(1274,240188175867049786649616834577),(1275,69521536631065378811396296),(1276,8707921672962785788108),(1278,1013428124329910414),(1279,1040450275608510671),(1280,13577366650333239771216),(1281,139103657451617),(1282,34155991687204313848217632),(1283,990895282853224588),(1284,118211594076231),(1286,10551785325185745502233),(1287,130306826453197),(1289,12766097217358431739983),(1290,827042477460455760500823244872),(1291,133605428519069),(1292,972895731106177177),(1293,1139536064882999453),(1294,16912924796),(1295,76171292811814382176207058),(1296,11806353092076122865689),(1298,118761684885575),(1299,1094478076094898330),(1300,118761685827735),(1301,14497276102),(1302,8966203116541158547657),(1303,111225787599529900205940815),(1304,1044962122311327951),(1305,102815075917974),(1306,12987070831177165439005),(1307,134156727582907),(1308,133605160050847),(1310,127008090284239),(1311,12617998487),(1312,128657693171867),(1313,12322934001327489499150),(1314,1982694),(1315,8265136760399987286172),(1316,123616834470152191827386402),(1317,10551929453568162258958),(1318,34458075464566542386429992),(1319,1026942225639629000),(1320,56826413414915290053197854),(1321,810742502202261534),(1322,8412557569709665771688),(1323,864790096045736000),(1324,1135040711928258738),(1325,1040455773099507878),(1326,100616455323807),(1327,1094503917571063974),(1328,1094503917638443174),(1329,102816753819818),(1330,1135040711928217778),(1331,101716571013289),(1332,1094503916765667511),(1333,12483739706),(1334,120960977436859),(1335,1013397337601654926),(1336,981868288160776281),(1337,12322906976431257542670),(1338,118208238706845),(1339,1094501167718318230),(1340,6899906538516784529551),(1341,37782510941183411468107802),(1342,8302012232500166361208),(1343,1135028616763613340),(1344,120410080772283),(1346,1026944424327389329),(1347,12987016787981905813536),(1348,1053944579802652841),(1349,65289410570967669760229521),(1350,12765628834750780792858),(1351,990912328639144093),(1352,5829855740962542395422),(1353,131957033476281),(1355,1094503917571219657),(1356,9298212923638247186507),(1357,1094503367748239538),(1358,114910240571529),(1359,1058472916629209118),(1360,129203220455454),(1361,128104850071694),(1362,1053962173465305230),(1363,8634098642579275219111),(1364,8855364996965891448886),(1365,7121262966551994310710),(1366,6789108968389319205000),(1368,15385147569556775731260),(1369,309519165923789313519502458912),(1370,100616052662429),(1371,133602945056918),(1372,133602945056927),(1373,70730646931632093518160014),(1374,7084252339176946802713),(1375,1080990919329906854),(1376,106113476067358),(1377,8707921672960638042284),(1378,9298240006267967332527),(1379,98967590600824),(1380,12765628834200420999194),(1381,13355924648408021327914),(1382,129205234262191),(1383,1058442681200779430),(1384,968375087236792473),(1385,9298253512116429856951),(1386,8412728729038313152669),(1387,124806650757288),(1388,8412557571359201657000),(1389,8929151952371149840465),(1390,9298249016208954138736),(1391,981870489063325789),(1392,1099011914909573335),(1393,9002956961759147999262),(1394,8412710711340798935190),(1395,102816283967639),(1396,132501755133982),(1397,9298240006267967250602),(1398,1040432681274720431),(1399,10604142622),(1400,1040437628540108969),(1401,126456052301854),(1402,8523364137141049614495),(1403,8375664084311025746090),(1404,981870484633411611),(1405,86446239585456102966550542),(1406,8265123242997524987979),(1408,963853886832238615),(1409,711654509138894875),(1410,1008905284121591904),(1411,1035926881885814886),(1412,134156727763095),(1413,138554908549305),(1414,11806208974138932191257),(1415,864774697848676383),(1416,134156727550135),(1417,27808651491857247890653210),(1418,1753191),(1419,123315045737123898500644930),(1420,127005942538415),(1421,711652310518341665),(1422,16107044919),(1423,16107618416),(1424,1080962878159519856),(1425,8634008573885262643345),(1426,8523418197380820164758),(1427,70730683775565250262589585),(1428,981886981401468955),(1429,837753100084912186),(1430,9298140900131283918875),(1431,1008925627301560472),(1432,16107069552),(1433,9664618512),(1434,16241524752),(1435,131956831314032),(1436,133057014972528),(1437,8265109735504090431638),(1438,69823878775441777262977166),(1439,7969961814929762943129),(1440,7121285486749087408281),(1441,940906974040123966614305194044),(1442,8855148809893817745441),(1443,10551803339584254976022),(1444,945838393240854617),(1446,279806791223248854758038175773),(1448,118210050850999),(1449,106389641527147222668673053),(1450,8966144560948835704986),(1451,73450656270314461604733078),(1452,1753209),(1453,56825306493165181198278796),(1454,1058448729051619482),(1455,1139531116342124698),(1456,8486367051903113371681),(1458,1139513522344140954),(1459,7084391984306607366177),(1460,62871558931738411075223692),(1462,11812552846),(1463,126458467917914),(1466,1085468127255675049),(1467,16309305499),(1468,68915671633582329186009230),(1470,9298262518767942295737),(1471,133605831139511),(1472,73148867564292370530435279),(1473,70730683838633239379574991),(1475,702645114417717281),(1476,864791194214334521),(1477,114852565058373786924490781),(1478,601708682971479263127449272524),(1479,74051318551781368211636256),(1480,7707939643711617683618049972248634),(1481,8634058125027982229646),(1482,1080980472493310064),(1483,11409670193),(1485,12765561280206010277919),(1492,623995230714383414939600142492),(1493,19647258425742143007178777),(1494,1135030266232520905),(1496,10588913034053053702170),(1497,8265123235304366096417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c363811f0dd1 0x18543c346cd9262 0x20a44eb46158d9a 0x2a1c325889500fa) (w 0x1ebc15f8af90732 0x1d8436287a50dce 0x177c36686150efa 0x185651c82170896)) (q (w 0x25ca3b3c8270811 0x1eec3748a1b13d2 0x1e1e22587b70efe 0x1e0c0a189e91435) (w 0x2e6c23e41438896 0x24437c8b9488fb 0x227c312880f150e 0x1e1c0a1876908fa))) (q (q (w 0x11ec23c850d077e 0x1f5a0a1c44b013a 0x1fd42a787b90fe6 0x1874205860b0636) (w 0xd2c4b98a8d00fa 0x1e14455819b019a 0x1a9a0a1c44b0286 0x286c09283230bee)) (q (w 0x1edc46f87630dd2 0x231409688dc88f3 0x286c191840b0122 0x11e623c859d0516) (w 0x22ac340812d1029 0x2740a1847908fb 0x177c30a8a39042e 0x50c32889d68287)))) (q (q (q (w 0x1a5c04888288287 0xafc54680d70c3e 0x1b7c37a86ef118a 0x5210bcb030d6e) (w 0x23405b447991f2 0x160c32445f780de 0xdd4280847e8b07 0x291a30ac649094a)) (q (w 0x9ec2cf47838622 0x1e1e3e387d084f7 0x20523cfca031001 0x50c04e85830b16) (w 0x1f1c2c1879e8f8f 0x1d8a0a1c09d0286 0x50a09ec385027a 0x1d720a1c09d0b1a))) (q (q (w 0x13cc31245839196 0x13ce28b88af0922 0x79c2fa81ef05ed 0x61c31081ad04de) (w 0x1ee45468b131306 0x32415f80150122 0x237c21a854f15fa 0x1eec3bf87630d8e)) (q (w 0xf9c22587830f82 0x20a23cfc143092e 0x160c15f8491112a 0x160e3ae87250d82) (w 0x1c960cd8a131285 0x260c0c380b114b9 0x123c312889f0e4a 0x24420783030b7e))))) (q (q (q (q (w 0xac38083d68b7f 0x173444f8afb151a 0x85c31786250612 0x1b3458184911332) (w 0x95429283f50b7e 0x103c27980910b06 0x177c225879f002a 0x125c1f38783086a)) (q (w 0x92c40042178286 0x85c30a88150613 0x50c04e84970bbe 0x2444c187d8842f) (w 0xbe413782750e62 0x124431780150bea 0x1e943628139057e 0x10d410b87b30ec2))) (q (q (w 0x103c22584970f06 0x85e2ef814307ce 0x237c2a784790f71 0x286c1a283390f82) (w 0x85c23b81430f6e 0x5a427343d7813a 0x33c2ea859b0616 0x2a3418380070c06)) (q (w 0x227c48987f3142a 0x25fc247862511ce 0x2c7c25e834b0732 0x1e400883d115e) (w 0x1c00a88f90495 0x10d419683450672 0x103c292844b07ea 0xffc261400787ce)))) (q (q (q (w 0x208c25a89030f0e 0x11dc2ef8143000e 0xf5c04e821708f6 0x10d454b8308800f) (w 0x19243c340cf87ce 0x1c06788230972 0x11dc2ef814307ae 0x1e04e821708f6)) (q (w 0x1eac00a88f913ad 0x286c1a283390a9e 0x85c00387a90f66 0x2742c68143013a) (w 0x2762c78480800f 0x244c4f584a10469 0x25a433283bf019f 0x1d143aa82cd1722))) (q (q (w 0x1d1c3a9875b0d7a 0x2c7c5c5872e8287 0x17bc3338a1d107a 0x5a646e864f05f2) (w 0x13dc34b81310d6d 0xb3450e411b8236 0x23740b482178e5e 0x125c04e86510896)) (q (w 0x26ac08d41698902 0x50c240849902d2 0x5a62258007013a 0x20f2183c4990901) (w 0xc264578a1d0f32 0x231418480c70e5d 0x31e22588dd042e 0x9b420584c106c5)))))) (q (q (q (q (q (w 0x10ac063822f0122 0x2cfa063c48112d6 0x31c253880115a6 0x50c0b4842b060e) (w 0x112c240809d000e 0xfb45848ae4818f 0x31c18b831507c6 0x50e1f189f6818f)) (q (w 0x31c5d480070ea1 0x85e46b83cc82d3 0x12141ba836902d2 0x12040638ba90286) (w 0x9bc58c40c794fe 0x29fc1e682f913ae 0x2d0c33785f50902 0x1d843da86c5059a))) (q (q (w 0x23c51941698896 0x47c09886e70d4a 0xc240b48b6e8613 0x1c3a5809d060e) (w 0x31c3b086c50f66 0xdd41b48216813b 0x2745d48143090a 0x29fc00380c70e96)) (q (w 0x27624085930902 0x31e5d683e70869 0x27d20a1c22914a9 0x194453541698736) (w 0x3e400381c5042f 0x29aa183c09d01de 0x3bc07c8007038a 0x31c05180b11306)))) (q (q (q (w 0x54183809d0b1e 0x4c01380d08147 0x239c44f837f151a 0xd2c1cd84930c4a) (w 0x61c04b8ab6804f 0x3460038a6b018f 0x1b8436b80270ced 0xd2c41e40278dde)) (q (w 0x154c33d40ef82d2 0x22bc01380ef0d22 0x50c159402791be 0x112c01340ef856a) (w 0x28c06889ab01ce 0x9e003809d0b1e 0x61c07cc09704d9 0x3440138143845e))) (q (q (w 0xaa41e98534804f 0xd8458241699126 0x5a43e98ac714ae 0xb5c15c844b0956) (w 0x83c06c81c505b6 0x274068858f004e 0x5fc2ce8b04804f 0xb5c16d84ab02d2)) (q (w 0x21b410780d9038a 0x28c06889ab004e 0x275a013c09d0b1e 0x1c3a580a38286) (w 0x42a013c015004e 0x8cc2f440d19762 0x102c1df89a482d3 0x36451343078812))))) (q (q (q (q (w 0x164401381528613 0x15d44b2816c804f 0x243449c8665046a 0x10e4165861d113e) (w 0x54e27c834b12d2 0x11cc23a8ad50a19 0x19942b78a2e82db 0x191448988950c9a)) (q (w 0x8d2165c39909f2 0x5b43a682cb05ce 0x1d543ac8153077e 0x1d1c3a9875b0e8a) (w 0x5b625e844b0e9e 0xb9e30e89390469 0xc5e24b888f03e9 0x1d943e581530fa1))) (q (q (w 0x22bc50e83170f92 0x50c24b850d077e 0x11d423984bd0896 0x3640e24143802a) (w 0xcb61a5866882a7 0x9c0b681430b29 0x1c4a0a1c007013a 0x1c0a1874b0146)) (q (w 0x2604250814e8147 0x1d643a6834b0596 0x1d1c3a9875b0eaa 0xb540a941438896) (w 0x9c2c98143029f 0x9e04e80a3000e 0x1c013814f0e95 0x1d42013c0a3013a)))) (q (q (q (w 0x1c04e802702a6 0x12ac4d088008147 0x9c3a880a3094e 0xa445a04027800e) (w 0x9c26d87508147 0x2b5410b4143800e 0x50c003874f013a 0x54c07a86548287)) (q (w 0x9e01381bb013a 0x2761ba836911ad 0x3d61f183e7138d 0x9e00a80270285) (w 0x520a1c1290ce1 0x162c013409d813a 0x5b60038a6a829f 0x272210bc589004d))) (q (q (w 0x10d44d18587011e 0xd2c1cc840f07ce 0x20f458f85170ed2 0x112c45789d711be) (w 0xb2e10b814f0f06 0x24f21a2c5530f65 0x1cbc4628a871142 0xd1446f883d163e)) (q (w 0x85c16586cd115e 0x13f210bc14f0896 0x2a1c312889f130a 0x1ca409c85890e7a) (w 0x1cb435d87330e76 0x9c22582170e62 0x162c30a4217829e 0x4d433b42cb804e))))))) (q (q (q (q (q (q (w 0x27423f43458d6e 0x85c165816d01ea 0x1bd204ec14f0f06 0x1b6a07ac7c1025a) (w 0x54a0a7c733025a 0x2740b6821785be 0x276013858d004e 0x27400a80c70ea1)) (q (w 0xf4c4d84007800e 0x27401380070afe 0x9e33a8344800f 0x2762a985590fd1) (w 0x87449240c790ca 0x61c4c1826d04de 0xb2e0cf866c82db 0x1c821a2c34f0b5d))) (q (q (w 0x9644924375806a 0xc0c00a43cd84b6 0xf8e033811087af 0x18021fac7cd062d) (w 0x45220ec41d0842 0x20144d94421812a 0x2c6400a4473903e 0x11e617c826f08ef)) (q (w 0x1cfc07c809713cd 0x21bc390447b813a 0x1cfc0c3872088ff 0xdd44424481813a) (w 0x1cfc04c8a450f9a 0x29121bac5b9013a 0x26423f448f8902 0x11fe2dc809d0e7e)))) (q (q (q (w 0x1cfc522848114b9 0xec2044481813a 0x291423f8481093a 0x16e404e873f0132) (w 0x2354251403b86ea 0x256c56c819f099e 0xdd60c3898304da 0x29143e68015012e)) (q (w 0x27439f85b90512 0x12060c389d888ff 0x291404e873f0122 0x11fe23f87210b72) (w 0x1e2c33885a91051 0x1b4447e8325018a 0x29140ad80910b76 0x16e4144876d0252))) (q (q (w 0xec379809d0e7e 0x162c3f544998eae 0xa6c01c85f88973 0x9b42d682431326) (w 0x291439081871306 0x1cfc2dc82890076 0x126426dc097013a 0x1cfc2dc8b3508fe)) (q (w 0x136c2dc447f813a 0xbf224cc09d0e7e 0xa40fe8adb1192 0x2f43c587e304de) (w 0xc6c19183250b1e 0x1264048842b0b76 0x291459a812908fe 0x1cfc2dc82890eda))))) (q (q (q (q (w 0x2f601d86f3013a 0x102452281870b59 0x27439f80910856 0x9b223fc7210b72) (w 0x30403e80fd00b6 0x40224cc10b021a 0x26cc15c875701b2 0x12642e185ed05f2)) (q (w 0x255c2c580190fd6 0x1f340af83f5093e 0x1bcc09280bd148a 0x11fc35882810076) (w 0x1cfc2dc82890eda 0xfd624787e9013a 0x1ec44af84290df1 0x1f3408688a300fa))) (q (q (w 0xec37985b9148a 0x4944bd84b88933 0x1db4140803b0de6 0x1fa404e873f0512) (w 0xe0c1cb831c8973 0x18143c5834906fe 0x1ec42d18b81088e 0x126406080c300fe)) (q (w 0x239c085810d1146 0x1b4425c85ed0b86 0x14fc381877707ea 0x1ac40928a45097a) (w 0x1db401d86f308fe 0x27439f85b90512 0x11ea01dc58f0fc6 0x8401d8a85084a)))) (q (q (q (w 0x123c2dc80bd0f9a 0x19b411180f88077 0x5432b81eb0402 0x27439f848f0076) (w 0x241201dc0bd0b72 0xfdc30840bd812e 0xa243b640c387b2 0x42a111c09d0e7e)) (q (w 0xa04480431d818a 0x244379828b0d62 0x1efc4c18af500fa 0x16e411182f10076) (w 0x7bc47d80210fd2 0x1cfc522818703ce 0xa2c4804397813a 0x1f404c80910de6))) (q (q (w 0xec3df809d0e7e 0x12521ecc22305e2 0x28142f98569112a 0x1a3c0a083a305fa) (w 0x19b410182010fc6 0xf64136819f0486 0x840f7839704de 0xec3df88fb03ce)) (q (w 0x61c3f485b90446 0xe5e04e873f148a 0x1faa0e7c1cf0595 0xb04081c1031436) (w 0x16c032803d11fa 0x7443ab84a30542 0x1f340da81b703a6 0x8741cb81ad0446)))))) (q (q (q (q (q (w 0x1cfc522818704da 0x148c3f142a1813a 0x12543c583910732 0x23e421184e9064a) (w 0x133c0d386b10946 0x2254150866d051a 0x1efc2f685f30bc6 0x73c3f485b90076)) (q (w 0x61c135826d0486 0xe5c04e873f148a 0x1f8c1cc88188543 0x26cc3c587eb0b12) (w 0x23e43ab85ad064a 0x1f3414681a706ea 0x16e4178803b0f7e 0x90c0e781eb0042))) (q (q (w 0x9bc150839704da 0x1cfc522818704d6 0x40a165c223013a 0x26cc02d8065007a) (w 0x74c3ab88fd0946 0xb2c33681b5036e 0x1f3415082f90572 0x90c13783970446)) (q (w 0x29140c3826b04da 0x1a3a081c09d0e7e 0x4b40a086f3005e 0x90c0e781eb0206) (w 0xec3df826b04da 0x1cfc52281870446 0x16e404b8397013a 0xee390809d0e7e)))) (q (q (q (w 0x175a04ec3d11325 0x514088410384de 0x65421b414181aa 0x2fe3fc80be839f) (w 0x74e05b87f900a9 0x152111c343016d 0x432150c0fd015a 0xe6447542cb8b9a)) (q (w 0x5360a681108687 0x7b4278896f0719 0xa6a1bac1bb0066 0x8b457343979242) (w 0xfd614c838e87b3 0xfde0718063122d 0x1dba173c2e70cb9 0x61c26444378602))) (q (q (w 0x75c0ed805488f7 0x11fe30d843e83b7 0x52247c1bb0029 0xb3c0bf4499806a) (w 0x12e646c8014859f 0x2e22267c1ed0029 0x214400a44db8c9e 0x33423f881e89cf)) (q (w 0x13ce49d801488ff 0x2eaa27bc44b0925 0x7f428d450d824a 0x14fe22b835e8a2f) (w 0x11222b4c1b70bfd 0x11d43c9456f86aa 0x15fe22884908aeb 0x220a2c1c81b0215))))) (q (q (q (q (w 0xed402a40438086 0x1bc07e43b58032 0x6d4169882c8b0f 0x16fe1cc84948b3b) (w 0xe3221ec4530879 0xb5c0bf4197832e 0x8408545d585b6 0x17e608686da8bbf)) (q (w 0x104620884130c01 0x17fe38380611061 0x24a221ec0c90879 0x64400181c70482) (w 0x43405082fd013e 0x2861db895e8007 0xbe40f881f704f5 0xce4527419185f6))) (q (q (w 0x16120e3c38b071a 0x92c3de4241823e 0x99a13dc1870b16 0x1f2c56c8b210492) (w 0x8449d43b78302 0x25ec2f685c30216 0x1bc408f826704de 0x1f9c06082ab01be)) (q (w 0x1b3c169876b04f6 0x2ce2155c3b705b6 0xedc0e882ab12c6 0xede48c82ab830e) (w 0xaac42b81871671 0x2b7448d4603836a 0x2d143b58a370fca 0x9bc1438285049a)))) (q (q (q (w 0x115c48486cf0fce 0x180c59080e30f5e 0xaac13d87e70302 0xedc06c86cf01be) (w 0xc17c427b93b2 0x97c07c885e8007 0xbe212ec27b04ba 0x129c4b64285900e)) (q (w 0x6ec44b818700c6 0x97413d83d90557 0x25c2ab879c84bb 0x97612e87e304f6) (w 0xda4005801f009d 0x2e4121806a84f7 0x2940308252876f 0x14f41ba82eb076e))) (q (q (w 0xe341ad89070656 0x25c446142538066 0x5fc175c04f0166 0x2e21adc43106da) (w 0x8e40dd843114c6 0xcac45a88c28473 0x2904552849f0856 0x5fc03280590472)) (q (w 0xe3428280e500be 0x452072c3b10066 0x10c424f42398112 0x10c400c82ea8657) (w 0x7d2175c3b10066 0xbac24f80f316d2 0xec401980e502fe 0xcc1ad850481cb)))))))) (q (q (q (q (q (q (q (w 0x94c02740f38762 0x7c24583ed07de 0xda4019827b090a 0x94c01881f484a7) (w 0x127c1b4817f0a26 0x14142c580e501e6 0x83c1d88033071a 0xc610582070402)) (q (w 0x127c233827b12bd 0x3961d8834f0862 0x80407282390061 0xc600a85050066) (w 0x3963b7811f0da5 0x52079cb0f0ec5 0x82444942399062 0x9ee15d8a4884a7))) (q (q (w 0x16fa175c1571515 0x35415a435b9656 0xd1c4a840d585be 0x3ea15ac0b50172) (w 0x88413342df81b2 0x7bc2b54347850e 0x7f4406867086eb 0x1216101817e876f)) (q (w 0x122e1108b7503ce 0x1a9c374812501e5 0xdb400f40f38516 0x97612e871e803f) (w 0x13c2301c6fd0dd1 0xb6c18446058376 0x18560da80148c23 0x5fa30dc05f1169)))) (q (q (q (w 0x52324c1991242 0x84165464f8556 0x19a645a80148597 0x19b600a818714b5) (w 0xd4448805f0229 0xe3c1b3838c8ceb 0x2e6c293859886cf 0x179447686670546)) (q (w 0x114440f80cd0b8a 0x2b5c30886c0871f 0x1d74137828d0bae 0xf3c54745278512) (w 0x35c22584510efa 0x175c36083090572 0xa243ae84230502 0x149c26089dc81af))) (q (q (w 0x2b440488a6504da 0xc0406b86a1044a 0x1dfc3c7878d0ef6 0x35e2c4858f045e) (w 0x117c17c835f0bdd 0x30406f8b670f66 0x2d7453482db0572 0x62c2538ad7118e)) (q (w 0x9bc5698287051a 0x1dbc11788470116 0x246c36942258fda 0x3645b3853b08be) (w 0x12942f484af01be 0x22c1378ad3116a 0x1fb43b7822f108e 0x93414d855106bf))))) (q (q (q (q (w 0x99c0e689b1030a 0x17c3f8806704da 0xf4c4e74185845e 0xd7c359445f864a) (w 0x162422f81cd0aa2 0xc0411286b286bf 0x26c2112c58906be 0x19c48886cd171e)) (q (w 0xb6c15c803501c6 0x9bc463893b1062 0xd1c253819902fe 0xd8c13682670316) (w 0x22c2c4822f0396 0x1a9c2c487c30ec6 0x22c3344347844a 0x8bc11286a7068e))) (q (q (w 0x20e422f8860844b 0x192413643478f82 0x74411789ed1622 0x1eca1afca2712c6) (w 0x14ec25584e3126e 0x289c15c835f06c7 0x1fb411781cb030a 0x117c0e6813f0aa2)) (q (w 0xa2c27144af8b12 0x24dc03587610126 0x152c25583e507e2 0xd7c15c853b04a2) (w 0x12bc3b88185144e 0x16240e5845f082e 0xd1c112809b045e 0xd8e15c8362830b)))) (q (q (q (w 0xd7e4d8806706bd 0x28fc369810304cd 0x40e11783630612 0x40c2078651082d) (w 0x1fb411781cb06be 0x61421b8301027e 0x1624112809b068e 0x35e144858f01ae)) (q (w 0x8bc12f86690f09 0xf640e88a3e8207 0x72e32783d8830b 0x40e117810304ce) (w 0x40c49380970ef5 0x192456b88cc8207 0x664117896303a2 0x160456942258492))) (q (q (w 0x2e4a1a3c22f0a66 0x24ec0c588ef0982 0x6641268ad70a56 0xc54136822501c6) (w 0x12d41af858110f6 0x1bda0c5c22f04ce 0x42c37386b70a7e 0xd8e2f685ef0b86)) (q (w 0x1dc4085853f0b89 0xbe436f86bf0ec2 0x88c24f436386c6 0x62c01083630232) (w 0x1642ca887b07d2 0xb6c06080e301be 0xae411285810956 0x93456b829b04de)))))) (q (q (q (q (q (w 0x99c0cc84b506be 0x520c5c22f04da 0x93456b818b118e 0x99c0cc84b506be) (w 0x289a0c5c22f04da 0x99c0c5834716ee 0x18c4b6418b845e 0x72e0e5818a8447)) (q (w 0x213c4e583b1006d 0xde0df84a509da 0x170c2f682f91099 0x6fc08688c0837f) (w 0xcc010801d0232 0xc4c18a803716f2 0x97c255854b0b2a 0x16042b281cb04de))) (q (q (w 0x24c02b818504a2 0x7341af83d900be 0xae411184b5012e 0x40c0c5807d147e) (w 0x7606b822f0512 0x99c1368225144d 0x10542484037845e 0x35e285801480af)) (q (w 0x2a141d883c512f1 0x61615582668207 0x25341e78b25094d 0x6fe5af86cc8317) (w 0x72e10a82910609 0x1afc36f811d0cfd 0x109453e4027804e 0x72e0b081ca823b)))) (q (q (q (w 0xc20afc15f0ae9 0x4ac44c403182c6 0x88e0ee8510842b 0x89616e82d915ad) (w 0x24ba12fc1ef0701 0x25741c542ab81c2 0x153437942dd8ff6 0xd7e27c8888868f)) (q (w 0x1d621b1c8f701fd 0x321c0c69d0502 0x2ee05d80b902c2 0x58626681a31125) (w 0x14e20d1c0cd1591 0x11fa1e2c3d30466 0x1ed43ad87e10696 0x1ed21ecc78f0dee))) (q (q (w 0x3d43b743e59532 0xfc61f4854a81eb 0x22bc41e834b09c1 0x13641bf441793ae) (w 0x9bc1b8437f89c2 0x19da1b8c1ad01f2 0x10de36f86f103fa 0x17da255c08d1559)) (q (w 0x208c2fb44af82ae 0x464145800909b3 0x23540cf88968517 0xcb44eb45118302) (w 0xcb646f8b1f107a 0x105a293c08d00d5 0x237425282f90c7e 0x121220bc4a11002))))) (q (q (q (q (w 0x22c4c144858412 0x60c10481aa8a57 0x1d8c09a86868357 0x2c5a09ac1370d8e) (w 0x4de2488495072a 0xcec222844b0c0d 0xa0437a433b879e 0xccc0e443958d2e)) (q (w 0x8041038a528393 0x85c5b289b68667 0x16342c586cd01b2 0x72e36c81ca842f) (w 0x16541da828b1181 0x1ba400482170dd6 0x46419981cb0d9a 0x66405f80fe8517))) (q (q (w 0x1bac0f580d900de 0x134199800900a6 0x136199800902e6 0x57c21885f71181) (w 0x1bac17780d900de 0x14e0e5800902e6 0x28fc0f289d91189 0xa2c029804d105a)) (q (w 0xd1a026c2170232 0x46c029c6f502a6 0x85e02680bf8b26 0x85c37480530265) (w 0xb540994053809a 0x2bca10bc6e901e6 0xa2e41781810306 0x231216ac3c514b5)))) (q (q (q (w 0xaa4177c8c101f2 0xb5c199828b03ce 0x85e10b85930236 0x1bda029c17500a5) (w 0x18dc14b428b8b16 0x2fc0798289060a 0x14e10b80530232 0x2fe1108229136d)) (q (w 0xbba110c0530666 0x14c11082b103be 0x2fc1584053842e 0x46c0998ac0842f) (w 0xa3c528405380a6 0xb4c5294133860a 0x82c0e5813305a2 0x24540c388aa8267))) (q (q (w 0x72c48588c48397 0x4cc52981b503ce 0x2b8a0e5c11900a6 0x115c4b4854d077e) (w 0x6141e788b08443 0x23020c2c54d0de6 0xada114c49f0856 0x1b9c0718917030a)) (q (w 0x1bdc15c86ef0442 0x163c37186f50de2 0x19c29a8346830b 0x61637a81851062) (w 0xcc14bc01f00a1 0x9240c283b10a0a 0x5e4122825105b2 0x4cc36686b70396))))))) (q (q (q (q (q (q (w 0xa5a0c2c11900a6 0xec428280330c26 0x7c00d83588397 0xd744af8a6c8037) (w 0x2b3437580550016 0x7c1d98358803f 0x6e56681cb0036 0x257c1e581030d05)) (q (w 0xecc3758a850772 0x8d429486f2803f 0x1994060891301de 0x1bac49f819312d2) (w 0x1542c786f080ab 0x1b9c37782cd08ae 0x4cc36f828b159a 0x61400d8a810dc6))) (q (q (w 0x4cc36681cb0d6e 0x13200dc11900a6 0x152026c05302ea 0x134417b405588ae) (w 0x19bc33585f5121a 0x15ec225822881df 0x4cc36f86f501de 0x154373801f0dee)) (q (w 0x1b8c37886ef04ae 0x4cc36f86f7059a 0x7c42e8216803f 0x83c0f7858b053a) (w 0x7e37580310666 0x1560ef82651189 0x1bd411080e30dcd 0x15415b86ef0dee)))) (q (q (q (w 0x1bac01886e30de2 0xb6412882450572 0x1bd2018c20f0666 0x7c01880559542) (w 0x4cc35b86cd0036 0x6e026811900a6 0x20bc05f80d90565 0x20bc528801b009a)) (q (w 0xb7a00dc01b009a 0x117c54d401f80de 0x22aa018c23107a6 0xc4462404d83aa) (w 0x1bac4af8007009a 0x157432886da80a7 0x10a41d789350dda 0x13402983110756))) (q (q (w 0x10a45c688aa809b 0x1c4af846308c2 0x13646086eb009a 0x52029caef0de6) (w 0x2c3435940bf8782 0x4a41db41038ede 0x1ca4094867a8267 0x72e2658730830b)) (q (w 0x756378811f0d9d 0x145a0efc5a70a35 0x106434b4217873a 0x72424842218dea) (w 0x189417d82f90926 0x17142e185bd0bda 0x252400341c9857e 0x291453b87fc8453))))) (q (q (q (q (w 0xa5e118861a8517 0x102214ec4a516ed 0x268a154c3c7084e 0x2cec1cc80b50232) (w 0x6a4549858b11be 0x91c02d8ac7099a 0x14e40de840f0806 0xf4c4b087670a7a)) (q (w 0x1e3418d83c516fe 0x1f4418883510c56 0x23841ed8349094a 0x2a5c51542478fca) (w 0xf1c4e142d38646 0x1dbc13b8a2085bf 0x4e434f42778d66 0x1b1a177c6950d4e))) (q (q (w 0x22418141318262 0xcce017801485ef 0x1e8a1a3c0330029 0xb442e0435985a2) (w 0x6160c286da85a3 0x78e0f18a970631 0x9ac13681a715b1 0x49437a426b896e)) (q (w 0x76c17443ab8d66 0x26cc402881083b7 0x19c0318036875f 0x17c2b7403792da) (w 0x47c364406380c6 0xc621dac7650dd6 0x9c1dc83b3120e 0xed61da811b0d9a)))) (q (q (q (w 0x153401d43b78512 0x194414480e50773 0xa24366811b0856 0x10662a880e48807) (w 0x132e20181cd0512 0x1b4210dc1750435 0xbdc00a44d18a9a 0x141628f84c485ef)) (q (w 0x145e26281a7157d 0x147e1e9884b0819 0x1cbc36186cb012e 0x26ca294c6d30a9e) (w 0x248405c453f9246 0x15d6033805d0aca 0x15d403580710ac9 0x1b4c29484d080e3))) (q (q (w 0x153403f828289a3 0x173c0b585a10bc2 0x1d0203fc23702e2 0x1cd416085970322) (w 0x17b40b8c72b0df6 0x25d415180250bc6 0x1cd416081b100fe 0x7c40fb872b0df6)) (q (w 0x8c01281708323 0x178c2d485ed0216 0xb040c882a50bce 0x87c2ab80868047) (w 0x166c13e85dd0b62 0x9411b807f0b42 0x170c2f1810b0546 0x59c2f681b1035e)))))) (q (q (q (q (q (w 0x1cd4160802305f6 0x632011c72b0df6 0x1cdc43381cd110a 0xa943968021035a) (w 0x170c2f186710216 0x1f416080150bda 0x9401182f8804b 0x149406340238582)) (q (w 0x167c2ed821f004b 0xbe40d7823703ee 0x17b415282a3138a 0x4242e285c30bca) (w 0xb0439a86fb0046 0x3b41e681088047 0xaaa011c2c10046 0x156401d87d1012a))) (q (q (w 0x1fe2a9855f039a 0x287c2be8589048d 0xb7c18c83d30a7a 0x7342a987d105a6) (w 0x156401d84a50abe 0x9da0b3c2551002 0x5440a5876f057e 0x1894249839b0d22)) (q (w 0x10f4310889f0bea 0x1f7c1a5811908a6 0x1fc4eb855302ce 0x18642c2414b84aa) (w 0x28743b784db15be 0x237c2c5815513fa 0x1d64069872f0296 0x30408a811901be)))) (q (q (q (w 0x734442878d022e 0x1f7c3e888010abe 0x1fc4eb855302ce 0x13e4319414b84aa) (w 0x73404a814a82a3 0x162c50e414b8abe 0x1cbc09c8b5282ab 0x2b2c3b781ad01aa)) (q (w 0x239c32086250b1a 0x1e341a58a430c12 0x59c3ef807f13ae 0x237c0a580210aa6) (w 0x5a206ac2550b16 0xec06a803501be 0xd60a581670ab2 0x206206ac0951335))) (q (q (w 0x34c1e981110232 0x23b421e86d3012a 0x1d641cc8a430c12 0x842c588df006a) (w 0x52c06a878d0696 0x1f7c2af81cd1002 0x1fc4eb855302ce 0xd62ac803b04aa)) (q (w 0x44408c858b0659 0x25451c8b77081e 0x3543c6802102ce 0x1fc2a988010296) (w 0x73401a84a10a2a 0x156401d82550abe 0xd42c48b1e806b 0x23c0a6403584aa))))) (q (q (q (q (w 0x124406089b48223 0x239c4768625132a 0x103418d83830c12 0x150418383d3081e) (w 0x842c788df012a 0x52c06a878d0696 0x7342ac803b1002 0x154c0b387df0abe)) (q (w 0xd450e807f13ae 0xccc0a5413984aa 0x2b7c0608146829b 0xc341e18439087e) (w 0x17ec31c8a0109a6 0x254476864d11ba 0x7ec0fe86350ba2 0x2124185860911ce))) (q (q (w 0x1a441ce837f14e6 0x4e43f284f9029a 0x1e341a58035143a 0x1f7c0a5802101aa) (w 0x200403f89d702ce 0x7342ae85530dea 0x156401d82550abe 0x112c24888de806b)) (q (w 0x275c4aa844512ae 0x17cc06080cd112a 0x157c0e689c50046 0x103c2a987d104aa) (w 0x162450e407f8252 0x1a443b7807f01ab 0x1bd412a820f041a 0x1fe0f781390aa6)))) (q (q (q (w 0x275c066802301a9 0x1a443b783cf0252 0x54107820d00fe 0x1bd412a855f039a) (w 0xec25287df0272 0x11aa03fc5530ab2 0x1fbc4aa84450646 0x33436989d7079e)) (q (w 0x4a401180c1018a 0x83c10686910ede 0x4e437a855f039a 0xec25287df0fa2) (w 0x287403f85530ab2 0x8e00a82550b12 0x28c44dd8521032d 0xb0450e407f864a))) (q (q (w 0x1e34338858901da 0x4a44eb80cd00fe 0x1a44563876f12b2 0x83c1048203041a) (w 0x157c0e68023002a 0x1bd42ac803b04aa 0x3b2011c1390aa6 0x96429f407f8582)) (q (w 0xb0403f881104b6 0x275c06685910ede 0x287409c85530dea 0x164407a40d584aa) (w 0x51e2a980ed8b1e 0x4e40a3858901a9 0xf3c5bb8444828f 0xec2af81cd028e))))))))) (q (q (q (q (q (q (q (q (w 0x283c29141478ab2 0xf2c4bc84bf1082 0x17c3f88967081a 0xf3c2218445094a) (w 0x154c3e8855f039a 0x3520a5c5590076 0x16442c7858901ea 0x154c01181470296)) (q (w 0x2a5c52740d58272 0xc941c48a3d1706 0x1fe44314147800e 0x51e003814710e6) (w 0x199c29a88330675 0x18bc313853b0b56 0x287416084910c1e 0x163c2c4876f11be))) (q (q (w 0x112c011840f0b22 0x1f4406a8147079e 0x9542af81cd0aa6 0x27ba011c5590076) (w 0x237c3b780c50392 0x23fc4af85910e5e 0x259c3f7807d0646 0x1f3c09c86f50046)) (q (w 0x51c22587050ef2 0x7342a987d101aa 0x156401d82550abe 0x1cbc062864a8047) (w 0x21fc47f88df00fa 0x8c1c8833f0142 0xf3c22581390dea 0x154c3e880d5028e)))) (q (q (q (w 0xec12a855f039a 0x154c09c80ed0ab2 0x129a011c2551002 0x20440840a180c6) (w 0x3b612a880081ab 0x4e617082e302fd 0x14c429a84bf1089 0x5260a48ab4828f)) (q (w 0x14943f484a716fd 0x92c3e0414b948a 0x5fa0a6c58b0b12 0x28d2051c0a3051e) (w 0xbcc22d4167882a 0x55e0ab82a082d3 0x11141a4844b13e5 0x13dc22141718892))) (q (q (w 0x18b42e183490c4a 0x5c60b880c10216 0x22d20b4c27502d1 0xe9438e418d8486) (w 0xac40eb8af68323 0x65e0c381e715da 0x256a0d7c28911b5 0x6c614481c10116)) (q (w 0x1dbc07c85510ebd 0xa241cb81b08393 0x6bc11881c883e3 0x6be144870b030e) (w 0x1ad20e4c9470a69 0x16bc35541f78b16 0x1acc354895706a2 0x1aac35941fb8d42))))) (q (q (q (q (w 0x128c2c78836841b 0x91e350820d0a4a 0x1a6a12dc45f0d41 0x91c01d825b0aa6) (w 0x22a40fd86b3041a 0x7ee21286a90d42 0x287a123c3b90d65 0x15cc123862b07fe)) (q (w 0x83421284290d52 0x77a0fbc1f70b1e 0xe740fe80ef13c2 0xbd423c41df89f2) (w 0x15dc33780ef0bea 0x2a2458c425b8ace 0x9de0f7800f002a 0x15dc2f885630a31))) (q (q (w 0x9dc077887904fb 0x13e42a9869b04b6 0x96e34e82c10d5a 0x1a540ef86730032) (w 0x1acc34e82c10c66 0x77e356834b09f2 0x14d456b83ff10d5 0x12ec16d82d71342)) (q (w 0xec34d822f0612 0x9de359854d0aa6 0x19941df80cf0075 0xb345c589690a9a) (w 0x9dc34a40cf88ae 0x255c21481df019e 0x7ec35984250d52 0x164c34f849d0936)))) (q (q (q (w 0x162c35a858f0d5e 0xee2067c1f70d5a 0x1a9424b86b3142e 0x26c412d41df819e) (w 0x154c29d86730d36 0x193433282170aee 0x27ac25084e11226 0x20fc1e7834906da)) (q (w 0x1344166854d0076 0x13e406786a503be 0x127434f86b50d5e 0x162c24d858f092e) (w 0x1aa44ab84290b26 0x7dc35686b3084a 0x1a6a067c20d03f6 0x1acc12385530ca2))) (q (q (w 0x194401d40cf819e 0xbec077827c83bf 0x7de52f803a81df 0x7ee226844f1179) (w 0x1a6401789b90229 0x2ad434d855f0d46 0xbc417781191636 0x682017c3850d4e)) (q (w 0x6861d483670032 0xd92106c94d0075 0x84c01d421783c6 0x1a44014878c8427) (w 0x1a4409587c0848f 0x204067425b8dea 0x9f629c803a84ef 0x291213bc2771601)))))) (q (q (q (q (q (w 0x12f41bd8801003a 0x1fc445a88688507 0x17c03282830fb6 0xa8632a80c68507) (w 0x16e4522818713bd 0xa0e14182a112c6 0x20043fe80970515 0xaae4ef85b88517)) (q (w 0xa0c1458187052e 0xb861f484ba85a7 0x102429a82e38b02 0xf4c02f8065105a) (w 0xb4e16980c710d2 0x61c15542a18542 0xa0c14582a112c6 0xaae0dd82a185a6))) (q (q (w 0x24c15081e513b1 0xb4c01a874085a7 0xf542dc42d3820e 0xaac071891707a2) (w 0xbce144886885df 0xfe169803f0071 0xaba17ac6550075 0x2b1c072822705ae)) (q (w 0x78410082070416 0x21a20f0c2d30dea 0x1bc05b84af0116 0x17540fa8100855f) (w 0xabc004800b0082 0x364037815f0862 0x1f443b780e50756 0x164c08c82d30dea)))) (q (q (q (w 0x1acc051815c81cb 0x3d438881270da6 0xa840da80e50f82 0x1f7c3e8802103c2) (w 0x1e3416986f50556 0xfc34882ef0f66 0x16e44ef80c6807f 0x31e53b803a8147)) (q (w 0x1e82072c58b0fd9 0x1f41fe831b1042 0x1734306810d0706 0x128456586470c8a) (w 0x6b40f280a305aa 0xd2c01f82a10516 0x843c682ef0f66 0xb4c37a82ab0fbe))) (q (q (w 0x14d41718a3e807f 0x8cc1e98407081a 0x2c6404581f08203 0x1ff4240829710d6) (w 0x28c155810110d2 0x40601f828303ca 0x28c080801d0d71 0xfc14181e506f6)) (q (w 0x28e2c084ba807f 0x2ddc2998623038a 0x10640e641018466 0x237436f840302bb) (w 0x10ac1db849e836b 0x46446088c5009a 0x78608f84d0809b 0x7c6366811b009a))))) (q (q (q (q (w 0x23720aec15d1181 0x1340f8815d0806 0x1a7a026c6cd0236 0x494339402f805e) (w 0x4a434b415d8cee 0xa8a09dc15d0276 0x2b3a0aec0cd0582 0xb041c741f18406)) (q (w 0xa2e090835e8507 0x1bd2150c8e10075 0xf3c01d42ab9522 0x8ae115803a85a7) (w 0xea16ac5490075 0x14d401d42e38a66 0xc1e252803a85df 0x128a119c2330075))) (q (q (w 0x14bc01d430d8a4a 0xcee1e3803a865b 0xea19fc3d50075 0x8bc01d435f87a6) (w 0x8c6118803a845f 0x236a1b3c8770075 0x252401d436d8a4a 0xe0e29284a886ff)) (q (w 0xea1c2c9eb0075 0x14b401d4389924e 0xe5e50f803a871f 0xea1d2c5010075) (w 0x207401d43b7945a 0xf1e405803a8773 0xea1e6c6230075 0x1fbc01d43cf87b6)))) (q (q (q (w 0xf564ea803a87a7 0xea1edc6610075 0x216c01d43ff942e 0x101e440803a8807) (w 0xea0e2c1c50075 0x296401d4415946e 0x10a6569803a8833 0xea21cca650075)) (q (w 0x215c01d443d95c2 0x115e44b803a887f 0xea22dc9b10075 0x259c01d446b93c6) (w 0x1276497803a8903 0xea251c70d0075 0x200c01d44a593da 0x12be49b803a8953))) (q (q (w 0x291225fc5250b71 0x14943cb44e18a4a 0x140629286e489ef 0xea28acb7f0075) (w 0x151401d451993e2 0x14964e6803a8a43 0xea294cb570075 0x2ddc01d452d96aa)) (q (w 0x1e003803a8a5f 0xea0a9c1530075 0xf2c01d45318ece 0x14ce41f803a8797) (w 0xea184c3090075 0x28e401d4535971a 0x14f64b1803a8a73 0xea29fca610075))))))) (q (q (q (q (q (q (w 0x7401d4545944e 0x62e0c5803a803b 0xea2a4c8cf0075 0x21ac01d445f88be) (w 0xd961b2803a8ac7 0xea114c2290075 0xc401d4417882e 0xf161e2803a8063)) (q (w 0xea288c5110075 0xb4401d435986b2 0xa7614e803a85a3 0xea0a3c1470075) (w 0x78c01d451f8a3e 0xb7e16f803a83c7 0xea154c2a90075 0xdc01d4297852e))) (q (q (w 0x159655c803a806f 0xea0e4c1c90075 0x40401d4217842e 0xee026803a8203) (w 0x136112858105c5 0x1ea2bac2d3122d 0x2a41f580f7049e 0x7141af840900d6)) (q (w 0x156404a89ab0466 0x29e4036406b81be 0x37c0358095022e 0x3841e8891c80d7) (w 0x7bc487862e80f7 0x68a054c8d10922 0xe644d140df877e 0x45e2c9872881ef)))) (q (q (q (w 0x1ca2127c311165d 0x49c27e43eb8b1a 0x1ccc09584fc8af7 0x226044810e8afb) (w 0x1b42c5814f07d5 0xc0e181870687d7 0x1b439981210db5 0xad22c2c6bb0b26)) (q (w 0x13f21f7c31507de 0x1aec2c28729023e 0x2a1424d889a8b0b 0x161425588688b33) (w 0x169e2a787388b3f 0x2aac38d81d30209 0x46439b828f0522 0x16a605780a70b0a))) (q (q (w 0x2d6c021824903b5 0x29c0a080d3021e 0x1941774043815e 0x21ec0a0c067021f) (w 0x10c0a7815f0cbe 0x16141f581190e6e 0xc54394859f015e 0x10c4021814e815f)) (q (w 0xfac08c8737015e 0x10e394859f0b0a 0x642188303029d 0x161439b87290086) (w 0x16a2021c59f014e 0x1614021889d002e 0x2a1424f40438b3e 0x4641578584814f))))) (q (q (q (q (w 0x1bc07d40438086 0x1ca2057c5850232 0x1614057871b047e 0x102443440af8e66) (w 0x19c38d83050166 0x34c0a7872900be 0x242c28119015e 0x2be0218041008a)) (q (w 0x10bc08284bb0281 0x127c056802502ae 0x11402080af03ea 0xfac08c8737008e) (w 0x106021800b0b0a 0x2e2057c2490525 0x464028849b00be 0x55e03382ee8283))) (q (q (w 0xa9c0128251048a 0x3c4057814103ae 0x164c02180410012 0x2b405340af8b0a) (w 0x1e600581f500f2 0x7d400c804b0655 0x2bc07e404b8016 0x7d403c804b020a)) (q (w 0x2c2c281190e6e 0x34c089404b8086 0x46438d8729029e 0x10402180090b0a) (w 0x34c04440798096 0x22602085850232 0x1ca405287190609 0x4640258089029e)))) (q (q (q (w 0x43a052c04300f2 0x1441b7831907da 0x46439b889d0422 0x2ec1f78432814f) (w 0x3ec39b8067014e 0xe2a053c1190b0a 0xaa418c882506d2 0x2401280a7000e)) (q (w 0x53c39480790082 0x161447f804b0112 0x294021800b0e6e 0x5c44e82b48083) (w 0x46439b80410032 0x2240a787290b0a 0xc12020c0a50096 0x46403b80ab1556))) (q (q (w 0x227418240a58b0a 0x10408280170092 0x2240a78729014a 0x464021804b00f2) (w 0x164c2be40418b0a 0x612021c0410cf6 0x106020804300da 0x1b436d8125022d)) (q (w 0xbba021c0410d36 0x15ec3994049843a 0x10e020869b0086 0xe39484db0005) (w 0x10c39484db1365 0x21a401280068097 0x3342e9873080f3 0x119c00340898182)))))) (q (q (q (q (q (w 0x200451e8868814b 0x2242ef40a79186 0x125c4ab8425167a 0x200443485c3147a) (w 0x1cdc053804b0bda 0x164c03686db0086 0x2262c587430e4e 0x8d410f816f0365)) (q (w 0x178c489815d054a 0x21c04d804b0bda 0x17642ee85b30616 0x1bec2d080010c6a) (w 0x33439482c10e56 0x163c39e854f10ce 0x207c408802b005a 0x9403686db0086))) (q (q (w 0x22439687410e4e 0x21e23383fe8003 0x60008731004a 0x16640d68047172d) (w 0x7f40f9867b02d2 0x10ac2c7849f0e7a 0x56c43381cd014a 0x2714025826f04fe)) (q (w 0x170c2f285ed1366 0x1cd439480010b8a 0x1d0401280430e6e 0x22ec2c987270112) (w 0x2261838ac48003 0x22439d84f901dd 0x1d0c02181530572 0x94000858b0e82)))) (q (q (q (w 0x1cf42c9872903fa 0x153c39c87070b1e 0xc1c080409b8e82 0x29e39e84f90e76) (w 0x151c077818306e9 0x1ca43a180430572 0x163c3a0873d0b26 0x29c0a980010b16)) (q (w 0x42c5858f0e86 0x241c26d40ab804a 0xbbc15c84170976 0x54c1ff810106be) (w 0x2ac0198233014a 0x10c43480a70e0e 0x162c2c787430b26 0x26c33d80250002))) (q (q (w 0x63a0854f0e72 0x1eca011c02314d5 0x29d204dc6d30192 0x4fc09840a58232) (w 0x29c55e8762814f 0x11940df402f805e 0x1cdc29a85a6814f 0x2ac0f188008157)) (q (w 0x1d0439b846908da 0x14bc030849c8157 0x2be39b80ad841a 0x18c401083c10e0d) (w 0xd3c1a9872d0316 0xc6c19c83e90632 0x1b6c206848105de 0x12bc070805f00ca))))) (q (q (q (q (w 0x14cc22283490182 0x2ee16987370086 0x183c151853b0091 0x1d0c0218727058e) (w 0x8a406083db0093 0x23fc45b8a4f0d76 0x18bc2d5844b05a6 0x2ec18787330b7e)) (q (w 0x10c207872d0e6e 0x121c05583f681e3 0x2b9418783e701ce 0xb4c05d80f10622) (w 0x17fc39d40ab8e6e 0x1d0c1bf83491302 0x2ac35d847101ba 0x189448980af0942))) (q (q (w 0x1cb418787330b7e 0xc445728043081e 0x3c439b82d30176 0x2004183873a8157) (w 0x1cf425087431302 0x1aec5a384fc81bb 0x173405780dd08e2 0x16fc31289130c5e)) (q (w 0x103c396830f0e66 0x1f4216869b0086 0x2ec078831115ca 0x2ac393873705a6) (w 0x17c11440ab8e7a 0xc4457280ab0692 0x2ec169873d01e2 0x12435d40ab8e6e)))) (q (q (q (w 0x1f4572846f08da 0x30403686db0212 0x18bc2d585cd05a6 0x1cdc18787330922) (w 0x2ec225840f0086 0x164402587428093 0x10c4c786bb08e2 0x255403e882309fa)) (q (w 0xb4c3938049093a 0x124431785cd0bea 0x10c39b830f0e66 0x2ac05d844b081e) (w 0x4c2c880028093 0x1f434d8109021a 0x11041b4849d1046 0x17d439586fb0e6a))) (q (q (w 0x124431785b70b9a 0x10c39b830f0e66 0x1b6c05d844b081e 0x1241ed80ab00da) (w 0x1f404a85f88007 0x18bc2e68441093a 0x1cdc18787330922 0x2ec225840f0086)) (q (w 0x38436d40138042 0x4c1bf80c10216 0x17343fc81c70042 0xc3c39984910c5e) (w 0x112c20780430e6e 0x282001c0030176 0x120405782d313fe 0xc1c40040138006)))))))) (q (q (q (q (q (q (w 0x1ffc36d4049815e 0x183c33785cd131e 0x1f422580430af2 0xb1c4af87330902) (w 0x22dc3a188ff0d76 0xf4c05784a70646 0x12e05d87370006 0xbbc10e801109f9)) (q (w 0x1cd4393804b0a76 0x1aec169872b0df6 0x1d0c4af873311fe 0x2bc2538323116e) (w 0x2ec39b800307a6 0x120402483f70092 0x5fa001c0130006 0x15043e040119546))) (q (q (w 0x12613a82f88027 0x52025c39b0929 0x10ac50c406b80d6 0x5ec2aa8b068143) (w 0x1cdc443817d02ee 0x2ae25b84b50ab2 0x2ac2a480690cb5 0x204c3b740ab802a)) (q (w 0x2ee0ac80fc815f 0x1bda06ec5590085 0x157c0e640f18b12 0x7342af806c8227) (w 0x1c9c0758742822f 0x1b6c02187330e62 0x4c625d82ee81d7 0x208a09fc0ab0631)))) (q (q (q (w 0x2ac45441418156 0x5a60558956829f 0xe5a0b7c0ab1085 0x2ac0bf41778156) (w 0x5f605587f882f7 0x24720bfc0ab11fd 0x2ac54241858156 0x6fe05588728367)) (q (w 0x2cf20edc0ab0939 0x2ac29442118156 0x8a60558940843f 0x21d211fc0ab0a59) (w 0x2ac29a427f8156 0xa9e0558ad48527 0xb3a0fac0ab03e9 0x2ac0e942af8156))) (q (q (w 0x71e05581c683a7 0x209215ac0ab1321 0x2ac24542c78156 0xc0e0558648859f) (w 0x121216ec0ab05b9 0x2ac0f143198156 0x4e6055813883c7 0xc5a10bc0ab042d)) (q (w 0x2ac03d43178156 0xc8e05584d880f7 0xc3a056c0ab0159 0x2ac008430f8156) (w 0xc1c4c381e28023 0x4fc1f682168157 0xc1c1db83f3087a 0x6e40b0817a842f))))) (q (q (q (q (w 0xc1c04481bb0946 0xa7419f856e8113 0x6e60c8816882c3 0x1de20ddc3070159) (w 0xc1c28c429d8aa6 0xce628383de8657 0xce427a8b7515ad 0xd3e2a887728673)) (q (w 0xd821bac20903d5 0x153c3ba439788a2 0xa7404b872a876f 0x1cac28f8779069e) (w 0xd3c3bc83b7053a 0xc1c285429d8ef2 0x5160a282c8869f 0xa7614e854d0ef1))) (q (q (w 0x5f651e817d0b5d 0x173417e825f0219 0x10940b7425f8bea 0x2d720b7c325147a) (w 0x7941c642c981c6 0xf541ab863d09e2 0xbb418883130806 0x6742c7858b09ba)) (q (w 0xc1c0c481f70772 0x5e42c584388313 0xc1c01b81bd0462 0x5e60fb8189030e) (w 0xf520cec2310799 0xa841b584d50c7a 0xee40c4819d02f2 0xc841ab4179860e)))) (q (q (q (w 0xc1c1b584a9027e 0x5cc277418982f2 0x163c2898aeb03d2 0xa841188357070e) (w 0xc4c0bc836b0952 0x162c1838189079a 0xc841a8813e8313 0x5dc1af8326833b)) (q (w 0x6744fc831103ef 0xf3c2c58179060e 0x5ec00884cc833b 0x8c41158961037a) (w 0x27e42c783870466 0x6741898315079a 0x6240bc8307079e 0x6762c784028023))) (q (q (w 0x44275858b062a 0x7dc0bc41bd8312 0x6720bcc1bd0b16 0x44275858b0622) (w 0x79400a419d8312 0x13ac0ce817905ba 0x460de81890022 0xf5455f81750a95)) (q (w 0x4fc0bc89870022 0xc1c2c581bd033a 0xac065810a8023 0x5e60c183748197) (w 0x3e00781d70431 0x1dc20c4c1b3093d 0xc6c07b419d8b26 0xdfa0dec40d1692)))))) (q (q (q (q (q (w 0xf2403941d786aa 0x79614480dc80e7 0x1b7a0fbc8a50211 0x4ec34f867f0246) (w 0x27604b809c8247 0x49c092819d0f85 0x253c0b441258dee 0x78a09dc2d306ca)) (q (w 0x6761838481133a 0x78e09f81e30df1 0x5ea10cc35f0811 0x16244b08ac30306) (w 0xc442c489608543 0x2c7c07b88ae85bb 0x69c05a811911be 0xb740bd84d70352))) (q (q (w 0x16c18d82a10a7e 0x145413e840d0456 0x93c207835f078a 0xf3c1a483510432) (w 0x44188836b0a12 0xc1c1d2819d03c6 0xd7c16f8176833b 0x1d820bbc19d060e)) (q (w 0x20d20cec76314f6 0x69405c41a78532 0x1bc215815b0bee 0x56e14b80148173) (w 0x1a341aa81430f11 0x840f4856903b2 0x6dc2f685c3063a 0x9340cc817b0482)))) (q (q (q (w 0x1dac133826d04de 0x129c17780150512 0x19402f80c10a32 0x38c3aa86f100ce) (w 0xa243b581d50d9e 0x1f5c2aa80db01c2 0x22d458f4143858a 0x50c032805f002a)) (q (w 0x50c11f885e8287 0xf4404b8184834b 0x1cf40d285570f3a 0x8fa0c2cb1d0286) (w 0x50c2ad82c5166e 0x20ac02b4143830a 0x5445a824a80af 0x69633a8014830b))) (q (q (w 0x2c2a0d4c1870ac9 0xc417784df071e 0xd7c29c83c70462 0x7562d68818836f) (w 0x2cc40d4c1a90029 0x10220eccb1f0fee 0x201452541e38856 0x2df417740498092)) (q (w 0x8c41af81df0a4a 0x2c7439e885f0b16 0xb0418487548433 0x906144876b0572) (w 0x862136c16d0029 0xcf42dd42199662 0x362fb80b9001a 0x904387427d811a))))) (q (q (q (q (w 0x906144876b0fce 0x8643de82310309 0x9041cb41858116 0x1f9459d85210fce) (w 0x50c3d7835f012e 0xa243b5812d0462 0x8643de81d90de2 0x50e58f885f030a)) (q (w 0x168a0c2c8170029 0xa742fe4219853a 0xa6614e88bc8483 0x165a150c29d0c01) (w 0xa742cd42c5853a 0xb7e14e839e85bb 0x1042176c29d0839 0xa7409b4309853a))) (q (q (w 0x7ee14e81fa826f 0x189404f80e90921 0x28342e385c30b6a 0x4b413980810a1a) (w 0x3a612e8b1e813f 0x147a011c2550045 0x41c265425d812e 0xa762c7886c84e7)) (q (w 0x1b52190c2d30889 0x76c240842b01b6 0x43a0edc1250d6a 0x1bc08280bb0976) (w 0x1c1b481848177 0x1a4c3b880190176 0x1f0c36a812b025a 0x254c204813f0856)))) (q (q (q (w 0xaa437b811906be 0x2ee0ed81250d6a 0x2ec082c54d0fd9 0x49610580148177) (w 0x4ae1df82d307b1 0x6161f28b2d0c61 0x13ec26982410c75 0x65628e851b032a)) (q (w 0x76e0c781c31499 0x540c3803307c1 0x24c0db80c68483 0xcf61a68708836f) (w 0x5203dc09500f5 0xcd40e741ab8356 0xbec17e85bf047a 0x260a11ec5ed0c4a))) (w 0xb743cd418d831a 0x32c40f8811005a 0x8040ff886c85bb 0x3ff)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123707273224246),(1,986406528108871734),(3,995415378846400626),(6,557138307605500927637458174096),(7,326705636228948679571119993354664251891852),(8,1058472921126355058),(9,1135030266030391389),(10,174),(13,6899870500373311791134),(14,102816619053134),(15,6936818032816577257612),(17,16174759991),(18,1491059),(19,864778000343892001),(23,1008911880117485601),(24,1053960524197716082),(26,450590),(27,124257364795506),(29,864778000343646241),(30,127008761258150),(31,102816082419832),(32,100065826226209),(33,12214255649),(36,299607786041985620508739362830),(37,12986944725439192760337),(38,9334903784442890092658),(41,123709890478110),(42,15771877406),(43,10588976087196683132960),(49,129207314800791),(53,14429937823),(54,12215115830),(56,41875063343124737692696056433512489110),(57,7933059316282608001174),(60,121510666289334),(61,127008291610783),(63,86745039536134485736423450),(67,123709756252274),(68,8855495628299160641650),(77,981870488727281691),(78,1040451924875927735),(79,240186966387719739778397323289),(80,1013428127752511641),(81,16443408573),(82,118208171581473),(83,76472638710391065552306209),(84,29079742750146929419105613692732178458),(85,8892389116448593272946),(86,124259512541298),(87,708167596012793995236951728150),(92,8302003200008452776086),(93,9298127373940984610849),(94,118761685950647),(95,128655344058510),(97,4206308057702352912456),(99,1035946125620854898),(101,10551947481160811274251),(103,123709487775768),(104,264946977058585738679398121486),(106,86441553675610017862246425),(107,131956899332279),(110,12214755361),(111,104579868404599722252656671),(114,15100510328),(116,16107659376),(117,5111721883151140974732571075592214),(118,1884215),(119,309521583996838996413585424416),(120,132501755363358),(121,1008911880251703329),(122,1008911880251441185),(123,34155733468823776722993184),(124,118209782366374),(128,15168135282),(129,96721149803507756529279007),(130,16912449651),(135,134154512719986),(136,968380033428308121),(137,1753143),(139,14362787999),(141,864778000343957537),(142,1013429227600052344),(145,864778000075456545),(146,12953460881),(149,343043510136423217708594222858142960844814),(152,9298113891732022509682),(153,34155069282443883503108113),(154,1008911880117420065),(155,1010265462141132823407404638240),(156,106115557032093),(157,8670983145520625279090),(158,1008911879848984609),(159,14228750536),(160,119311441690777),(161,16107061360),(162,788217356501598353),(163,9003060573691461648498),(164,123707340349597),(165,1053968771071795320),(166,139103657451640),(167,123709286916303),(168,37783101309053012942479389),(169,103366643654770),(170,15100985468),(171,134152365236338),(173,127005875200114),(174,94905288935630121780789279),(175,8301958157414907936913),(176,1058472920723611762),(179,106390084357094681826557981),(180,123709622509772),(181,34458075451054643992690728),(182,4685689757393953241241532473016346),(183,1040455223410811022),(184,542281209391555010140188172302),(187,1058472920454709362),(188,1085494515534733454),(189,12081004712),(190,1040453024387555530),(191,121510733349021),(194,41875428490870181241535359303859560462),(196,8302025743848803926161),(197,70730241089731879131857010),(198,1040432131384664214),(200,1058469621383405766),(201,309519165923766794971609792538),(202,500915584819735427168524935864474682204208),(203,69823841746828046554751146),(205,15705358442),(206,4543799551108154024646519560601626),(208,62569475050789542951002254),(209,104576031409769848825667615),(210,13892845727),(211,70730683825120790693068942),(212,127005875232882),(213,8892375605647496257672),(215,15503646784),(216,8633913997743868960919),(217,123709286916241),(218,864778000343236641),(219,1035946124077424754),(220,8670983143871089336518),(221,1058472920723677298),(222,4361238044940791857438637930659872),(223,132505379938511),(226,103366643630194),(227,995414828620832910),(228,63475689912756135013843058),(229,8043618185727237677083),(230,1753174),(231,297137347494716231541116469282),(233,4482848325663525781442146834940040),(234,4361171201015443564451645343662094),(235,8670956121173276180594),(236,16107430000),(237,34458075464566542386470955),(239,118761685704818),(240,85766269313055),(241,1013428127752462486),(242,12952952865),(248,1085496714558021798),(250,123709890822301),(251,18136064199188913963876374),(253,14315123814493904920648),(255,8264938578374802260001),(258,1040432130981044275),(262,1017933926738837618),(264,8523373161384681005198),(265,1032479775902164654429017956383),(266,3579082724898160984081),(267,8892389116448727556210),(268,224852409663494),(269,1080969475833340048),(271,8302003222002040750194),(272,711652309981650974),(273,1135037413930401981),(274,1139535512979595432),(276,1013428127551553686),(277,12148170866),(279,102816619585650),(280,12282388594),(281,12550824050),(282,109412398870107956041179215),(284,129205167079578),(285,4427745561524495106099),(286,4594116865210905763658227894359473756846702624),(287,986406528176308338),(288,1085494517682331793),(291,927820696128839695),(293,131956831871073),(295,123159866613912),(297,1085494515534741673),(299,8855491084563197567006),(301,1008893187614244897),(302,127008022913138),(303,1072108970650359255324858507286),(304,15503646887),(306,103916131229862),(309,8597025012095827361942),(310,571983612040409045366091284506),(313,100615783194655),(315,1013393482733314071),(317,1012669107979486760398422941730),(318,68010047315124624955744400),(319,8302021240799134081227),(321,2535585955985303166299219354181646),(322,19647258430245742634549270),(324,1581239),(325,309519165923789306921090277405),(329,69823546729544850863652978),(330,105565532897432),(331,1040432130981847154),(332,1747451636638908488),(334,1085473073916936225),(335,8855419053355559501905),(336,1837523629186318408),(339,1013431426757615773),(340,968391028141899890),(341,711652310518538270),(343,8892389088408227872910),(346,98967926169768),(353,138553901154425),(354,213857293385734),(355,116562259992721),(356,1058466321506164911),(357,1950137255880548374),(359,72844680538322124993282214),(360,869297544567799922),(361,120410953375858),(362,134704470073458),(366,47521746761534239977301491585189666840),(367,14351814606019314769930),(368,138554908549309),(369,134155586650226),(371,309519165923793816569373777949),(373,65289410557456870878118033),(374,15052993577442018426905),(375,134154512908402),(377,1753281),(378,102815746965618),(379,10671562897),(384,126456119107681),(385,842274846687944858),(387,129208120270962),(388,15052993577442018517068),(389,194621209362531),(390,15705333875),(391,1013431426891849943),(395,1040455223813529757),(396,132503232192687),(398,10551803340134145040398),(400,990912328974418034),(401,7933018773990558343304),(405,1058472920723415154),(406,124808731189362),(409,10671497359),(412,72846451511323793389117610),(413,118211795902578),(414,13355924648407215857675),(415,14698569842),(416,13577312602188029632529),(417,34155733468823776454246414),(418,8523382168583667310797),(419,13892722831),(423,8855495628298892206194),(428,869297544567668850),(429,871566008315838952282819870752),(431,14430134386),(432,37783396411922745173442592),(433,5111711971772808855189187672096916),(435,1017931727581134962),(438,12885844032),(440,35726755085634031725437986752489283615),(443,15436824666),(446,12322906976431257542726),(448,837753097937174585),(449,15436898419),(450,1135031365140103282),(452,842273746773524594),(458,711652308370792478),(459,37783396411922195417628704),(464,240188176272882659873069162527),(469,711652312061845537),(470,86441553801713007995387935),(471,309512515282083774287235506198),(474,7933041309580948373537),(477,1008923428546789520),(478,72543814295617704243101838),(481,1522279351986061395),(485,8634067138824910782578),(491,87421443293329),(494,87971601817753),(496,1085463728604979342),(497,116009215451286),(504,138554908549300),(506,1053962173465280654),(509,29319845736439718850330655),(511,120960977182834),(515,124259512311922),(522,134153036587122),(524,1135031363327901810),(528,118208238706830),(532,9298176929482153582706),(539,8855301933380122583070),(540,1135031362992357490),(543,846779546565165170),(555,842274297670320242),(557,1098993770350174322),(559,1040449725315604594),(565,8338770595064497520754),(569,309512515282083774287235506190),(571,15503655095),(572,11806956639297712128032),(573,1040455772025577647),(574,1035951072483721249),(575,27506087995559712257204238),(576,986407080079573106),(577,12987016787981636993041),(582,10552217703737335218207),(583,15772115115),(588,13892837519),(594,16375799922),(595,15705358563),(597,7932928700348474990728),(598,15033966688),(604,113810125045910),(605,138554908508349),(607,1753203),(609,1080990919330308294),(611,1044962121573064870),(615,11409866894),(616,1277980),(621,105565331324985),(624,1884275),(625,37783211944481459865616416),(627,129205166981262),(633,12684992654),(635,13825368142),(638,12214255646),(639,1878069771875745852),(640,15033327712),(641,37783211921949166198521888),(642,1085494518957351078),(645,1080990919330029743),(646,2398346975798534291481),(647,1135039063399415980),(648,8670811988390866919538),(651,1080990919330046118),(652,124259512279154),(658,118209849516146),(659,7933045805483725889684),(661,1040432681274695833),(663,15167873138),(664,1017932277471658098),(665,990912328974811250),(667,118207567044691),(670,842273747041992818),(673,13724918087124272185396),(674,846779546565034098),(677,138554908508340),(688,15053083658781287170102),(689,8523287577596651708530),(690,100616455315570),(692,1058442131310518414),(693,11812520078),(695,1058466323049865370),(696,1020099166546597742856454406176),(698,8634062633025789968498),(703,12987070831177367224352),(705,19647110820264355939172366),(707,8117288054694580789388),(718,106115422871725),(722,15089887040847405711394),(725,3547451),(726,116010759012502),(727,1040449725382910154),(735,12987016787981637378080),(737,3383583),(741,36269877760486248263516184),(744,3187043),(754,3416379),(757,14362476560),(762,3547457),(763,7969961801733878521992),(769,9298167939323516395550),(770,1062978719843836079),(773,3481935),(775,37783211944482009621430304),(778,12550774955),(783,3514715),(788,8670987648019868377263),(790,24181431311140196295327758),(795,12550840477),(801,32342381650910976496230442),(805,29319845686869884500394006),(809,134702725243050),(811,824254950418817166),(812,112736502093620529255030818),(814,104576695564619044209549341),(817,34155069322960886986653713),(819,3416445),(820,127005875388566),(822,1040455773099507895),(828,57128644878783260614418486),(832,15436611648),(834,9298140877039728304144),(860,13893165238),(865,14362574876),(870,1008911880251736097),(904,32342344752912628957028366),(906,1711489362825216060),(907,932346290217803935),(919,12215091228),(932,1008923976758140986),(936,15436562490),(957,14362984526),(960,10200997912),(962,15436726350),(968,14631485530),(969,66498483964537087903039633),(970,37782510941182860168790047),(1016,127008023109787),(1019,16108011632),(1022,1884374),(1024,1884342),(1028,118761685926041),(1032,10551947470165694996502),(1034,15436873824),(1036,532377691032703401500782886926),(1039,10551947470165694996494),(1044,1059731987518848873676346228762),(1046,12617998506),(1051,1080990919330291919),(1052,126458870571104),(1053,1058466873409683663),(1054,15704965226),(1062,12885614656),(1066,86441775180659589822799886),(1071,16107880560),(1072,15034138720),(1075,1491031),(1076,1753270),(1078,1008911880251637793),(1085,138554908508345),(1093,1139513522008596634),(1094,968361891486441614),(1098,3514721),(1103,3383643),(1109,15436333086),(1110,16913186940),(1111,13825917006),(1113,138550679928919),(1114,1040432131183337622),(1116,1008923976489705526),(1119,14362820666),(1120,14362591262),(1121,123709622239385),(1122,12215107614),(1129,120411020517559),(1134,12886392896),(1135,15033876576),(1137,120410952958111),(1140,711654512695975969),(1141,29319698112943135964528654),(1142,3416411),(1144,1950094376806318112),(1145,24181431293125797785845777),(1146,1085494517078286505),(1155,14430150809),(1158,3481969),(1161,3383659),(1168,102816753819802),(1173,1134993975368638494),(1174,55616786528941771532173456),(1178,70730683825120790760251596),(1183,14020088508102268911676),(1185,1035946125889749142),(1186,1013428127551529110),(1193,118211594494102),(1197,105565532823704),(1209,264946977058585753522872246294),(1211,127007620407462),(1217,1040432681274695830),(1220,29319698112917294823981078),(1221,29319698112917294823981070),(1222,119861063303371),(1223,10551803340134145040406),(1225,1040449725517127830),(1226,12765709902292852490266),(1231,8265069192108837552161),(1235,1085494518957400233),(1236,12987052816778052313120),(1239,869297544366366874),(1241,11806479192865622130720),(1245,1040455773166624934),(1246,120960977617053),(1248,1040449725517127703),(1250,11806479192865622065184),(1257,15436529779),(1259,14631223386),(1263,118210050842790),(1283,990895282853224588),(1284,118211594076231),(1294,16912924796),(1298,118761684885575),(1300,118761685827735),(1310,127008090284239),(1311,12617998487),(1316,123616834470152191827386402),(1317,10551929453568162258958),(1326,100616455323807),(1331,101716571013289),(1333,12483739706),(1335,1013397337601654926),(1336,981868288160776281),(1347,12987016787981905813536),(1348,1053944579802652841),(1358,114910240571529),(1359,1058472916629209118),(1360,129203220455454),(1363,8634098642579275219111),(1364,8855364996965891448886),(1368,15385147569556775731260),(1369,309519165923789313519502458912),(1370,100616052662429),(1373,70730646931632093518160014),(1378,9298240006267967332527),(1387,124806650757288),(1396,132501755133982),(1398,1040432681274720431),(1400,1040437628540108969),(1402,8523364137141049614495),(1403,8375664084311025746090),(1418,1753191),(1420,127005942538415),(1423,16107618416),(1425,8634008573885262643345),(1427,70730683775565250262589585),(1428,981886981401468955),(1432,16107069552),(1433,9664618512),(1437,8265109735504090431638),(1446,279806791223248854758038175773),(1448,118210050850999),(1452,1753209),(1453,56825306493165181198278796),(1454,1058448729051619482),(1456,8486367051903113371681),(1462,11812552846),(1463,126458467917914),(1466,1085468127255675049),(1475,702645114417717281),(1497,8265123235304366096417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c19ac0350085 0x1e0402141278512 0xbba093c1270512 0x10a121c24d0486) (w 0x33c353424d8aa6 0x49e09384ac869b 0x49a1aac54d0eb1 0x164c25641278b26)) (q (w 0x2414884aa86af 0x2cc2044291824e 0x281c5ad81d300ce 0x234037817b002e) (w 0x49c059c305051e 0xa4409c82910232 0x2342404125824a 0xa4614483348273))) (q (q (w 0x4941ab812109a1 0x23449641258522 0x154c12d429182ea 0x164c09282890086) (w 0x96e2a682ee824b 0x43a19ac08f07ad 0x4442a5810f86be 0x4942c6808f0552)) (q (w 0x1141824365824e 0x43c05a829104a2 0x22341b2828f00b2 0x49404781110232) (w 0x52022c1e5024e 0x1a1434340b583ce 0x19fc09786be8223 0x2d843dc4125970e)))) (q (q (q (w 0x7b40cf82b4824f 0x81c00a412f83d6 0x36c05380ba83cb 0x1b34079808d07a2) (w 0x2c19140a7808a 0xd8a05dc46f02fe 0x149c05d80ff048a 0x3cc08c806f07a2)) (q (w 0x15cc022886d0d9a 0x11436680a701b6 0x46c2158808814f 0x26f205dc3d1008a) (w 0x29c1e880bb08ce 0x4d2053c11911c6 0x294022802f066a 0x11409280ce8177))) (q (q (w 0x23c1f180a0819f 0x2ec0528119019e 0xccc08c8420811f 0x1141da408f811e) (w 0x5a405e40a1811e 0xd8a052c3b30366 0xbbc03a805f05aa 0x162c19d840900c2)) (q (w 0x46400381b302d2 0x2841d980a7008a 0x1d405280dc80eb 0x17dc05c8a9c80eb) (w 0x9c2158119011a 0x23c02280750246 0xdbc1b9858680eb 0x3d42a6825c8143))))) (q (q (q (q (w 0x11403a83370652 0x19c05040a5811e 0x29412680f48143 0x2960478075008a) (w 0x1b3408c80a10819 0x28602280f30282 0x29405080910499 0x23c03a80f301ea)) (q (w 0x23420540a1808a 0x1d407980a50142 0x237203ac045011e 0x153407a40a1835e) (w 0x2440768042814b 0x50451e82c70552 0x23c43680f30752 0x49c2aa804500ea))) (q (q (w 0x21b41d48141147a 0x114047807501e6 0x10404882a88173 0x4a4344855d0aaa) (w 0x48c0a7842b147a 0x1d41d8808f008a 0x10ac51e88ab0172 0x23c02283b10246)) (q (w 0x28f434080b900ea 0x2e41d881230856 0x106047804500ea 0x1d64a2831f1451) (w 0x10ac05cc49f03ea 0x464091886d004e 0x7840da40bb808a 0x1d402981f5017b)))) (q (q (q (w 0x1040228119093e 0x114047847d011e 0x5ec172859480eb 0x2410781ff140e) (w 0xcc0278051038e 0x4fc00c8119002a 0x10405d842d084e 0x11403a842b0d9a)) (q (w 0x5cc174404f811e 0x281c019800f02ea 0xc4423a80190342 0x3c0b480b8801f) (w 0x3cc08d858b0b1e 0x11408c80bb009e 0x1dba027c041011e 0x12ec25240518756))) (q (q (w 0x5a400c80c7140e 0x29c003849f084a 0x464020858b009e 0x23c07981230236) (w 0x11f203ac4e1008a 0x127a05cc08f008a 0x138400380b90856 0x29c08c804f00ea)) (q (w 0x19c3c9404f8082 0x1bc4838409027e 0x1140524075811a 0x4fc1b4817d000e) (w 0x241c04780a703ea 0x10b41754007809e 0x5414b824c814b 0x3f421580f50a9a)))))) (q (q (q (q (q (w 0x4fc003801900ea 0x23c0228119014a 0x1bc0278907011a 0x21b4215800c800f) (w 0x23c0228119000e 0x47c0294007811a 0x6d421584d1093e 0x11408c80070d9a)) (q (w 0x14a003c041011e 0x46424f8317017a 0x13c020808f008a 0xde40ee850e801b) (w 0x281c2a6801106ba 0xa9c00c858f001e 0x162c006816900a2 0x1c079811b0246))) (q (q (w 0x29c0478041009e 0x3ea003c0450232 0x7a006c07705ae 0x1c08c801705b6) (w 0x11443686cd01e6 0x12ac0cf81d2801f 0x3407e817b0012 0x46406c808d00de)) (q (w 0x21b436680f3000e 0x1ca006c00f008a 0x2409f817b044e 0x364046806f05d6) (w 0x3400c81410646 0x3cc366886d001e 0x2600380450232 0x2dc038800b03e9)))) (q (q (q (w 0x19c034805d093e 0x23448384090366 0x162c00380450232 0x9a005c0090856) (w 0x464215800b04fa 0xd7a005c009008a 0x932006c4090a9a 0x114028800d012e)) (q (w 0x17412d400d8016 0x57c02d863707e2 0x1c06c800d02d2 0x2408d80510b16) (w 0x26022800b0246 0x22005c01b0029 0x20f2003c00700d6 0x25420440098512))) (q (q (w 0x82400a400d87a2 0x5e1018014801f 0x5200cc59d0029 0x22400a401b8302) (w 0x9e5768014803f 0x52020c1830029 0x63400a40458a22 0x1460d78728809f)) (q (w 0xeb2029c12f1305 0x24b202bc45100ae 0x8c445a405b82ca 0x23aa034c1b100bb) (w 0x14a037c3f907fa 0x91a029c187031a 0x1fb2038c02107c2 0x61c03885890506))))) (q (q (q (q (w 0x3d43ac801506f6 0xdb401287b30f82 0x14a039c1070a9a 0x18420c40758042) (w 0x3e2030c30702ee 0x72c45f81870462 0xf8203bc023019a 0x1d4c33e80d10042)) (q (w 0x2c642288061042a 0x22fc535875b030e 0x18419340898e9a 0x61c58c847b007a) (w 0xe5c46f403d860e 0x23743a08a1d0582 0x4c03880d080c3 0x2822038c37b0fbe))) (q (q (w 0x4ac0c281e70362 0x41c2c1847303de 0x25ca047c26f06f6 0xf8403e868b0222) (w 0x23c010802900a6 0xf40388551039a 0x1840c381af1632 0xdec2c480770112)) (q (w 0xa600a802300e6 0x734083855101e9 0x172014c029000e 0xb4086806180fa) (w 0x1744185833d058a 0x244c44a89a90532 0xbe42f685f30b86 0x2c6401e826f0f5a)))) (q (q (q (w 0x1e9c37f837b097a 0x11643a582c10f66 0xd8400a87b508ba 0x275c2c487b50582) (w 0x2ecc3b087b30e96 0x41c03980290f4a 0xb603e816c8053 0x14a014c58f0051)) (q (w 0x8140ae40718072 0x20442e285e5075e 0xb606682c1005a 0x1f404281770399) (w 0x79c01e806880e7 0x83c0c38b190b12 0x1de016801480d3 0x15341b687590fda))) (q (q (w 0x52044c0250b12 0x8403e808f80a6 0x1d7403b878e812b 0x16240148747115e) (w 0x296044845f00ef 0x1860c3806104bd 0x163c3a687490afd 0x2c6413780610c5e)) (q (w 0x1d1405280150eb6 0x22b2030c0890b12 0x29400a81af005a 0x264a030c58900c2) (w 0x8423f83bf011a 0x16bc1c6824f0692 0x2361928a3d126a 0x1f44c483af0f85))))))) (q (q (q (q (q (q (w 0x50419d84db1326 0x2341c883a7037e 0x33451e80ab081e 0x270432540a58b1e) (w 0x23422883bf0722 0x28f42078763033a 0x2942c78771019a 0x22451e80ab14d6)) (q (w 0x1de03080770b12 0x22603081130e4d 0x1cca046c7950f81 0x2141d740a58f2a) (w 0x22cc04680a504ea 0x1dbc02b8762810b 0x163c04287290ee2 0x22403081cd0b12))) (q (q (w 0x15343d9405780ee 0x1de22f879080c3 0x15c014877d00c2 0x267a02bc05713ae) (w 0xa72042c1070b1e 0x15c04281070482 0x15c00388690052 0x15e04b80528053)) (q (w 0x15c010809703a9 0x2cc41cc84bf030e 0x140427b8085802a 0x5401681048113) (w 0x940148088811b 0xd0419881ce8113 0x160c15e82bb121a 0xe7447981330b92)))) (q (q (q (w 0x91c348881f03fa 0x232052c705019a 0x9404483550b16 0x844c5406180c2) (w 0x1f0434883bd0746 0xcc02b4089881e 0xc940668089002a 0x12fc59887b3147a)) (q (w 0xd5403080290a9a 0x170c246805280af 0xbf42c185ed0042 0x644186408d819a) (w 0x28f41928837023a 0xa402b854d097e 0xc940dc405780c2 0x15c0124061947a))) (q (q (w 0x29e00384be80af 0x50a02bc36d00ae 0x18ba055c0570052 0xe041ad80b784be) (w 0xcb41a581bc8173 0x260c45a87530a2e 0x2ee0c3875902ee 0x2ec03e80910171)) (q (w 0x1d3445f8015030e 0x8f428e40b98e8e 0xc242b040bb8732 0xaf415d80bb1492) (w 0x113c48685ed08f2 0x192c4c485c90b86 0x33412a84bd1022 0x1d400a40bb8732))))) (q (q (q (q (w 0x3341a5862d00eb 0x73403a806e817b 0x1f405e87df02ee 0x1e343e083990176) (w 0x732037c7cf0e0a 0x2e4037855104ba 0xc1c1af853080df 0x68c512837c80eb)) (q (w 0x23b430580750fbe 0x26242e285c9081e 0x33443488df1022 0xcbc2df407594d6) (w 0x227c305862506fa 0x185c1e181a30c3a 0xac16f821903f6 0xd2c1d0862d089a))) (q (q (w 0x1d403980830fbe 0x219c3e787050e82 0x33445788df0732 0x9ec150402b94d6) (w 0x15b420f8571050a 0x26242e1844d089e 0x1d606688110c96 0x68c2df89a90185)) (q (w 0x17142e188ed0c4a 0x154c21182dc8107 0x227c06f840c8173 0x16fc07b86250636) (w 0xe8422780830172 0x1f40bb873b0696 0x154c39a86fb00ea 0x219c53583990056)))) (q (q (q (w 0x1bc46f88af10d2 0xa0405b85be8057 0x1be3d986a514e2 0x61c037809100b9) (w 0x145c196881880bb 0x14c4c188b50042 0x540c3805d00fa 0x1e943c889d7053e)) (q (w 0x52015c02b0efa 0xa4015405d869e 0x972015c0ab00ae 0x78c14d406f80ae) (w 0x22d428b8a89065a 0x1d60c38983031a 0x1bc45f4083802a 0x1d604b807480df))) (q (q (w 0xa4016858b115a 0x1bc02b802b0022 0x4403a402d802a 0xa40168791002a) (w 0x552016c0570056 0x622037c74100fe 0x1f446181630552 0x1bc06a88110d66)) (q (w 0x21a44578741014a 0x5443a14075819a 0x154c00086bb0b16 0x1e4535834b00ea) (w 0xb441e89d7115e 0x12f4055802b0022 0x117c42f401180ae 0xb622f88be8057)))))) (q (q (q (q (q (w 0x1d6014805700b9 0x120c04684130329 0x243425e81fd0746 0x11342e186250b92) (w 0x2c8c348407987f6 0x61c22f81cd00f2 0x1e600a87df0f9e 0x1e4057809510a9)) (q (w 0x44015802d0f82 0x1d4083802900ae 0x154422f81cc8057 0x4402b802b00f3) (w 0x23616080e48057 0x8403e80530e45 0x170c40f881100a7 0x1e404684790bda))) (q (q (w 0x4402b802b005a 0xae008805700ee 0x262a016c033034d 0x154c010867b0746) (w 0x1ae458f8089077a 0x52019c8df081e 0x1ae4019802d805a 0x275c0668869147a)) (q (w 0x136c23981548067 0xcc0b788c30042 0x1ae451e84c3060e 0xa44eb886914d6) (w 0x284015801100ae 0x4400388be8023 0x57411d85768057 0x191c48985ab0cca)))) (q (q (q (w 0x5428584a1046a 0xb0427c819308aa 0x217c3ef858b0fda 0x7343bd855110c2) (w 0x33412a812d000e 0x4402b802b00ba 0x22c45a40298052 0x1c01487908057)) (q (w 0x1c43440298022 0x1c01488688067 0x2c9c00a40298022 0x17aa03bc86d00af) (w 0x1d4094800700ae 0x10a014c0110052 0x73401480578abe 0x7344268011000e))) (q (q (w 0x5c2008c011000e 0x1f04123839b07a2 0x153425f84f71666 0xdc43f640298022) (w 0x61c2c48b1903ce 0x11742494075841e 0xbb409b40798726 0x172c03c82790b4a)) (q (w 0x1f0403a8014811b 0xa42a684bf0eb2 0x13dc0128085004a 0xf400a40298a02) (w 0x85c43480290b12 0x17201ec0290022 0x21a201ec03d0052 0x4401e805d815a))))) (q (q (q (q (w 0x15ba01ec029060e 0x61c45a85ad00ca 0xf4031c01500c6 0xf40b080250022) (w 0x23740d7803d8022 0x474469403d807a 0x234c008406586a6 0x1004160826c80eb)) (q (w 0x111c22187ed0182 0x19403a830f0b16 0x1534008803d0eb2 0x4201ec025097e) (w 0x17401e83070a32 0xf6008803d060e 0xf601e88dd035e 0xcac019405d814e))) (q (q (w 0xf602e8011007a 0x263a02ec4050b59 0x17b42e1831d00a6 0x14e3ac82bf08f2) (w 0x4da014c0a70051 0x1e44d482a10836 0xa6014836c80cb 0x94008809d097d)) (q (w 0xe441a240298052 0x1a400a40758282 0x1e623883fe80d3 0xcfc118802b0391) (w 0xae00a8b191512 0x216014803d0022 0x25604280230e81 0x2624317825911e1)))) (q (q (q (w 0x1acc09c840f0b7e 0x1b4c06282bf0a1a 0x21a41cc87410eb2 0x189c1608ab08143) (w 0x112c2388a870fda 0x1f043ac80a107fe 0x2543f2878d0fbe 0x41c07a80290022)) (q (w 0x1aca04ac085007a 0x31404f898900ea 0x40a03aca3d081e 0x1244216862f0bea) (w 0x27e207844b02fe 0x21a416989c100e9 0x1fc08440758e82 0xb0404f83210182))) (q (q (w 0x264c03e80790fda 0x1d044348a3d05a6 0x21404a80750da6 0x41c07a87590f82) (w 0x97203ac0110052 0x1e603a8b590052 0x21a203fc5530005 0xa4008807f00f2)) (q (w 0x21a2014c07900ea 0x21446e407580fe 0x1c400a40298052 0x35c2c7802880e3) (w 0xa203cc03d061a 0xc3c149407f8b16 0x9a2042c46108c6 0x8c4087818b10f6)))))))) (q (q (q (q (q (q (q (w 0x2141e58321012e 0x14c04386d2812b 0x1fc04a81cd0aa2 0x4403c8029007a) (w 0x21c01d403d835e 0x44014803d00f2 0x14c361403d820e 0x119c029c1cd0aa2)) (q (w 0x4401e809d0052 0x2741ff805280ff 0x4401e807900fe 0x21c139403d835e) (w 0xa40088079007a 0x1202029c025007b 0x42403e82771186 0x21419080c100de))) (q (q (w 0x21a453580750006 0x44029803d0052 0xa621584808023 0x4601e801111b9) (w 0x21a2029c27f0a65 0x214029406f8006 0xcc0084079947a 0xf62708011807a)) (q (w 0xdda03fc0110ea1 0x5344004085819a 0x1ee2043c0110fda 0x442a7858b0602) (w 0x2560088801010e 0x542b4865702f5 0x21c04a82c2813b 0x9bc29240878022)))) (q (q (q (w 0x1f0410985ef1366 0x25616087b30b1e 0x8dc0f981f902d5 0x17942f6815d138a) (w 0xebc40885c50b86 0x27c03e80c6813f 0x95404a87e50143 0x1ecc04387cf0022)) (q (w 0x29601e837b0eb2 0xa944d981db1389 0x170c2f285ed02ba 0x29e06682c10b8a) (w 0x189c2bf840f03bd 0x2ae3d987c10426 0x8a204ac0950eb1 0x87c056c38b06a2))) (q (q (w 0x29c08580210156 0x2543f2809f00fa 0x1f3c01e80a50f1a 0x1ecc066880104aa) (w 0x4404387590582 0x2dba04ac0110ffa 0x20e2052c751019a 0x2dbc055c2c1072e)) (q (w 0x2de3a8858f015f 0x1fdc2a787c50141 0x2dc2a787ab04aa 0x21c04a837b0ea2) (w 0x2b2050c011007a 0x29c10f810b0042 0x1e143e2809f00fa 0x2dbc12a87f70a9e))))) (q (q (q (q (w 0x2843a880b7015e 0x2540438011014a 0x1ff40088801007a 0x13fc2e240958022) (w 0xb041d788110ace 0x187c06f8384813f 0x27c03e882906ce 0x15cc2c787f709f2)) (q (w 0x27e2a787ab0582 0x2ac04f80310f09 0x66c0a5854f0f56 0x4403f8085094e) (w 0x1ff401e8095010e 0x21600888010022 0x15da04ac0c1047d 0x1ff204fc4b30962))) (q (q (w 0x21401e8011012a 0x63c0e1808c812b 0x189415189c5046e 0x17142e185e50bda) (w 0xb04084828503ee 0x250a046c7050f9e 0x9541bd808d00fa 0x14ec307408d85a6)) (q (w 0x1204087844b081e 0x129c04b81d71076 0xb04046878d0a32 0x1c5409d408d85a6) (w 0x83417784a70a76 0x179433382a3043a 0xdec4a140a185a6 0x294029878c814b)))) (q (q (q (w 0x42403e8481061e 0x2343e080a10b8a 0xd32029c2d30582 0x424140807d0052) (w 0x2842f785c51366 0xb042a783010f72 0x1fc04a87fd00a6 0x214043803d0022)) (q (w 0x15fa014c0111002 0x23b4312843b0a6e 0xf622885c50b86 0x1a02029c24302f5) (w 0x1ff2014c0110052 0x4601480070022 0x4a014c0070ff9 0x12b41cc864b0b1a))) (q (q (w 0x7040e880b28027 0x82c0f581e90306 0x1a440108159002a 0x2d34331862d0e5e) (w 0x2043ef86b30696 0x2ca41cc801300e6 0x21a453589d7163e 0x12b40118553115e)) (q (w 0x2872009c5930512 0x2aa2039c4510b1a 0xa2439980eb0b22 0x19203fc1070b1a) (w 0x227c00286250432 0xf44ca80d10196 0xd2c2c6874308a2 0x1d0443481770e76)))))) (q (q (q (q (q (w 0x164c399807f00fa 0x1cd40e5872d0e62 0x1614480130df6 0x14009c2890049) (w 0x1cbc06d8574800b 0x6ec1cc80090516 0xa244348b1f143a 0x1425685910b1a)) (q (w 0x15641448a6b0b26 0x1ba01ec289115e 0xa24002803d0026 0xbcc1af8992800b) (w 0xf6009800500fa 0x103c14480730921 0x170c3128357147a 0x21a400187311022))) (q (q (w 0x1c9c0098005007a 0xb2c31740038512 0x112c1f384910422 0x28f420787f10642) (w 0x12b4169899300fa 0x4c00282f300f2 0x12240168088807b 0x154c3f28325147a)) (q (w 0x2ca41ab8837060e 0xbcc00185530046 0xe0028013007a 0x1c0e6828900ad) (w 0xe14488010006 0xc14484fd006a 0x1615780148007 0x52009c2010029)))) (q (q (q (w 0x299c00a402391ea 0xf63148014805b 0x5202bc7170029 0x2bd400a4065954e) (w 0x1ce57b801480df 0x5203ccb750029 0x181400a407d96ba 0x206129801480ff)) (q (w 0x52042c2cf0029 0xc6400a40878a56 0x2361f080148113 0x5204acac50029) (w 0xfc00a40a1832e 0x2960f88014807f 0x52053c0a90029 0xb2400a40a98672))) (q (q (w 0x2b60bc80148157 0x52057c1450029 0xf7409a401595e2 0x4d417b802e8167) (w 0x2de07084b8805f 0x2e600180111255 0xccc08c80b30279 0x2ee00180108167)) (q (w 0xd600180110069 0x22aa05ec499017d 0x205205fc0030022 0xd405f806d0496) (w 0x1b601a806c8183 0x30e13780870729 0x156001801100a9 0x1b4062c093011d))))) (q (q (q (q (w 0x32e06080550932 0x32c18680d70049 0x117c46040cb8182 0x4406080cb0db6) (w 0x1b4066c0350006 0x30406580cd0352 0x2de04980b68183 0x2ce05980930229)) (q (w 0x21a065cabb07e9 0x3cc1a3809d050e 0x1dc08c80b310da 0x1de00180350086) (w 0x21e01a80bb09f9 0x19c4ad819900a5 0x29bc27080570aca 0x2fc24c80930972))) (q (q (w 0x14e0608003010e 0x27600180111181 0x18602980c100c2 0x184059c4990189) (w 0x15aa030c08700a6 0x3bc0f78437068e 0x162c37b82570582 0x4437a86dd0de2)) (q (w 0x6bc13080c10006 0x2f40308053010e 0x14c043826100c2 0x276003809c8183) (w 0x98403080bd0182 0xd402980c10086 0xc00886da80a7 0xc040434061806a)))) (q (q (q (w 0x2ba400180110dea 0x30602980030022 0x12018c0310195 0x19c2b282430036) (w 0x126404984b900ae 0x1405b8030800b 0x1384060849900a6 0x21c0318031810e)) (q (w 0x140c2c7860280af 0x15c06186f70582 0x440d786dd0172 0xc402985890006) (w 0xc404380b3010e 0xc344dd84be80af 0xc4043826100ae 0x160028a9e80af))) (q (q (w 0x22c110857f15d1 0x1bdc37382310cd2 0x26cc2f988950b12 0x9bc0d786dd0dee) (w 0xac22f81cd08ee 0xc00880050b12 0xc4043805300ae 0xc0088005017a)) (q (w 0x14c018805704c2 0x163c03b4005810e 0x4640298031034a 0x35c1804005800a) (w 0x44374830d0dea 0xae030800300aa 0x15440e6825d1155 0x2ec01580610dea))))))) (q (q (q (q (q (q (w 0xc6c1a184f68057 0x102420681d9081e 0x98404785ad0042 0x12fc002824b0132) (w 0xaa018c02b004a 0xc4280405380da 0x15612580528063 0x14e02981a90055)) (q (w 0x1ee202ac03100aa 0xac0db8055162a 0xc401a80550e66 0xac01880528057) (w 0xc603680be8057 0x138401881b70ff9 0x25c0414031817e 0x230436d854d1542))) (q (q (w 0x4401580350dea 0x9b2029c0310006 0x1ec04c82bf0136 0x153425f87590da6) (w 0x14c0a48031035e 0xc403681a90056 0x1c460402b80a6 0x1e00180110056)) (q (w 0x2972014c0290055 0x1c014811904c2 0x1e01a802b0086 0x1bd4002854d00d1) (w 0xd400180110db6 0x3c2014c0bf000e 0x244038402b9366 0x2d6401a86db000a)))) (q (q (q (w 0xc00880290dea 0xac36e4053817e 0xae00380030dbe 0x225457482ab0095) (w 0x14c1ca802b0be6 0x1437186df000e 0xc00880290cee 0xc0284011813a)) (q (w 0x34c0574029806a 0x112427680788057 0x13c2d6866d15ae 0x294049807b01c2) (w 0x9840088007000a 0x146058829a8097 0x1bc0278a5d001a 0xc344d3866d0132))) (q (q (w 0xc03682610096 0x1c2708011000a 0x114c06480a6801b 0x1a6c35d8423057e) (w 0x1c9c39987410e62 0xbdc015808d04c2 0x4400380350666 0x2cec19340298052)) (q (w 0x13a429183bb12ee 0x8c26b828d134e 0x16b40bd808900f2 0x29423b8093009e) (w 0x9840088007000a 0x13c0288a5c8047 0x264037805d0812 0xc344d384c90cda))))) (q (q (q (q (w 0xa403682610046 0x440028003001a 0x1c2c7800709c2 0xd455a8042800b) (w 0xba006c1190022 0x163c00680110006 0xc40d48005000e 0x1d8a001c0870022)) (q (w 0x1640082890496 0x114117804d0b29 0xbc440084e1087e 0x16001848f000a) (w 0xc47481210015 0x2e16c8002800f 0xa006c48f0005 0x38c00140118466))) (q (q (w 0xa606c80028047 0xa015c2b10005 0xadc001402f8566 0xd630a80028063) (w 0xa021c22d0005 0xe24001404b855a 0x13e3298002809b 0xa028c6790005)) (q (w 0x20b4001405385ea 0xf601e800280ab 0xa02bc4150005 0x2484001405d89ce) (w 0x18e214800280c3 0xa034c43f0005 0x116c001406d88ae 0x1c6235800280df)))) (q (q (q (w 0xa039c0730005 0x2d440014077880e 0x1ee03e800280f3 0xa03ec1530005) (w 0x14f4001408393be 0x22611c8002810f 0xa045c9af0005 0x1514001407f80fe)) (q (w 0x24651f8002811f 0xa00cc0190005 0x894001401d803a 0x21604280028127) (w 0xa04bc3030005 0x11400140998ac6 0x26e1ac8002808b 0xa04ec2d10005))) (q (q (w 0x25400140a584d6 0xde01b8002812b 0xa053c1010005 0xfc00140a18142) (w 0x2be0e28002807f 0xa035c06b0005 0x2ac001401f803e 0x2c607480028157)) (q (w 0x1da001c88b0005 0x1de4e98005094e 0x1ff2059c0e7000d 0x129c2708231041a) (w 0x1e2002c00500ee 0x10e203bc083012e 0x13842c4823100e2 0x200400280ab094e)))))) (q (q (q (q (q (w 0x263405440058046 0x99c037824910f6 0x24c2ca805f00ce 0x114034837b007a) (w 0x138400e8231010e 0x20041448005001a 0x129c2708036800b 0x252002c801000a)) (q (w 0x197439640378b1e 0x439d86bb0e86 0x17c06340018e62 0x6c0168262808b) (w 0xac005805f02f6 0xac0ee8037001a 0xe0c03f804300f6 0x2004002837b003a))) (q (q (w 0x1ec4004005801a 0x1ff2016c0230037 0xb401e8383008a 0x1da002c01b000a) (w 0x6e3fe8801006a 0x200400d84e1010d 0x129c270852e8037 0xfa002c01b000a)) (q (w 0xfc40a3401b8a9a 0x21a451e84c706be 0x2242c6809b00ca 0xd7c434402d814e) (w 0xb42ca858105de 0x4c2016c005005e 0x21a451e835f084a 0x94017802d0b16)))) (q (q (q (w 0x2aca016c035000a 0x28744eb88af00a2 0xfc2a98075163e 0x2403280b30ad6) (w 0xbfc21c84d1095a 0x163404d808b0b26 0x2601782b90112 0x15d44eb84530c85)) (q (w 0x21a446f883d115e 0xbbc17183bf0942 0x1654001858109a2 0x94004802f0112) (w 0xe0d68035005a 0x11542a187050cb1 0x24fc2bb855304e2 0xbe417d8001013e))) (q (q (w 0x244c2fa861f0cca 0xd2c27286470c8a 0x22bc2ba84f913ae 0x237458f8a1d107a) (w 0x2314001858b10d2 0x2401782b90112 0x6b401a802d004a 0x42000c0310066)) (q (w 0x59a000c001004a 0x1dc435f87630c4a 0xe52580490b86 0xd7c51e82e105dd) (w 0x2bc008858910d2 0x260008005004a 0xb6128835f05dd 0xa5429180470355))))) (q (q (q (q (w 0x12ec18a89070446 0x3c01c835f05de 0xb40bd80ad09ae 0x400285890b22) (w 0x34012802f006a 0x94008800910d2 0x21a2000c02500a6 0x2600280010fe2)) (q (w 0x22e439982cd09c5 0x3e3a187310e52 0x3da016c0230001 0x20f445789d70696) (w 0x1034207831b11be 0x2c402f80670812 0x162c004800d0002 0x275a017c869005a))) (q (q (w 0x287441e88af05ce 0x134425088c50063 0x2c4011807d0a5e 0x2400680010096) (w 0x1f2017c02f004a 0xde01280010096 0x22bc4eb871111bd 0x23401088c5107a)) (q (w 0x21ec21a817500b6 0x10341f483f10982 0x16402b89530812 0x17c268852f00ce) (w 0x34000804b006e 0x16242c785910012 0xb40028025005e 0x1c256402d90d2)))) (q (q (q (w 0x1e01d84d10b26 0x1032016c0330059 0x5ea017c05f00ce 0x1400a809d0032) (w 0x13040178868802b 0x9401680b50a5e 0x2c7a00cc001000a 0xb8c00584a10062)) (q (w 0x5ec115804f0056 0xa426881e50026 0x240168019118a 0x9400f80010046) (w 0x13cc02a400b800a 0x86c267804102f6 0x2c01c80150032 0xb401280050012))) (q (q (w 0x734001800e8013 0xbbc20688c50a76 0x19c26882b90982 0xfc297801100be) (w 0x2db401480550042 0x163c00a8023016a 0x9400280090b12 0x55a001c001005a)) (q (w 0x5c0bd822b009e 0x1400480810006 0xe000802d004a 0x940018029000d) (w 0x6c02e40018002 0x413080d7061a 0x28c2524003800a 0x5ec04c83270626))))))))) (q (q (q (w 0x1b4026808f00c2 0x3e401a801d06f6 0x2840ad82610462 0x35c0018231000f) (w 0x242001c0050002 0x13140bd80a504ca 0x3401a830d134e 0x14000800304c2)) (q (w 0x9c03985048013 0x2405a8085002e 0x14000800304c2 0x11dc00380628013) (w 0xc2c480090462 0x12fa000c0050002 0x45a001c00100d6 0x6a2003c00100d6))) (w 0x1400080070006 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h73 h95 h97 h124 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1211,Z2200,Z3641⟩,⟨Z518,Z1413,Z2378,Z3906⟩,⟨Z721,(R u128 Z1650 128),Z2778,Z4007⟩,⟨Z948,(R (R Z1983 u47 47) u55 55),(R u128 Z3216 128),Z4106⟩⟩,⟨⟨Z300,Z1262,Z2241,Z3741⟩,⟨Z590,(R (R Z1469 u31 31) u61 61),Z2488,Z3928⟩,⟨Z781,Z1778,Z2904,(R Z4031 u23 23)⟩,⟨(R u82 Z1008 82),Z2028,Z3325,(R Z4122 u124 124)⟩⟩,⟨⟨Z380,(R u18 Z1305 18),Z2311,Z3803⟩,⟨Z618,Z1504,Z2636,Z3949⟩,⟨Z797,(R u98 Z1837 98),Z2978,(R Z4048 u124 124)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2070,Z3458,(R Z4139 u124 124)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1381,Z2356,Z3866⟩,⟨(R u73 Z657 73),Z1538,(R (R Z2721 u55 55) u61 61),Z3967⟩,⟨Z820,(R u34 Z1916 34),(R u59 Z3042 59),Z4069⟩,⟨Z1158,(R u98 Z2145 98),Z3582,Z4161⟩⟩⟩,⟨⟨⟨Z184,Z1215,(R (R Z2219 u111 111) u123 123),Z3682⟩,⟨(R u73 Z539 73),Z1425,Z2435,Z3912⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2787,(R Z4018 u23 23)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3292 127) 128),Z4110⟩⟩,⟨⟨Z309,Z1268,Z2254,Z3761⟩,⟨Z604,Z1478,(R (R Z2538 u81 81) u97 97),Z3933⟩,⟨Z785,(R (R Z1795 u67 67) u97 97),(R u59 Z2926 59),Z4035⟩,⟨(R u82 Z1012 82),Z2041,Z3337,Z4126⟩⟩,⟨⟨Z391,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3813⟩,⟨Z628,Z1513,(R (R Z2646 u119 119) u123 123),Z3954⟩,⟨Z807,Z1852,Z3001,Z4054⟩,⟨(R u18 Z1088 18),(R u73 Z2094 73),Z3464,Z4144⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1391 u123 123),Z2361,Z3875⟩,⟨Z690,Z1548,Z2733,Z3972⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u59 Z3079 59),Z4074⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3596,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1222,Z2224,Z3697⟩,⟨Z548,Z1437,(R (R Z2458 u47 47) u64 64),(R Z3916 u124 124)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),Z2804,(R Z4023 u23 23)⟩,⟨(R u18 Z982 18),Z2011,(R u128 (R u127 Z3299 127) 128),Z4114⟩⟩,⟨⟨Z335,(R u73 Z1277 73),Z2267,Z3765⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨Z789,(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z4040⟩,⟨Z1043,Z2046,Z3424,Z4130⟩⟩,⟨⟨Z403,(R u82 Z1332 82),Z2332,Z3829⟩,⟨(R Z639 u9 9),Z1527,Z2665,Z3958⟩,⟨Z811,Z1881,(R u63 (R u59 Z3024 59) 63),Z4059⟩,⟨(R u82 Z1107 82),(R u73 Z2103 73),Z3489,(R Z4150 u124 124)⟩⟩,⟨⟨(R u73 Z488 73),Z1395,Z2365,Z3881⟩,⟨Z703,Z1606,(R (R Z2748 u119 119) u125 125),Z3977⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3091,Z4078⟩,⟨Z1196,(R u98 Z2163 98),Z3617,Z1196⟩⟩⟩,⟨⟨⟨Z288,Z1230,Z2233,Z3733⟩,⟨Z557,(R Z1445 u124 124),(R u128 Z2477 128),(R Z3922 u23 23)⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2881 u55 55) u64 64),(R Z4027 u23 23)⟩,⟨(R u82 Z998 82),Z2019,Z3318,Z4118⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u18 Z1296 18),(R (R Z2297 u47 47) u61 61),Z3793⟩,⟨Z614,Z1500,(R u98 (R u82 Z2586 82) 98),(R Z3943 u23 23)⟩,⟨Z793,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4044⟩,⟨Z1058,Z2055,Z3445,Z4135⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u59 Z1351 59),Z2341,Z3849⟩,⟨(R u73 Z650 73),Z1533,Z2683,(R Z3963 u23 23)⟩,⟨Z815,(R (R Z1901 u69 69) u97 97),(R u63 (R u59 Z3031 59) 63),(R Z4063 u124 124)⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3524,Z4155⟩⟩,⟨⟨Z498,Z1406,Z2374,(R Z3900 u23 23)⟩,⟨Z713,(R (R Z1629 u31 31) u64 64),Z2755,(R Z3981 u23 23)⟩,⟨(R u82 Z910 82),Z1955,(R (R Z3200 u61 61) u64 64),(R Z4099 u124 124)⟩,⟨Z1200,(R u59 Z2180 59),Z3632,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1212,Z2205,Z3644⟩,⟨Z529,Z1418,Z2379,Z3907⟩,⟨Z722,(R u128 Z1651 128),Z2779,Z4011⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),(R u128 Z3217 128),Z4107⟩⟩,⟨⟨Z302,(R u73 Z1264 73),Z2242,Z3756⟩,⟨Z598,(R (R Z1470 u31 31) u61 61),Z2512,Z3929⟩,⟨Z782,Z1780,(R Z2908 u119 119),(R (R Z4032 u23 23) u124 124)⟩,⟨(R u82 Z1009 82),Z2031,Z3327,Z4123⟩⟩,⟨⟨Z383,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3806⟩,⟨Z620,Z1507,(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨Z804,(R u98 Z1838 98),Z2989,Z4049⟩,⟨(R u18 Z1077 18),(R Z2088 u9 9),Z3460,Z4140⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1388 u95 95),Z2357,Z3868⟩,⟨(R u73 Z663 73),Z1540,(R (R Z2722 u55 55) u61 61),Z3969⟩,⟨Z821,(R u34 Z1918 34),(R u59 Z3073 59),Z4070⟩,⟨Z1161,(R u98 Z2148 98),Z3589,Z4162⟩⟩⟩,⟨⟨⟨Z185,Z1216,(R (R Z2221 u111 111) u123 123),Z3684⟩,⟨(R u73 Z541 73),Z1426,Z2446,Z3913⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2788,(R Z4019 u23 23)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z4111⟩⟩,⟨⟨Z315,(R u73 Z1271 73),Z2256,Z3762⟩,⟨Z605,Z1479,(R (R Z2539 u81 81) u97 97),Z3934⟩,⟨Z786,(R (R Z1796 u67 67) u97 97),Z2946,Z4036⟩,⟨Z1021,Z2042,Z3339,Z4127⟩⟩,⟨⟨Z392,(R u82 Z1328 82),Z2329,Z3823⟩,⟨Z633,Z1515,Z2647,Z3955⟩,⟨Z808,Z1866,(R Z3017 u124 124),Z4055⟩,⟨(R u18 Z1089 18),Z2096,Z3465,Z4146⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1392 u95 95) u123 123),Z2362,Z3877⟩,⟨Z694,Z1549,Z2736,Z3974⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u59 Z3080 59),Z4075⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3613,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1224,Z2228,Z3703⟩,⟨(R u73 Z550 73),(R Z1442 u124 124),(R (R Z2459 u47 47) u64 64),Z3917⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),Z2805,(R Z4024 u23 23)⟩,⟨(R u18 Z983 18),Z2013,(R u128 (R u127 Z3300 127) 128),Z4115⟩⟩,⟨⟨Z336,(R u73 Z1280 73),(R Z2270 u124 124),Z3767⟩,⟨Z611,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),(R Z3938 u124 124)⟩,⟨Z790,(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4041⟩,⟨(R Z1046 u23 23),Z2052,Z3427,(R Z4131 u124 124)⟩⟩,⟨⟨Z404,Z1337,Z2333,Z3830⟩,⟨(R u73 Z645 73),Z1528,Z2671,(R Z3959 u124 124)⟩,⟨Z812,Z1886,(R u63 (R u59 Z3025 59) 63),Z4060⟩,⟨(R u82 Z1108 82),(R u73 Z2106 73),Z3493,Z4152⟩⟩,⟨⟨(R u73 Z489 73),Z1400,Z2368,Z3895⟩,⟨Z706,Z1617,(R (R Z2750 u119 119) u125 125),Z3978⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3177,Z4081⟩,⟨Z1197,Z2166,Z3618,Z1197⟩⟩⟩,⟨⟨⟨Z289,Z1234,Z2235,Z3735⟩,⟨Z565,(R Z1446 u124 124),(R u128 Z2478 128),Z3923⟩,⟨Z778,Z1746,(R (R Z2883 u55 55) u64 64),(R Z4028 u23 23)⟩,⟨(R u82 Z999 82),Z2020,Z3319,Z4119⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3799⟩,⟨Z615,Z1501,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z794,(R u98 Z1828 98),Z2965,Z4045⟩,⟨Z1064,Z2059,Z3451,Z4136⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u59 Z1357 59),Z2342,Z3854⟩,⟨(R u73 Z651 73),Z1534,(R Z2697 u124 124),Z3964⟩,⟨Z816,(R (R Z1903 u69 69) u97 97),(R u63 (R u59 Z3035 59) 63),Z4064⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),Z3553,(R Z4156 u124 124)⟩⟩,⟨⟨(R Z511 u66 66),Z1407,Z2375,Z3901⟩,⟨Z718,(R (R Z1630 u31 31) u64 64),Z2756,Z3983⟩,⟨(R u82 Z912 82),Z1958,(R (R Z3201 u61 61) u64 64),Z4103⟩,⟨Z1201,(R u59 Z2186 59),Z3633,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1213,Z2211,Z3651⟩,⟨Z531,Z1421,Z2380,Z3908⟩,⟨Z723,(R Z1653 u95 95),Z2782,(R Z4013 u124 124)⟩,⟨Z952,Z1988,Z3222,Z4108⟩⟩,⟨⟨Z305,Z1265,Z2250,Z3758⟩,⟨Z599,(R (R Z1471 u31 31) u61 61),Z2525,Z3930⟩,⟨Z783,Z1789,Z2912,(R Z4033 u23 23)⟩,⟨(R u82 Z1010 82),Z2039,Z3328,Z4124⟩⟩,⟨⟨Z385,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3808⟩,⟨Z621,Z1509,(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨Z805,(R u98 Z1839 98),Z2997,Z4050⟩,⟨(R u18 Z1083 18),Z2091,Z3462,Z4141⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1389 u95 95) u123 123),Z2358,Z3873⟩,⟨(R Z668 u69 69),Z1545,(R (R Z2724 u55 55) u61 61),Z3970⟩,⟨Z827,(R u34 Z1922 34),(R u59 Z3074 59),Z4072⟩,⟨Z1167,(R u98 Z2151 98),Z3591,(R Z4163 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1217,(R (R Z2222 u111 111) u123 123),Z3686⟩,⟨(R u73 Z542 73),Z1428,Z2448,Z3914⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1720 34),Z2789,(R Z4020 u23 23)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3294 127) 128),(R Z4112 u124 124)⟩⟩,⟨⟨Z318,(R u73 Z1273 73),Z2258,Z3763⟩,⟨Z606,Z1481,(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨Z787,Z1799,Z2947,Z4038⟩,⟨Z1023,Z2043,Z3341,Z4128⟩⟩,⟨⟨Z400,(R u82 Z1329 82),Z2330,Z3826⟩,⟨Z634,Z1516,Z2652,Z3956⟩,⟨Z809,Z1868,(R u63 (R u59 Z3019 59) 63),Z4056⟩,⟨(R u18 Z1094 18),(R u73 Z2100 73),Z3467,Z4148⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z1393 u95 95) u123 123),Z2363,Z3878⟩,⟨Z695,Z1550,Z2745,Z3975⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R u59 Z3081 59),Z4076⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3614,(R Z4167 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1225,Z2229,Z3704⟩,⟨(R u73 Z551 73),(R Z1443 u124 124),(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),Z2859,(R Z4025 u23 23)⟩,⟨(R u18 Z985 18),Z2016,(R u128 (R Z3316 u124 124) 128),Z4116⟩⟩,⟨⟨Z346,Z1288,(R Z2275 u124 124),Z3773⟩,⟨Z612,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3939⟩,⟨Z791,(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4042⟩,⟨Z1051,Z2053,Z3434,Z4132⟩⟩,⟨⟨Z405,Z1341,Z2335,Z3831⟩,⟨Z647,Z1529,Z2679,Z3960⟩,⟨Z813,Z1892,(R u63 (R u59 Z3029 59) 63),Z4061⟩,⟨(R u82 Z1109 82),(R u73 Z2109 73),Z3495,Z4153⟩⟩,⟨⟨(R u73 Z492 73),Z1401,Z2370,Z3896⟩,⟨Z707,Z1623,(R (R Z2752 u119 119) u125 125),(R Z3979 u124 124)⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64),Z4091⟩,⟨Z1198,Z2170,Z3619,Z1198⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1235,Z2236,Z3738⟩,⟨Z581,Z1447,(R u128 Z2480 128),Z3924⟩,⟨Z779,Z1770,(R (R Z2884 u55 55) u64 64),(R Z4029 u23 23)⟩,⟨(R u82 Z1000 82),Z2021,Z3321,Z4120⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3800⟩,⟨Z616,Z1502,Z2594,Z3945⟩,⟨Z795,(R u98 Z1829 98),Z2966,Z4046⟩,⟨(R (R Z1070 u69 69) u81 81),Z2063,Z3452,Z4137⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1370,Z2343,Z3857⟩,⟨Z654,Z1535,(R Z2699 u124 124),Z3965⟩,⟨Z817,(R (R Z1904 u69 69) u97 97),(R u63 (R u59 Z3036 59) 63),Z4067⟩,⟨(R u82 Z1120 82),(R u34 Z2132 34),Z3560,Z4157⟩⟩,⟨⟨Z512,Z1411,Z2376,Z3902⟩,⟨Z719,(R (R Z1631 u31 31) u64 64),Z2767,Z3995⟩,⟨(R u82 Z914 82),(R (R Z1979 u47 47) u55 55),(R u128 Z3214 128),Z4104⟩,⟨Z1202,(R u59 Z2190 59),Z3635,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1214,(R (R Z2217 u111 111) u123 123),Z3680⟩,⟨(R Z536 u9 9),Z1423,Z2381,Z3909⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),Z2783,(R Z4017 u23 23)⟩,⟨Z961,Z1997,(R Z3228 u125 125),Z4109⟩⟩,⟨⟨Z307,(R u73 Z1267 73),Z2253,Z3759⟩,⟨Z601,(R Z1472 u61 61),(R (R Z2537 u81 81) u97 97),Z3931⟩,⟨Z784,(R (R Z1794 u67 67) u97 97),Z2922,Z4034⟩,⟨(R u82 Z1011 82),Z2040,Z3335,Z4125⟩⟩,⟨⟨Z386,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3809⟩,⟨Z622,Z1510,(R (R Z2645 u119 119) u123 123),Z3952⟩,⟨Z806,(R u98 Z1840 98),Z2998,Z4053⟩,⟨(R u18 Z1087 18),Z2093,Z3463,Z4142⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1390 u95 95) u123 123),Z2359,Z3874⟩,⟨Z671,Z1546,(R (R Z2726 u55 55) u61 61),Z3971⟩,⟨Z829,(R u98 Z1932 98),(R u59 Z3075 59),Z4073⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3595,Z4164⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1218,Z2223,Z3688⟩,⟨Z545,Z1432,(R (R Z2456 u47 47) u64 64),Z3915⟩,⟨(R Z772 u111 111),(R u34 (R Z1729 u2 2) 34),Z2801,(R Z4022 u23 23)⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z4113⟩⟩,⟨⟨Z334,Z1274,Z2262,Z3764⟩,⟨Z607,(R Z1494 u95 95),(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨Z788,(R u34 Z1801 34),Z2958,Z4039⟩,⟨Z1032,Z2044,Z3417,Z4129⟩⟩,⟨⟨Z401,(R u82 Z1331 82),Z2331,Z3827⟩,⟨Z638,Z1519,Z2664,Z3957⟩,⟨Z810,Z1880,(R u63 (R u59 Z3023 59) 63),Z4058⟩,⟨(R u82 Z1103 82),Z2102,Z3488,(R Z4149 u124 124)⟩⟩,⟨⟨(R u73 Z486 73),Z1394,Z2364,Z3879⟩,⟨Z701,Z1552,(R (R Z2747 u119 119) u125 125),Z3976⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),Z3085,(R Z4077 u124 124)⟩,⟨Z1182,(R u98 Z2161 98),Z3615,Z1182⟩⟩⟩,⟨⟨⟨Z287,Z1227,Z2230,Z3706⟩,⟨(R u73 Z554 73),(R Z1444 u124 124),(R u128 Z2473 128),Z3919⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1742 98),(R (R Z2880 u55 55) u64 64),(R Z4026 u23 23)⟩,⟨(R u82 Z997 82),Z2017,Z3317,Z4117⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u18 Z1290 18),Z2276,Z3774⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3940⟩,⟨Z792,(R u98 Z1826 98),(R Z2962 u123 123),Z4043⟩,⟨Z1053,Z2054,Z3439,Z4134⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u59 Z1345 59),Z2339,Z3832⟩,⟨Z648,Z1532,Z2680,Z3961⟩,⟨Z814,(R (R Z1900 u69 69) u97 97),(R u63 (R u59 Z3030 59) 63),Z4062⟩,⟨(R u82 Z1113 82),Z2117,Z3496,Z4154⟩⟩,⟨⟨Z497,Z1404,Z2371,Z3897⟩,⟨Z709,(R (R Z1628 u31 31) u64 64),Z2753,Z3980⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),(R (R Z3199 u61 61) u64 64),Z4097⟩,⟨Z1199,(R u59 Z2173 59),Z3620,Z1199⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z1259 u9 9),Z2240,Z3739⟩,⟨Z588,Z1455,(R Z2483 u111 111),Z3925⟩,⟨Z780,Z1777,(R u128 Z2903 128),(R Z4030 u23 23)⟩,⟨(R u82 Z1007 82),Z2025,Z3323,Z4121⟩⟩,⟨⟨Z353,(R u18 Z1302 18),(R (R Z2302 u47 47) u61 61),Z3801⟩,⟨Z617,Z1503,Z2623,Z3946⟩,⟨Z796,(R u98 Z1836 98),Z2977,Z4047⟩,⟨(R (R Z1072 u69 69) u81 81),Z2064,Z3456,Z4138⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1375,Z2345,Z3861⟩,⟨(R u73 Z656 73),Z1536,Z2700,Z3966⟩,⟨Z818,(R u34 Z1910 34),(R u63 (R u59 Z3037 59) 63),Z4068⟩,⟨Z1156,(R u34 Z2137 34),Z3561,(R Z4160 u124 124)⟩⟩,⟨⟨Z517,Z1412,Z2377,Z3903⟩,⟨Z720,(R u128 Z1647 128),Z2768,Z3997⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1982 u47 47) u55 55),(R u128 Z3215 128),Z4105⟩,⟨Z1210,Z2198,Z3639,Z1210⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
