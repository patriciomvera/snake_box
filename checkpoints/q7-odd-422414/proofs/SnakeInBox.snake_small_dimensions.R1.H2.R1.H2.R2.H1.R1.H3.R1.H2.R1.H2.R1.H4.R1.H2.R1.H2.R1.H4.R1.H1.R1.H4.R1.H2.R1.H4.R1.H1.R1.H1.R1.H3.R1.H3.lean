import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2533249 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879702671) (lf 133605092909203) (lf 1711436585662906428)) (node (lf 97317584773263) (lf 101717107859607) (lf 123709622395033) (lf 3490145)) (node (lf 7969822186296669536392) (lf 1581231) (lf 16242229475) (lf 1785946)) (node (lf 12081004712) (lf 1053955576194228362) (lf 876591) (lf 12081004712))) (node (node (lf 13356032135) (lf 132504104607917) (lf 14832836821) (lf 3547567)) (node (lf 10403094675) (lf 101717107875993) (lf 120960977617050) (lf 3342709)) (node (lf 837755303000948874) (lf 1679561) (lf 127008761233574) (lf 136351656640566)) (node (lf 1035927981128999046) (lf 15906480269) (lf 132506722107568) (lf 1035927981128999046))) (node (node (lf 10403029131) (lf 133603213631667) (lf 119311441649815) (lf 3522871)) (node (lf 117110136348821) (lf 1414162721943142426) (lf 139103053766861) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 963883583378350214) (lf 7181459531) (lf 131954281152576)) (node (lf 129204361732267) (lf 123709085573325) (lf 13724918087124272185396) (lf 129204361732267))) (node (node (lf 112710479126669) (lf 16443187381) (lf 53332287234073) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 139100906021045) (lf 1585320401323098192) (lf 136349643374616)) (node (lf 106113677893785) (lf 15638012041) (lf 132507057873069) (lf 128657491050586)) (node (lf 11611234445) (lf 8855446076609906966728) (lf 1135041812513849524) (lf 11611234445)))) (node (node (node (lf 9799024774) (lf 792729753094504590) (lf 1089988771796639890) (lf 139104597410012)) (node (lf 114910844690577) (lf 1515577) (lf 8265118743802991411352) (lf 3260771)) (node (lf 32437539397651) (lf 105565600006318) (lf 7047274567) (lf 1966192)) (node (lf 30239724199943) (lf 6241787981) (lf 1974385) (lf 30239724199943))) (node (node (lf 110511187370119) (lf 132503030800529) (lf 14832803989) (lf 3391773)) (node (lf 14161207443) (lf 136902151184565) (lf 1810525) (lf 3424633)) (node (lf 1286173) (lf 1630279) (lf 132506789404873) (lf 119859250413626)) (node (lf 11879653543) (lf 5436465223) (lf 1666395641519816786) (lf 11879653543))) (node (node (lf 11476787339) (lf 1089973376620331187) (lf 118761685926038) (lf 3506491)) (node (lf 47832446984199) (lf 12550824091) (lf 123709890928797) (lf 119856431841296)) (node (lf 1318945) (lf 4899528713) (lf 130307900137643) (lf 123159127523406)) (node (lf 129205167055019) (lf 132505178595529) (lf 136905641320661) (lf 129205167055019))) (node (node (lf 113809185431691) (lf 9002857885867424759956) (lf 136903762043093) (lf 3408215)) (node (lf 101715631349911) (lf 106115557138589) (lf 123709890961617) (lf 105563585773596)) (node (lf 106113677861009) (lf 120410416455883) (lf 139104396091597) (lf 128657893703776)) (node (lf 15906250925) (lf 1728595) (lf 1693419988130267192) (lf 15906250925)))) (node (node (node (lf 10134560903) (lf 106114751783085) (lf 7852433491) (lf 1139544861982818492)) (node (lf 7674638256168252850316) (lf 35737953558553) (lf 1558296054712647706) (lf 3309933)) (node (lf 50031738707987) (lf 1441187618644951072) (lf 128108608643271) (lf 113261375242286)) (node (lf 127005338443943) (lf 14027432139) (lf 7583965233) (lf 127005338443943))) (node (node (lf 756688309946753158) (lf 8855301943827363070096) (lf 48934106587159) (lf 3326245)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 53332555702301) (lf 3187075)) (node (lf 103914386186389) (lf 113812943986823) (lf 136905372803273) (lf 131953878499386)) (node (lf 15637815465) (lf 114363102478534) (lf 134706483585203) (lf 15637815465))) (node (node (lf 13624500363) (lf 4094107701) (lf 1777753) (lf 3408193)) (node (lf 118207768879239) (lf 35738222026781) (lf 139103053717661) (lf 102264782405656)) (node (lf 35736342732817) (lf 14564270279) (lf 1062978719843958954) (lf 136353267253326)) (node (lf 1053944578930204810) (lf 132505178595473) (lf 134706483601589) (lf 1053944578930204810))) (node (node (lf 113811198697611) (lf 1396146674501828630) (lf 123709622509721) (lf 3359067)) (node (lf 119307280490633) (lf 139101174472861) (lf 123709823844512) (lf 136349911810076)) (node (lf 864779649611399312) (lf 120410282221707) (lf 1135037413930401964) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 136905641238713) (lf 8707709976289488486540)))) (node (node (node (lf 11208351879) (lf 132503030849705) (lf 14564368595) (lf 3326211)) (node (lf 1812127763) (lf 66524816023605) (lf 121510733439131) (lf 3424627)) (node (lf 102814874558603) (lf 12953460897) (lf 127558852821190) (lf 131953073193006)) (node (lf 127005875364007) (lf 14832771277) (lf 132506990739664) (lf 127005875364007))) (node (node (lf 2885787659) (lf 133602945179827) (lf 1540279456911376406) (lf 3277107)) (node (lf 117108257235091) (lf 1531963) (lf 139103322218715) (lf 3441021)) (node (lf 121506572181645) (lf 127008023109831) (lf 1117020816129196200) (lf 119859653066816)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 133605831098546) (lf 8560118009301034123400))) (node (node (lf 112709673787531) (lf 12148170901) (lf 66526426882121) (lf 3547567)) (node (lf 963853893275631750) (lf 68723570745373) (lf 9298154428528259072156) (lf 119856968712216)) (node (lf 53328528744465) (lf 15638077641) (lf 1941613) (lf 136353804124246)) (node (lf 4094042157) (lf 132506252353737) (lf 139104664330421) (lf 4094042157))) (node (node (lf 927837190347636870) (lf 101717107957927) (lf 136904298930389) (lf 3318163)) (node (lf 119309428007049) (lf 9298023808194401697964) (lf 1859683) (lf 1523770)) (node (lf 160532187676712) (lf 129206509461643) (lf 925775) (lf 136355146301546)) (node (lf 11879702699) (lf 120410819158163) (lf 136904768684216) (lf 11879702699))))) (node (node (node (node (lf 1138823) (lf 11745452199) (lf 133605361344659) (lf 1711436585126035516)) (node (lf 97316510998665) (lf 12282388631) (lf 136904298930329) (lf 3514795)) (node (lf 7969822190145161576584) (lf 1532087) (lf 16242262243) (lf 1835104)) (node (lf 1368103) (lf 1053962173263995018) (lf 843855) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 16443449557) (lf 3383707)) (node (lf 14161191059) (lf 136901614297257) (lf 120960977551514) (lf 3252619)) (node (lf 981886983818403986) (lf 1745097) (lf 1908841) (lf 105565599039546)) (node (lf 1035927981531652230) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 1035927981531652230))) (node (node (lf 11476770955) (lf 133602945163411) (lf 118211661586583) (lf 3359035)) (node (lf 954862087519248530) (lf 12685107379) (lf 121510733389981) (lf 1179664)) (node (lf 8117414157133615939724) (lf 1035941177416278150) (lf 7181262891) (lf 136352327729216)) (node (lf 102815948431499) (lf 132505178595533) (lf 13724936101522781667380) (lf 102815948431499))) (node (node (lf 918828891648401546) (lf 12685058197) (lf 66526963769369) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 103916399599773) (lf 1585320401323098144) (lf 138548666662936)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 139104127639757) (lf 131956025983066)) (node (lf 15906218155) (lf 8265082710607389065360) (lf 1135043461982617780) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 1089990970819895442) (lf 139104597409980)) (node (lf 6493974569610265067656) (lf 35737953558581) (lf 9150562459341049888920) (lf 3309923)) (node (lf 50029725442067) (lf 1441187618913452080) (lf 7047274535) (lf 1982578)) (node (lf 56628540203047) (lf 7315529805) (lf 7584194609) (lf 56628540203047))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 16443416725) (lf 3178789)) (node (lf 12013756563) (lf 136901614280857) (lf 68725987057755) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 12027736546106405347334) (lf 132506789404841) (lf 123157785346106)) (node (lf 12416524455) (lf 5302214727) (lf 1666395641519816754) (lf 12416524455))) (node (node (lf 13624270987) (lf 1089971177462849682) (lf 972895731106496662) (lf 3522875)) (node (lf 100615582834835) (lf 846779546229620890) (lf 139103322218701) (lf 123154966773776)) (node (lf 18143888220177) (lf 5973352521) (lf 129207851638955) (lf 126457662455886)) (node (lf 129204361715851) (lf 114912858284177) (lf 136905641320629) (lf 129204361715851))) (node (node (lf 96216999387271) (lf 1499191) (lf 119311441764505) (lf 3424599)) (node (lf 119307280507017) (lf 139101174472885) (lf 123709890961569) (lf 119857237147676)) (node (lf 123705863905425) (lf 129206509478091) (lf 139104396091565) (lf 136354475212896)) (node (lf 12684992653) (lf 63228026216531) (lf 1693419988130136120) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 97318524526737) (lf 6241853525) (lf 3162371)) (node (lf 7674638256168252850312) (lf 66524816023607) (lf 1558296054712582170) (lf 3285391)) (node (lf 50031738707979) (lf 12953559225) (lf 128108608643239) (lf 123156980039726)) (node (lf 100616656707719) (lf 14832738507) (lf 132507057856721) (lf 100616656707719))) (node (node (lf 900812294115631238) (lf 1466419) (lf 1540279456911474758) (lf 3309863)) (node (lf 15944596496403) (lf 136901614182553) (lf 68725987057693) (lf 3375485)) (node (lf 103914386186381) (lf 127008023060679) (lf 136905372803241) (lf 136351925076026)) (node (lf 12416524425) (lf 936862535504150670) (lf 134156727894226) (lf 12416524425))) (node (node (lf 7453250302387237781643) (lf 4094074901) (lf 66526426882133) (lf 3440961)) (node (lf 118209782161559) (lf 68723839311931) (lf 139103053652125) (lf 105563317338136)) (node (lf 53328528777233) (lf 15638012103) (lf 129758144315562) (lf 138552290541646)) (node (lf 1417261) (lf 132506252353741) (lf 139104933028053) (lf 1417261))) (node (node (lf 113811198697607) (lf 1396146674501730326) (lf 136903762043081) (lf 3391835)) (node (lf 119309428007061) (lf 139100905971869) (lf 123709823778976) (lf 138548935098396)) (node (lf 1008911880453062800) (lf 129206375243915) (lf 1135039063399170220) (lf 136354877866086)) (node (lf 1433647) (lf 133605092925651) (lf 136905574121688) (lf 1433647)))) (node (node (node (lf 13355835527) (lf 132504104607919) (lf 14832804051) (lf 3350935)) (node (lf 5570224147) (lf 66524816023577) (lf 121510733373595) (lf 3506547)) (node (lf 120407060603019) (lf 869298094524989600) (lf 127558852821158) (lf 102266795671606)) (node (lf 127005338427527) (lf 15906513101) (lf 132506990739632) (lf 127005338427527))) (node (node (lf 2885902347) (lf 102816485367955) (lf 1540278906820018198) (lf 3359031)) (node (lf 99516339626131) (lf 1414163272303001642) (lf 123709890977949) (lf 3539325)) (node (lf 121508719730837) (lf 118211393151111) (lf 1117024664621220008) (lf 123158187999296)) (node (lf 1400875) (lf 1712209) (lf 2007157) (lf 1400875))) (node (node (lf 95118293049483) (lf 16443154611) (lf 66526426882073) (lf 3178821)) (node (lf 963870385950048390) (lf 106115557187757) (lf 9298167940976408625308) (lf 123155503644696)) (node (lf 53330676293657) (lf 14027399305) (lf 13429734148749316948012) (lf 138552827412566)) (node (lf 7315365933) (lf 123709085524113) (lf 1135043461982863572) (lf 7315365933))) (node (node (lf 97316511015053) (lf 101717107957911) (lf 123709622493337) (lf 3375457)) (node (lf 6789122479188201341064) (lf 9298010295745849426076) (lf 194620672491619) (lf 1572928)) (node (lf 1417385) (lf 129207314768011) (lf 925743) (lf 138554169589866)) (node (lf 97318524510351) (lf 133604958691475) (lf 2072701) (lf 97318524510351))))) (node (node (node (node (lf 1204359) (lf 96218744414351) (lf 1089990970954121427) (lf 139104664527069)) (node (lf 114910844559501) (lf 12282290327) (lf 136903761928345) (lf 3539297)) (node (lf 7969822190145161560200) (lf 1532079) (lf 1892455) (lf 1884262)) (node (lf 30239724216359) (lf 1053962173398212746) (lf 843823) (lf 30239724216359))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 14564368533) (lf 3375385)) (node (lf 10403111059) (lf 136901614297241) (lf 990912328639266970) (lf 3375481)) (node (lf 981886983818403978) (lf 1745101) (lf 13282160193960348811304) (lf 113262180548666)) (node (lf 1384489) (lf 1695823) (lf 1990771) (lf 1384489))) (node (node (lf 13624254603) (lf 133603213598867) (lf 118761685926086) (lf 3391803)) (node (lf 1237015) (lf 103916399648939) (lf 139103053766813) (lf 105562780467216)) (node (lf 8117414155484147122316) (lf 1035945575462789254) (lf 130307900334283) (lf 138551351017536)) (node (lf 129205167038635) (lf 114912858316945) (lf 13724936103172250435636) (lf 129205167038635))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 66526426767385) (lf 3162451)) (node (lf 101715094462613) (lf 139100906021037) (lf 1585320401323032608) (lf 1277980)) (node (lf 123705863938193) (lf 1663051) (lf 139104127639725) (lf 136354072559706)) (node (lf 12685025453) (lf 8855378520966094717072) (lf 2039929) (lf 12685025453)))) (node (node (node (lf 4764917767) (lf 35737416622097) (lf 1089990970954113170) (lf 139104597278908)) (node (lf 7674566190327676371080) (lf 66524279136309) (lf 1794139) (lf 3342697)) (node (lf 32437539397643) (lf 1441187618913452064) (lf 6913024071) (lf 2031736)) (node (lf 56628540137479) (lf 5436448781) (lf 7584161873) (lf 56628540137479))) (node (node (lf 110511187435657) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 3227941)) (node (lf 14161240211) (lf 106115288604825) (lf 53332555816989) (lf 3506553)) (node (lf 85837127663781805736280076) (lf 118211393167559) (lf 136904835915977) (lf 126456320278586)) (node (lf 15637749927) (lf 114912858300615) (lf 1666395641519685682) (lf 15637749927))) (node (node (lf 11476885643) (lf 1089973376620322962) (lf 118761685827734) (lf 3350935)) (node (lf 118207768879251) (lf 1548349) (lf 123709890863261) (lf 1245208)) (node (lf 35736342732825) (lf 7047094345) (lf 129758144512202) (lf 128656685744206)) (node (lf 129205167022219) (lf 132506252353743) (lf 139104664576213) (lf 129205167022219))) (node (node (lf 113809185431687) (lf 30239992635415) (lf 123709622509769) (lf 3490135)) (node (lf 119309428007063) (lf 106115557073053) (lf 123709890896033) (lf 123155772080156)) (node (lf 123708011454617) (lf 113813212455051) (lf 132507057627309) (lf 138553498501216)) (node (lf 15906349229) (lf 12470512451469814947858) (lf 1693419987324829752) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 132503030849709) (lf 7852499029) (lf 3187075)) (node (lf 7674638256168252833928) (lf 66524279136297) (lf 1558295504352788506) (lf 3359091)) (node (lf 102814874558611) (lf 12953559201) (lf 128108608413863) (lf 126455514972206)) (node (lf 127005875314855) (lf 15906480331) (lf 132507057856689) (lf 127005875314855))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 12617969311018801217558) (lf 3309867)) (node (lf 46731190542357) (lf 7084382990303170461848) (lf 123709890978005) (lf 3391869)) (node (lf 121506572230797) (lf 118210990497927) (lf 132506789159081) (lf 138550948364346)) (node (lf 15637881001) (lf 114363102478478) (lf 134156727894194) (lf 15637881001))) (node (node (lf 42333143965709) (lf 12416622771) (lf 66526963769431) (lf 3506497)) (node (lf 118209782145159) (lf 68723570860061) (lf 9298167940976811344076) (lf 113259898847256)) (node (lf 53330676293661) (lf 13490512009) (lf 1062978719843958954) (lf 119861129461846)) (node (lf 3020251149) (lf 123709085556881) (lf 139104933028021) (lf 3020251149))) (node (node (lf 783705509597364358) (lf 1396146124410372118) (lf 119311441666201) (lf 3440987)) (node (lf 101715631349897) (lf 139100905906333) (lf 123709555343520) (lf 1425454)) (node (lf 1008911880453030032) (lf 129207314800843) (lf 925803) (lf 138553901154406)) (node (lf 26941189349415) (lf 118211795902611) (lf 136905574121656) (lf 26941189349415)))) (node (node (node (lf 11208417415) (lf 132503030849681) (lf 16443416787) (lf 3449251)) (node (lf 3422773267) (lf 101717107974297) (lf 120960977617098) (lf 3539315)) (node (lf 120409073885339) (lf 630857) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 127005875298439) (lf 14027432077) (lf 1085497268139327664) (lf 127005875298439))) (node (node (lf 5033385995) (lf 133603213615283) (lf 119311441748167) (lf 3408183)) (node (lf 99516339658901) (lf 1414163272303001626) (lf 139103053766869) (lf 3383707)) (node (lf 6936696433977169445004) (lf 127007486173319) (lf 1925227) (lf 126456722931776)) (node (lf 58827831894059) (lf 53331750363153) (lf 68727597867123) (lf 58827831894059))) (node (node (lf 112710479093899) (lf 12685090997) (lf 66526963769429) (lf 3293509)) (node (lf 1253401) (lf 106115557187741) (lf 1843297) (lf 128653061865496)) (node (lf 53330676293649) (lf 15638143177) (lf 139104396091627) (lf 123159932829786)) (node (lf 11879686315) (lf 132505178546321) (lf 1135043461982863540) (lf 11879686315))) (node (node (lf 88520417992841) (lf 12416639143) (lf 136903762026649) (lf 3408225)) (node (lf 7969714099905612644488) (lf 1581243) (lf 133606435250403) (lf 1687630)) (node (lf 1482921) (lf 1053962173398221003) (lf 876647) (lf 138554572243056)) (node (lf 11879702695) (lf 133605361377491) (lf 1711436585663037532) (lf 11879702695))))) (node (node (node (node (lf 1204363) (lf 11745452175) (lf 981902380739747986) (lf 139104127525053)) (node (lf 114910844559497) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3162467)) (node (lf 1269787) (lf 1499311) (lf 57731273482279) (lf 1917034)) (node (lf 56628540153895) (lf 1679437) (lf 647215) (lf 56628540153895))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 16443482325) (lf 3424537)) (node (lf 12013723795) (lf 106115288703129) (lf 120410617757850) (lf 3408249)) (node (lf 981886983751221386) (lf 14228750536) (lf 136905372803303) (lf 117660227125306)) (node (lf 7046897705) (lf 5436465227) (lf 64329148424243) (lf 7046897705))) (node (node (lf 10403045515) (lf 837769598330101906) (lf 972895731106496662) (lf 3440955)) (node (lf 47832447000599) (lf 12550824107) (lf 139103322218709) (lf 113259361976336)) (node (lf 8117414157133615890572) (lf 1646665) (lf 130307900334251) (lf 119860592590926)) (node (lf 129204227498123) (lf 123709085573321) (lf 139104933028083) (lf 129204227498123))) (node (node (lf 96216999387275) (lf 16443154581) (lf 123709622509781) (lf 3359063)) (node (lf 119307280507029) (lf 139100906021021) (lf 1585320401054597152) (lf 102265050841116)) (node (lf 123708011454621) (lf 12175328513094859710474) (lf 130307900154029) (lf 138553095848026)) (node (lf 11879686285) (lf 8855446076609772716176) (lf 1693419988130267224) (lf 11879686285)))) (node (node (node (lf 9597689991) (lf 62126769446929) (lf 1744981) (lf 139104060407996)) (node (lf 7674638247921714299016) (lf 35737953558569) (lf 1558296054712647754) (lf 3244397)) (node (lf 50031738724379) (lf 1441187618913386528) (lf 6912794663) (lf 2064508)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 7584161841) (lf 10847144907794660253702))) (node (node (lf 110512261243017) (lf 8855234388183685070992) (lf 1761367) (lf 3309861)) (node (lf 14161436819) (lf 136902151184553) (lf 68725718605853) (lf 3539321)) (node (lf 121506840682651) (lf 127007486189767) (lf 136904835915945) (lf 128655343566906)) (node (lf 12416589993) (lf 114912858300559) (lf 1666395090623021106) (lf 12416589993))) (node (node (lf 13624369291) (lf 1482805) (lf 118211594469526) (lf 3375425)) (node (lf 100615582834823) (lf 35738222026797) (lf 139103322218653) (lf 100065759117336)) (node (lf 53328528777241) (lf 14027399367) (lf 129758144512170) (lf 131955220676686)) (node (lf 837765199746654346) (lf 123709085573265) (lf 139104664576181) (lf 837765199746654346))) (node (node (lf 113811198713999) (lf 1396146674501828646) (lf 136904298930391) (lf 3539287)) (node (lf 101715094446217) (lf 139101174472877) (lf 123709823844560) (lf 126454307012636)) (node (lf 123708011454609) (lf 129207314784459) (lf 1080994218401956012) (lf 128658296356966)) (node (lf 15906218125) (lf 12470512453668838203410) (lf 136905641238745) (lf 15906218125)))) (node (node (node (lf 10134610055) (lf 97318524493969) (lf 6241820693) (lf 3293443)) (node (lf 1204243) (lf 66524279136281) (lf 121510733439179) (lf 3391859)) (node (lf 120407060603027) (lf 12953526449) (lf 127008828350631) (lf 128654538260526)) (node (lf 127004935774343) (lf 13758980237) (lf 132507057660081) (lf 127004935774343))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 1540279456911474710) (lf 3326251)) (node (lf 86321931657363) (lf 9150449853405433594024) (lf 123709890977997) (lf 3416479)) (node (lf 103914386137229) (lf 127007083520135) (lf 1080992019110232232) (lf 113262583201856)) (node (lf 15637749897) (lf 114363102445710) (lf 134156727763122) (lf 15637749897))) (node (node (lf 86321394720907) (lf 12685058227) (lf 53332287348761) (lf 3522881)) (node (lf 819738705199775878) (lf 68723839311901) (lf 8265136760400524181660) (lf 117657945423896)) (node (lf 35736342700049) (lf 14564335817) (lf 129207784521898) (lf 123159664394326)) (node (lf 7315234859) (lf 132505178579089) (lf 136905641074869) (lf 7315234859))) (node (node (lf 927820697673220230) (lf 12416639155) (lf 136903762043033) (lf 3490139)) (node (lf 119309428072601) (lf 7084401006900703232156) (lf 1013430876934635680) (lf 1490998)) (node (lf 368681) (lf 120410416439435) (lf 925799) (lf 131957099724906)) (node (lf 3154468903) (lf 133605361361107) (lf 136905573990584) (lf 3154468903)))) (node (node (node (lf 13355901063) (lf 106114751766673) (lf 14295916693) (lf 3514795)) (node (lf 10134659219) (lf 136901614297269) (lf 990912328639266970) (lf 3309941)) (node (lf 120409073868939) (lf 178126521466952) (lf 127558852591782) (lf 113261912113206)) (node (lf 819750800968704134) (lf 15906611405) (lf 132506990543024) (lf 819750800968704134))) (node (node (lf 9597722763) (lf 133602810945683) (lf 119311441748119) (lf 3506487)) (node (lf 117108525703317) (lf 1414163272302936090) (lf 121510733455517) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 59930564976683) (lf 128655746220096)) (node (lf 10994736874783114616842) (lf 62128917192721) (lf 66528306159669) (lf 10994736874783114616842))) (node (node (lf 95118293082253) (lf 12416622741) (lf 66526963769417) (lf 3342663)) (node (lf 48932092911641) (lf 103916399665309) (lf 53332555800609) (lf 131951596797976)) (node (lf 88521223381137) (lf 14564270217) (lf 132507057873101) (lf 126458467762266)) (node (lf 12684992683) (lf 132506252353681) (lf 1117027414004367540) (lf 12684992683))) (node (node (lf 97316511015049) (lf 12416639127) (lf 136904298930377) (lf 3440993)) (node (lf 7969822190145161576596) (lf 1581239) (lf 15705358563) (lf 1753174)) (node (lf 1482925) (lf 981897982156300426) (lf 876623) (lf 1482925)) (node (lf 97318524477583) (lf 120410953375891) (lf 1711436585663037500) (lf 97318524477583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2a3bfc3fd0889 0xc9a3c0c5770af2 0xd3c1da478386ae 0x34400447858772) (w 0x1dc42bd87148f0f 0x15dc2c287188e2b 0xf141da47158e2a 0x188432b478980de)) (q (w 0x1b323c5c3110caf 0x1aa23c6c70d08c6 0x1e46329878f8d56 0x14623c9c3110bd2) (w 0x1004004479589fa 0x1e6623a83268f2f 0x1aa43cdc6ab0cfd 0x1e7e2f584e70f3b))) (q (q (w 0x1a923d0c0170011 0x1af432147a38d7a 0x1c241df86c28c87 0x197433c862e8f4b) (w 0x223d3c31f02f2 0x1e8c31d47a98486 0x1eae1ba849c8f47 0x14ea3d6c3590a75)) (q (w 0x5c1db47af835a 0x1ece1c887828f63 0xf2c19347b5876e 0xdb419347b7878a) (w 0x1bd40e486f88f73 0x1eee068844c8393 0x223dac7b50771 0xf3c1db47bd848a)))) (q (q (q (w 0x1f06149826e8f7f 0x178a3e1c2d30615 0xd5c22647c584c2 0x95412347c7869e) (w 0x77c0f1860a8f93 0x1f36321864e8f97 0x1eca3e7c55d0b31 0x13c427987d18832)) (q (w 0x17e23e9c4a30942 0x171c2db47d588ee 0x1f662ae854c8faf 0x19f23edc2a70301) (w 0x13d23eec6b50d6e 0xc0437a47df879a 0x1f8e0b187028fc3 0x3ea3f2c6230d65))) (q (q (w 0x1a0c34047e78542 0x13943f4c6550d03 0x1fb61ec84f48fd7 0x1fbe35a86b70ca1) (w 0x46c00447f1861e 0x1af433847f3822e 0x19223fbc67b0feb 0x1adc32247f98c3e)) (q (w 0x1fe63fc86768c8b 0x1c0a3fdc7f50d65 0xf1c19347fd89ca 0x13d426584c70fff) (w 0xce41d8480189e2 0x1ffe25b87fe9007 0xc9c26583c109e5 0x2016400848108f6))))) (q (q (q (q (w 0x201e26584c7064d 0x128a404c2ad0fb5 0x1e62405c4c106d2 0x1fa4187479988d6) (w 0x203e2018008901b 0x1c091481186f6 0xf041934123824a 0x18ee35e863a824b)) (q (w 0x193a409c7910bd5 0x8cc15e48158c76 0x187e30f863e902f 0x199a40cc6ab0cd5) (w 0x206e35286678d7a 0x19ea40ec4c1064d 0x1adc35a481f8cce 0x208623b85f68d6b))) (q (q (w 0x1bf2411c65b063d 0x209e38488258af2 0x1d04414c5790e6d 0x5e430d86308e83) (w 0x18c605484a08c37 0x153a415c5c70bed 0xf64403482d89fa 0x20c635b8672905f)) (q (w 0x20bc38446698cd2 0x171c2f948338e1e 0x20de2b4859e906b 0x30a41cc2890bed) (w 0x20ee13184290276 0xedc1d8804b00e9 0x20fe1bb849c907b 0x210638485750e0d)))) (q (q (q (w 0x1c14421c5830df9 0x211e2bf8706908b 0xb4437948498dfa 0x161c39b484b85a6) (w 0x11ac1fa8448909b 0x6a40d685a0909f 0x166c1ac853890a3 0xd742d048538b3e)) (q (w 0x160438c485586ae 0x15d438b47198eee 0x140a38bc7190af6 0x1da238cc04f0aa6) (w 0x1d72389c7130b02 0x1da6376876d095e 0x215e1e4852906c5 0x21660ef81ed0aa5))) (q (q (w 0xf9a42dc39b0ae5 0xeda42ec323064a 0x834188485f867a 0x1a66355869890c3) (w 0x12404548638c8e 0x1af434a48658086 0x15c2433c64f0d7b 0x21a62d0859b0736)) (q (w 0xc32435c1af0459 0x1a4004486d8fde 0xc9a438c06d10df 0x1adc31e487387e2) (w 0x1a5243bc69710eb 0x6d41b146958fca 0x21e632186a48fcb 0x1aa4300861d0d71)))))) (q (q (q (q (q (w 0x17f435a86a68c3b 0x18ec35946a78bd2 0x21ee0ee81808d53 0x1a5a43ec5bd0e19) (w 0x1af435246978d6e 0x2206105859e90ff 0x1cfa441c35f0065 0x1c3a442c7790526)) (q (w 0x184c000487d90fa 0xd3c1a246138c2a 0x221e00f83b68c2b 0x17b2444c5bd0b59) (w 0xed2445c2730f46 0x1b8230ac3b90c2a 0xafa446c2910526 0xf24193488f8f9a))) (q (q (w 0x1886310864a9123 0x155a325c6430d65 0xee2449c04d009e 0x12c2ab489586ea) (w 0x15742a748978092 0x16ec166860c9133 0x22762ae86089137 0x207244fc2930df5)) (q (w 0x228624e881d897a 0x1822451c4230bbd 0x177a452c60f04ca 0x229e307860904ca) (w 0xeda454c2350579 0x14a42cc48ab8792 0x22be213860e915b 0x196e32d86b10cc9)))) (q (q (q (w 0x1ffa330c6b10cc1 0xf342774665896a 0x22c61ba84a68fff 0xeda3a1c2970e85) (w 0x119c19348b3865e 0x22d62278449065a 0x22de236832d0899 0xee245cc3fd094d)) (q (w 0xcb419348bb8672 0x22fe25b8326917b 0xc9a460c2d50dd1 0xcb41d848c38842) (w 0x8c60bf8230918b 0x14e23e8c7d10899 0x231e2cc859f0362 0xc9a464c423064d))) (q (q (w 0x113a465c46708da 0x11fc19348cd8676 0x23461a88326919f 0xc9a339c8750ce5) (w 0x9842f048758836 0x22fa469c5f30bf2 0x116c2f548bf896a 0x17dc0da853691ab)) (q (w 0xf1c09248d78be6 0x23661e683b0824b 0x188e31186b30c05 0x13c246dc3d9064d) (w 0x13c246ec4f50732 0x182246fc4f306ae 0xd441a048e18846 0x239640684e291c7))))) (q (q (q (q (w 0x16ca3ddc7990f75 0xdd41d848e7884e 0x17cc0da85f691d3 0x113c1a8844891d7) (w 0x23be21185e291db 0x23c625383930941 0x13ca479c5170a01 0x9c247ac16f07aa)) (q (w 0xfac11a84910ce6 0xd641a7851e8ce7 0x1274027838091ef 0xb5c18643818942) (w 0x204e409830c91f3 0x13bc278816507c9 0x15c247dc3250646 0x188c33848fd873e))) (q (q (w 0x89c2cd4623891e 0x541aa80348ce3 0x240629385a091ff 0x240e21c881f09cd) (w 0x2416240847b064d 0x241e10585230b41 0x242614d83110bda 0x236a467c479119d)) (q (w 0x7a447e48db87a6 0xd2485c5a10b32 0xd604a8091001e 0xed2486c339089d) (w 0x138a487c04f008e 0x1a6a488c4910fee 0x244e33b85a90d06 0x198a48ac1b30065)))) (q (q (q (w 0x41b386190c9a 0x24662b1854c922f 0x15942f1491b86d6 0x187c336491d8302) (w 0x247e2b081808c3f 0x138a490c2af0301 0x146a335c66b0f36 0x78c0e7479b8a56)) (q (w 0x249601280fa9247 0x6042b981970f35 0x1e6e3f78602832f 0x1fbe169815b061a) (w 0x155a493c5930be5 0x19b2494c57303c6 0x7343de466d8d06 0x24b61bc80089257))) (q (q (w 0x24be342865711f1 0x1122320c6590c81 0xec232cc445003e 0xaf2498c3b50036) (w 0xd0c222493385aa 0x24c41a249358cb2 0x11bc27749378762 0x146c0d585f89273)) (q (w 0x65428d493b8a5e 0xaac0c0493d8a5e 0x146c0108340927f 0xcf429049418a32) (w 0x14643d785209287 0x251616282468f5f 0x18224a3c5270be5 0xdac49b49498b8e))))))) (q (q (q (q (q (q (w 0x253619381251297 0x253e1b784b70939 0x16da4a8c5bb0c01 0x12224a9c5cb0472) (w 0x197418f4955854a 0x255e1b7849c8cbb 0x16cc2dc825b0bc5 0x256e3ce85e692b3)) (q (w 0xc7a4aec5330301 0x11f42fb431f8cb6 0x19de34186768cb7 0x10b2341c11f094d) (w 0x24bc271495f817e 0x1534028837e925f 0x131c30449618a9e 0x108427a49638b9a))) (q (q (w 0x12d43d5496589e6 0x25a6291859a92cf 0xb1616281df039d 0x11124b5c0a70011) (w 0x149c2cc496d8672 0x213e066884e92df 0x23ea42bc32f10ad 0xc1c37a48fb8992)) (q (w 0x185e30b800092e3 0x5e2000c6190001 0x18b40bc46198c56 0x5e631781788c57) (w 0x189a314c6b70c51 0x1ac434346278d56 0x18ae351862a8c5b 0x185a317c6930d11)))) (q (q (q (w 0x19e432e46178cf2 0x18de32686368cbb 0x1c62000c64d0001 0xe4c277464d809a) (w 0x1a1e19483b08cf3 0x101a344c19d048d 0x1a4e0578009067e 0x1f22351c10f1265)) (q (w 0x7940c0427b84f6 0x1ac6168830c8d57 0x60235bc39f0b3d 0x206c21b4719844e) (w 0x88438c49338bd6 0x25ce1b489368e33 0x231a4bac64104e1 0x106c47349778ad2))) (q (q (w 0x16d420e85b891cf 0x25ee025838292f3 0x15c24bec3b70762 0x25fe2cc85a103d2) (w 0x15be30681ed0add 0x43c30187fb0925 0x251a4c0c2d5095e 0x1e6c18749838b92)) (q (w 0x261e0578406930b 0xf544c4c16509e5 0x1e442f6498b899a 0x148c4c7c311131b) (w 0x26462cf85990416 0x264e11983e90b6d 0x26124cac5271215 0x16642d085590416))))) (q (q (q (q (w 0x11e44c149858a4e 0x1fee3fd8490932f 0x2482499c0c71265 0x1fec30049218552) (w 0x12423fdc2d5021e 0x169e30086a30b4e 0x1fc616b87f10c01 0x15ca4ccc5bd095e)) (q (w 0x24a42a6499b83c6 0x267e0638436933b 0x17aa499c2971265 0x16f425782d70c3a) (w 0x26862ae89608c3b 0x1a94186889b0bd5 0x226e33786670cae 0x1a462ad865d0d21))) (q (q (w 0x128a286c50d0b51 0x12bc3fd49a386ea 0xba617481808ff7 0x15be2e9856f0c11) (w 0x26724d2c5d30c11 0x149c4a0499d86ea 0x12bc08785a6934f 0x26a6132860e8b4f)) (q (w 0x113a489c913091d 0xe4c2a649ab8036 0x26be0aa88e4935b 0x14921f6c31f07d9) (w 0x134c1934525834e 0x26ce30789b189a2 0x257a4dac4f90b5d 0x23824afc5cd07e6)))) (q (q (q (w 0x88c0c048e18842 0x238445349b78452 0x26ee0ad830c9373 0x113422280a90815) (w 0x156e347855a937b 0x1a3e1a9834f0b31 0x26fe2cf83590b35 0x15324e0c22b0b41)) (q (w 0xfcc2d949c389fa 0xccc28f49c58b9a 0x10e404d83ee938f 0x6a40c043ef8866) (w 0x179c29285ea9393 0x272e17981808a4b 0x15324e6c1170011 0x2324e7c55f06de))) (q (q (w 0x1f742714397872e 0x1fa427149d18c02 0xac0dc49d3861a 0x14841a9851a93ab) (w 0x26be16889ae93af 0x13f44e1839312c1 0x276e19f844c93b3 0x27761ab835d0f9d)) (q (w 0x277e06880cd0011 0x10224f0c0b70161 0x253c4f1c4a3015a 0x253e19284b706de) (w 0x205a4f2c8db09e5 0x205e25085b7020e 0x279e1bf8007080d 0x27a64f2846709e1)))))) (q (q (q (q (q (w 0x26f24f5c4f90b51 0x26f24f6c323069e 0x25fa4f7c3230666 0x1fb24f8c3210a52) (w 0x14a428049f393ba 0x27d62ae87cf12c2 0x40c082809f0185 0x130c25f8326813f)) (q (w 0x155c1cf899a93ef 0x16ec2fa499b8a9a 0x1ad418686010512 0x1394342867d0cae) (w 0x261629389850776 0x1f7627287dd0c05 0x67a4fcc4b305aa 0x15a430449fb8042))) (q (q (w 0x146c4fd851893fb 0xccc239844c93f7 0x17e413e89fa93ff 0x1662500c51b1276) (w 0x1532501c55f07ae 0x14c41934a058abe 0x11cc2348326940f 0x159c02681ce9413)) (q (w 0x1462505c54d0aae 0xd444a04a0d8a5a 0x11f41934a0f8a32 0x109c4694a11890a) (w 0x285629389471427 0x1e0e21083990f05 0x285e191853111a5 0x127250cc55f0b31)))) (q (q (q (w 0x216430749e393c6 0x158c1934a1b8aca 0x287e15885f8943b 0x1282510c2d30619) (w 0xb4c1874a23822e 0x28062938a00944b 0x289e2ea829f0be9 0x183248cc36f1231)) (q (w 0x234a514c5d505c2 0x602515c32306b2 0xbd43074a2d9276 0xa8c2fc4a2f8aca) (w 0x166c0d785f89463 0x40a519c55d0a66 0x17540c04a358056 0x28e60ee822c946f))) (q (q (w 0x24e61c883931271 0x168251dc8db0f9d 0x236c50c4a3d8776 0x21b643686009433) (w 0x252251fc93b13f5 0x88c2d14a41903a 0x291616989849487 0x1272523c1ed0c19)) (q (w 0xba2524c39f072a 0xe6419342e985da 0x292e02f808a85db 0x2522526c56b0c15) (w 0xfdc40e83270ad2 0x16cc4c385b4949f 0x1a1e1b28686930f 0x123a2d3c2d50b4d))))) (q (q (q (q (w 0x199c3fa84330d0e 0x29462af83268d0f 0x24da529c3390a31 0x1eaa52ac3b106a2) (w 0x1e0c3044a578832 0x296e1b489e294b3 0xcaa52ec36b064d 0x448b865f063a)) (q (w 0x1244006803d0132 0x621b8433091e 0x3619d87b10899 0x26619185d311ad) (w 0xd9a195c0690771 0xc9a32fc8230cc2 0x159430546618ba6 0x109c20e87aa8f63))) (q (q (w 0x267e22b899e922f 0x296a2b7c56f064d 0x245c4934a5b864a 0x20744d28326924f) (w 0xf601e865e934b 0x232fc9f70945 0x1241da400187d6 0x29861bc855714bf)) (q (w 0xec252bc42114ad 0x163c1884a63865e 0xdac5024a658bda 0x299e05c80b0940b) (w 0x138a534c5bd0c01 0xbac0c0479d8f3a 0xc8c26b4a6b85de 0x1a1e1f5868694db)))) (q (q (q (w 0x1702537c3fb064d 0x230a2e0c65d0d3e 0xe542cc4a718726 0xf0c293880314e7) (w 0x29de1b583b094eb 0x25fa448c3c31121 0x29e619383c90a62 0x252a462c3c91189)) (q (w 0x2384193494b8642 0x1a1253dc55d13ba 0x6bc2d0478b8f16 0x200c4bd83b694fb) (w 0xc94243497b8672 0x29cc4bf4a7f8642 0x2a06295867094e7 0x2541c39310e9))) (q (q (w 0x138c33d86670fea 0x2a162938a528003 0x288a543c33d0771 0xcf428f4a238806) (w 0x102a0cec19d1513 0x2a44b64a8b8832 0x25b2546c339089a 0x2432547c41d0846)) (q (w 0x139a548c0ad014a 0x9840c0495b92b6 0x2a56336869a9527 0x2a5e1928569114d) (w 0x17e254cc56b0301 0x283254dc52f0566 0x6a40cf4a0d865e 0x2a7e1cd8326953b)))))))) (q (q (q (q (q (q (q (w 0xa8e29782a30be9 0x10ca550c3eb086d 0x16f44094aa387d6 0x123c334843a954b) (w 0x2aa63fc82be954f 0x25f2555c32d0889 0x2ab6190835113ba 0xc9c535839f0c15)) (q (w 0x10841ae85330bde 0x18342b48660955f 0x14c42998a6b0c1e 0x2ac621383268cc3) (w 0x1824559c7830be5 0x13cc23f8806956b 0x173c3054ab789ea 0xc9c1cf85989573))) (q (q (w 0x19ce06386729577 0x17e255ec56b1241 0x17bc2cc4abf855e 0x1982560c5690c12) (w 0x108c2f04661955e 0x1242561c5f5155f 0x13f43d74ac5821e 0x2b1e05480088f5f)) (q (w 0xcec2264ac9803a 0x2b360e585529597 0x24ba567c4710899 0xa6c390492f8966) (w 0x12ac3f58a248e43 0x2b4e27e855695a3 0xcec22684190f69 0x1e6c5124ad5919a)))) (q (q (q (w 0x118c14d89d28f37 0xb4c4478a2493a7 0x2b5e45e844c911f 0x2b6626684c9064d) (w 0x20da4d7c4ad135d 0xdac3c4483787ae 0x640ff8a9c8f13 0x2446256891083ff)) (q (w 0x2a7621184190b65 0x1c41dc4adb89fa 0x2b7e20c840695bb 0x1382570c2570c19) (w 0x16944794ae38956 0x128c056849c91e7 0x11e450c88ce95cb 0x2a961698aa495cf))) (q (q (w 0x10ca574c3910705 0x13ca575c4950cd2 0x4540a04aed879e 0x2840a340bb8176) (w 0xd8401a40a18286 0x68201ac095036e 0x13f44944aef835a 0xd7419349299386)) (q (w 0x8f42e585b495e3 0x2bd60f2859e95e7 0x4fc0a081eb00c5 0x202c197832695ef) (w 0x294023800895f3 0x2bf618286f495f7 0xeca57fc1530dc9 0xeda580c33b00da))))) (q (q (q (q (w 0x1282581c33b00da 0x11c24f4b05903a 0xddc1d883b90f06 0x284e50985f2960f) (w 0x2c2603880730011 0xf241d84b0b8dea 0x2c3e1cd8a60961b 0xa242d4887704e5)) (q (w 0x2c462f985f90b76 0x5ec0f281a10411 0xbf437d4b1385ee 0x1114564844c962b) (w 0x148c0c1888a962f 0x214a445c5190a42 0xf8a58cc17b042a 0x10842504b1b8722))) (q (q (w 0x2a2c2264b1d864e 0x128c20d82ec963f 0x96c12342ed894e 0x2c8e2dc85b31643) (w 0xeda574cae9076d 0xff42dc47d18fa2 0x16cc12d85b8964b 0x91c2dc4b2787fa)) (q (w 0x2c72593c3fd164e 0x6b40cf4b1d91e2 0x1132594c5190a42 0x2cae19d88cd0832) (w 0x1532596c39f0ae5 0x147a491c5571246 0x23b458e4b2f86ba 0xce429048ed8892)))) (q (q (q (w 0xed41a782ec9663 0xccc1934b338772 0x2cde19c8b28966b 0xf9a59cc2350b59) (w 0x8d413743e78732 0x22ec3e8890c9677 0xd4c22647d18672 0x6c2904b3d86ba)) (q (w 0xccc58e40198032 0x128a58ec44f0892 0x1a0e34184090836 0x22aa59fc41b0811) (w 0x149c28d48ab8662 0x6ac21185f49683 0x2d0e28d89fb147e 0x2d1627a84c90249))) (q (q (w 0x29425a3c32f100d 0x2cc0954a5190aa 0x14c42cc40b38216 0x153c2b281808217) (w 0x23ac3e48255058e 0x28244c34b498bee 0xb0c2ab860d092e 0x171c2d985b5058e)) (q (w 0x1f2457885f49697 0x2bc5a48b4b15e3 0x2d262e385b50b66 0xe4c12b89450aa9) (w 0x15562b186090c16 0x6042b282e50c15 0x17dc47587c904aa 0x251454e8b48928b)))))) (q (q (q (q (q (w 0x16d42d980af0aaa 0x16842b945558b8e 0x17d415a817b035e 0x284419387b306ba) (w 0x2bcc17e854f0aae 0x2bc2aa8af1058e 0x1ece54e85b50b66 0x25162a783950aad)) (q (w 0x1b1c3a9820f111d 0x1c2437c88290af2 0x13cc08388298292 0x23fc24484a3011e) (w 0x66c290833f0d26 0x240e789310032 0x91c0bf817d0376 0xd02447c0af058e))) (q (q (w 0x72c5308b29087a 0x20a407d4af18006 0x9643e481bb111e 0x540478931003e) (w 0x128c083801903f2 0x240cd85210d26 0xb1c123817f039e 0x2bc40e78301015e)) (q (w 0xe541d0855f0a6e 0x5f4190839f0736 0x2514163824702fe 0x148429b4829815e) (w 0x10f40fc82030b3e 0xdcc1c88987039e 0x17d4414854d06de 0x91c3e4817d02fe)))) (q (q (q (w 0x1ecc1908945058e 0x16d42d980af0aaa 0x18404a4373953a 0x1c04255870e8a6f) (w 0x20a62b0854e8f67 0xdfc00183411651 0x2bc62bd8708911f 0x2d2e1828b498dea)) (q (w 0x6043e481c51052 0xdcc47585f704aa 0xdce2da85b3015e 0x1bec5a6c1550dc9) (w 0x15cc1928986969f 0x1344cd854d0946 0x106c2054b5180a2 0x16d438544998932))) (q (q (w 0x1e763ce85ea96a7 0x146a5aac4fd0a41 0x106c2034b5789fa 0x22be45785de96b3) (w 0x18225adc02901f9 0x15ac58c4a47948e 0x2d7e2b2854e96bb 0x22bc2ee4b618382)) (q (w 0x12ac25686f28bbb 0x2d8e46d85a0915f 0x1d9a5b2c55d0b35 0x1bae45786eb0966) (w 0x2a82457c5c70c15 0xc8c26c466b8cd6 0x1bac3b44b678642 0x1ac03380088dd7))))) (q (q (q (q (w 0x2da62a987068ed3 0xf561ea83db064d 0xe6c1ac859307c1 0x2db60f1818096d7) (w 0x2dbe10c82150301 0xe64403881d09ad 0x20a25b8c4271362 0x46c2514b738382)) (q (w 0x1bd25bbc37b16eb 0x2dee1838b798af6 0x13ba5bec32507c5 0x16d25bfca9d11ce) (w 0x3f25c0c26104aa 0x2e160b48b83805a 0x27c619188db13e1 0x16642d0856b1391))) (q (q (w 0x2a3e54788909393 0x22725c3c979064d 0x183a4d4c55d1352 0x166a5b8c60b16e2) (w 0x15ac57a4b898a4e 0x2e2e2c386f495eb 0x26fc1e486fd042a 0x161c37e4b8d8ad6)) (q (w 0x140908b04971f 0x824025807706fe 0x77c41488590a26 0x7942cd82f505ca) (w 0x2c6420e83d316e2 0x201c30488db0ba6 0x15ac5c786f5171a 0x286c4244b919092)))) (q (q (q (w 0x2e441f18b1b0732 0x11544ad4b91971a 0x214c2dd8a8f0dfe 0x12f44d286090e1a) (w 0x1c0c44883c30776 0x2a3e2cd8523079a 0xd942a188590e0d 0x18843fa82bf0926)) (q (w 0x43c27286850cf6 0x1c0c5478701095a 0x1b0c0a88b91079a 0x79416683bb02f6) (w 0x1be437d82f50dca 0x2e345b882ef05ca 0xd9442c45438ad6 0x19ec3fa88490926))) (q (q (w 0x554256810f09ca 0x2e460278120951f 0x1b34427849d160a 0x256c22a84630dfe) (w 0x16ec386859b0a46 0x269425e8609083a 0xc9c0aa8a8f0e02 0xf7c1e883d70e06)) (q (w 0x1be437286fb0a86 0xb9417a81e505de 0x15ac1dd8b8d16e2 0x1754170860a8a87) (w 0x2a3e2be870685c3 0x10844a38b8d8e0a 0x4a426e848d09ae 0x4a440387028253))))))) (q (q (q (q (q (q (w 0x20744d887010dca 0xe7c2ea85a10a62 0x4a6170855d1452 0x138a559c5931565) (w 0x1b3437d815b0f16 0x114450882890552 0x12a42ea85f30bea 0x201c23f85f29727)) (q (w 0x82c2ca8b930e06 0xb841cf8ab30252 0x166a094c5d51452 0x23ac2fc8605035e) (w 0x14cc53e42e18a66 0x1662559c7831453 0x1e0c55985f50c0a 0x13ba170c53305c2))) (q (q (w 0x28f42734ab391b6 0x56c18686550d02 0x6bc16686fb0d9a 0x183414482af0566) (w 0x28f622885330bea 0x143c0c1851b0e09 0x18ec33382730872 0x94c1c487a68a1f)) (q (w 0x139c27181d9082e 0x19ec186831101c2 0x56c287864f0c4a 0x1b341a38291018e) (w 0x282450883270dfe 0x11442ae85690a06 0xeec2cc40e18dee 0x76632a868109ce)))) (q (q (q (w 0x764187820b0b35 0xb3417386e502aa 0xc0c22880e10c1e 0x174c2e38533034a) (w 0x38658a82e1147a 0x1c0c46783d31581 0x2112070c2e101c2 0x140c2d0851b1122)) (q (w 0x171c2e981ab035e 0x38451988eb0bf2 0x38609481810a66 0x4a628d857d0e09) (w 0x17e438385030356 0x23ac2e385331466 0x7662e988ea834b 0x1832129c5d50be5))) (q (q (w 0x115c1f64347900e 0x8d41c680b50696 0x4b409584e509c6 0x1a0415e8ac50166) (w 0x195432187f50c52 0x43c186864f0ca2 0x26c438086e505a2 0x56c30684a9103a)) (q (w 0x1b3437b83470e06 0xaa4155829f0df6 0x14c42ea828904ba 0x2d62ae860a8167) (w 0x175412980b30bed 0x38437c81a50302 0x233c40389fc8167 0x17bc44e8a8e8257))))) (q (q (q (q (w 0x1c2a0d2c5270e0a 0x22044d742538b66 0x15a430582eb0df6 0x108438086e5064e) (w 0x69440e89b10f06 0x17bc0c0812b0e06 0x38437c85330a62 0x2e4a070c0b308a2)) (q (w 0x233c38185a10416 0x1e0c2cc87830ad2 0x4ac17081808257 0x17d2095c0e10166) (w 0x272409441a594fa 0x1c1c0d285c70a06 0x203427341298f9e 0xb3446d870302ba))) (q (q (w 0xeec2288b7111c2 0x165c36186fb06ae 0x4a410589b7044e 0xc3414485f4834b) (w 0x56c27386850cae 0x1bec15785f485c3 0x174c30682cd05c2 0x233c19386cd0e06)) (q (w 0x6942cd85691422 0x4a41ab83bb08a2 0x4ac07080b30302 0x183412e85f48167) (w 0x38409580b30baa 0x3861ee83268167 0x1bd2094c11d0941 0x141a1412b8382)))) (q (q (q (w 0x18320d2c40b137a 0x282456f42e185e6 0x16d405782770bee 0xd1e2a2839506e6) (w 0x1c021a5cb7b0e11 0x1a0409484e30956 0xb5c35686f90dca 0xa6c40985eb05a6)) (q (w 0x2434382412982b6 0xe3638488270aee 0xfb61ae83510f29 0x270c102839b0769) (w 0x209c2bd836b0dea 0x2b6c19389450e12 0x1c491420589fa 0x105e0ca8191048e))) (q (q (w 0x16e42e5892b0302 0x22287c4fd0b66 0x16d405785b116a2 0x81428d45b18b66) (w 0x270c2b185b10bde 0x2b6c1938a0506d6 0xcbc19e833909fa 0x13f42e58a2c840b)) (q (w 0x270c27e8b0e8b63 0x24f40c0462586f2 0x189449485550472 0x251c057800906f2) (w 0x13f410285b10b6a 0xdac5374205867a 0x78c0e389c30012 0x816197833d040a)))))) (q (q (q (q (q (w 0xde419383fb0011 0x13f41028557128a 0x146a102c32f067a 0x143c0c085558a5e) (w 0x25141b589c30ace 0x16cc2e485cb064e 0xcbc19e84fd040a 0x114c22c803c840b)) (q (w 0x1fd4219848f0922 0x12bc2fe86b30cce 0x2b438081450dca 0xf61f486ff0806) (w 0xf2229ca610011 0x261c2dd85e304ca 0x256422984030146 0xe841cd85630e1e))) (q (q (w 0xdac4e18559073e 0x13f429e8325070e 0x4fa01ec70d074a 0x1a8c27186e50292) (w 0x19bc33386210cf6 0x1c0c25584550866 0xe8638789290ffe 0x1bd41d0855d15e1)) (q (w 0x72c02680430df2 0xde44e185571256 0x107c1fd87010012 0x239c37f83e907ee) (w 0x13f44bc823315b6 0x14ac20b851a8087 0x24a40f1892b0302 0xe8627e89c30aae)))) (q (q (q (w 0x148c35188790bcd 0x7840a289fb0dca 0x8cc0e782c502f6 0x14ac2ce41e18df2) (w 0x7845b98b6f0302 0x6a42d041e18a92 0x20a40c0852b0a36 0x1ffc381845503c2)) (q (w 0x51437241e186f2 0x15cc4c081ef03da 0x27ea0f7c70f0ab2 0xb160bd81c10a76) (w 0x1c0c37d84630251 0x4045bf83010d9a 0x64428d81b5036e 0x20b41628181039e))) (q (q (w 0x2ac37c81e103de 0x243de896b0486 0xe841b283ad06f2 0x10ac2e687010e1e) (w 0x16cc3d585bb0ba2 0x239c56d89790086 0x814386803d064e 0xce419e832f0dfe)) (q (w 0xd0201ec32909fa 0x146c4eb852b071a 0x13f40c081cf0322 0x2562021c051007a) (w 0x27641bf860f064a 0x27ec1a98341163a 0x10c0bd81df0382 0x8fc12180ab014e))))) (q (q (q (q (w 0xf427e8005015e 0x167a021c0510a92 0x4a6295860f0d56 0x7860bd8307039d) (w 0x173c12381290a76 0xe443498959130e 0x15244ec837f064a 0x2419b833f1282)) (q (w 0x13f401e80510086 0x6040e08b8a8253 0x16cc2e8824703c2 0x4a41b7832707ee) (w 0x13f40218009066e 0xb1c028803d0dfa 0xd0400284068087 0x78619f87968253))) (q (q (w 0x816193836f0251 0xc8419b880f12c1 0x16e44bc81e1040a 0x13f42a480510086) (w 0x20444f34043807a 0xb1e2ae8826858b 0xccc19b82c512b2 0x25142a7803d0646)) (q (w 0xd021c6c4fd0086 0x1405580a7163a 0x5ec414853a87f7 0x2419f81971282) (w 0x16cc2e885cd07f6 0x153c01e837b07ee 0x25141c6832712f2 0x27ea1fdc4fd0086)))) (q (q (q (w 0x7bc37c83050482 0x153c0c088290a76 0x2514193897911ce 0x6445c5441789fa) (w 0x5ec2b9852b0a36 0x16cc2e8842b082e 0x13c1a083f3138a 0xfec380837f0006)) (q (w 0x153c4a2838d064e 0x1bf427e83650086 0x17441d04043807a 0x25e41f989c50b66) (w 0x2e2a1c6c4fd064a 0x155c01e86fd0396 0x25621d0c4fd0086 0xcfc0f0838d143a))) (q (q (w 0xe3602189c309fa 0xc9c094856312b1 0x12ac3f7412989fa 0xc0414b87030df6) (w 0x1bdc08086cd16fe 0x95412c86f9039e 0x65c2c9823d0472 0x78c2ac870f1252)) (q (w 0x2b6c19285571386 0x4a416384fd12f2 0x25041a08015003e 0x13f438083a1071a) (w 0x10c4e1870d007a 0x17442e68196802b 0x4a619283f70b66 0x4a419389cf104d))))))))) (q (q (q (q (q (q (q (q (w 0x270c0f1803d0682 0x5427e80430aae 0x22e4026838c8253 0x10c2ab80150252) (w 0x1814252401589fa 0x16cc2dc89590156 0x116c49941298806 0x28c08086cd032f)) (q (w 0x9142dc83e91592 0x6540c886f71246 0x78c2e781810356 0x16ec27e85571386) (w 0x6641818922848b 0x1b3422d89330dee 0xfa456480a30202 0x16ec12289590f8a))) (q (q (w 0xe840048129130e 0xcdc1aa89d70dfe 0x5419183510666 0x13f438680431386) (w 0x155c0f18a2c802b 0xd4419b82c51386 0x172401e84fd0642 0x2db2021c0150b96)) (q (w 0x25044a289c30a5e 0x7840218327040a 0x172c2e4803d09fa 0x842874043802a) (w 0x78c0c0852f0a36 0x4a600a84fd1386 0x146c4fd80210f51 0xe544b78826848b)))) (q (q (q (w 0xc9c4a281290722 0x542e585c9007a 0x2dcc413412989fa 0xf427e817b048a) (w 0x4a41a8852d145a 0x13f42e580430b72 0x8e41b94043802a 0x812094c4fd0b6a)) (q (w 0xc1c2fb892315b6 0x16d4057824704ee 0xdca102c4fd0b66 0xcdc09482050482) (w 0x16d40f080af0012 0xf427e80430b66 0xd1c2d94043802a 0x71c2a7855706f6))) (q (q (w 0x4a627e80150086 0x14b44eb82790bf1 0x4a42e4832706a2 0x24f40c081c7128a) (w 0x13f400a80430472 0x14b41828a3e8253 0x24ac4a2832706a2 0x13f42e485cb048e)) (q (w 0x5402180070006 0x13f409483730252 0xccc1624129802a 0xf42ab8945064e) (w 0x25e42dc80430006 0x209a0f0c4fd0252 0x215449d403d807a 0x6a401e855f064e))))) (q (q (q (q (w 0x270c0c0852f0a36 0x172c0f08051038e 0x10c09485b512f2 0xc9a00ac4fd002a) (w 0x24a201ec55f0a52 0x173c01e853b0642 0x16d44bc85cb0087 0x270c59481810472)) (q (w 0xc02881cb038e 0x1e5427e8521035a 0x66c0044129802a 0x16cc2da81cf015e) (w 0x73a0e3c5cb15e6 0x2bc11e80090336 0x10a0f0c5b30b6a 0x6040e381e10ba2))) (q (q (w 0x14840d681e30a92 0x4a400a879509fa 0x66418181ce8087 0x1bf4448885e840b) (w 0x642bd85870e12 0x174410286f51652 0x1484094817f03c2 0x50200cc4fd002a)) (q (w 0x12a425586e50fc6 0x91624a848f021e 0x3fc381816d0df5 0x17a422884550526) (w 0x91433a878f0bce 0x1c0437f81970d9a 0x244088401015a 0x640f9819b0392)))) (q (q (q (w 0xfa456482050dee 0x99c2e789590e1e 0x16ec2e8826504c2 0x5fc0e381e10e1a) (w 0x1e5429184fd0a42 0x270c1b28129002a 0xd2c59440198086 0x101c2f180050a4e)) (q (w 0x640c081c1083a 0x542908795035a 0x1a2400441c789fa 0x71a0f0c0af0393) (w 0x17bc193836f162e 0x16d44bc85e30a5a 0x10c4e1812903c2 0x640c085fb038a))) (q (q (w 0x1e5427e8521035a 0x90c59441c7802a 0x72629081c9000a 0x167a0f0c4a90c1d) (w 0x1c3c57882058a86 0x1bd40e485b9038e 0x6040ee81c1038a 0x6b409480430032)) (q (w 0x543ca84fd0a42 0x241bc88268033 0x1c242bd86f50336 0x155c00a85210aba) (w 0x10e27e80190a9e 0x5fc0cc8305048d 0x178c2da8b790253 0x14840d6853b0646)))))) (q (q (q (q (q (w 0x5fc38480150f2a 0x153c02189450ae6 0xdca0ccc4fd0032 0x1e5429683270b92) (w 0x13f400c8945002a 0x72402781ee8383 0x1c040e082410df2 0x16cc09483f7083e)) (q (w 0xc9c2e488e712f2 0x15cc0bf81990a5a 0x153c00a85210f2a 0x642ab8365128a) (w 0x222a094c04309fa 0x1b3422a8297018e 0x4c3ff81010e06 0x1484594888f003a))) (q (q (w 0x5120ccc6ff0dee 0x66c0048045009e 0x1c044c086e50332 0x16cc37c83f307ee) (w 0x8f412b825504b2 0x2b6c4bc85d10472 0xf4386818111ce 0x4a429385291052)) (q (w 0x14840d680430e1e 0xd944a280150f2a 0x642a785590aae 0x8fc4bc404389fa) (w 0x6b4414803d0302 0x153c00a87950a42 0x4a602184fd0032 0x66619185c90f5d)))) (q (q (q (w 0x25640e0c52d064d 0x16cc0c085650332 0x14840d680af047e 0x25142a780150f2a) (w 0x4a402184fd0032 0x5fc2e785728087 0x25e4193852d123a 0x251409480430b6a)) (q (w 0x14840d680190a9e 0x5627e80150f2a 0x233a00cc2850899 0xed2021c47f12e6) (w 0x2b94004412986ea 0x4940388073096a 0x6661ba88e90772 0x6b61e7806f0769))) (q (q (w 0x71e4d882f50c21 0x72622a845b0db5 0x72437084570ed5 0x1d5c23186d68393) (w 0x17fa0f7c1c90eb2 0xd6c01942398d2a 0xc8448287ec847b 0x9065c786f4847f)) (q (w 0x16cc05382831641 0x25e454e83f30892 0x95600a870a848b 0x21a42fa842314a1) (w 0x2a542d742598bf2 0x21a213cc3eb1542 0x18dc33142858a66 0xb1e1aa8032858b))))) (q (q (q (q (w 0xcde361815d0e05 0x1f4a1a3c5630c1d 0x119c09243738976 0x232c27a438d89e6) (w 0xfee00880328743 0x232220bc0bd0209 0x1e0c5b8860d0736 0xaac20b443386ae)) (q (w 0xd8408244539422 0x122222cc53906ba 0x1262233c321064a 0xcdc37d4489815a) (w 0x2ee16f80ba866f 0x257a24ac3c90215 0xd5c4f6449988d6 0x14ee1ab8aac8a1f))) (q (q (w 0x1262142c17b0509 0xc844fa449989a2 0x159e0ad89d28a87 0x126e027849b0705) (w 0x4822cec0171355 0x21b22d8c003000a 0xdd459945d185ae 0x8428a8aee8bc7)) (q (w 0x1440f181d08a2b 0xe441bf46258a92 0xca41b28aea8c6f 0x53c3744663876a) (w 0x1a4e53884f28d13 0xc9420d83e509dd 0x1440e743e58646 0x17d2355c54f0a9a)))) (q (q (q (w 0x2a8c38046ad84ca 0x1b8616a8a688daf 0x1d5e00183790c29 0x1292102c56b0409) (w 0x151c2cd44a587f2 0x1e5e2b5860e8eb3 0x1e9e2b585dd1499 0x11123d4c4cd1195)) (q (w 0x10742f047af892e 0x1f4e2eb81808f8b 0x6023f1c073150d 0x2cb42a9480d8056) (w 0x20464a885f6901f 0x182a43cc01715f5 0xd4446148818bba 0x2a82227c449089e))) (q (q (w 0x34c366488b88b6 0x232634a8a68911f 0x1c1248ec3cd0b41 0xdd449b49298aee) (w 0x24ce00a87069257 0x2abc2fc49378e16 0x256611a827092a3 0x234211cc2390b55)) (q (w 0x257e2938a3f1686 0x10ce2fc84330b41 0xc9c2b48b710b3d 0x19842fb49738ba6) (w 0x10ce219853112e6 0x19862c285810edd 0x10ce21982210165 0x2ca4b9c52713f5))))))) (q (q (q (q (q (q (w 0x17d2219c43305de 0x2af421949818b8e 0x26be40384f09357 0x1962490c9210865) (w 0x17c452649c390ea 0xbbc11084330b36 0x18a219c9ab1242 0x24860a381410082)) (q (w 0x1c1a4d5c10f0dc9 0xf442d049c58b02 0x23b61fe88ec9393 0x274e1a9835d0efd) (w 0x27661a783570efd 0x6fa4f3c1c516bd 0xee15d82bd0076 0x13524f6c4230bb5))) (q (q (w 0x27d60a0813d00c2 0x1d324fec3eb1671 0x122a50ec5870b02 0x2aa42494a2d8846) (w 0x84c10b8180947b 0x28fe1bd8556842f 0x63a4a1c19b1285 0xa3430d418f8016)) (q (w 0x4744d1428d852a 0x2946036885e9347 0xed2498c3751261 0x17d2530c06906ee) (w 0x120c2fb4a6f8a4e 0x15560c8855494fb 0x154a2adc62b0ab5 0x2a1e2af862b86d6)))) (q (q (q (w 0x154a54ec3df0b41 0x13d2554c55f06de 0x14fc2494aad879e 0x265c46d453f8c06) (w 0x2af61e08904955f 0x26c2560c52b16c9 0x2b6e2b5860f137e 0x2bae1b0835b0b41)) (q (w 0x2072577c0b701b5 0x4942774af3937e 0x171620885c495f7 0x13c2587c53116c5) (w 0x227223cc9e508f2 0x11ec1ea4b178b76 0x183258ec4f109e6 0x190c4544b218b8e))) (q (q (w 0xf9c1da4b2d8c9e 0x28144af43e78f0a 0xc9a4afc4fd0f2a 0x167c42a8a05873e) (w 0x2d0e11589c89673 0x61614a818504dd 0x49414ac8cf09e9 0x233a5a8c4c9099a)) (q (w 0x2d7e27984f5099a 0x16ba5b6c5d31121 0x1a8427d85ab0b8a 0x171630c861b0c5a) (w 0x26c430cc8f71159 0x13ec2df85aa8c37 0x18322dfc68b02f2 0x15742cf462d8b9a))))) (q (q (q (q (w 0x1a861ef89888d17 0x13ba4c4c4211671 0x158c4674b7b88a2 0x225c0268b3296ff) (w 0x7a42a94b938aae 0x15b45034b9583ba 0x3822b6c59f0b42 0x281e2b680e187ae)) (q (w 0x2e5e130825d0c15 0x2e662cf89bf16e1 0x22b25cdc0cb0011 0xf742d04b9d87ba) (w 0x2e744d94b9f8a52 0x14b424285f89367 0x2ce427a4485854a 0xc9a59cc4f312ca))) (q (q (w 0x5ac58e4ba18a6a 0x2e8e1ad80fc963b 0x1c2a12cc2590b35 0x14ac4e44ba58b6e) (w 0x1c2400a8928974f 0x271437a4ba99082 0x2eb62c086f49757 0x2112300c4ab0c01)) (q (w 0x2e225d7c849002a 0x281a5d8c1ed03ca 0x161c3a44a078446 0x15fc2ba874e9767) (w 0x2ede1b08032976b 0x2ee62c385850e95 0x16825ddc52f0a3d 0x2ef61e885330452)))) (q (q (q (w 0x1b3e44687210d9d 0x1c8644687430da5 0x1b723a1c0c70d99 0x257a446c6d50afe) (w 0xaac2fb495f8a4e 0x18aa5e0c5d5177f 0x29742a6462b8ac6 0xc9c2b4860e94bb)) (q (w 0x15743834bc39362 0x2f162bd85810e12 0x2e6a5e3c3291545 0xb943cb4b9b819e) (w 0x161c2bd874e9793 0x2f3629a85a09797 0x17e25e7c37b0aa5 0x171c3854bd18512))) (q (q (w 0x20ae415870a97a7 0x1e5a5eac9370e09 0x149c2fc479785ea 0x2f6602f814297af) (w 0x2f6e38a84fd0e2d 0x4fa0f8c2cd03e1 0x174c2fb4bdd80c2 0x2f6617a8bd897bf)) (q (w 0x2f8619385310bf1 0x4fa5f1ca110209 0x3ea5f2c4bf017e 0xbcc0a04be7817a) (w 0xa8451a4be9817a 0x2e9e1148ba6946b 0x2fae11485351391 0x1b025f6c0570119)))))) (q (q (q (q (q (w 0x17da360c15502ba 0x17b25f7c2ab0b96 0x3f25f8c29308aa 0x3fa5f9c4210852) (w 0x51a5fac47d017e 0x157c4b74bf7817e 0x8d41f585ae97f3 0x2ff62ae870897f7)) (q (w 0x2ffe2cd81ed10d1 0x7ae17c81eb027d 0x224bcc9790e15 0x300e0458c0180ae) (w 0x1f22102c1e50409 0x16d62d985b5015e 0x185a602c5cb14dd 0x17d2088c1110226))) (q (q (w 0x12b437441138b96 0x2f1e2288bc6980f 0x11f4508889117f1 0x2fe615285270bf2) (w 0x1e9a604c1b110f5 0x5fc1174c0b85de 0x2bfc361422f82fa 0x303654d818095ff)) (q (w 0x1b32607c5850e09 0x53c3724c1182b6 0x1574540414f8d9a 0x305622b86cc9827) (w 0x1d6e37184570eb5 0x305e36181590d99 0x302a60cc3751245 0x15743554c0b82fe)))) (q (q (q (w 0x30761c980529837 0x26f2195c3790655 0x307e19c896d083a 0x1ec2610c3390899) (w 0xbbc2b285dd05de 0x308e1fe870a8f63 0x5ec113852b10d1 0x7c22088e2984b)) (q (w 0x584174831a91c7 0xdbc4cd89e2984f 0x58418d4c29864a 0x115c39342dd85ba) (w 0xe4c24d47278da2 0x302e2198c0a8937 0x1e9a3d8c17f0f61 0x10641f247a782fe))) (q (q (w 0x2c3e1918b0e87cb 0x28aa615c4fd0b65 0x5544974a2b86ae 0x24be17a8ada82ab) (w 0x2df256dc9cf1851 0x6c58f4b7d8646 0x43c488459d8b3a 0x2c7e0eb82ba9223)) (q (w 0x122a614c45b0d99 0x1bca245c4f512ca 0x241427a46f3821e 0x11ee23d89e4985b) (w 0x43c3af4c2f89e2 0x12e42794c318dde 0x1dc42c1874e9867 0x2bac019474f8f02))))) (q (q (q (q (w 0x1e0657f87028ee3 0x8f627a823d0209 0x2bae397857d0e59 0x30d62a981fb0769) (w 0x1fd415e89931589 0xff424e4c378c86 0x113446e8b3487fb 0x1b8625786e0966b)) (q (w 0x1b0a3a5c57f0e95 0x52e36686e50296 0x1c3261cc9290e11 0x12b43b24c299852) (w 0x30f64d587009877 0x1b1261fcc110df5 0xc1c38a415982b2 0x1c8c0ad86d09883))) (q (q (w 0x311621385b69887 0x1d5a623c37515c9 0x46c32f4c4980d2 0xcb440583268cbf) (w 0x1a41bc83b49897 0x5660ac86d2989b 0x26c45ec89cb0281 0x3ea627c02b005a)) (q (w 0x313a628c0b702be 0x72c51f4c4f816e 0x314e0af813c947f 0x19fc32b878f14c9) (w 0x16344c74a658d0a 0x163653284e70b22 0x12824c7cc070e71 0x220c07d4a65898a)))) (q (q (q (w 0xb4046488381fe 0x1460288a5e980f 0x1bd252fc6610de9 0x25dc1934c55981e) (w 0x22640ef87a692ef 0xe544634c579836 0x31664be83b10642 0x306a62dc29b11a9)) (q (w 0x274262ec89903be 0x181c57949d18b7a 0x317e16989d095e7 0x318639685830e49) (w 0x40212dc25b15c1 0x1dba080c35106aa 0x22441d8474b8e96 0x25c62c289708edf))) (q (q (w 0x1d32570c8930011 0x15f63a5857d0b06 0x18523a5c1751241 0xd12631c04f008e) (w 0x97417b41018202 0x2ac05685b898cb 0xebe1d7837e98cf 0x1afe0ae815b0d7d)) (q (w 0x1bd2634c3d11899 0xddc1d84c6b8b0a 0x1ba40a986c498db 0xf4453041538d82) (w 0xdd417688e88d83 0x154c5ca81ce8d8b 0x102c4664a618b3e 0x1672466c0051656)))))))) (q (q (q (q (q (q (q (w 0x12c1db459d800a 0x4941f988b498df 0x15d438448b58782 0x1c08f868298e3) (w 0x31ce1b8849c8d07 0x31d6192839513c5 0x22425c84b0df1 0x31cc1c04a8d951a)) (q (w 0x6600c851e98e7 0x31de1c0837b0939 0x49200cc3590031 0xfcc4b6435987e2) (w 0x31ee43188a898f3 0x16ba341c3770d05 0x232a431c8a910c6 0x157c4654c7d86d6))) (q (q (w 0x11b463e8803118e 0x2cec37c4c7f8ffe 0x320e10786c29903 0x67a642c7430dfd) (w 0xd8c42881fd0026 0x4e29485a10a3e 0xb5416b8b150df1 0x200c1c9897a990f)) (q (w 0x32263d1895892f7 0x111a645c2010de9 0x125c2774447866a 0x283e2938a0e892f) (w 0x149c28d81a90509 0xad42fc428592e6 0x251c49d85270bae 0x323e56c84f0991b)))) (q (q (q (w 0x1112648c3830771 0xe6c2a64c93869e 0x325e390871c992b 0x1cda379c6f30ecd) (w 0x1dda64cc73f0afe 0x11323bbcbb50af2 0x1b3264dc01b002e 0x305c3814c9d82ae)) (q (w 0x1cdc0ae86c6982f 0x172c4a34c9f8e92 0x1b6c0ab86ca9943 0x15fc3a341578d7e) (w 0x14cc48f46bf8ec2 0x20423b0c5a10b3e 0xe6435b48118512 0x247e1cf88c68d6f))) (q (q (w 0x328e1c98b950d6d 0x1d32652c5331461 0x9ea3a6cbb50eee 0x14442d9427b814e) (w 0x18025dac5f30eef 0x7e437a46018d66 0x1bf41808b8a83f3 0x32a62bc8708994f)) (q (w 0x13d2655c3db09e9 0x1eea656c3db02d6 0xb4451e4caf866a 0x2d3c3814a3d821e) (w 0x32ce10e8b9e9963 0x32d605b80cd01f9 0x29b265bc55d137d 0x56439d4a6d8642))))) (q (q (q (q (w 0x30fc381415782ae 0x5be0b78caa82b3 0xaf2655cbcb0de9 0x11b44034cb99356) (w 0x1d1c2bc87629977 0x32e44c984908e8f 0x1fd434286211356 0x43c61b47638cf6)) (q (w 0x1c942bf872e9327 0x1b340a686e4986f 0x3444ed4cbd8df6 0x311620d8c4493b7) (w 0x2eea65fc47109e9 0x66c2904bbb8322 0xab416e4cc1867e 0x106c210893485bb))) (q (q (w 0x1b940a886c29987 0x24d466181a4998b 0x15fc3bc41a5975e 0x15fc3bd4cc38ea2) (w 0x192c3514cc78ea6 0x15ac4a846e18dc2 0x25465c48a6f0a4e 0x2afa0d2c8bf0349)) (q (w 0x14cc1578ac30a66 0x1bda157c43302fa 0xf340214abf990a 0x9dc3e4404388de) (w 0x15b6110856c8f93 0x167a561cca10301 0x1f22642c561172a 0x168a164c0ab0592)))) (q (q (q (w 0x23f60bd81af11fa 0x1ffa650c8bf09dd 0x1fe45624cc9917e 0x33361b2848e9997) (w 0x1672667c3691005 0x82437a459d802e 0x2cd620d8b3499a3 0x251c5eb82610f89)) (q (w 0x335602b813e99a7 0x139a66bc2610569 0x2cd42244cd98fd2 0x2cd6069847109e2) (w 0x2cd266dc069076d 0x3545654cdd82d6 0xc00380d881ab 0x14ac15089d49597))) (q (q (w 0x174c4a34195832a 0x25bc0f489008543 0x275666c886083d3 0x41266cc5611711) (w 0x25266fc13f0f06 0x232670c0fd0f06 0x2140a34135826a 0x4fc0788094810b)) (q (w 0x170e34f85c299c7 0x138a1d7c391075d 0xd44474469f88c6 0x2ba41dc4ce586ae) (w 0x16f440d88d495d3 0xf340f44ce79116 0x33ae2de88d499d3 0xf4c50c852b12ed)))))) (q (q (q (q (q (w 0x28ea676c321064a 0x9743064ba19742 0x33c62ea85f719df 0x27f221dca950875) (w 0x2cc3864a9598f6 0x33ce452818098f7 0x33d62938ae7128d 0x155c04081fb1471)) (q (w 0xc22094c3750252 0x2d1c4be41fb8412 0xc9c4b7894a968f 0x17e267bc4951122) (w 0x31c38e4cf99452 0x75c15f471d8da6 0x1b3c64b41d783b6 0x1b3e2658a9683b7))) (q (q (w 0xdfa3f6c7ed135d 0x236c4b749af800e 0x18144568806992f 0x15ac085460589de) (w 0x33ee29885a08217 0x414081801d15dd 0xacc01587d50372 0x2bbe2998ca50452)) (q (w 0x140a67eca470165 0x14cc41a893b1466 0x24ee1508c96906b 0x195434081e109c9) (w 0x327c10a871110c2 0x2e241dd86c70e92 0x7a45038bb11276 0xa8439b81810ad6)))) (q (q (q (w 0xa244a385d5106a 0x7a40c041e197ae 0x20d42ea81e11122 0x28da0f0c9470542) (w 0x17e42f9856b1452 0x14cc54c42a18b32 0x257415046c78542 0x226410a8a5e8543)) (q (w 0x167c0ee88af0a02 0xa8636382a115ea 0xa86150817f0165 0xa82363c81d0c19) (w 0x1a043fe41e183c2 0xcdc37d830d0caa 0xf441e683bb059a 0x2f7c44842a183c2))) (q (q (w 0xa860f082a10512 0x1cec39586b10dd9 0xf242b58b708e23 0xa860f082a10166) (w 0xa842548b6d19f9 0x15745b841e183c2 0x1d260018c908543 0x1ff62a6839112c1)) (q (w 0x1462430c1e10df9 0x9a249dc941069e 0xb140df494185e6 0x13f43a741bf86ce) (w 0xf442cf42c58e9a 0x1ac012809286cf 0x8fc56c8c2e8e9f 0x9c06787e692bb))))) (q (q (q (q (w 0x1f9e25584e2804f 0x16824b0c01701f9 0xf5c04a4a078a56 0x2dc09f4a2980c2) (w 0x30e21480c29467 0x17ca356c25d0d59 0xaa40894a378a22 0x17cc66b85f88227)) (q (w 0xefe1df84e48553 0x201c54cc4811959 0x25760b1895c96e3 0x166410585230f25) (w 0x27dc4d147938b3e 0x14740ff83b69347 0x18be31786388a3b 0x1e5427e834f170d))) (q (q (w 0x1e561c983b08c73 0x242632786a51211 0x1fea5c3c98909e5 0xd4453847fb8b7a) (w 0x12825efc3b5076e 0xc25c8c49d1722 0x6ac03e800f01ea 0x17e41b1851f076e)) (q (w 0x11fc296832f09ea 0x1bc5ef8aac801f 0xc61e784f3079e 0x1f639982930e45) (w 0x2ab41e784810d25 0x144450c8af081eb 0x2a644a58a7714ba 0xe7c23883cf12ca)))) (q (q (q (w 0x1bd458e8aad120a 0xc437a89c50062 0xd8e10a86f48063 0x11fe0bd856b10a5) (w 0x218230fc61f12b1 0x2054510469394f6 0x15240e8481592b2 0x746104805103c6)) (q (w 0x153a0f1c55f19ed 0x7422a4c60f03be 0xd9c1da83b70a2a 0xc1c10e806f1392) (w 0x72c2ab41d187a2 0x245c44e451586f2 0x214e1e48891103a 0x2e4a4a5c03f00c9))) (q (q (w 0xe441cb4a5d86ea 0x18c60528630872f 0xf825c1c15f1705 0x6c43e748fb91f6) (w 0xdd43c24b938d16 0x3fc1af88c2985f 0x12c1d748c381f6 0x324608a813c875f)) (q (w 0x212097c12f0269 0x23442fc40858112 0x22ca09ac5f50ba6 0x5a404a48b38f6e) (w 0x26263c1898891a3 0x1c0a64bc41d0815 0x46466a4c9f8f66 0x32b60a48cb1066e))))))) (q (q (q (q (q (q (w 0x335e0a4808b066d 0x2cc445d83790a05 0x2abe55781e899ef 0x10e2602c29f1809) (w 0x19dc2484cfd818e 0x318e0018c6299ff 0x34061dc8391076d 0x1c3a681c5b10945)) (q (w 0x14ec4034d0585aa 0xf344008c3309e6 0x2244637876e9a0f 0x342619c896d07e6) (w 0x60252dc4c114b5 0x21545594d0b8432 0x174c3634d0d864e 0x115427146c78646))) (q (q (w 0x344622a84e69a1f 0x2c1619183f11609 0x20f2689c5330b41 0x29946584d1599b6) (w 0x894156831a9a2f 0x346e66286fa9a33 0x16ca50cc3251431 0x10cc43045b38b8e)) (q (w 0x3e1e3800e8b8f 0x3462414c1c51051 0x130454b416982d2 0x656114819490c3) (w 0x31ca63ac39f18e9 0x20fc63b4c73907e 0x31de1908cae907f 0x2b6a018c16b0061)))) (q (q (q (w 0xf3463f416b9232 0x23f60da88fc95b7 0x1a4a63fc0af0891 0xc8c45946938866) (w 0x32be0018d149167 0x23ea577c15f15dd 0x5fc4a848fb8646 0x31fe0538c7e92a3)) (q (w 0x10da47dc32511f5 0x11543ce4d159136 0x347644f86f69a33 0xc3468fc7e91a1d) (w 0xed2690c6fb0e06 0x13c254fc785153e 0x29ec1c04d2382ce 0x30cc4f283d30832))) (q (q (w 0x1c341f588888703 0x279637f83d38e02 0xbb21bec39106f9 0x22619c0470096) (w 0x9ec2db4d258c62 0x1d6c25586d884f7 0x10bc27384e508ae 0x310e621872a8eb7)) (q (w 0x1c325dac5c91769 0x60234fc7030d3e 0x30242cc4d2784b6 0x25142af87fd0b3e) (w 0x48c0208146928b 0x7ac0a04041824e 0x1c3c56886fa8247 0x16e20f5c7010df2))))) (q (q (q (q (w 0x49a2dcc40118fe 0x11c0934ad19126 0xc9c0708bcc9813 0x34ae68e870c9a53) (w 0x268203ec07d0e35 0x7b44a4471b928a 0xa4c51049459642 0x1bec64187089293)) (q (w 0x33462841eb83d6 0x320e3cc8cb49643 0xb82058c0cd0161 0x30240a24d2d8b9e) (w 0x1040a04d2f807e 0x128c59f84a68083 0x1e6e169879a967f 0x244047815f11fd))) (q (q (w 0x3c55884ee811f 0xf3450c8cf515ce 0xbc04f48ff8a4e 0x34c65088a1e9563) (w 0x2aee21087831575 0x1bb439d81510d95 0x233c2fc415182a6 0x159442c88ae82a7)) (q (w 0x344e10c8d128d97 0x1c32699c36f1411 0x32e269ac6cd0536 0x231265cc6e505a2) (w 0x31be196889118de 0xdca69bc30102b1 0x3d40d64373823a 0x324605b8c9081eb)))) (q (q (q (w 0x34e603580251495 0xf3c1ea83df11f5 0xf564c583a11196 0x32823b0cb6f0ec1) (w 0xe4c45e40438086 0x262e09283b5076e 0x303c37a85b91611 0x32f447c45b989fe)) (q (w 0x32f247cc6fb0dca 0x28c40c040f581ea 0x30142938aaf1576 0x2aec50a4a319752) (w 0x28c41a58ca18a4e 0xa6c47c4a31900e 0x266247cc6fb0d9a 0x52436186f5041a))) (q (q (w 0x1bec59a8cdd060e 0x18bc11b499985fe 0x16a404e854109f6 0xf4c3fd8491091e) (w 0x276386870107d6 0xa6404e89990dfd 0x1fd413585050e02 0x1c3453486b30d7a)) (q (w 0x27617f86fb05ae 0x163c6628a9d0e11 0xc2c18685230416 0x23e404e82378bd2) (w 0x1aec35c86570f1e 0x1bec16b887d14d2 0x1c3438786e505fe 0x24cc1838bac813b)))))) (q (q (q (q (q (w 0x28c404e82998e16 0x12a445f880715b2 0x1adc10083b4813b 0x160437a83cd0726) (w 0x109c3bb42019752 0x804193897d0836 0x201c00a83cd1216 0x212445f89331752)) (q (w 0x16043f04015802a 0x49440184048403 0xc2e45f841b1506 0x22a2202c46f12d9) (w 0xb544d58ac50ff2 0x32f42418aac89f7 0x2de22a0c149198a 0x13ec37c458f860a))) (q (q (w 0x101437f858f07d6 0x8d437044058dca 0x13ec2c786f889f7 0x12a418584050e1a) (w 0x2b6437288bf0e02 0x27400a870b0dee 0x2c52185c8070e1e 0xc2c413440585ae)) (q (w 0x8dc58a430b8e12 0x1bdc27d86f910fa 0x1c0456c86e5013a 0x1e3c35d8657117e) (w 0x12a43858a690d72 0xc2c00a8ca10e1a 0x34aa11bc8070e1e 0x1564353458f85fa)))) (q (q (q (w 0x18be2d0859f0a46 0x8da0cbc3eb032d 0x13ec37c858f080a 0x1c2c1858ca10e1a) (w 0x1c0404e86f7002a 0x1b94403870f117e 0x1f7c422401595b2 0x17442288149013b)) (q (w 0x163c17e86fb0c3a 0x13ec37c85770e12 0x22fc38084a90dee 0x1c1456c86e50e1e) (w 0x201c43e870d002a 0x5438289710e16 0xe4c2a68b8c846f 0x14042138327073e))) (q (q (w 0xa9453e430b802a 0x160c52a86fc880b 0x1c14237878314e2 0x1be22c7c237002a) (w 0x1ad42d38b8d1052 0x193c32886430fea 0xa2414f830d0302 0x32f42c78ca50bee)) (q (w 0x22fc380830b080a 0x8dc00a85010e16 0x1b9417f86fb05ae 0xa7e403870f15b2) (w 0xa7c202c5770e11 0x30e214fc0150e0a 0x16143f045a7802a 0x1a9e00a861d8e0a))))) (q (q (q (q (w 0x69623787df0349 0x169c2c780150139 0x1c142c28afc813b 0x20e435845a7802a) (w 0x26ac45486430c9e 0x2740a485a70df2 0x1bec185858f05ae 0x8dc14f86f70d4e)) (q (w 0x1c3c45f87010e16 0x27656c86e5100e 0x7442e58bbf02e1 0x1bd43f083050ec2) (w 0x2b643828585108a 0x13ac276809d002a 0x82c3f886fa846f 0x60425486b70ada))) (q (q (w 0x17e42dd85cb0a66 0x2b64372870f0bee 0xc9c2758149100e 0x27400a84ff11ce) (w 0x1bea14fc4ed046e 0x17442d181810442 0xa242dd85f10b96 0x2ebc2dc898a8617)) (q (w 0xa7c47e830b130e 0x13fc4738327073e 0x52427684eb046e 0x201c38788bf0952) (w 0x27400a8ad90dca 0xa7e27f8986846f 0xa7c185c94d1089 0x69404e88bf064a)))) (q (q (q (w 0x8dc14a8015046e 0x17241858b8c853f 0xa7c1e688448617 0x5411b81a50616) (w 0x321c30141a5813a 0xa7e00a8844846f 0xf344b28a05118d 0xa7e0d28015053e)) (q (w 0x1b9438784a9046d 0x694463855915b2 0x8de2768807002a 0x169c37c82d51325) (w 0x1c0425482370d66 0x2b64372870f117e 0x8de14f809d100e 0x109c19388db123d))) (q (q (w 0x5600a81a5046e 0x2ff20d2c09d1752 0x1a3c3828b8d0aee 0x8de4948709100e) (w 0x1a2c38285851915 0x21141e6897d076e 0x30e411b84b90996 0x24145588806846f)) (q (w 0x131c267817d055a 0x131c0e0429f8996 0x22bc385430b8996 0x13b6149879289d7) (w 0x15b6081825f01f9 0x22b22c7c94b0125 0x258c5d045a78ad6 0x86456045b98aba)))))))))) (q (q (q (q (q (q (w 0x1d9462d86d88ba3 0x8fa2f8c7550e72 0x11443f346a782da 0xedc0258a8c8d6f) (w 0x33ba370c00d1006 0x19a4562475584c2 0x285a334c3eb1542 0x15942a447618b4a)) (q (w 0x2e241cd89008a93 0x78e19281e28eef 0x1fc6193889119f5 0x295c2db82c90bed) (w 0x224417685c907ee 0x319a164c3750792 0x134431645b789fa 0x16d62da85f68c5b))) (q (q (w 0xc9a0a6c14d0dd9 0x8b2414ca5719ca 0x22fa41cc68b1726 0x26b44d048af9532) (w 0x6dc5db48f98aba 0x23f61bc8adc836f 0x1f3a485c5bd13f9 0xbfc0ac491f8542)) (q (w 0x252e4fb87aa9267 0xc8c2f183f70b62 0x253620c80fc8b63 0xcda4b2c4551545) (w 0x3274361497185fe 0xd2c293819c930f 0xc1c37a85850e0a 0x221e00b88869317)))) (q (q (q (w 0xc44186820b03e1 0x1edc1cb8b0083e3 0x94036833b0f76 0x26660678b2b0292) (w 0x21214ec29d17cd 0x1edc05f80fd0842 0x292c02f81e5011a 0x2fc1988486935b)) (q (w 0x64c0138a350046 0x32c414e89ad0302 0x25c403680251332 0x33c4c582ff0292) (w 0x33e4488c58804f 0x24ca0c9c41f1299 0x291c17b4027804e 0xde4566429d8c1a))) (q (q (w 0xde4028855285ef 0x2a405288b08663 0x1b141ab8018890f 0x22ec19c8803008e) (w 0x144029401986ea 0x1a4487836d00b2 0x2b94681800880a3 0x8c60be823080b3)) (q (w 0x221a362c5610aa5 0x2af4278493387a2 0x16443ee494d89e6 0x1fa451045918b16) (w 0x25c60dd82c08fbb 0x29c24cccd01064d 0xec4370897b07da 0x31e21f6cbaf0672))))) (q (q (q (q (w 0x2ebc1f688910f06 0x112413d85f687db 0xc9c13dc3f30b92 0x167c61a81ce92f7) (w 0x2a1c1b5855f190a 0x14cc67c49ad8786 0x24d664989348a67 0x123a4ccc3391331)) (q (w 0x28dc22247f78fee 0x285e33b848e940b 0x30620b2c16507a9 0x118c4ea43d594ba) (w 0x1f7a4eac15b0536 0x57c6714a31970e 0x20e457a87a6946b 0x28de231858c9073))) (q (q (w 0x6fa52ac29704e5 0x124c0ea803900aa 0x1914418812d057e 0x116c67e40398c52) (w 0x4b60b6894c80ab 0x6fe3458cb70541 0xdd419d80730771 0xcee4d4818083ab)) (q (w 0x147a22dc32f1619 0x29da0d4c1b10352 0x24ea0d8c8cb0782 0xf062938901123a) (w 0xbe20b6c16d1859 0x43c37444939762 0x1b542bc86de8c53 0x1b7e1918c6e8dab)))) (q (q (q (w 0xf34374c3390dc1 0x20fe41f8d249063 0x204616988111441 0x1c2a4e4c21d1391) (w 0x10c42484a7d96aa 0x28244bd443189be 0x1b6e60886da8923 0x8d459d81f50575)) (q (w 0x25ee592870a83eb 0x199c366867b0d3d 0x12e45a3469f8872 0x132446d8b5e951b) (w 0x1fb465d89e88993 0x341c1c087ec953b 0x201c23d43818972 0x128223dc23f0fda))) (q (q (w 0xf345184ab18972 0x2af61e683b49463 0x14e41918353019d 0xd4e17e86aa819f) (w 0x1c2a562c3510a3d 0x8ac1b347d78fae 0x2b162968ac4959b 0x2b0a546c4cb1519)) (q (w 0x2d9c0d24ac383d2 0x2c3655688269603 0x2c320dac1b50209 0x2c366588d1b0292) (w 0x346c58ac1a51639 0x32f46588b0d0902 0x2c5611f8b14961b 0x2c3465e8d1b0292)))))) (q (q (q (q (w 0x1bd2592ccb1161b 0x1b6c38e4b2b9a26 0x1b6c369471d818e 0x1b6e02f81808da7) (w 0x1bec38787c30df1 0x24825a3c657166b 0x97c12e8147073a 0xd6c1fd80fe84bf)) (q (w 0xfee0be8417017a 0x1c2a416c82d0e15 0x173c38545cb8b96 0x13f627e870a8b9f) (w 0x177a2edc5a50bb5 0x16942f045df8b4a 0x1ef63de870a8bc3 0x92a281c5a50a05))) (q (q (w 0x1694205424b8b4a 0x17362e6870a8817 0x1c2a1f9c3f30e15 0x169420443f787ee) (w 0x10362d2840c8813 0x1c2a201c4030e15 0x169412644018802 0x9262d28248849b)) (q (w 0x1c2a2e4c5c90e15 0x169432642438486 0x22e645c870a8c9b 0x228a280c5a50a01) (w 0x169446948a38b4a 0x254e4a9870a91a7 0x229a4b1c9630e15 0x16944de48a78b4a)))) (q (q (q (w 0x260e4c1870a937b 0x1c2a4cbc9970e15 0x239c38544998932 0x28562d28a1491cf) (w 0x1c2a4f7c5a513dd 0x205c385477f8efe 0x278e2d289e2902f 0x143a515c5a51455)) (q (w 0x293c385450f8b4a 0x150e2d28542949f 0x26e24a7c5a5129d 0x169454b49b98b4a) (w 0x288e511870a952f 0x284a593cb270e15 0x16942ee4a138b4a 0x12262d284888bbb))) (q (q (w 0x1e9a5aacb810e15 0x91438547a78b4a 0x22062d28880848b 0x1c2a4c0c9810e15) (w 0x29043854b239646 0x27664ec870a9483 0x1c2a476c8ed0e15 0x257c38549d393a6)) (q (w 0x2b4e569870a92bf 0x1c2a5afcbaf0e15 0x2f6c3854b819752 0x1ec62d287b0970f) (w 0x307a5c9cc2b0e15 0x16946054ba18b4a 0x1753 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19109802627395240610011181250073182240),(6,972895730972352647),(7,1121523315909451977),(9,72846304000435343800713398),(10,132506252452040),(12,71032915284528047613993099),(19,1008920128266493985),(24,123708950913169),(26,70427603630808318149271692),(28,4649849668905177246855952763819621033412083729),(29,777516413555760094553181634604),(30,8892398125847945208020),(32,544759510679549847462585991314),(33,616566985831266862540575596744),(40,936862535705043083),(42,12618117929805699014681),(44,8117553791813754781834),(62,9150449853955188408377),(66,66498631664601462463430801),(71,515043206896254627164032450700),(76,9335174029561080512725),(78,133056008265928),(79,534854176828936409132123234440),(80,8117414157133615882380),(88,64987511238522682488291475),(89,139104932995244),(90,1139544862318485692),(93,8117409665079062012051),(97,995394484165582994),(103,614091105900306089425457766568),(106,972895730905047175),(112,132505379938449),(122,557135586673924122975054995489),(128,569517102945257196904988704902),(133,9335174030109359808685),(136,1824007880823758854),(137,1121529913448865973),(145,5111711971772808855189187672096916),(146,123709286916303),(148,4766925871952262943298156806602913),(149,129204227498030),(150,1013430876330533017),(151,66800826086393288456257672),(154,9335174025161289031864),(165,85772108693537),(166,8264843959344669401113),(167,85772108308513),(168,1008911880117420065),(169,1121523865665241272),(170,4612122915974116999197),(171,1008911879848984609),(172,123158188458017),(178,123709487816849),(180,869298093518168209),(181,8929282601847367581901),(182,1013424279059439769),(183,1013428676904624273),(188,222104838832168),(194,11437526291494759424041),(199,10847144907794660253719),(201,7859263322892843270280),(202,8892371075658583056529),(203,36574286205931623916429337),(204,8670983144970064019631),(206,1044962121035997319),(210,15101305032),(212,127006882013353),(214,1013423729169260689),(216,8670983143871089336518),(218,70427898747188300177637512),(219,128102769434758),(223,1139543212648005808),(224,1121524415823773900),(227,9335151509361906786461),(228,1117015863091470423),(232,1085481322133446801),(234,8670956121173276352647),(235,1414190210337841178),(236,1139547609419653289),(237,1116998272919207993),(240,76473745654660274002067534),(241,9187564045424532250829),(244,1121528813870252205),(245,5111761497232619485836955431338016),(247,1117015867252736089),(248,792352958149339777467081490464),(250,6369444173129812637842476311650351),(252,11879669806),(253,58035302350049520953639054),(255,100067437764751),(256,1581163),(258,139104395698349),(267,98967926202513),(279,1080963428250927248),(280,1080969475833340048),(283,139103657795805),(284,37783212025555599678210098),(286,4564077006535383658608659358941318),(287,1085491218744606873),(288,1687726),(289,100617327632498),(290,1017931727581429874),(292,837769598330101875),(293,819754100241612915),(294,837769598262722675),(297,134155586912370),(298,15772475506),(300,76171514199765411257778348),(301,139102986346675),(303,544756790485752738703819907216),(316,34760233285634986286137366),(317,9187573042178493685946),(322,623997044324487282064853745838),(326,1842038771873669164),(330,1121520016233693344),(332,15503646834),(334,76473561092630749182853276),(335,76472860120860096462061721),(336,9335137998013873062076),(337,1121530463137489065),(340,75264192533143952200892568),(343,1121529364297031849),(354,133606770761934),(355,896308694488260742),(356,75264598474127206478651599),(366,7121285482350571135129),(368,1139544860908757149),(372,106115557032093),(374,986403230916870298),(379,1062978718568669323),(389,9335174025712856998109),(399,186372858675272),(405,1058459725174284427),(408,1062978718636040331),(411,123158188392481),(413,9335137998014611030184),(419,1139539913106628796),(421,1966263),(425,8707921672961107804332),(428,8302021239699354034383),(433,132503030833198),(435,1085497266461343889),(441,1013430325232271517),(446,1053962173599563979),(448,1139543211977171104),(454,8302025744398761451680),(459,7564079388915934544008),(464,1013428127618662560),(471,119860794843279),(479,12987016787981905428497),(480,75264524642109967967109296),(489,111834788881267204559659058),(490,8670987648569691291822),(498,8855450582408893153424),(499,72543814313632103021019278),(502,8966203114341464228055),(503,846853145309220565352855535686),(505,118211795902578),(507,120410819158130),(509,534853270134576201759936684176),(510,1094495670428688586),(512,118211661160562),(513,120410684416114),(514,1966183),(516,963886882650996851),(517,981901281160478835),(518,981902380672106611),(523,65288783476248604570755208),(536,856683826994317094600625569815),(537,139104932995265),(541,1670883296013762582),(547,7969961829224621981831),(551,995413729243398294),(553,75263159357832243644145800),(556,614088687900872197106937569428),(557,1085494517682487497),(563,1008925627905581208),(572,1121528813467697312),(573,1139543211976687769),(575,9335169526511208628397),(578,1121523314298642585),(579,1058466322848080019),(580,121510196109427),(581,74961702814824861019668632),(584,9187573041627999568058),(585,623997044324473749823011897524),(586,1121528814205788361),(587,8302021240249109840075),(588,9335020892325443477618),(589,128657693171867),(594,8117553797862142460051),(612,9187564039927443488925),(629,1139547610761625714),(630,596758433233301089616807780384),(637,37783396492986988307603485),(638,129208120270962),(640,15436898419),(641,15705333875),(646,13651113095330674655303),(647,981902930294153331),(650,1058470171138973835),(654,574474002033364376239985836209),(658,931039717331005828323848421448),(665,1121528812863619241),(667,62871706577752443885592712),(669,9335137988668561154249),(671,7708172341677700124820318760296474),(672,75263934238194521875161121),(673,626470506329985814232024293491),(676,1139539913509404845),(682,1121523315976298665),(685,33853944816841031007174696),(691,4464548965583463874585),(694,7969808679346279465096),(695,76473745650166570851860680),(702,15705358542),(710,36574175444400737622622240),(711,4219246330294658346999938901188744),(712,37783101264017565484982304),(718,1089990971020664967),(723,9335137995814782705837),(728,601709891565230457882338771079),(729,1139547611231699154),(730,75264635376617605148655798),(731,1094503917570711699),(732,76473524293741836055969961),(735,8195009592078595304595239553302568),(736,36272091640008665385730100),(737,14905527722240192970804),(738,61479310120983581885907971940762877992),(739,1139547611097399374),(740,136905641074802),(741,136905640812658),(742,139104664330354),(743,139104664068210),(744,9335137998015349252265),(749,1135043461982617715),(750,9150688572223633391731),(751,1117027411990839411),(752,1135041810500321395),(753,1058466322848104590),(760,931005870987166365753912754266),(768,15200680130468276559932),(770,76473598080715931871019216),(777,213856219643910),(778,8486466158039661658246),(779,222652312666118),(780,1085497268072161446),(781,76473450484245343788908701),(782,1884353),(783,12654984380961251581974),(784,3547451),(785,37782916774058281973399612),(786,130305752514731),(787,3449113),(788,7084252335878412132379),(789,1139539912234213546),(790,1139544310683238557),(791,596749969571990183645884940344),(792,120960977133715),(795,981899631557959818),(796,73450914556265487023046834),(797,3383607),(800,3547447),(801,3383611),(802,3416379),(805,3121467),(806,1062974317032202355),(811,3547457),(812,118761685926023),(813,1121530461929537689),(814,222656742391880),(815,986399382491603083),(816,15705358383),(817,4219253764885110406635521900691482),(818,1013431426891784399),(819,3383639),(820,284754017687192385712879280150),(821,284755528881373903497283764246),(822,3514711),(824,1085497268139204777),(825,2332704912893443004169322554933273),(827,3514715),(828,1013428677374484683),(832,3514721),(833,8929210537655454359691),(835,1022601344229814078840305811543),(836,7084252339176946802713),(837,1139543212648169648),(839,132506990485703),(840,33853944816845430664527916),(841,9335174030111171772494),(842,3121523),(843,3416435),(844,3449203),(847,5030592224785789858132144985210902),(848,1085491220019650705),(849,11585118278274758623261),(851,1085491218744877209),(852,3121463),(853,8707921672960638042284),(854,136904768463029),(856,11806208973589243494429),(858,3416445),(859,12987485177736650776608),(862,3383667),(863,128657491869786),(864,1085487920612253835),(866,1085496716369961130),(867,1139547609620979900),(869,9335174031210683383981),(871,9335169527061703041229),(873,1008911879848075288),(874,131955221004312),(875,12618554794363924963398),(877,810740302440702093),(879,1085485721589457035),(880,8523368657784785199302),(884,1040450275608494287),(885,1135030266030686301),(889,9298140883638609731611),(904,792349332072929274772731658272),(905,128657894260832),(906,16108011694),(907,16108044462),(908,132504104632497),(909,76473450479738995181469876),(910,554655172754491303161277718551),(912,1116998270905163831),(915,7896044216647773003834),(928,131955221332032),(929,83568722632727),(931,131956026753114),(932,70730204160229230425260167),(933,37222846517228019213326997614924824720),(934,16108044494),(935,62870636662092568835793031),(938,139102986379445),(939,8671005660219421343883),(940,8892389116999019921579),(941,871585958027008451779867836448),(944,9298280541962477576307),(945,874059421176295198406792937531),(948,96217066512527),(951,1085484072322023622),(952,8892123369431062618246),(955,1121528813870227632),(959,986407080079966322),(960,123155772473377),(961,14832836817),(962,113813011112078),(963,968358042658816138),(964,1058459725644292241),(965,1589806406348177440),(966,136349643186265),(967,3449209),(968,3088705),(969,596758433233301089616807788576),(970,995409880751382726),(971,1139543211641249949),(972,119311441690777),(973,37782916774043986778521632),(974,36574286124867380446691360),(975,36574286124865180886564896),(976,83022926962826),(977,3088695),(978,131951059804241),(979,9335169526508390031475),(980,1013431426757615773),(981,1058466873409683663),(982,1117024664621293736),(983,8154447287659701821638),(984,9335169523210190692467),(985,138553095626845),(986,977397681265098894),(987,116562259992721),(988,954876934080757899),(989,968386083359498375),(990,842271545871089778),(991,1013423728900579470),(992,11437526296992653131814),(993,11806479192865622130736),(994,1135041812513841332),(995,118211527385238),(996,102266997989522),(997,139104596893867),(998,2629947),(999,1139543212648366288),(1000,1040449725315334286),(1001,1121531011685253288),(1002,1121523864993988761),(1003,1139547609016713330),(1004,1139543212648317130),(1005,869296444452176025),(1006,13023964301730452537376),(1007,1085491219751624864),(1008,1581102),(1009,1040445326933483655),(1010,65289669010057027776749704),(1011,12987070831177367224352),(1012,2892097),(1013,1445708812874547232),(1014,1139543211977146528),(1015,309517654397557380915957006361),(1016,9187564032779678744752),(1017,120407060603014),(1018,3383643),(1019,1589821252104241226),(1020,2842939),(1021,37783396492986989851140125),(1022,8707921672962785812686),(1023,1085491220020134095),(1024,1139534415280070816),(1025,1040449725382910154),(1026,1139534414675706009),(1027,139103322218696),(1028,106115288629401),(1029,1139531116141191322),(1030,810742501195522185),(1031,76171182131344440615600298),(1032,7708108006276379231926934898696224),(1033,36574286084320138514333728),(1034,309519768837001462063827255318),(1035,777500097263769101223275757627),(1036,3449175),(1037,3088727),(1038,139103053766856),(1039,2892119),(1040,1121530462063755417),(1041,213310893555784),(1042,1687665),(1043,1966286),(1044,1058466323519627468),(1045,1139547609419415666),(1046,1062978720179241074),(1047,1139543211977187537),(1048,8892371098751481864399),(1049,1013431426219999344),(1050,9335174030110903435433),(1051,1139543210634641553),(1052,5132063721132262641663872142262416),(1053,121508719665298),(1054,7674777888649368436870),(1055,8117553796213009211526),(1056,1966314),(1057,1687655),(1058,1884366),(1059,1917007),(1060,1917134),(1061,1135009371148263485),(1062,113262583087151),(1063,118211795427475),(1064,132505111175335),(1065,9335137998014544224463),(1066,132505715417264),(1067,8892371093803075444872),(1068,129206173802669),(1069,1135039063399211180),(1070,1080987070167130256),(1071,1040445877024571527),(1072,9335169527061702992077),(1073,284755830743754298146871984154),(1074,6494024117452704669832),(1075,3039553),(1076,9298244509318241452204),(1077,7084382987553988771984),(1078,37783211921949166198521888),(1079,932325396946477190),(1080,113809252556943),(1081,986406530055766216),(1082,121510196510920),(1083,3039543),(1084,10403111055),(1085,98967926169768),(1086,138555109056627),(1087,3088755),(1088,9335169523759611019379),(1089,455612715245090992391564951686),(1090,9150639008432972570679),(1091,114363102060679),(1092,13651153631026661179442),(1093,103367622207080622914215958),(1094,128656686120984),(1095,118209782145048),(1096,132505379938511),(1097,129207784136843),(1098,1058466322848465038),(1099,129207784038539),(1100,1139543212648317098),(1101,849303339624973870246088081440),(1102,1139544862318485724),(1103,105561236906039),(1104,1139531116342493384),(1105,1117027412326383731),(1106,139104060407989),(1107,9335169523761758765171),(1108,11585073225236054728730),(1109,1085481323139809415),(1110,1085497268072218825),(1111,1013431426891325585),(1112,1058466323049865370),(1113,1040445326866129038),(1114,8966131047950527881366),(1115,1013428127551529110),(1116,986406529451376754),(1117,1040449725315760270),(1118,968390482010407111),(1119,123709890977992),(1120,7084252354570109820987),(1121,66800678634040638034854036),(1122,1085485721589465289),(1123,9150670557827942711496),(1124,13688047119174080364604),(1125,123709622509772),(1126,8929206034605582499975),(1127,136904298930380),(1128,62871263855890825760309384),(1129,9298280537014675341427),(1130,13872496542762007986201),(1131,9187577558973267247304),(1132,1085491219147604166),(1133,132506252378321),(1134,123709555318944),(1135,123709823721632),(1136,139104060383445),(1137,119310837670039),(1138,29319845722916825407553568),(1139,124259646742642),(1140,1058466322915647686),(1141,136905573990569),(1142,986406526230118514),(1143,1135043461982658740),(1144,120410617782426),(1145,124807925784691),(1146,1013430876196315281),(1147,127007620407462),(1148,76473450479738995382894798),(1149,8855410050012112601245),(1150,1058459725174530187),(1151,9187564045425673248975),(1152,1121528813870252208),(1153,29319698144468883111936022),(1154,123709622419609),(1155,132505110650929),(1156,1020135437826175646525613670425),(1157,916113412467674390415538610231),(1158,1040449725517127830),(1159,114363102093451),(1160,29319808829438023770046493),(1161,35063091961364546388115530),(1162,900821639964467334),(1163,1103511116020621519),(1164,1139539913509396685),(1165,1139539913509298381),(1166,1085495068646301872),(1167,9335137998015416565948),(1168,544755279439118145865691332752),(1169,8670987639222433071242),(1170,55616491349509745386070151),(1171,5050916750045727257143868984533199),(1172,1884273),(1173,71032878391039350506381512),(1174,1058459725509836934),(1175,1139543208688459933),(1176,1058466322915647623),(1177,1085481319784390791),(1178,8486475169637500330190),(1179,15503081578),(1180,1121520016703463627),(1181,8560329705974331482318),(1182,1121523315976364201),(1183,1121498023584923801),(1184,76473560930495114746503316),(1185,1040455772629491847),(1186,1139547611231649965),(1187,1121530463808970968),(1188,96718677800160054364004384),(1189,8670956118424497488029),(1190,1013430876330262681),(1191,8670983144970533838963),(1192,75264561580636857687212205),(1193,1121511768218574962),(1194,616561847416868611005405929655),(1195,1058466873409683661),(1196,11437499272096421175318),(1197,36574286156395326617550880),(1198,132506251927705),(1199,616566986015761318276620468338),(1200,65287897906425678936473735),(1201,1139540463198052466),(1202,103367622207083921718042694),(1203,8670983144970466771151),(1204,132506990280809),(1205,98416425255046),(1206,1040450275608510671),(1207,1121528814205984976),(1208,1414224295198343194),(1209,75264524642109965081100456),(1210,1950089428668399638),(1211,76473708761179823500034248),(1212,124259109585010),(1213,1017933926738837618),(1214,8634058125577939419334),(1215,9298244509318241714380),(1216,1139547610493157490),(1217,9187564043225643262066),(1218,5050916748228279694518374927663136),(1219,83572547919905),(1220,132505983983792),(1221,136903090692231),(1222,1445722007819452472),(1223,8043645193034236928064),(1224,596758433233301074223644999712),(1225,1022612225890252600466699935773),(1226,76171514199766513923891408),(1227,9187564043226247241842),(1228,8523364152535823220878),(1229,9298240006267967611082),(1230,76171182131347190535807180),(1231,12618009843415447429145),(1232,76473450479738995181469900),(1233,8670956116774760177821),(1234,9335174027361318961352),(1235,75264524642109967228846280),(1236,1139543212648267957),(1237,85768014356507),(1238,8892389103253648261258),(1239,981897982156300435),(1240,139103053611165),(1241,76473450484245341574242449),(1242,1666456664415027250),(1243,132503232192657),(1244,9335169523761758806131),(1245,11806353092076122865689),(1246,8043753311868605218931),(1247,132506990485680),(1248,1085495067505336465),(1249,8154433776310325674119),(1250,1916975),(1251,1044962121573015718),(1252,1085495067438080145),(1253,1139514621117661341),(1254,986374640459923590),(1255,1085496717980950733),(1256,309521584070576447957808676896),(1257,1049459124130619506),(1258,36573585072016539659739153),(1259,127008761258150),(1260,986406529921523826),(1261,1040450275608043655),(1262,1139543212648243401),(1263,118207768879242),(1264,63475173277808086433841299),(1265,8117553798412569755763),(1266,111834788881316133498413106),(1267,1139539913509134509),(1268,1085491220020125856),(1269,1666456664482406482),(1270,1135043461982863577),(1271,8523377665534265466995),(1272,9298244509318174744777),(1273,9335137998014946812064),(1274,41875225666782005104206695762565955729),(1275,121510733349021),(1276,37782916796570231252451357),(1277,8560329705972183711912),(1278,111829918476942290041921591),(1279,1121523315238314134),(1280,9187564043226314375342),(1281,1085496718383489169),(1282,75264635322574959376261330),(1283,1085494517749383337),(1284,136903762043084),(1285,71032730754029767500349595),(1286,1121523315976560841),(1287,75264524642109967430238414),(1288,136903761952921),(1289,9298280537015010918515),(1290,76171514199764863985320051),(1291,1932094823784398922),(1292,1085496718383653069),(1293,1139539913106604205),(1294,15705161775),(1295,1121523865061171353),(1296,11806479192865622130720),(1297,990912325082046578),(1298,11806479192865622065184),(1299,1139547610493149365),(1300,72845344589573134576918664),(1301,1135044009322422387),(1302,9150688561780017922200),(1303,1139539913106366621),(1304,1085491219147391136),(1305,66496823744058005826723980),(1306,4462667441651053929332178511077516),(1307,36574175444388092634726425),(1308,7084346957107501006992),(1309,9335137998015416770772),(1310,27808651491859996669722653),(1311,1058470171944280203),(1312,9335174027361318928498),(1313,8892393620597372199057),(1314,5050916748228279694518374927654944),(1315,139104597278893),(1316,130306826453197),(1317,53199119357155448965939336),(1318,1139544862318100653),(1319,76473745654661923538010226),(1320,1040445877024596103),(1321,1044962122311327951),(1322,11437526291493953937430),(1323,1058466323519676623),(1324,1139544861982793937),(1325,9335142492817743012045),(1326,1058470171944542347),(1327,15705358510),(1328,596758434229817130051825942666),(1329,1040445877025063113),(1330,1139531116342124698),(1331,64383048328715367900954771),(1332,14020088512500852293692),(1333,139101174472872),(1334,1008927827197239452),(1335,1121530463808970936),(1336,121510599155912),(1337,9298244509318241714379),(1338,9187564043225576104141),(1339,1058460275534569670),(1340,76171514199766512648708300),(1341,1139543212648243404),(1342,1058472919313989746),(1343,1117015867454570701),(1344,1085497268072095913),(1345,121510196502728),(1346,9187564043226314367183),(1347,1085496716705767594),(1348,1044962121035858055),(1349,1089990971155439762),(1350,76473192207307015183794383),(1351,1917031),(1352,1040449725315375251),(1353,134702590951592),(1354,287236849089221411937397956634),(1355,9335169526510537777267),(1356,123708548259985),(1357,1121523315305160857),(1358,1139543211977138336),(1359,1067469673812541582),(1360,12618090910408166268950),(1361,12618090910408166268998),(1362,309521584070535900715809177632),(1363,27808651550416138681237526),(1364,1085496717511073962),(1365,972895731106570441),(1366,1013428677307007121),(1367,9187573055923462873261),(1368,1139534415481421978),(1369,1085491220020134100),(1370,9335174031760506552529),(1371,1139547610023592096),(1372,1139544312226742453),(1373,1085495068377948360),(1374,1085491219147604110),(1375,117659959230487),(1376,9335137998015349260457),(1377,75264598474125007254061224),(1378,1121523315372531878),(1379,116008611299462),(1380,116009685147786),(1381,117657945956491),(1382,1085497266461483153),(1383,1013428126947156118),(1384,8670987648018525937810),(1385,1058472919582457970),(1386,968387729405624455),(1387,7969961830324536705174),(1388,123709890822301),(1389,74962293205220159091564751),(1390,932356186829086859),(1391,981904030141407378),(1392,1058470167649075334),(1393,12987070831177367224400),(1394,120960977551507),(1395,9187564045425740357849),(1396,8634058125027579117706),(1397,128658297012282),(1398,1013430876330262673),(1399,75264524574524632911257745),(1400,1966127),(1401,9335137990317962666160),(1402,1139543210836074669),(1403,544755278406032920444406988938),(1404,76473081472792229632860314),(1405,1013430876934668495),(1406,1531950),(1407,85771571437601),(1408,1135030815988334748),(1409,968388282986668167),(1410,1139531116678127770),(1411,8080651300866537078923),(1412,113811198722191),(1413,113809252540462),(1414,123707944304673),(1415,1121528813467541680),(1416,5050894460773731803735194545209366),(1417,313091682872998208164800610350533086134406),(1418,1085491215993086097),(1419,1139543212648267893),(1420,9150670557827942441133),(1421,8265082710607321956496),(1422,123709823328401),(1423,11585046203638290464813),(1424,64986551913254707258335368),(1425,8338874179505261527154),(1426,12886179873),(1427,68312389450507019835555954),(1428,8523413684433464967302),(1429,1121528812326428718),(1430,11843327642267988451354),(1431,1040450824424702118),(1432,1040455773166624934),(1433,986402131404865678),(1434,11807051219845809373232),(1435,69823804979453883109982342),(1436,1085491219214500000),(1437,11437499272096421175334),(1438,128107534688406),(1439,8929210537655118545042),(1440,1121528813870399654),(1441,1085495067438227601),(1442,8302030247448095752349),(1443,15976015380504168038448),(1444,1966254),(1445,1966267),(1446,85768417058849),(1447,105563586043937),(1448,9187491980133442781341),(1449,134155586650226),(1450,124257230561394),(1451,1094503917638443174),(1452,995415378779332754),(1453,65289410570967669760229511),(1454,9335169526511208620205),(1455,1687666),(1456,1139539913509036205),(1457,1085495068646342832),(1458,1139543212648366256),(1459,1135028616763613340),(1460,129755929460842),(1461,1067481219825541326),(1462,9335174032310597722319),(1463,132503232192687),(1464,1139534415615172753),(1465,1085496717980590253),(1466,990912328102027403),(1467,1058466873409249419),(1468,1425521),(1469,123709823778905),(1470,1008923428546789520),(1471,9335174027912148689113),(1472,1966194),(1473,65289410557456870878118033),(1474,65289410719586457463455889),(1475,131956630470770),(1476,1121528814205984944),(1477,1425487),(1478,1917158),(1479,1687599),(1480,8117553796211801292946),(1481,1099007517198532722),(1482,129206173704365),(1483,139104060121269),(1484,1139543212715114672),(1485,100615582834826),(1486,1085497268072161425),(1487,1085494517279621265),(1488,74055229829061571216269427),(1489,65289705903524282327285908),(1490,134154512908402),(1491,1085494517682217105),(1492,1139543209829310579),(1493,1917102),(1494,1425515),(1496,1121528813870096557),(1497,123159127523375),(1498,75264598429080764441837767),(1500,15436726319),(1501,1121523314097250473),(1502,1121528812259319953),(1504,1139547609419391129),(1505,9335137985368885264541),(1506,16980484143),(1507,12618550336945597931607),(1508,1139543211641364653),(1509,16107814959),(1510,1085481872895901865),(1511,1062978719373934731),(1512,136904768684089),(1513,139104933027954),(1514,7651278950),(1515,1121528813870317752),(1516,76472675437228434505547921),(1518,66498483964537087903039633),(1519,995414828620832910),(1520,9187564034979037544632),(1521,75263159371343042257780872),(1522,66196547657538609962229900),(1524,76472675473257231524511897),(1525,1085481323140030609),(1526,62870046285209169762017416),(1527,1121529912375025817),(1528,113643491624268673533354039),(1529,8154420235271450837128),(1530,75263491412736369298186390),(1531,66498779238544706291048588),(1532,75264524660127114047447193),(1533,111829881506892948957519927),(1535,9298244509318241558704),(1536,707145415577936006),(1537,435803256654173686345998860422),(1538,9187573055923462529205),(1539,62871558931738411075223692),(1540,981886983751221391),(1542,9187518998980616093849),(1543,1884207),(1545,9335137998015349399721),(1546,83569393999959),(1547,123155504037921),(1549,76473450479738993033724076),(1550,66800715464475091397607563),(1552,1040450275608486038),(1553,120410953375858),(1554,9298244509318174482601),(1555,7121271971551621914777),(1556,136349643120727),(1559,1058466322848489614),(1560,8486484144393913065499),(1561,986403230782185611),(1562,71335294263840300300902575),(1563,128656686399546),(1564,1966310),(1565,9150566911255912357917),(1566,119857236893723),(1567,105563317608481),(1568,16108011703),(1569,8265006138415116664865),(1570,133605495578802),(1571,1058466873409659027),(1572,8671005660219421368459),(1573,76472638732920062094139546),(1574,1058460275534078091),(1575,626446022704158281875865084041),(1576,55616380669045303061651592),(1577,56825306493165181198278796),(1578,1884334),(1579,626472622208528154501192302766),(1582,76473450479738993235148974),(1583,2535600816706162261670369016897568),(1584,126457663143994),(1585,1035945575932190859),(1586,7084401006901038776476),(1587,133605830647955),(1588,1085496716705276043),(1589,1425511),(1590,986402681496584331),(1591,8892299034010014261387),(1592,1966187),(1593,1053963273782313099),(1594,1090001416650145997),(1595,118210990121095),(1597,139104395559032),(1598,8670983143871089336523),(1599,118761685672083),(1600,11437819058456290058278),(1601,64987289796530653948436616),(1604,13909362977973501091862),(1605,11879440430),(1606,5050916748232006472816148891484312),(1607,1013428676837245085),(1608,56826413324833400894414988),(1610,1058470171273437386),(1611,1103514964244193426),(1612,128656686448704),(1613,118761685377159),(1615,138553499271261),(1616,76171514204273961841959112),(1617,1085496717645291693),(1619,1687745),(1620,1966159),(1621,16107815086),(1622,67707963330605608711839777),(1623,936862535235518603),(1624,123158188490785),(1625,1085494517279613073),(1626,65289927079803932852248712),(1627,1139543212648112304),(1628,11585257889863609835570),(1630,105563586494497),(1631,1013428127618302105),(1632,1040455773166362759),(1633,136355147006072),(1635,138554170261628),(1636,8892344073855182692552),(1637,11621863147636018077725),(1638,1558357077675171922),(1639,8523382168583667310797),(1640,792727004046802990),(1641,76171514204273961841918163),(1642,66496823744058005491163275),(1643,67706930240855147390500897),(1644,9187564045425672847533),(1645,936862535235281035),(1647,4239479217460481894408915371786376),(1648,4482848325663525781442146834940040),(1650,1058466323519627465),(1651,309521584070549423609117614102),(1652,9187564043226247192749),(1653,113643639274792352479641625),(1654,76473708761182573151494313),(1656,1139547609688113333),(1657,1139540462862172328),(1658,9187577559523358728417),(1659,73148535450834849361936523),(1663,1932094823784398874),(1664,113813212414094),(1666,138542559223837),(1667,1139543211977072800),(1668,73451135912682525975765131),(1669,1085466478122492076),(1670,8892344074404670046384),(1671,12987052816778924843040),(1672,12987052816778589241376),(1674,42041297796418856933272514776873041942),(1675,76472823218374097180508193),(1676,36574286124867380379582496),(1677,105563586428961),(1678,105565331071033),(1679,11843354684208932642848),(1680,554655170503718310191405924384),(1681,1013430876934512797),(1683,1139531664017686696),(1684,8892285518811005001873),(1685,136352328237113),(1686,1139544311152943261),(1687,4462669911486872336897757622165643),(1688,1121523864255864985),(1689,9187537015030876397771),(1690,136349642924089),(1691,123157047607329),(1692,435807790716356108556700885127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533249,get4 s2533249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315a0b5c5a502d5 0x169463a4baf8b4a 0x21862d28860976f 0x23322cec5a50b39) (w 0x22d438548cd8b4a 0x1a0e2d28682916b 0x1c2a5dfcc670e15 0x1d8c38543fd87fa)) (q (w 0x264e4c9870a8ec7 0x334a157c5a5055d 0x16944a84bdb8b4a 0x1b3e2d286ce92a3) (w 0x1f122d9c5b30e15 0x18e438547c58b4a 0x2d5e5ab870a8c73 0x1c2a089c1130e15))) (q (q (w 0x16944f64be7980a 0x2abe557870a93db 0x296a5fecd090e15 0x16945454a5b8b4a) (w 0x30162d28cf69517 0x1c2a605c5a5192d 0x169459f4bb5976a 0x25164a2870a967f)) (q (w 0x1c2a365c6cb0e15 0x34b438545b98b72 0x2762d2809c9823 0x1c2a164c2c90e15) (w 0x18b438543ed87da 0x30662d28ca08c5b 0x20e22dbc5b70e15 0x9ec38545a58b4a)))) (q (q (q (w 0x16d62da870a84f7 0x1c2a2d8c5b10e15 0x12443854839988a 0x2ae655c870a8923) (w 0x1c2a561cac30e15 0xb143854bef97de 0x1c2e4578b1c858b 0x1daa1f2c3e50815)) (q (w 0x149c2be48af9876 0xfd44694b1d8e9a 0x14fc15f4c1f8892 0xafe08784af05aa) (w 0x256216acccb0d45 0x1a8e327853f8c76 0x1d92615ca09128d 0x17fa616c75d08aa))) (q (q (w 0x2a8a61dc2bb0c96 0x114436b4c45903e 0x284093814298af 0x29fe2658a7e98b3) (w 0xc941b784c113c5 0x127420c89e298b7 0xc9421488c298cf 0x31e60558ba498eb)) (q (w 0x230a642c1e505f1 0x202418d4c879012 0x325e2418bee9927 0x28b264ec2331749) (w 0xbc4306880111be 0xe34691480182ce 0xf1c1d0438d82ce 0x59c1c68ad9099a))))) (q (q (q (q (w 0xf1e5a284f0871b 0x237e10585590f35 0x17fa2c5c58b0bfd 0xaa2516c6510d6a) (w 0x2b625a2c5330a62 0xb0c12344818902 0x2bca12dc25b0c1a 0xb0e4a284eb03ca)) (q (w 0x27642cc4af38ad6 0x227c68c49d393a6 0x182c2dd870d0e06 0x88c11081e502a2) (w 0x12e426284a90ad6 0x20742b586ff137e 0x227e2b5881d13a6 0x183a4e9c1e508fd))) (q (q (w 0xb0c2b5889f040a 0xf7452142c38ad6 0x1bd42c385c6913f 0x26fc2cc82150f06) (w 0x290e2b5881d0a62 0x166c1d285ef0b8d 0x140444c85ef8afa 0x183c5d881e503be)) (q (w 0x290c52382c30ad6 0x81610287a69487 0x2562161c2c31486 0x30dc521c9fd10ee) (w 0xcc11183670d7e 0x3fc08280c50022 0x9ac0bf82b70dfe 0x2a842f8401182f6)))) (q (q (q (w 0x18fc31d866d0d4a 0x310c0f7871d12b2 0x9ac37f81490022 0x126c3b78a1c8023) (w 0x54437a8611027a 0x88c10a81e503ce 0x2ea42b589bf0d1e 0x29b20f7c3230292)) (q (w 0x177c0f7449b85ea 0x15ac0bf80110646 0x5243f68ba90586 0x1e9c24d88a68023) (w 0xb0c0f7c3230ad6 0xf5c111859e8937 0x177c19381c702a2 0x177e5d4856b02fe))) (q (q (w 0x10ac0e3c1c71961 0x15ac008849b0bbe 0x460a487ed1752 0x1fb45d4856b038d) (w 0x7bc00885bb0292 0x460a482c30fda 0x1e9a0e3c2f50f4d 0xc9c1ae85a303ca)) (q (w 0x15ac3c1842114fe 0x5fc00888a3148e 0x5fc17288808023 0xebc28981fa83df) (w 0x2bd45b2847f0a9e 0x1e9c0f281df10b2 0x2ea4161826b0022 0x32c2008c56b03de)))))) (q (q (q (q (q (w 0x15ac5cc41ef85ea 0xebe1108b9883f7 0x177e19b849b8ad6 0x7ee2ef822303f5) (w 0x15f22efc4cb064d 0x177c4f985a70a76 0x17340fd88db09ea 0xb0c2b5860f0c16)) (q (w 0x2c92008c0110292 0x4600882f505de 0x52454e82ef03dd 0x440a48a9c83df) (w 0x4600881ef03f6 0x7be135849b1a56 0xbd40a4847b1961 0x7bc00882ef0e42))) (q (q (w 0x11e44178ab68023 0x10cc65841ef8292 0x14c444f41fb8022 0x11ec4d8879688f7) (w 0x10cc0fd83370ad6 0x7be00881ef0022 0x5ec5c4821512e5 0x1e5c08589b083f7)) (q (w 0x140447c857c8217 0xe9417a856b09d6 0xc31b447b8b8e 0x140c30c8b95033e) (w 0x2e240fd89b1042a 0x171c1d2810b08f6 0x13ac161817b04d6 0x42e3cb82f50ad6)))) (q (q (q (w 0x26c453d84950af9 0x134c085878303d2 0x71c085c56b0f2e 0x42c5ae8a5e838f) (w 0x22b44488a1c88f7 0x11ec5e1892f06c6 0x15ac17a81c70c5a 0x1614276873c88f7)) (q (w 0x13b64168bb91122 0x20b427685850ee5 0x6fc10a887b0dea 0x7bc0bd817f08f6) (w 0x182c2dd862d0216 0xebc2b582f5038e 0x126a085c56b05ea 0x8545d641c785de))) (q (q (w 0x279c3308afc875f 0xc14575447b8e5a 0x11ec2c286f516e6 0x29642e3447b8a02) (w 0x2c645b985ef0b3e 0x160c2c286f5042a 0x2384448449b8ad6 0x14f42bf85c7163a)) (q (w 0x17143b9859b0b3e 0xa2c14782930416 0x1a6432786b1061e 0xb4445486470c86) (w 0x126c61886ef0e7a 0x7bc2b581d30bf6 0x140416181c70216 0x1ce2145c47b046a))))) (q (q (q (q (w 0xf64536428f8c52 0x2ec4281891f0c1e 0x15ac0fd852712de 0x17a43c8830c87b3) (w 0x42c1ec820488f7 0x816135828b0586 0x171a145c29308f5 0xf664a289890b06)) (q (w 0x224427285cd0ec5 0x1d9466188af08f7 0x11ea24dc3bb0de2 0xa2c39c8c99131e) (w 0x42c0f782c30936 0xeec2cd8523038e 0x2e640ef882d0b3e 0x11ee102856b08fe))) (q (q (w 0x11ec3b5828b0e75 0x7bc2b5859b0a46 0x2bd4275447b838e 0x26bc12344ed8ad6) (w 0xe9427f88390d96 0xe642e385b509ae 0x25145e984ed0f06 0x5fc135847b1712)) (q (w 0x81408582c30ad6 0x8545d542b98572 0x182c21384d71946 0xae40f2860f0586) (w 0xa2a15cc10b0ad6 0x183c39981e512d2 0x11ee0f7856b1792 0x1cbc14583af12d1)))) (q (q (q (w 0xa2c3bc43af8e66 0xc142cc8523175a 0x182c21384d70732 0xb0c2b583af05ca) (w 0xae423d810b03de 0x2d45c989d2875f 0x328c26b85cd0836 0x42c161847b075e)) (q (w 0x1cfa1d7c2b9040a 0x109c26b8ca3175a 0xb9430783050c16 0xb0c2b583af0e46) (w 0xebe15c81c70216 0xb940f283d90e59 0xebc275847b9762 0xae6102856b0572))) (q (q (w 0x1faa1d7c68109c9 0x1f42cf830d0776 0x15ac391872b08f6 0xa3a23dc1e505ca) (w 0x18843c782bd17e2 0x1394342867f0936 0x7bc0e384a908f6 0x106c5d282330776)) (q (w 0x1f2c416859b0a46 0x135c23f83ed0dfe 0x794085859f0732 0xb0c2b58609149a) (w 0x9ac10282b90b76 0xa24415428f8e06 0x13b432787830e22 0x11ec3ae86ed1326))))))) (q (q (q (q (q (q (w 0xb942b586090952 0x19ec27242e5949a 0x1d7c57a89930776 0x2ec417283d90dde) (w 0x12a40f2847b051e 0xae42dd8609149a 0x7bc161856b04d6 0xa3e10281c70216)) (q (w 0x169c40342b9846e 0x258c46d828f0572 0xae6102828f0ad6 0x183c0f288db0b3d) (w 0xa3c2b589630572 0x22b411b41e5840a 0x182c213880711b6 0x15ac0f282cd0c1e))) (q (q (w 0x71c5d68884851f 0xe642cf82151946 0xa3c305842709ae 0x13ac085860f0586) (w 0x8142b581e5059a 0x2eb468c8778838f 0x12a41f686ff0e26 0x85437a81c70cc2)) (q (w 0x135c65183990b3e 0x13ac2dd8427051e 0x794166860f0c16 0xb0c0f7810b040a) (w 0x24545f9410b8ad6 0x9ba0e3c42901fe 0x15f20c7c271031e 0x7961798ab90a86)))) (q (q (q (w 0x7940f7c55d1091 0x26c426880e1098a 0x1ec2d041e5866e 0x29409e8615019e) (w 0x114c29d856d10ae 0x15ac30383830302 0x131400380050aba 0x320c05b84d101c2)) (q (w 0x26c45f584d3005a 0x11645cb818080f7 0xd9c2cc84950446 0x5245f5807b173a) (w 0x134419b80e11362 0x26ca03dc159016e 0xcdc17981e503de 0x17c04a407b80f6))) (q (q (w 0x8a45e641e58446 0xb403d81e50302 0xcdc0ac89b101c2 0x24a03dc4d10292) (w 0x14d41b080cf00f2 0x2f0c0708b9f1382 0x141158301037e 0x33e1788433000e)) (q (w 0x2dc09e80a5190d 0x440678c1700c6 0xbfc21982f10dee 0x134426284d300f6) (w 0x234203dc0070292 0x8ac0708327005a 0x7961158836819f 0x1be422a86691749))))) (q (q (q (q (w 0x25ac06686ff05fa 0x12f46438701018a 0x33c05c841b084e 0x31ec38186e5029e) (w 0x1bdc00881e500ca 0x32c43c082ff0866 0x524002800700f6 0xbac40640658952)) (q (w 0x10a4404831b020a 0xb42c7407b8842 0x1ec0708327019e 0x7941158703029e) (w 0x10cc00881490f02 0x1ee65882ff0dee 0x13441938b9f0cc1 0x6fc18086f509a6))) (q (q (w 0x1ec1788c170456 0xcdc10e8bac8173 0xc9c42a89dd0e0e 0x33e03d84d109a6) (w 0x21c43b4896100f1 0x254049813900ae 0x105c5e28b9683cb 0x79410e89b70dea)) (q (w 0x564070802d019e 0xc9c0328149066e 0x33e03d84d109a6 0x36c41e89bd16bd) (w 0x230c1fd802906aa 0x1c6405e82a7082e 0xbfc193821b0456 0x277429d88488053)))) (q (q (q (w 0x1bdc0088c930052 0xbfc21982f10172 0x1940a48327019e 0x1ec26984c509a2) (w 0x62c4eb87048023 0x2bc43f040298306 0x2cba03dc01100cb 0x133c03d40b986a2)) (q (w 0x53203dc4cf02b2 0x1a2439d40cf82b6 0x32f2067c6d3019e 0x37c334414d80f6) (w 0x1be408780c70ce6 0xf6c1d086ff05fa 0x1b34380814b0dca 0x52425c84cb013a))) (q (q (w 0xbfc37b807b0952 0x53c38140df829a 0x1ee03d80df021f 0x2ea418088051955) (w 0x346c3c0807b0292 0xc6c180822e81bf 0xd6c3ed809f05d6 0x52414f84c70d4e)) (q (w 0x13a406f8d1b00f6 0x346c403816d0f02 0x27e03d87810996 0x1ee04f8b7100f5) (w 0x345a04fc30116f1 0x29c47640df9562 0x29e593897b177e 0x2420a7c21d0eed)))))) (q (q (q (q (q (w 0x1cc20c5c74f1802 0x1c945eb81e58af2 0x8d4144807d18c2 0x13820f7c27504e6) (w 0x206433d8aa30752 0x2b8a102c6750fea 0x123c1d383ab188a 0x2fea102c3eb040a)) (q (w 0x242a117cb3b10ee 0xaec61b426f9192 0x9ce13a863d0c8a 0x251a13ac3af0d35) (w 0x86410a8bd71526 0xa7e1f5899e851f 0xc3215ccd0b0e99 0x148c2f442c38526))) (q (q (w 0x283c3b042e58b7a 0x23043a24351934e 0x347c16143619096 0xd4e1808352874f) (w 0x5b668d816d0295 0x31521d4c86f066d 0x10321d5c0a91612 0x21e45d68937167e)) (q (w 0x5c05480090096 0x9fc5d085f6875f 0x223c4ea870d0032 0x12c40183bb0d86) (w 0x10fc37a86fb0012 0x2c241d58017075e 0x2bc200cc2ff0152 0x6428143d9950a)))) (q (q (q (w 0x223c4ea870d07b2 0x2402588030776 0x1bec1d58017075e 0x2c2437a86c305fe) (w 0x9fc41540198152 0x308c1818bfd03d6 0xeec4ea870d0032 0xebc21f8803111e)) (q (w 0xbfc37d815d0756 0x1bd4004804b0d86 0x6605480171612 0x245cd898b1851) (w 0x2e6c3ab8b8c84ff 0x327c55343ab8756 0xd9444e83cd0e02 0x14241db88951506))) (q (q (w 0x2e3445583b90b76 0x1a9438488d50bda 0x1c3469a86670aee 0x262c00f8017086e) (w 0x2b2c06c86cd04fe 0x2a41f480c50756 0x1bfc38282ff0df6 0xeac20682988757)) (q (w 0x206c2f642998152 0x34d429183af886e 0x9fc4c5819d0e1a 0xfa40628acb01b2) (w 0x1bfc17f86fb0152 0x12d43ff40d98756 0x24dc3848409081a 0xc1c37a8bad0af6))))) (q (q (q (q (w 0x1c1c4a7893684ff 0x9fc5d68adf120a 0x3641d580a9060e 0xca41dd890284ff) (w 0x1c341dc83b508aa 0x31a45fc8019066e 0x2eb42bd87070e12 0xeac37f82ff018a)) (q (w 0xddc18386f50e06 0x3645cd827f0532 0x1b7c00a8ab281b3 0x2a406a80091702) (w 0x26f213fc0d9087e 0x110c092827f18da 0x36421f80d50012 0x1ffc1a5427f8152))) (q (q (w 0x36421f827f0836 0x301414085f684ff 0xa66034828191ae 0xeae3868d35146d) (w 0xeac14c80190501 0x1c0c44786fb0e12 0x107406982ff02b2 0x2413f832307e6)) (q (w 0x36421f80a901aa 0xa663fb84e48503 0xeec09f86e5095a 0xedc1b28045009e) (w 0xfa400c81750772 0x10fc06a80090886 0x9fc0ac87030152 0x106c20f80d305fe)))) (q (q (q (w 0xeae06c83f10e02 0x110c1d583d119b5 0x36421f80d50012 0x1dba140c2810152) (w 0x21021d5c6df0f72 0x2414083ab06f2 0x110c054843f01aa 0x641dc43d981b2)) (q (w 0x110c1ec827f0e06 0x1edc1d9401981b2 0xf6400c827f80d2 0x35422180090502) (w 0x6605480d9087e 0x140c47b83f7064d 0x148444a88871a02 0x13c09f40d5802e))) (q (q (w 0x57c66a40d9808a 0x5c44a8b8c82bf 0x2a400c80db003e 0xf6644888408503) (w 0xd861b0884b0e45 0xa021edcaf70f01 0x36c00f801d01aa 0x2e0206ac0190152)) (q (w 0x2a406a8281881a 0xf6e0a483da87db 0xfee00b801f0e91 0xee41dd83650531) (w 0xa6600b801f110e 0x31ac182812707b6 0x1c1438187b30e02 0x1ffc1fd8a7d113a)))))))) (q (q (q (q (q (q (q (w 0x7400183e907da 0x2b7c00c80db003e 0x107c192840d16b2 0x2a406a8407083a) (w 0x49c4998280824f 0x6405480db01aa 0xeac0388b8681ab 0x49e1f98009112e)) (q (w 0x49a140c0a91611 0x35422180d10152 0x49c49683b8824f 0x35422180a901a2) (w 0x344488b80824f 0x2a41f9812701ae 0x49e06a843f0032 0x1c0c38087b30531))) (q (q (w 0x3442e889d0533 0x641f480d7182e 0x26f420d80a91816 0x35421f8443024e) (w 0xfee0b0813e87db 0x251c594887d13d5 0x161433d87050d7a 0x1bd41dd885d09ca)) (q (w 0x241bc88fd0762 0x26f41f487030f66 0xfc1fd44079816 0x241bc83b9008e) (w 0x20f201fc3370f02 0x227442e83b71612 0xfb4068803f080e 0x107c0548c0b0032)))) (q (q (q (w 0x110c09389bd0836 0x1e1a01fc0d5087e 0xa621f6c0d50152 0x641f680d707d2) (w 0x151430442998152 0x1bea04cc0991662 0xc040ed870d0b1a 0x1e34384857b0dea)) (q (w 0xee414c80990e06 0x35c581801707a2 0x2a4605801907da 0x110c09389bd0836) (w 0x2b2401f80d5087e 0xf4403281588133 0xfc1f680d71606 0x35404c80190152))) (q (q (w 0x354221803f0656 0x5ec5e2885a807f 0x1bd42a988f7033e 0x23f40248c330a02) (w 0x23a444a837514ba 0xdd400b876f0012 0xfc61183f1112a 0x35422180190152)) (q (w 0xfe05487a0802f 0x12606a84430772 0x1dbc0248add0e2d 0x5c06a83f10886) (w 0x2b245988b8c8093 0x308c281804906ee 0x2e32024c01701aa 0xfcc1ec4099802e))))) (q (q (q (q (w 0x110c21f86e1002e 0x1c3a093c0d50132 0xcdc37d8d2b102a 0xc143f086f90c12) (w 0x210454283d10b26 0x146400e8b3703e6 0x302c281841b1662 0x2643708127137a)) (q (w 0x6405480c50dee 0x5c06a8443087e 0x36465840178092 0x301c193401d8292) (w 0x1a413f836d008a 0x224444340458f6e 0x2ba41ac83b68093 0x5c06a84430502))) (q (q (w 0x49424b83b280d3 0x19e41c1409987e2 0xf3457840d98766 0x1bd404c80d9024f) (w 0x10fc05480690f42 0x1a600b80d50886 0x1eb204cc3cd1871 0x8c40d482b50bee)) (q (w 0x2cc42a583010412 0xf3c1dc80990a3e 0xedc092841d079a 0xf3456380d11692) (w 0x2b24034803f076e 0x354221843f0032 0x49c37a4019802e 0x5c00c8443195e)))) (q (q (q (w 0xf34420403f81aa 0xfc47e8071076e 0x35422180170032 0x139c40f8434802f) (w 0x110423587b48033 0x1a600b8aaa807f 0x315204cc0170889 0x36c00b830112da)) (q (w 0x1c52054c2ff0006 0xdb40b08cdf1006 0x11c01f40d580ba 0x1e6423583ab01aa) (w 0x110407380ed01d6 0x35c06d83010152 0x1f8201fc2ff0006 0x9a2054c03f1796))) (q (q (w 0x1dfc12684c50bb6 0x3662058b5e81ab 0x39e02e8c1d0285 0xc9a075c0671955) (w 0x24d40dc83f3005e 0x3b63cc86390346 0xbe017802b07c5 0x68c1938b7713dd)) (q (w 0x4140dc80bf0276 0x157c3cc80ed005e 0xbfc3388bff0b42 0xbc4180895d0006) (w 0x58415682270636 0xbc2958bb8805f 0xbfc0be82fd048e 0x2d7a017c3010dea)))))) (q (q (q (q (q (w 0x174594813d0c9a 0x11dc3cc84750a72 0x6dc2ca841711c6 0x51a076c0bd0006) (w 0x105c3cc8abb00ba 0xce05e80030066 0xd5422280d501b1 0xc8c23a8921020a)) (q (w 0x3b43ea80330642 0x8ac1108181017a 0x58417f8c2705fa 0x2872019c2e90602) (w 0x4f4027804d0d8a 0xcc072880900b6 0xc0437a802f05d2 0x35c0b0803f0152))) (q (q (w 0xbe17f800301b6 0xdbc4f140338f0e 0x31c52a403f864a 0x339c400870e809f) (w 0x179427983cd1702 0x16e0b3842f0d9a 0x1bd45d6858517a9 0xf2410d8b3880bb)) (q (w 0x1c3c6738b8100ba 0x59c02d81a5099e 0xb4c2c5405b8d9a 0x194c2fd86fb166a) (w 0x16a054c6f90d72 0x2a417f812d157e 0x1c242de842f1696 0xc14054405b904e)))) (q (q (q (w 0x1b9402d86ff071a 0x17ec24684af193e 0x1bd441384a90b7a 0x2a202dc7090af6) (w 0xcf400486830602 0x2b9458483b91176 0x16f402d870106ea 0x1c1442088270952)) (q (w 0x1c242bd86f50aee 0x167c1ca879880b7 0x3082054c6e91006 0x282406ac96d002e) (w 0x502076ca7501af 0x6fa093c9f7022e 0xc44161820b059a 0x2c5c145413b8526))) (q (q (w 0x32dc29182cd1362 0x5862ae859b037e 0x35419c8a570edd 0x29d44dc41a386ea) (w 0x6de06a855d14f6 0xdd43d588c513ed 0x29422741b99846 0x1eac48789ad0242)) (q (w 0x48661181b91162 0x6e62ab810712e1 0x13ba0edc46f01a9 0x1adc408427f951a) (w 0x3543c188028503 0xa6663e88028517 0x24c2195c52d0551 0xd564ce8375192a))))) (q (q (q (q (w 0x261a1acc3751171 0xdb60ac8cbd02ca 0x113a1c1c3f514cd 0x113a1d9c4d50836) (w 0x261c37d43cf90e6 0x1c0c3d281ea87b3 0x5743c583be83d7 0x1dec4af877482bb)) (q (w 0x161c5d685850ea6 0x23e44d443bf83e6 0x24045be88d287db 0xfb61f6871a87e7) (w 0x31321facb3d138d 0x6cc07f43fb8f6e 0x2dc2388163196a 0x101e2c38afc8367))) (q (q (w 0xc9a204c0cd089d 0x27dc250803f07f2 0x103635186b0807f 0x10be25587eb1441) (w 0x58c1e384811299 0x10d6066844882c7 0x74221fc4010161 0x1c01741d1860a)) (q (w 0x97e0bf825e805f 0x34ba220c4c908f1 0xa241884453800e 0x354545890c8623) (w 0xd2c44883b488f7 0xd2e1fb8377008e 0xddc599807100b9 0x11c1bb878488ff)))) (q (q (q (w 0xe64487448188fe 0xc0c1a580071722 0x113a246c47f0236 0x20e427f87570506) (w 0x11c246832711ce 0x1c08d8b910902 0xa0e181847f0696 0x2b4c1a5c3071755)) (q (w 0xddc23f804d0506 0xeac20c8b068507 0x1b921d5c33901aa 0x1c0c38786f913f2) (w 0x346c55e83bb0ab2 0x46c023890f0c9a 0x14041d58683167e 0x1c360834b14ba))) (q (q (w 0x2bc414182ff06ee 0xec21a5c3070dea 0x31bc62043ab8f8e 0x2c1425183270516) (w 0xddc341811f1016 0xeaa227c34b0506 0x2c1400b881d1896 0x1c59f84a70946)) (q (w 0xeae1a5828306ee 0xcb41db83570889 0x2bc21abc489103a 0x12741f8890f1122) (w 0xd2c141837706ae 0xd5e1d580470dea 0xa1c28b83d51755 0x183414e825704ba))))))) (q (q (q (q (q (q (w 0x278c20e811b05fe 0x127400b8c630772 0xa0c22783570696 0x5e1d5804706ee) (w 0x11c00b87851039 0xc1c1a583770756 0x2294589860e802f 0x228440e83f1153e)) (q (w 0xc0408d83050f0a 0xddc45d8017009a 0x346a141c0710006 0x3d60a48cb101ea) (w 0xa1e2808a5d1719 0xd2e03883771176 0x6842b985970411 0x20e4123817d02fe))) (q (q (w 0xe6427f84db0aa6 0xd2c1fe80a7117e 0xc026811b0506 0xc141da8785000e) (w 0x5c03883771176 0x29e03883771666 0xddc0388abd1081 0x31cc3c18bb48343)) (q (w 0x319c5ed428387ee 0x22441418c19093a 0xed43c28add1082 0xc03880a70c2a) (w 0x319c0f0428386ee 0x29021a5c3a5149e 0xd2c2b7839b14b6 0x1e1414188a1103a)))) (q (q (q (w 0x29c1bb8071076a 0x6438142838602 0x5f44418abf0392 0x107c306829d04ba) (w 0x1b044488173083a 0x228440e83e91082 0xeec56e83290f0a 0x47c1bb8071076a)) (q (w 0x3d4001800701b6 0xa0c0d0811b0602 0x6600b80a70dfe 0x21f438184b310d9) (w 0x34ac37d870f0dca 0x72434f434b87ee 0x12a43c181c7157e 0x22440b9834b18e6))) (q (q (w 0x2b7419487850d82 0x36c1bb8071076a 0x68407a8003000e 0x5c05386ff0506) (w 0x47c08d801906c2 0x240c38140198602 0x34ac690870c82e7 0x6600c88408343)) (q (w 0x3fc55f81c902e5 0x97411881ad0112 0x2074306829d083e 0x2e542f985731142) (w 0x82441489170b2e 0x1444479839b153e 0x6452e855315a6 0xca43c2830101ea))))) (q (q (q (q (w 0x1bfc1da83bb15ba 0x1341bb80710c2a 0x1c06d811f0236 0x2ccc05380170006) (w 0x5b200cc37700e2 0x22625d8665096e 0xa2c1bb82871171 0x172053c3770946)) (q (w 0x29c0038b3f0032 0x2af43c040a786ee 0x11c08d83770d82 0x6437a8af1014e) (w 0x22a45e28d0481b7 0x1c0a0b6c69d0c42 0x22844b3870f13f2 0x2a7c0b685af07d2))) (q (q (w 0x29742a984f90ab2 0x1bd42c082350e0e 0x1e1402681070032 0x1bdc06d83b50776) (w 0x1b940238377002e 0x29c08f86f90236 0x2200bc01900ba 0x128200cc017188e)) (q (w 0x1cc56a40479846 0x157c19889ac809b 0xa3c1f940a78786 0xb0437c40db8a4e) (w 0x5b6596830e823f 0x34da0b9c9310031 0x327a0d6c0dd09ba 0x29443178009024e)))) (q (q (q (w 0x1c3402b80c1052e 0xba40c0887d0e1e 0x240401a8561007a 0x2e9c37b8b9f0d16) (w 0xf445a1822b06ce 0x1bf4384870505fe 0x17460b810f0e0e 0x2eb406e814902b2)) (q (w 0x1bd42c2857b0b0e 0xf6a01ac4dd035a 0x2fcc1608037020e 0x26c0fb81890c2e) (w 0x2cec44485bf018a 0x188435e818512b2 0x17a435786a50c82 0xf0c4488523017e))) (q (q (w 0x1c3c43e859f0b36 0x1dc40df81d30ac2 0xac418b81810e1a 0x305c0a48289054e) (w 0x1bd42c386fd0b0a 0x1be411a8bad0e0e 0x17417f86f705fa 0x4f201bc2e90602)) (q (w 0x2454380a500c6 0x2f4441802f039e 0xdc18d82210e32 0x1bf460b82fd0292) (w 0x2eb438386f50b0e 0x230a01bc2e90602 0x2a1c49084270092 0x1c640e780bd04d2)))))) (q (q (q (q (q (w 0xe001831b0442 0x22241e983e91295 0x17a437f86a50d7a 0x166c1e185230f76) (w 0x1c3c43e859f137e 0xc5c3868ba90ac2 0xc14482b11012 0xdc002833d049a)) (q (w 0x1bf460b814905d2 0x1c145d687070b0e 0x1be411a86f50b0a 0x17417f86f705fa) (w 0x294c4f240038602 0x1acc27c86bd07aa 0xc6c16685ff0472 0xabc387887d0ab2))) (q (q (w 0x14ac5608a81055a 0x1be411a8003044e 0x1bf402e87070e0a 0xbf417f86f70292) (w 0x16142c38c17175a 0x15ec38483010dea 0x2bfc26e83010dea 0x4e19780128007)) (q (w 0x13f45fd83eb0875 0xc19b403789f2 0x13f4591404989ba 0xf44528800880c7) (w 0x137c50b409b98d2 0x13e45fd82790d36 0x34437f83eb0a42 0x8d43808365018a)))) (q (q (q (w 0x1bdc44a83b90046 0x9c19e80250336 0x95426e80350da6 0x15ec37a83050df2) (w 0x2a8a013c0490e12 0x1a6c33686770862 0x2b4427c803717f6 0x14c37f86f7020e)) (q (w 0xca419c83070e02 0x72c02b801706f2 0x1be4013800911fa 0x1bd45a78255060a) (w 0x12404d87090af6 0x180a013c04910e2 0x8d416982bd0c96 0x1bec37c870f0f66))) (q (q (w 0x151432f8053020e 0x144c2cd8b650ab2 0x1bdc104830509fa 0x2441ee81cb060e) (w 0x1da40a48b4f00ae 0x1242c386f5043a 0x9c37e85790e12 0x1ff45b585188137)) (q (w 0x15c048809b147e 0x8743b48149169e 0x161c37a85790e12 0x12426e80270dfa) (w 0x180c35481ee8137 0xecc16680c50e1e 0x57c09e85590952 0x28fc44987fd1342))))) (q (q (q (q (w 0xd0428b846b048a 0xf7407080bf0136 0x24437b818307ae 0x72c02b83070412) (w 0xd436981490012 0x8743b48305169e 0x1bd402485790e12 0x137401386fd0b0e)) (q (w 0x10e4136811e8137 0x190431086671902 0x17b408386af0d4a 0x1ff41448b550942) (w 0x2fcc0c984550302 0x148c295859301f6 0x1bfc194801f0e1a 0x33042908b410a36))) (q (q (w 0x2fc69c8025060a 0x1b4c0a4874f01c2 0x8240dd8b4f006a 0xc1c37b87690336) (w 0x15e4384821d0136 0x1bf42c386f50092 0xeba00fc4dd004e 0x127420b83e90512)) (q (w 0x1f2052c9f718ce 0xfac13c83af046a 0x31422a80a50e02 0x6043dd80230dfe) (w 0x148c29585110e1a 0x152c2a3859b1712 0x1bdc00f84f909fa 0x28a41ee8209060e)))) (q (q (q (w 0x943a7819b1a72 0x8743b483050136 0x161c2bc86f50e12 0x1240a480270dfa) (w 0x2d3c26e80350da6 0x8e2558204803f 0x2502013c21d16c9 0x60469387550bb2)) (q (w 0xbcc042407d8322 0x24a204dcb4f042e 0x28bc61f80bf00fa 0x151c304407d969e) (w 0x8cc11a89790b9a 0x1c344b286fe814b 0x15dc38285551662 0x178c32487010cda))) (q (q (w 0x22c19481330576 0xb3401589790772 0x18340c085470c4a 0x1bc0a482e10c12) (w 0x6ec5a78a2f187e 0xc1437c80a50406 0x1bfa052c3070dee 0x3144ef82891486)) (q (w 0x60401580fd020a 0x108c48b85d90e02 0x2fc0a485bb0b9a 0x94a060cb4f187e) (w 0x151c12d80af0492 0x3041708609014a 0x1be418386f70396 0x2965a78a2f060a))))))))) (q (q (q (q (q (q (q (q (w 0x26c052807d0411 0x2d3c3db89b1017e 0xf440378709187e 0xacc5f1407d8796) (w 0x30fc0a4818a8137 0x137419b8769169e 0x251c57787d2814b 0x30fc427801e815f)) (q (w 0x7443ac893a8183 0x64410c80930412 0x27dc25240dd8a56 0x1bf40118701022e) (w 0x115400f80dd00de 0x14ac37f870f16ae 0xc8c06081911582 0x28a405f809b0e1a))) (q (q (w 0xcdc10c8b4f0056 0x8e26e8149187e 0x137419b806f1085 0x2d92011c0230e0a) (w 0x210a04dca7b036a 0xcdc015809307a2 0x8640a48c3f09ba 0x49c18282f88183)) (q (w 0x47e191817b02fa 0x1da408f837f0045 0x2fc04d806f00ce 0x8645a7802b1452) (w 0x13740a48c3f066e 0x37406087048047 0xcdc01581490046 0x300a011cc3f09ba)))) (q (q (q (w 0x320c07e876901a2 0x28a405f802308d6 0x8645a78c3f0056 0x8e0a484dd066e) (w 0x137419b80e10149 0x28a40118d288137 0xcdc61f8b4f0056 0x8e26e81490432)) (q (w 0x2f3a052c4ab0cd5 0x32242f540c18396 0x12a43078c9e81bb 0x4ce28385aa823f) (w 0x9620c2c7771855 0x2f5a0c4c52712a2 0x1d4a0c5c7771412 0x6120c8c77d0af2))) (q (q (w 0xb0a0c5c18b04c2 0xcda0c9c8a90f9a 0x15b20d6c2130422 0x26a0dac0d1004a) (w 0x11a413d409b843a 0x1c0c01a86cc838f 0x69447a403582ca 0x6920e4c46d1196)) (q (w 0x5be0e484f102de 0xd60a48035021e 0x133425d850f0741 0xe340a48b5f15b2) (w 0x43e01a8c170296 0xe3408789e91795 0x1bd401a814b182e 0x112a01ac1490602))))) (q (q (q (q (w 0xd6c65a83e50066 0x257456c8b5f069e 0x13c425d84f5071a 0x1ec580410f88e2) (w 0xd4087847109e2 0x224413407b8292 0xd423884f100f6 0x8fc0d2407b8292)) (q (w 0xd423884f100f6 0x5f411e407b8292 0xbfc17e87c9048e 0x33406884291072) (w 0x13c45af88b5024a 0xd403d847109ea 0x1ee0a4816f0292 0xbb42ce80eb0011))) (q (q (w 0x22c04a83c50722 0x11d43cc80611452 0xb145a940898056 0xf14070808911de) (w 0x4dc51a84770f32 0x4c408180bf1076 0x2c84123803301f6 0xac15682dd05e2)) (q (w 0xd40be822502d2 0xc9a044c14905fe 0x22c04980610f8e 0x10405f80ef01ca) (w 0x3cc64d40e58636 0x3ae02f8009028e 0xba207dc6db0285 0x2240c0410f8112)))) (q (q (q (w 0x524087831b054e 0x27dc0754137806a 0x240128c771496 0x3bc3e3809481d7) (w 0x46c0a1813d13ee 0x4dc02f80eb005e 0x524087831b006a 0x49c23a8b8481d7)) (q (w 0x43c07580cd016e 0x1122075c149006a 0x314c67080ad01f2 0x2dc0c0805f18b2) (w 0x23a087c007019a 0x1edc03089f51812 0x106c06c83271362 0x104224844d1706))) (q (q (w 0x3e43c18536811f 0x23e020808f0f32 0x4e406c87b70129 0x39460480fa812b) (w 0x3cc0778449012a 0xa9c087808f017e 0xa9c08780330636 0x52401a807b0636)) (q (w 0x22417480eb0112 0x344492403385fa 0x27b45ef8b5e811f 0x4f426980ab04d2) (w 0x21c23b87990142 0x2c8407f807f0106 0x2d7a03fc0bd019a 0x9a2041c783121e)))))) (q (q (q (q (q (w 0x26c4041824d13da 0x4f40a3847708ea 0x24017805701fe 0xa9c05e808f00fe) (w 0xd417e818105fe 0xcc10f80890292 0xd9a019c08905d2 0x1c1c38486fd0ac2)) (q (w 0x1bd45d6857b0b0e 0x5a40c0821f0602 0x20e189807f806a 0x21f453486950b55) (w 0x1f1422240878e1a 0x11dc50f88210a22 0x153c27c8501010e 0x8d43f085810e0e))) (q (q (w 0x226180805c810f 0x1c3c37c84b3010e 0xbbc16d81df03da 0xb3401a82ff0dee) (w 0x1b9403d870300fe 0x1402041c0830066 0x194043cc1b1826 0x1f8404485810e0e)) (q (w 0x60417e82fb0602 0xce03f80330106 0x1164054803d1439 0x2084070859f0b42) (w 0x99413183010dea 0xa9c115831b02fa 0xf60198149006a 0x1bd42b88c69171d)))) (q (q (q (w 0x1fc1b3824080ff 0xf4192884f0012 0xc041758263011e 0x5fc0a4822b0636) (w 0x19401a8033054e 0xc03d87028067 0x3445ad40038066 0x100463c403388ea)) (q (w 0x24c1ce808a806b 0x1ee0b283d8807b 0xc9c0c083350fc9 0x23203fc06100be) (w 0x20e0a480251936 0x52404184f5066d 0x13d40ac40838006 0xc0a48083011f))) (q (q (w 0xc0a4808e8107 0x2b6409c8032811f 0x2fc03f403389ee 0x940da810301fa) (w 0x23c0688033066e 0xce00181490106 0x52401984f51961 0x1ac5c540338006)) (q (w 0x94046806d0dfa 0x32c43cc80610292 0xcc2388003066e 0x1ae03d8cbc8067) (w 0xc019806d82b2 0x346c2388c8e8067 0xc0a483d9066e 0x32f203fc03306b6))))) (q (q (q (q (w 0x1fc012815902ca 0xc03540258006 0x2b6406c844680d7 0x2fc09284f10976) (w 0x34407e8033000a 0x940a4806b08e2 0x1fc06184f080ff 0x344238856d01fa)) (q (w 0x94002814900d6 0xe5c2ba8b6880d7 0x40c0d7887b0736 0x31dc193803d036a) (w 0x2fc07087091936 0x56401280d101fa 0xc19b80331962 0x209a012c06b0292))) (q (q (w 0x9423580e10f6e 0xcc0358159066e 0x45c24f40258006 0x2dd4004403387fe) (w 0xc65880250066 0x1c2404d86f4807b 0xcdc38185790b0e 0x5c25f80030dfa)) (q (w 0x32c40128009007a 0x1e645c1406b8006 0x1ac06680b713ee 0x32c40ac803d0986) (w 0x1c3a01ec003066e 0x32c41ff811701be 0xa4139406b8006 0x31406986f7046a)))) (q (q (q (w 0x6bc37a8103037a 0x604016808b042e 0x140c3cc8327059a 0x2f405f8bd90e0e) (w 0x12c1b88143008e 0x7400b811b06f6 0x1c3c00484c500ae 0x564012814900d6)) (q (w 0xc37c83371962 0x2f46424029807a 0x1ebc02b815f0286 0xb4046808b069e) (w 0xdc45f28799064e 0x5640a480570096 0x17ec00183371962 0x27dc0168c8280d7))) (q (q (w 0x95c091407f8986 0xffc058807f0282 0x5240358009016e 0xcdc6588159004a) (w 0xa43f985fb0006 0x940018cb1007a 0x52423884f08053 0xc03d80290976)) (q (w 0x1c2c68d403d8052 0xa401e8003197a 0x2d7c2878ad88053 0x232c01ec3c709e2) (w 0xc0b28b2480d7 0xa40a4803c80f7 0x1ec1ec8d1b08e2 0x28cc205403d8006))))))) (q (q (q (q (q (q (w 0x1ee1928399073a 0x1fe37e83071715 0x20e23580e11951 0x23e37e833702b2) (w 0x327c53440958006 0x16f42d686bd0d66 0x112412a83e9046a 0x7c381409b85a6)) (q (w 0x56404d80cd0143 0x1c3c37b80290df2 0x1584057409b8006 0x2a61cd832707c2) (w 0x9840208c851711 0x284c2f980bf11f6 0xa40a488d30faa 0xc01e8cb102b2))) (q (q (w 0x1042938ca88083 0x1bf4066844300c6 0x25404d870d0152 0xd3c012834300fe) (w 0xc0ac8cb1066e 0x2b42054041807a 0x2f6c1f0832500f6 0x1c34020844904aa)) (q (w 0x32c40ac81490136 0x2541a780250686 0xf4001802900fe 0x3032020c6fd108e) (w 0x18e4d88bc1145e 0x229c184802711f5 0x18c3fe84fd0a22 0x1bf44d8857f0e0e)))) (q (q (q (w 0xcdc1a780250686 0xf400181591962 0x15741f040278052 0x15fc38380270736) (w 0xd3c02086fd00fe 0xcdc0ac8083007a 0x9e001803d0dfa 0x106001803d011d)) (q (w 0x15fc38280a10e0d 0xc01e86fd0b06 0x18c066844c80c7 0xf40ac80270082) (w 0x9e00186fb0006 0x30e2020c0030df5 0xf141e8879901aa 0x9c0018159066e))) (q (q (w 0x1a445b4027807a 0xf6465f8336807b 0x13d2031c0030292 0x1bd2034c0270292) (w 0x74437a407b80de 0x15dc2c2870900ff 0x18e382802700c6 0x20e37a83070ded)) (q (w 0x2f72031c0631089 0x213c2248327015a 0x307a047c0cd016e 0x15fc38385510a22) (w 0x24403c8307056e 0x9740c08c8503be 0x3fc01580ad027a 0x52465a8449089a))))) (q (q (q (q (w 0x1c0318027004a 0xc37e80b7019a 0x1c2410e898880f3 0x2e2c14586fd0af2) (w 0x1bf45af80790123 0x1841cf83930516 0x18c42789b1064e 0x25623a8b8280f3)) (q (w 0x26e37e85b7108d 0x15fc654855f0e0d 0x179a054c6fd0143 0x168c38785230b7a) (w 0x32a43c7821d0d16 0xc1c37b88a90c8e 0xe8c1c285870dea 0x1c3437e809b0152))) (q (q (w 0x41c54882cd0df2 0x4fc0a3845108ee 0xc9c03c8061011e 0x9c0148149012a) (w 0x18c42780cd000e 0xb1c65a4029816e 0xcdc23881b3159e 0x9400181490052)) (q (w 0xa60018b25019a 0xa4381801f1091 0xc034806301aa 0x1e610b86f480d3) (w 0x902047c21d0de9 0xa400483a900ce 0x1a42388337004a 0x741d140678006)))) (q (q (q (w 0x7619b8cb100ae 0x28400e8a710121 0x266404686fd01e2 0x24193805700ce) (w 0x11ac23a8cb1066e 0x524014806908e2 0x18c01380250006 0x2fb200ec00300da)) (q (w 0x2401689d90096 0x22e4478840913ee 0x52408e8c23008e 0xcdc6588159004a) (w 0x2d7a013c01d0006 0x2dc21f402987f6 0x9400487bd022a 0xc6588159003a))) (q (q (w 0xc0148336808f 0x31a44074029808e 0x4f45af82e306f2 0xa405f8499195a) (w 0x4640ac8149039a 0x32c40238057003a 0x2d7a014c003066e 0x1c01280530752)) (q (w 0x32c402380570232 0x14e0018337003a 0x18e05e82df0279 0xac432822918e1) (w 0xa438381c30302 0x46419b805700c6 0xc0ac8cb1008e 0x337a033c149003a)))))) (q (q (q (q (q (w 0xdf40d787b7017e 0x1a6015808d0116 0x2d7c05f88bd0089 0x604171813d01ce) (w 0x19c029804b00d2 0x46402b802900c6 0x740a48027008e 0xc19b8cb102b2)) (q (w 0xc0c12582ca804f 0x324400481190386 0x5240bf805f05c6 0x32c40ac801d004a) (w 0x9e0138003066e 0x1bf2014c2291451 0x1c1c1fd8047880e 0xa4384804b8aea))) (q (q (w 0xac0a4846b0f32 0xcdc0ac80270302 0x14e0018cb1003a 0x1c24192804b066d) (w 0x6040ac802b0052 0x5246588337004e 0x1bf2014c01d0006 0x1bd466b85870752)) (q (w 0x5240828305035e 0xcdc0ac802b000e 0x11c19680448097 0xa402580bf064e) (w 0x60419b802500a6 0x564658811900c6 0x9c0a4801d0006 0x2c840d78ce08053)))) (q (q (q (w 0x18c09f81810056 0x2408a80cd016e 0x7401281490052 0xc19b8cb102b2) (w 0x8ec1c14029804e 0x2e0c01583270302 0x320c08a80cd016e 0x15c03080090f32)) (q (w 0x32c419b80270052 0x94001814902b2 0x2ab468d4025803a 0x5241b6816308e2) (w 0x9e02080250006 0x2d7c68d8a990139 0x1041b6847109e2 0x9c01281490006))) (q (q (w 0x9c1b9806a804f 0xdb423884f511ba 0x9400e80030292 0xb3416140038082) (w 0x1a142dd86570c1a 0x207200ec4e70f3e 0x2eec37a40258a5a 0xa61dd8990804f)) (q (w 0x1f9a015c61f1541 0x143455140418fba 0x12ac1f585bd0002 0x1f9c33d86bd0cce) (w 0x1ca40528734808b 0x12e18f83ee808f 0x1ca2023c0470e55 0x16ac2d4823507d6))))) (q (q (q (q (w 0x17b43d18b3a80a7 0x149c4e440578a46 0x18e22a804480bf 0x1c34695858d0e11) (w 0x8542cf40678df6 0xb4425681a080d3 0x2d2035c7030df6 0x2b62036c5cf05e6)) (q (w 0xb440c9408b8a62 0x17740be822c811b 0x1e9c0df80b51366 0x1e5c67940918aba) (w 0x2774538828a812b 0x20c204dc0d5036e 0x1d4a050c3cd0532 0x1c943a8871f1292))) (q (q (w 0x195c18740a58e6e 0x82c055c69d0153 0x16ec1668ac10b52 0x2043df40ad812a) (w 0x1f3c34585a50a22 0x2c61e68307175e 0x24430781fd0c35 0xeda05ec55d02c2)) (q (w 0x14ec00940c38cc6 0x4e26889b11122 0x281a068c79512f9 0x11444c840d38432) (w 0x23644be87ff072a 0x31d206cc3cd01a2 0x1b6419380810196 0xa6c53b83b71352)))) (q (q (q (w 0x26dc52880090512 0x313445689910a22 0x1ce43e7868b0b4a 0x2a206fc55d0eca) (w 0x1b241668685041a 0xf241e882a11a22 0x1d7461680df0776 0x2a637a87650e72)) (q (w 0x179a058c0b11a0d 0x82c2918a250f22 0x37e2de859f0b32 0x1e3c51289070bcd) (w 0x17fc35d86b90cae 0x16f416980df0ab2 0x11440c1805681bf 0x15e06a8b3114a6))) (q (q (w 0x1bfa04ac55d0129 0x114422a80e181aa 0x35419c81b081cb 0xc1c4298a6081cf) (w 0x3ae00b83750aba 0xeec0ce852312b5 0x2742077c1730032 0x3bc25489f706c2)) (q (w 0x20740b940ef8b7a 0x116c66440f190a6 0x22fc3328a6281f3 0x116c4fb817281f7) (w 0xec207ec37507a2 0x15a07fc32f0796 0x168202bc6f70526 0xc9c57c85290a3a)))))))) (q (q (q (q (q (w 0x45c53283f91122 0x3274138410390c2 0x24342f580c50b76 0x41606a8c2308a2) (w 0x343419381fd0171 0xda448240b99566 0x43e00b805902e2 0x288c004807310bd)) (q (w 0x7443ff84f3021e 0xf344f88309117e 0x2bb41ec4073802e 0x28f2087c14902c6) (w 0x2fc0a24115895a 0x466107815c817f 0x6203bc45300ed 0x28b4186411b8976))) (q (q (w 0x49e5bd80de8247 0x4de56c87a90079 0xc3209ccced0b71 0x13437a413d931a) (w 0x12a41dd8172809b 0x278209fcd0f1a22 0x33620080cd18fe 0xd209bc13715b5)) (q (w 0x2aca01ac86d0b76 0xd9a0a0c23712c6 0xd744bb4143843a 0x258c0a088db1476) (w 0x1e6456b41418aba 0x240388abc828b 0x5c4463884f0a8a 0x270c26c81d1048a)))) (q (q (q (w 0x2b6c46583a1007a 0xf605383cd026e 0x2414984a90069 0xd640ea86f707fa) (w 0x1b8a01ac375002e 0x7f4116407192ba 0x4de0f4890110a2 0x17d20a5c5331585)) (q (w 0x28520aec5cb0556 0x2f6a0afcc1908e6 0x57c25084a31a66 0x28243e2844882cb) (w 0x6020b4c777030a 0x2f9c5e98af30546 0x5f64cd84a282df 0x226460d81dd037d))) (q (q (w 0x11cc3b0418598ba 0x60c1f48b10835f 0x27fc28f8445018a 0x31920d8c52d0666) (w 0x10b42b285f70262 0x174c3638b0507e2 0x4c640e8327134a 0x112432c8427107d)) (q (w 0x234a0d9c3f1140a 0x196a0d9c1b30382 0x6e425341b58b92 0x16b42d583e909f2) (w 0x79439241b786ea 0x1dbc2a28acc8373 0x10640038b3700ea 0x1f44486847b119a))))) (q (q (q (q (w 0x1e19c80d505fe 0x30644148bdb0f55 0xdd40d1845b03c6 0x140c180828480eb) (w 0x12bc16a41bd85fe 0x305c0518ba28383 0x339407f88b111d2 0x5244fb8117065e)) (q (w 0x23a2051c48706ea 0x70e1e88b430a22 0x225419385b10689 0xa5c06e41c9985e) (w 0x51206ec4630b7a 0xc9c19687990132 0x100c28089228133 0x22c42f1887100de))) (q (q (w 0x23a2037c01706ea 0x214c078855d0d1e 0x1c1a0a2c06501e3 0x5160a281cb8402) (w 0x19ec31086bd036d 0x1c3443e813f0d0a 0x18740d180750dfe 0x22403286f9046a)) (q (w 0x5160a287030396 0x20dbc55d06a5 0x29ac37f811f08aa 0x14042828c130136) (w 0x1c0438183a5036e 0x10cc386855d0a7a 0x6de032810b0112 0xbc06e89df0d99)))) (q (q (q (w 0x13ec3728007018a 0x18c37f40078e02 0x1c0437c83a5000e 0x34c460a40078a7a) (w 0x149c37f81e30002 0xc04003870d01da 0x1c041d2861d0a0a 0x224032870f0a7a)) (q (w 0x1c0c0a281b7193e 0x1e17f86f70396 0x224a017c3ff0869 0x127425183e9136a) (w 0xbe017800906f6 0x2261ff86310891 0xba003c007194d 0xc540df402f93b6))) (q (w 0xa7c3b340dd8632 0x4cc2f441458dc6 0x4ce11a85bd1676 0x6de1ba801700b1) (w 0xf34345821b18d5 0x1bf8e0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19109802627395240610011181250073182240),(1,1761313),(3,123158255845408),(6,972895730972352647),(7,1121523315909451977),(8,1139543211910078497),(9,626470506182425377938855084189),(10,132506252452040),(11,14698537099),(12,1058466873409659014),(14,42041297796421577053251128640680681504),(15,8671010151720326799393),(17,72846451466283398330064929),(18,9335174025712856965339),(19,1121523314097201198),(20,596758430023418982762189094944),(21,284753715345052498620337020950),(23,61481561743304014414921995762086600754),(24,123708950913169),(25,8117553798961654112403),(26,2620635683907972257395080209977441280456097824),(27,4766938253766190357717882698653718),(28,4649849668905177246855952763819621033412083729),(29,777516413555760094553181634604),(30,23021416408437591208649794978759756784273966096498),(31,581898015048859899945064489075),(32,309514329630174497402702463008),(33,616566985831266862540575596744),(34,20771641890459601515178760084308738080),(35,41875225666774144392830268248814780438),(36,9664471073),(37,6936866361981906311838118422577222),(38,968387729405567022),(39,11437526309087280939033),(40,936862535705043083),(41,916141522391061676920597569591),(42,12618117929805699014681),(43,4685796232328693435870563699007547),(44,8117553791813754781834),(45,126946066059707925521997880),(46,1425522),(47,9187564043225038971025),(49,2535600816706494325583344669671456),(50,1966273),(51,74962256118053579940102176),(52,1085497266528444589),(53,5030592236878368481722502595477533),(54,9335137998011993661554),(55,71032878391035500738855057),(56,9298244504365405536280),(57,343044673596334835324551515947437825376370),(58,623997044324491785664011559027),(59,36558191959466905131001617423115870342),(60,98967925956654),(61,113809185431598),(62,5132031524716348637686092750659617),(63,132505043869742),(65,442414),(66,66498631664601462463430801),(67,5132046387854321353888271600787571),(68,990912329042026643),(69,9187564044325758935197),(70,299616248522718419313334919194),(71,132503030603822),(72,42041866001037801945564245713115914355),(74,9335137998014610997405),(76,968390482010407065),(77,76473450479741743759220851),(78,123709890822259),(79,1581169),(80,8892389116449130209487),(81,4766938252864292741016549237874721),(82,6490995069909336106780441988153376),(83,1085496716705767610),(84,12706374328358259242629283834680590241061597851448974387109920),(85,1670871199909281824),(86,189339458024678531891439124430393008558415888438009888),(87,5050916748231637524401333480923281),(88,344406966280501673539279871569000872206451),(89,139104932995244),(90,1139544862318485692),(92,72846304040974338255061167),(93,8117409665079062012051),(94,23112760260770772661238221772779503024629979996192),(95,66498779238543056822280332),(96,1062978719373975691),(97,515045623493168444301780860954),(102,65289927066291484702695538),(103,1008911880117485601),(104,8634071641874446803142),(105,1085494517749375145),(106,127008090284239),(107,1121523315238363340),(108,40047740014006756935540338109163438112),(109,41875732783973081929155758403452272755),(110,1139543212648046753),(111,4888575735319791783350985038454816),(112,127008090218582),(114,1040445321497026649),(115,1058472921126330575),(117,76473450479735146152411319),(118,1121528813870309583),(119,1544931374172691725815516460641165566952936505473353056288),(120,1139543212648259791),(122,932350687727288353),(124,72846304040973788767707338),(125,8523409193480704614602),(126,72846451641947975603953809),(127,1040445326933696657),(128,569517102945257196904988704902),(129,344406966280491768507586953074131191619699),(130,62480003920862672815812206777862651959),(133,139104395567159),(135,8302025738899659399201),(136,1824007880823758854),(137,1121523863517569138),(138,29319808766378283138105373),(140,4169401060404111015953),(141,8670983144970063683718),(143,1062972671993020509),(144,596758131408097944533162475634),(145,37783211994006760236449824),(146,123709286916303),(147,40047557459937898337490874703765004320),(148,4766925871952262943298156806602913),(149,129204227498030),(150,1013430876330533017),(151,66800826086393288456257672),(152,42041886268587288869232917222859997370),(153,62481221061005004897964556338986418231),(154,9335174025161289031864),(155,75264524642100070147481744),(156,76473708761182573151199346),(157,792358098593123057195991621664),(158,36573843362462369485094944),(159,871580820129416288927610495008),(160,76473708761182573487202418),(161,1085497266461335697),(162,6937208072120736654353789046415415),(165,9187564043225643221106),(166,1139532214645751841),(167,9187564043224904753297),(168,1008911880117420065),(169,1121523865665241272),(170,4612122915974116999197),(171,1008911879848984609),(172,123158188458017),(174,1121523862712033394),(175,76171514199764863985311859),(176,5132046387853694033956232042569760),(177,123708950945945),(178,5111783787106236708159583228739699),(180,5111783787106089062127956420378739),(181,8670987648570161209459),(182,284745856294081232413839851546),(183,76473745654668521144508530),(185,1058466873409667279),(188,222104838832168),(190,76171182131347190535766170),(194,9335137998015013798062),(196,76171514199764861501964403),(197,9187564043225575891120),(199,767611684168065468537604784168),(200,138554572914812),(201,299616248522722925113529073690),(202,8892371075658583056529),(203,36574286205931623916429337),(204,8670983144970064019631),(206,1044962121035997319),(208,614085966415816465603772252192),(209,8892389116448727556303),(210,15101305032),(212,127006882013353),(214,1008903635055517729),(215,9298280541962410467443),(216,616563963000163946005651013687),(217,5111783784083626957172986143670387),(218,1121513417552896114),(219,8670960626971927068828),(220,131955221282874),(222,76171514199766513923661939),(223,76473450479741194674495681),(224,4612095891077415190557),(225,596758131850873851545034170513),(227,1121514519010951282),(228,4766935775472798587275838187749490),(229,1917121),(234,8670956121173276352647),(235,1414190210337841178),(236,1139547609419653289),(237,1121523315909517519),(240,76473745654660274002067534),(241,9187564045424532250829),(244,1121528813870252205),(245,623994323614131771605886566432),(248,792352958149339777467081490464),(250,6369444173129812637842476311650351),(252,11879669806),(253,75264524664630714949877933),(255,100067437764751),(279,284755831075917288663650066470),(283,139103657795805),(287,1085491218744606873),(289,100617327632498),(298,15772475506),(303,66498631651092862805975184),(311,2535600816705977789725482202652727),(314,1670888794243072032),(319,76473192207307014848250063),(320,517287690242628605853346771535619414253600),(325,1040453024387555530),(326,1842038771873669164),(327,9187564043225642967215),(330,1121520016233693344),(334,76473561092630749182853276),(337,1121530463137489065),(340,75264192533143952200892568),(348,8634004066987234681004),(351,940939013525403961419945697309),(353,11806461178467179749408),(356,75264524660120517112094834),(370,13873000950870357991480),(379,1062978718568669323),(389,9335174025712856998109),(392,1441253589946597408),(405,616563963000100890667562369176),(411,123158188392481),(413,9335137998014611030184),(419,1139539913106628796),(424,623997044324473768516387455091),(426,76171182131347190535807111),(432,1135012671697158205),(433,132503030833198),(435,1085497266461343889),(441,1013430325232271517),(448,1139543211977171104),(467,299610809352780439751368302624),(479,76171514199737919440044079),(480,75264524642109967967109296),(487,8154447287109207785622),(489,111834788881267204559659058),(490,8670987648569691291822),(492,105563317993505),(499,72543814313632103021019278),(502,9335137998015014060238),(506,1040449724912812182),(513,120410684416114),(514,1966183),(518,284745856257174233466464870422),(535,309514329630138468605683499040),(537,139104932995265),(544,1121528813467205789),(557,1085494517682487497),(563,1008925627905581208),(572,1121528813467697312),(578,1121523314298642585),(579,1058466322848080019),(581,74961702814824861019668632),(584,9187446934790850691186),(585,623997044324473749823011897524),(586,1121528814205788361),(637,37783396492986988307603485),(638,129208120270962),(640,15436898419),(641,15705333875),(650,1058470171138973835),(658,931039717331005828323848421448),(669,9335137988668561154249),(671,15237528551280588808214),(672,75263934238194521875161121),(676,1139539913509404845),(682,1121523315976298665),(685,33853944816841031007174696),(691,4464548965583463874585),(712,37783101264017565484982304),(722,5132063720829809704225343093735539),(729,1139547610090717298),(736,36272091640008665385730100),(737,14905527722240192970804),(740,136905641074802),(741,136905640812658),(743,139104664068210),(744,9335137998015349252265),(752,1135041810500321395),(768,15200680130468276559932),(770,76473598080715931871019216),(777,213856219643910),(779,222652312666118),(782,1884353),(783,12654984380961251581974),(784,3547451),(785,37782916774058281973399612),(787,3449113),(789,1139539912234213546),(797,3383607),(800,3547447),(801,3383611),(811,3547457),(814,222656742391880),(819,3383639),(822,3514711),(827,3514715),(832,3514721),(835,1022601344229814078840305811543),(839,132506990485703),(840,33853944816845430664527916),(841,9335174030111171772494),(843,3416435),(844,3449203),(848,1085491220019650705),(851,1085491218744877209),(853,8707921672960638042284),(854,136904768463029),(856,11806208973589243494429),(858,3416445),(862,3383667),(866,1085496716369961130),(871,9335169526510873321587),(873,1008911879848075288),(874,131955221004312),(875,12618554794363924963398),(885,1135030266030686301),(889,9298140883638609731611),(915,7896044216647773003834),(928,131955221332032),(929,83568722632727),(931,131956026753114),(933,37222846517228019213326997614924824720),(941,871585958027008451779867836448),(944,9298280541962477576307),(955,1121528813870227632),(961,14832836817),(964,1058459725644292241),(966,136349643186265),(967,3449209),(969,596758433233301089616807788576),(973,37782916774043986778521632),(974,36574286124867380446691360),(984,9335169523210190692467),(985,138553095626845),(987,116562259992721),(992,11437526296992653131814),(993,11806479192865622130736),(999,1139543212648366288),(1003,1139547609016713330),(1004,1139543212648317130),(1007,1085491219751624864),(1008,1581102),(1009,1040445326933483655),(1012,2892097),(1014,1139543211977146528),(1015,309517654397557380915957006361),(1016,9187564032779678744752),(1018,3383643),(1020,2842939),(1021,37783396492986989851140125),(1023,1085491220020134095),(1027,139103322218696),(1033,36574286084320138514333728),(1034,309519768837001462063827255318),(1035,777500097263769101223275757627),(1038,139103053766856),(1041,213310893555784),(1042,1687665),(1043,1966286),(1044,1058466323519627468),(1045,1139547609419415666),(1049,1013431426219999344),(1050,9335174030110903435433),(1056,1966314),(1058,1884366),(1060,1917134),(1062,113262583087151),(1063,118211795427475),(1064,132505111175335),(1069,1135039063399211180),(1073,284755830743754298146871984154),(1075,3039553),(1076,9298244509318241452204),(1077,7084382987553988771984),(1078,37783211921949166198521888),(1082,121510196510920),(1086,138555109056627),(1087,3088755),(1093,103367622207080622914215958),(1094,128656686120984),(1096,132505379938511),(1097,129207784136843),(1098,1058466322848465038),(1101,849303339624973870246088081440),(1102,1139544862318485724),(1106,139104060407989),(1113,1040445326866129038),(1127,136904298930380),(1129,9298280537014675341427),(1132,1085491219147604166),(1133,132506252378321),(1135,71635385522569407101362208),(1138,29319845722916825407553568),(1141,136905573990569),(1147,127007620407462),(1151,9187564045425673248975),(1152,1121528813870252208),(1154,123709622419609),(1156,1020135437826175646525613670425),(1160,29319808829438023770046493),(1161,35063091961364546388115530),(1164,1139539913509396685),(1165,1139539913509298381),(1166,1085495068646301872),(1171,5050916750045727257143868984533199),(1172,1884273),(1173,71032878391039350506381512),(1176,1058466322915647623),(1180,1121520016703463627),(1182,1121523315976364201),(1183,1121498023584923801),(1185,1040455772629491847),(1186,1139547609687761010),(1187,1121530463808970968),(1188,96718677800160054364004384),(1191,8670983144970533838963),(1193,1121511768218574962),(1194,616561847416868611005405929655),(1195,1058466873409683661),(1198,132506251927705),(1207,1121528814205984976),(1210,1950089428668399638),(1214,8634058125577939419334),(1215,9298244509318241714380),(1216,1139547610493157490),(1217,9187564043225643262066),(1218,5050916748228279694518374927663136),(1219,83572547919905),(1220,132505983983792),(1221,136903090692231),(1224,596758433233301074223644999712),(1225,1022612221130992629449635618845),(1226,76171514199766513923891408),(1227,9187564043226247241842),(1229,9298240006267967611082),(1231,12618009843415447429145),(1233,8670956116774760177821),(1234,9335174027361318961352),(1236,1139543212648267957),(1237,85768014356507),(1240,139103053611165),(1243,132503232192657),(1244,9335169523761758806131),(1245,11806353092076122865689),(1250,1916975),(1253,1139514621117661341),(1254,986374640459923590),(1255,1085496717980950733),(1256,309521584070576447957808676896),(1263,118207768879242),(1265,8117553798412569755763),(1271,8523377665534265466995),(1272,9298244509318174744777),(1277,8560329705972183711912),(1278,111829918476942290041921591),(1280,9187564043226314375342),(1281,1085496718383489169),(1282,75264635322574959376261330),(1284,136903762043084),(1285,71032730754029767500349595),(1286,1121523315976560841),(1288,136903761952921),(1289,9298280537015010918515),(1290,76171514199764863985320051),(1291,1932094823784398922),(1292,1085496718383653069),(1293,1139539913106604205),(1294,15705161775),(1296,11806479192865622130720),(1297,990912325082046578),(1298,11806479192865622065184),(1299,1139547610493149365),(1301,1135044009322422387),(1303,1139539913106366621),(1304,1085491219147391136),(1308,7084346957107501006992),(1314,5050916748228279694518374927654944),(1315,139104597278893),(1316,130306826453197),(1320,1040445877024596103),(1323,1058466323519676623),(1325,9335038907277064642675),(1332,14020088512500852293692),(1333,139101174472872),(1335,1121530463808970936),(1337,9298244509318241714379),(1339,1058460275534569670),(1340,76171514199766512648708300),(1341,1139543212648243404),(1348,1044962121035858055),(1350,76473192207307015183794383),(1351,1917031),(1354,287236849089221411937397956634),(1355,9335169526510537777267),(1357,1121523315305160857),(1362,309521584070535900715809177632),(1364,1085496717511073962),(1367,9187564043226246914162),(1370,9335174031760506552529),(1372,1139540460714762354),(1373,1085495068377948360),(1374,1085491219147604110),(1375,117659959230487),(1378,1121523315372531878),(1388,123709890822301),(1392,1058470167649075334),(1394,120960977551507),(1395,9187564045425740357849),(1400,1966127),(1405,1013430876934668495),(1406,1531950),(1413,113809252540462),(1414,123707944304673),(1415,1121528813467541680),(1418,1085491215993086097),(1421,8265082710607321956496),(1423,11585046203638290464813),(1429,1121528812326428718),(1437,11437499272096421175334),(1439,8080637785666051260531),(1440,1121528813870399654),(1441,1085495067438227601),(1442,616566985314681457386364256408),(1443,15976015380504168038448),(1446,85768417058849),(1448,9187491980133442781341),(1455,1687666),(1456,1139539913509036205),(1457,1085495068646342832),(1459,1135028616763613340),(1462,9335174032310597722319),(1463,132503232192687),(1470,1008923428546789520),(1471,9335174027912148689113),(1476,1121528814205984944),(1478,1917158),(1479,1687599),(1482,129206173704365),(1487,1085494517279621265),(1490,134154512908402),(1491,1085494517682217105),(1495,626472622171607639805522198643),(1496,1121528813870096557),(1497,123159127523375),(1499,1067473522573025395),(1502,1121528812259319953),(1504,1139547609419391129),(1507,12618550336945597931607),(1509,16107814959),(1512,136904768684089),(1513,139104933027954),(1515,1121528813870317752),(1517,76171514199764863649734771),(1520,9187564034979037544632),(1524,76472675473257231524511897),(1527,1121515066619011186),(1530,75263491412736369298186390),(1531,66498779238544706291048588),(1533,111829881506892948957519927),(1543,1884207),(1544,1139531664151781490),(1545,9335137998015349399721),(1548,76171514199764863985188979),(1554,9298244509318174482601),(1556,136349643120727),(1562,71335294263840300300902575),(1563,128656686399546),(1564,1966310),(1565,37783211994004011390222378),(1566,119857236893723),(1571,1058466873409659027),(1572,8671005660219421368459),(1575,626446022704158281875865084041),(1576,55616380669045303061651592),(1579,12618554850440829919302),(1581,9335110967620351402099),(1583,2535600816706162261670369016897568),(1587,8117553800061971415155),(1597,139104395559032),(1600,11437819058456290058278),(1605,11879440430),(1606,5050916748232006472816148891484312),(1611,1121520014421336178),(1612,128656686448704),(1615,138553499271261),(1619,1687745),(1624,123158188490785),(1625,1085494517279613073),(1628,11585257889863609835570),(1632,1040455773166362759),(1635,138554170261628),(1638,1558357077675171922),(1639,8523382168583667310797),(1640,792727004046802990),(1644,9187564045425672847533),(1652,9187564043226247192749),(1653,113643639274792352479641625),(1656,1139547609688113333),(1657,1139540462862172328),(1658,9187577559523358728417),(1663,1932094823784398874),(1667,1139543211977072800),(1672,12987052816778589241376),(1674,42041297796418856933272514776873041942),(1677,105563586428961),(1678,105565331071033),(1681,1013430876934512797),(1683,1139531664017686696),(1685,136352328237113),(1690,136349642924089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2ae206ec0dd0701 0x140409c818114d6 0x42c0df80dd07da 0x3ec0db40dd8aba) (w 0x7cc0cf413986ea 0x66e0cd86f4833f 0x8b20dfc1f3039d 0x7cc18441cd83e6)) (q (w 0x74610386f4839f 0x27ea0e9c1f310d5 0x7cc50541df83e6 0x7b63c486f483cb) (w 0x1bd20f7c1f31401 0x66437a41fd96de 0x8060f986aa8333 0x2eba101cc350de9))) (q (q (w 0x7cc1ea420583e6 0x6160f98184840f 0x1bd2104c5550de9 0x32cc37a420d9982) (w 0x8460f98a38841f 0x1bd2109cb610de9 0xbdc37a42158a2a 0x8660f985a4842f)) (q (w 0x1bd20eac1d50de9 0x53c37a421b851e 0x87615c86f4829f 0x1bd202ec1f300b9) (w 0x36c37a40f581ea 0x17e02f86f481b7 0x1bd2043c1f3010d 0x30437a406980d2)))) (q (q (q (w 0x6b60d686f48183 0x1bd203ec07d0de9 0x174437a40238046 0x2a60f980a8843f) (w 0x242069c0d30de9 0x250c37a409183e6 0x8863f186f483e7 0x1bd201ec03d0de9)) (q (w 0x50c37a40b98172 0xd601a86f48287 0x27f2112c0030dfd 0x70c103422790fa) (w 0x21c0088cf28387 0x1ec404f87090aba 0x187412a87e1000e 0xf4c43f85e6810f))) (q (q (w 0x1bf45a181c30a46 0x15ec2c380490e12 0x1154043870f10fa 0x1f8400382250e1a) (w 0x95437c82350e06 0x149c5a140878c3a 0x161c02487090dfa 0x187400380870af6)) (q (w 0x1f844e287030fc2 0x13e45fd84fc800f 0x114422b80e08093 0xbfc00386f6810f) (w 0x295c69181b6800f 0xdd407d8173024a 0x44c0c0409f800e 0x30940de8527155e))))) (q (q (q (q (w 0x20cc30280b481c3 0x1b3c4d482eb14f6 0x42c06e8c130302 0x1942c480070bf6) (w 0x69411f86cc81bb 0x1c0437f84f3032e 0x1c04f80e7079a 0x329a089cca700ca)) (q (w 0x1b9427d8701013e 0x21f430e811302ce 0x1be400380dd0e1e 0x95430e409f8e1a) (w 0x2e3a04fc1cb013e 0x10cc07087e111fe 0x1c032809f0c3a 0x5e2003c2ff0dee))) (q (q (w 0x6340c382cf0222 0x2cec15d82c1049e 0x58431d864303fa 0x45409d86e50c9e) (w 0x3c40a18701066e 0x8d42ae86fb0e06 0x153c1b281bb108a 0x1be428082050fb2)) (q (w 0x1c69587050e1a 0x19661c855d04d6 0xcdc03689b706cd 0x157437d8703169a) (w 0x1b40fe8160813f 0x12b4168803880db 0x1b0c03686e5187a 0x4ec32885850286)))) (q (q (q (w 0xe940788701013e 0x1bec38186f90a7a 0x194422855d000e 0xe6382870d1872) (w 0x15340dd85591875 0x892032c3750aae 0x1c0464f886d04de 0x2112036c70f05a6)) (q (w 0x140443e806d00ca 0x1be438782d3046a 0x9ac69580390df6 0x1bfa032c0070e1a) (w 0x16143408035027e 0x34ac3868a210caa 0x1c37d86f905a6 0x1bc49889cc806b))) (q (q (w 0xd45a6833707a2 0x1bec3828703002e 0x41c0664035800e 0x1b9410b81d70012) (w 0x342ac838b0d22 0x190c35a86031326 0x117422f85bb0dfe 0x193c32883bb08a2)) (q (w 0x104607886d0342 0x34ac29e8a21085e 0x1c342b386cd0e02 0x3637d870305a6) (w 0x3419b858500fd 0x1c3c3828035193e 0x211400387090df2 0x1c1401c857700ca)))))) (q (q (q (q (q (w 0xa4688400d84d6 0x199c025402988aa 0xe9c409864f082a 0x4f201ac2930586) (w 0x1ffa01cc04f0a16 0x50411b88451372 0x12e38284050aba 0xf3400381210079)) (q (w 0x15643478198807b 0x12a40d2860316ce 0x1c3c4ae89050ffe 0x30a401c404f908a) (w 0xf437f804f0d9a 0x1ad43c78133014e 0x2114384863b0d7a 0x15dc32786510ca6))) (q (q (w 0x12c38782d31292 0x1bec38286f9001a 0xe613580071a56 0x28c44ae808f130d) (w 0x24a4384884501ea 0x3401c81490df6 0x1c343828585000e 0xe600386fa801b)) (q (w 0xdd41aa899b0031 0x5245a8810e807b 0xe9448d86928097 0x224404c8b44809f) (w 0x1c0e38a090922 0xdac101859e80cb 0x24aa037c55f0786 0x15343b08327124e)))) (q (q (q (w 0x140402783751052 0x1a62b080688133 0xfc400484870891 0x13204fc01703aa) (w 0x136427800913be 0x3363488643163d 0x1fbc32784610716 0xa444dd842f0082)) (q (w 0x1ecc38086cd05a6 0x1c3c02686fb0e06 0x2824193840f013e 0x162429e8007035e) (w 0x1bc37c8235009e 0x140410a800d1872 0xd942ac8622809b 0xa0204fc5570a9e))) (q (q (w 0x190c340864f0d66 0x6ec04f40dd8c92 0x1c041f580dd0576 0x1bec1698703193e) (w 0x13437f80990e1e 0x1404027800700de 0x1be411a800d1872 0x31c023404d981e)) (q (w 0x1cac37f86d10e4e 0xa440638974808f 0x13e0a286e30cde 0x24ac64583230fe1) (w 0x26605382c90392 0x37650881b517c1 0x10bc0c083bb00d1 0x2fbc06e82890566))))) (q (q (q (q (w 0x115c02040dd9422 0xe406e86cd0522 0x9ac05380650dfe 0x1c04381800d1872) (w 0x1a4c04c870f0df2 0x1340538065074a 0x73c135800d1872 0xcda026c26b000e)) (q (w 0x1340e7806580fe 0x13661c826b000e 0x2cac0218129161d 0x10e1e6806f052a) (w 0x2c3a00acb670029 0x5456c849511be 0x1a4c37c86fb0e1e 0x12a41e682950292))) (q (q (w 0xe9403788cf0ffe 0x30e402685010086 0xaa200ac007001a 0x602021c1710116) (w 0x1fc0218c9700d2 0x233c14a87ff002a 0x9ac003806f1656 0x30e402683cd001a)) (q (w 0x21141358007039e 0x5616680b4801b 0x10e14880c71029 0x1b32026c10b0165) (w 0x1154033406992ba 0x1be37f870d0e06 0x35422880670e05 0x1c135806e80cf)))) (q (q (q (w 0x1c006826b00ce 0x39c4134067904e 0x46a037c067001a 0x3452045c3750442) (w 0x133c0b18c29157e 0x252204cc70d0dfe 0x264387822710ce 0x1bfc045870107d6)) (q (w 0x1b9204cc70d04d6 0x26409c8c3d011a 0x347437c86fb104e 0x19c003800d0e1a) (w 0x222a033c26b00de 0x28c623406f8c3e 0x1c3443e806c811b 0x313c03c809280db))) (q (q (w 0x26c4061810717d2 0xfac03688b300fa 0x7c03d808d0e02 0x32c43818455104e) (w 0x8940a4833702b2 0x9ac3868d1d00ce 0x1c00686fb0df2 0x9bc34c805a80f3)) (q (w 0x1c34387822705a6 0x16c267810e80b7 0x3474112808b0e02 0x209c37d826b0e1a) (w 0x1be403c882701ea 0x16e0338007001a 0x1bfc033c7e90051 0x1c3c2ae809b0276))))))) (q (q (q (q (q (q (w 0x1c3468e80e5154a 0x3437d86f904d6 0x272c05e4079800e 0x1bec386810b043e) (w 0x1af4254802e80fb 0x193c43684510f1a 0x1b44a482d3154a 0x347403e870f10fa)) (q (w 0x8d437d826b0e1a 0x19c09d402f8e06 0x1154552870f0aba 0xc9c1f884a080cf) (w 0x6ec1fa8aa9079e 0x190c3e082bb0306 0x3140838c3d0c76 0x1ac420681930c9e))) (q (q (w 0x1bfc01786e505a2 0x9ac3868d1d00ce 0xbe38182350df6 0x19e08580110675) (w 0x1b408b8b9f007d 0x8c047801f00ce 0xbc00183371962 0x9ac3868d1d0e06)) (q (w 0x87c19d401f8df6 0x332011c10b099e 0x193c2098465071e 0xb4c552812310da) (w 0x8c387887d1292 0x162429e895d0d9a 0xea011c2350e1a 0x18cc31a818f02ee)))) (q (q (q (w 0x190c3e0800b0c2e 0x193c08681090c76 0xb44358840d0326 0x141429e80230dca) (w 0x122a005c2350e1a 0x5244c383df041e 0x2c5468d40238006 0x2c0a4802312ba)) (q (w 0x347437c86fb003e 0x1c006826b0e1a 0x31c037400b80b6 0x2cfa00fc0710ece) (w 0x7d43e1402f86ea 0xb4c32b86410c42 0xfe578800a8077 0x253c1ba882901f1))) (q (q (w 0x5415d405b81ce 0x1f042d581f70b76 0x193c31d86430d7a 0x1bf200ac2350276) (w 0x1f02037c70300f2 0x18ec32182bb03ee 0x2943a9864f05a6 0x1c62c3826b000e)) (q (w 0x2c2c3806f007d 0x61427c801480df 0xd843798192802b 0x7e1498007003e) (w 0xb4c09384a910d9 0x16c37f801f0b7a 0x5403880e7079a 0x3414986f9046a))))) (q (q (q (q (w 0x1bc01c803f0016 0x2e9c03340158e1a 0x2c2c383370dfa 0x34003803f002a) (w 0x1b407e86fc803f 0x161c14983371962 0xfc37c801f0df6 0x1c00680150016)) (q (w 0x1a1c352401f8e1a 0x1fb2036c5eb00cf 0xf4a037c6cf14f6 0x1bf401d805b0d3a) (w 0x9ac68e86fb0e1e 0x1bc2c38225046a 0x7c37c870d0292 0x1c006803f002a))) (q (q (w 0x2e00682550016 0xaa200aca111781 0x209c4148cf1004a 0x82448c8181002a) (w 0x2c00681cf0426 0x35a00fc26b000e 0x115c01540259236 0x5437f86cd157e)) (q (w 0x1c04413891b004a 0x82400f86f90302 0x2c00681cf0426 0x209200fc26b000e) (w 0x60436680151236 0x84c00f82910e12 0x2c00681cf0412 0x7e01c826b000e)))) (q (q (q (w 0x1c50481b10261 0x9a012c00d0016 0x286c0048181067e 0x30445280590066) (w 0x942b184c106de 0x1c005800d039e 0x2692012c4f904d6 0x1b0a015c52d0aca)) (q (w 0x12a440e811901fe 0x209c1ba82210032 0xac0c040338e12 0x545088a9b0bf2) (w 0xcc14482910d9a 0x340e7802518b6 0xe413580070016 0x21d4502402b803e))) (q (q (w 0x175450489ef19e2 0x291c20d8a048067 0x28244f783270ba6 0x28240ec83268077) (w 0xe4c1458826807f 0xce0198563114a 0x1660138339104d 0x4ac01d862b104d)) (q (w 0xce01980590302 0xbcc00a85630c15 0x2f1c54d40598baa 0x33342a9406f804e) (w 0x159409582f5023e 0x1b3402c806f0302 0x19b433b8cb9133e 0xfac34e869b0c42)))))) (q (q (q (q (q (w 0x8d401986ff0092 0x7c01586f90e02 0x2c00681cf0072 0x7e381826b000e) (w 0x1f3c0c085d51569 0x149c085855d043e 0x9ac00381cf003e 0x4d200fc00d0016)) (q (w 0x14bc28d85190356 0x28244f7803e8057 0xfe13581ce8067 0x1c39180490e71) (w 0xc2c2f94059801a 0xac0c085d519e2 0x8240c0402b919e 0x158c2658201114a))) (q (q (w 0xc2c0ef402b8056 0xac0bd82130a92 0x33c45bf88a48057 0x174c47b832680df) (w 0x54c47584ef0356 0x253a038c52f119e 0xac0c08071004a 0x7c25c806f04d6)) (q (w 0x6e2012c00b001a 0x18f434b85ab046a 0x23dc14481831902 0x233c29684ef0bf2) (w 0x174c1b78375064e 0x42c5238a1b0b76 0xac27c84b9004a 0x9ac006800b003e)))) (q (q (q (w 0x233c00a832a804b 0x60403784cb100e 0x1b540638036802b 0x147c19487470372) (w 0x1bfc40381ab001e 0x1c40a988351536 0x7c01588cf0066 0x2c297802504d6)) (q (w 0x76c4134033801a 0x54019852f1432 0x9ac006800b003e 0xdc0dc406f800e) (w 0x2a6c57d8abf0e8e 0x9ac37f800b001a 0x73c013832918ae 0x14bc50c8325000e))) (q (q (w 0x1bfc029869b0cda 0x132c2b186090b76 0xac27c80250066 0x2c135800d003e) (w 0x9ac006800b002a 0x56037801f000e 0x1d1c0dc89ab1529 0x174c16681250067)) (q (w 0x291c30784ef0b76 0x233c2b2810b145e 0x9400a803b0dfe 0x34005801f0056) (w 0x26ac67f403784d6 0x1d1c0dc869b07d6 0x14b42f985bb00a6 0x12a42678807001e))))) (q (q (q (q (w 0x233c01d86ff006e 0x2c00f802b09f2 0x42c012826b001a 0xcc37f400f802a) (w 0xb342dd836b1272 0xd1c5178a471436 0x54085800f0996 0x3e005801f004a)) (q (w 0x209a00ac2d30575 0x2b8200fc00f007a 0x57c50481650112 0x1d428c83510042) (w 0x2c00f85271682 0x2200fc00d001e 0x2b9444981e5041a 0xdbc0b5817d1336))) (q (q (w 0x3c006801f139e 0xdd40df8552803f 0x6ca010cbcb002e 0x144450940259412) (w 0x8840e88019112a 0x209c1ba88290aa6 0x2c007801f0ae6 0x3c2b98021001a)) (q (w 0x28ac04783e28057 0x1272019c96f1712 0x2b1201bcbdb142a 0x2aec3c1820f026e) (w 0xcc2a2803718ce 0xce01280750a4e 0x21342c3816d0e49 0x2140838361019e)))) (q (q (q (w 0x284420c84250942 0x60435685d7128e 0x82c1148c19064e 0x25bc5c48a2b07c6) (w 0xac01980750a4e 0x34005800f003e 0x1459f403b800e 0x7fc26d819f025e)) (q (w 0x2b141af8851039a 0x2aec3c189890842 0xec2a2803718ce 0xac29380250066) (w 0x3c005826b000e 0xf9a002c01f001a 0x7b4110801903a2 0x34002836f0aa6))) (q (q (w 0xb4c4314025904e 0x6440dc8741046a 0x333c1f484a3020e 0x2edc42d8a49073e) (w 0x3c0068007004a 0x141b7801f09f2 0x2f2a010c021003f 0x845db885b199e)) (q (w 0x14007800d003e 0x278c21e81a8803f 0xdc0fc821112ae 0x2aa43bb8a031832) (w 0xc941b7801f0a4e 0x2c00380050642 0x2aa002c00f001a 0x12ac02487090b22)))))))) (q (q (q (q (q (q (q (w 0x1c0c16986ff0e02 0xaea00fc6fb0e1e 0x327c169848f0ff2 0x861f582350df6) (w 0x12434d8c9f142d 0xfac01081bb0a9e 0xd9437c87010e1e 0x34002800f000e)) (q (w 0x188400a40218dfe 0x1c04024869d0df6 0x6ec37c82350e1e 0x1bfc010854d0aa6) (w 0x34005800701ae 0x560078573000a 0x209a010c04f0ed9 0x1c0f54015802a))) (q (q (w 0x1400a802583da 0x1c0f68337001e 0x565788827002a 0x28445eb8a9b127d) (w 0x1400780470057 0x2c00a80ed03c6 0x327c5224033801a 0x1c37d870f0e06)) (q (w 0x540058005001e 0xcdc0198005801a 0x54006800700be 0x2bc46940338016) (w 0x1c3a01bc52701b6 0x12ac522403b801e 0x1600286f8807b 0x32c40a78a11006d)))) (q (q (q (w 0xcc002833702b2 0x3400a800f000e 0xac0ac40338016 0x145c7800303c6) (w 0x3400380150066 0xb4c2c840058016 0x1be4381870f0f36 0x6438484a90072)) (q (w 0xdd42a982210ab2 0x14095800f001a 0x3401280d6802b 0x9600a800f0016) (w 0x1c0464f83eb013d 0x14095870f05a6 0x1be401c801f0dfe 0x340078015004a))) (q (q (w 0x7c200acaf1000e 0x2f5c34282890cae 0x11c2558a1109ca 0x1c8c39587350e52) (w 0x15840078075000e 0x7a41dd80ed03c6 0x5466c81dd03ce 0x7e002800d0016)) (q (w 0x1ce402c84ab04e9 0x96003873b0e8a 0x1a745eb86570621 0x1d9c01080491422) (w 0x2fc3754021846a 0xce522803d0db2 0x1af40198bfb0eb9 0x28940b6864f020e))))) (q (q (q (q (w 0x9401082d30086 0x1bfc60c84f9003e 0x22440fd820b03ce 0x3b40f183bb1456) (w 0x7a42b08cd91762 0x2c135801500ea 0x56002800f001a 0x23945d9401f904e)) (q (w 0x51c01283610dd6 0x11dc07b80f30dfe 0x17842288a6f056a 0xf8c5be8aa911a6) (w 0x88c0f381dd1832 0x28ac0fd820b06c6 0x158466c8bb10776 0x5400f852703d2))) (q (q (w 0x34005826b000e 0x140bd817f001e 0x32c40468008802b 0x2bc41ba80170442) (w 0x3c00a800b00ea 0x209c00fc007001a 0x88c58d8b948043 0x840f48cd91456)) (q (w 0x3c006800b003e 0x2f44117401f800a 0x60c04f84f90a26 0x1ec1698a1119a2) (w 0x6b464f83eb03da 0x89438083370e1e 0x1c0c0ad86d30256 0x3400380390df2)))) (q (q (q (w 0x54002800f0016 0x2fdc0a8401f803e 0xf440f38c1902ae 0x33645d88a2b1122) (w 0x1c00f8af103d2 0x14007800d0016 0x209c00fc0150292 0x234c0798a6e8043)) (q (w 0x5445be81470bc2 0x88c0f38c1902ae 0x7a466c8bb11456 0x52400f80210a4e) (w 0x1c002817f002a 0x16007800d0016 0x3ec00c81cf0441 0x1b9200ac00706ea))) (q (q (w 0x1b341f581630382 0xe401d80430e02 0x1400a81db0dfe 0x8d4135800d0016) (w 0x12c07a40158df2 0x5400387090af6 0x3447f800b000a 0x209c00ac0050016)) (q (w 0x334400d8076803f 0x5c42a38545093a 0xac10481ab004e 0x86c66c8b890302) (w 0x13bc1ef80070926 0x2f5c13088d30856 0x284c5ed847919ea 0x145738a19001e)))))) (q (q (q (q (q (w 0x2c00a801f0a4e 0x95400a8b8f001a 0x2e4208005801a 0x184c2f6834d1045) (w 0x1054086878f003a 0x194c06484a90962 0x10341d381931026 0x40c37282d10d62)) (q (w 0x5c0f98009012e 0x1bfc0728d2b0016 0xe4002850300ae 0x9ac37c80070e1a) (w 0xeec194897c801b 0x226c00e8a970dae 0x394695800b0026 0x1428180570dfe))) (q (q (w 0x1be4003870d0072 0x21245c6800d04d6 0x1c0403586e5000a 0x1bfc03f8337001a) (w 0x1c344248b8d00ae 0xe4003826b0e06 0x1be400285030016 0x2afc29f8908801b)) (q (w 0x26442b489050d9a 0xf3402b827f08a2 0x2c01c8849171a 0x3437c80050a06) (w 0x1c386826b1a56 0x5246838848801f 0x34002800b001e 0x6041dd80d2801b)))) (q (q (q (w 0x3e0858c11003a 0x9ac00784c50025 0x197412785c2801f 0x105425883bd053a) (w 0x1a0427184e70952 0x1ac440986550b76 0x1b0c00786e505a2 0x2d7c5c6807f01ca)) (q (w 0x1be43818d2b0e1a 0x1c2fd800504d6 0x3e006800b0072 0x3c19b807f16bd) (w 0x3e006800b000e 0x2e942b484190171 0x60469389910b9e 0x2a3413f80d308a2))) (q (q (w 0x1c345af8b8d079a 0xe4003810b1a56 0x9ac002800f001a 0x341c5af40138016) (w 0x3400780130292 0x36003803f0016 0x36006804d0015 0x145c6400f8e1e)) (q (w 0x323407481688027 0x6245b1846f0316 0x146a00ac5270782 0x2cec0c1870d05ca) (w 0x193c329863b0f1e 0x1428180131442 0x1c3c003826b1a56 0x6e37c8039001a))))) (q (q (q (q (w 0x271419b807f1091 0x2c002801b003b 0x2c2c1db401f800e 0x12a401a8a230652) (w 0x1bfc1dd8389069a 0x17b408284e709c6 0x1e3c34087010dca 0x195402081550c76)) (q (w 0x2884072864f0ca6 0x34ac38687031092 0x1c009800504d6 0x1be400782d3003e) (w 0x7400f805d0072 0x3e003800b000a 0x1bfc372805500d1 0x1ad41948339057e))) (q (q (w 0x36432186670fea 0x1cc32786510e02 0x1c1c38788491442 0x9ac695870d0df6) (w 0x1c0058013001a 0x1be400d8005001e 0x21244ae80f48037 0x4c00586fb0046)) (q (w 0x6c002800f000e 0x127a007c005138a 0x66c544401b875a 0x22441fc801a803f) (w 0x29cc0ff83b48037 0x6a010c5271202 0x1c0400b8009022e 0x1be4381870f007a)))) (q (q (q (w 0x149c28c8039003e 0x2d040108a0d1832 0x34009800f0a06 0x6e13580050016) (w 0x1cac37384b31309 0x3c009800b0e6a 0x7e003800d06c2 0x1c0c37284b31489)) (q (w 0x3400d801f0e1e 0xe4009800b001e 0x1d6c23e89828037 0x119a011c3bb1122) (w 0x2cac4bf818102ba 0x9629381e90296 0x124c15a817b0e95 0x34005826b04be))) (q (q (w 0x1c0ba800f0026 0x205c0118702804f 0x193c32a86430d02 0x9c1b0801f061a) (w 0x109420c8a6f0512 0x260c2e4842108fa 0x6c01283c31122 0x3b403f86ff0072)) (q (w 0x3c002800d000e 0x1442480130016 0x2c00380648037 0x1c1c2bf86fd0036) (w 0x6e00289c5000a 0x29bc3378289168d 0x6043a185cb0872 0x1bfc67480071656))))))) (q (q (q (q (q (q (w 0x120c228820b01da 0xca448e899509de 0x140c2938a7311b2 0x6c1e680211682) (w 0x4c005826b001a 0x48a00fc005001e 0x29bc16982910b76 0xefc39f872f0dba)) (q (w 0x140c00f858103a6 0x2af42418b410102 0x13bc01085590292 0x25bc4ca84f314e6) (w 0x1c67483cd123a 0x149c002800d04d6 0x6c0058013001e 0x11bc10d8014803f))) (q (q (w 0x140c60c835108f2 0xd242e0401593e2 0x17fc07184390822 0x199c35a8627086e) (w 0x289432786510ca6 0xa44063814905a6 0x93c2ac86ff111a 0xe1c228846f0906)) (q (w 0x8744b7899509e6 0x236c193820b0436 0x54557899710d2 0x28746638c99186e) (w 0x149c00d89f1003e 0x34009800f0bca 0x1c13580050016 0x1bda005c083000b)))) (q (q (q (w 0x303c005400d800a 0x1c3c3d98c5e801f 0x4e12a809b0346 0x47c37280ad1139) (w 0xfac00089110952 0x157407584f90152 0x4c37f83a5030a 0x15ec384870301ca)) (q (w 0x141437b853d04aa 0x1be437d80050016 0x56003800f0e1a 0x274438084a90031) (w 0x5438782d3008a 0x1c0c07280130dfe 0x9542bd8709074a 0x1c3437c86fb0a7a))) (q (q (w 0x4e003800b001e 0x95400280b10ded 0x1b9200cc007001e 0x37c3fd8c2912ba) (w 0x1c041f580190e1e 0xf34050805b0dfe 0x1bec12a857b0e12 0x2c007870d0df2)) (q (w 0x3bc3d9401b800e 0x67416989d10a52 0x5400980e50e1e 0x15ec384801b0e06) (w 0x1c34007800b04aa 0x1437b86fb0df2 0x4e00589c5000e 0x25200ac57b0015))))) (q (q (q (q (w 0x460038cb10022 0x21f416986870c01 0x1c04008870f0f66 0xf440ca80fd01ca) (w 0x56465883370e06 0x1be438680050dee 0x95400982250df6 0x1c00a8709001e)) (q (w 0x1a1c3598a68800b 0x114438084a905a6 0x1f7c02d84f30e1e 0x1c2400283cd0032) (w 0x1c340078255002a 0x52400386fb0df2 0x2c4e28013044a 0x4600a8708800b))) (q (q (w 0x4043db8a77064d 0x314405b8bf5005a 0x262c62480090196 0xcdc65880030292) (w 0x1502009c159054a 0x1f5a00ac0390096 0x5c00482430806 0x1e0c06840199316)) (q (w 0x20ac4c089450a22 0x1f5c4a982770302 0x2f4c15180190b66 0x146413e81348033) (w 0x3c452d85031682 0x1a4a00dc0ed0a4e 0x184200fc3a503c6 0x15ac0f48bb116da)))) (q (q (q (w 0x7c281893d0302 0x289c00d853b1576 0x3b429383a503c2 0x2244524896e8037) (w 0x100c5d285c914f2 0x5c004816f0486 0x10644aa40179316 0x78400c89810a76)) (q (w 0x5c0768527074a 0x327c03a87068033 0x6c3878a450b02 0x1c3a00dc7030df6) (w 0x5c00c8701007a 0x1c0c007801b04aa 0x1400386f90df6 0x5e008800b001a))) (q (q (w 0x5c00788ff1389 0x3e008800b000a 0x4e3828013151d 0x99c03086ad028d) (w 0x29bc55d802b0302 0x149c0f4848517ae 0xa941e88bbd0026 0x1c0ac8cb1066e)) (q (w 0x5240028011001a 0x1c0078015001e 0x161c0054005800a 0xbf4002c0050dfa) (w 0x2e57e8004800f 0x12006c1c50009 0xb9c002400f823a 0x4e18180048023)))))) (q (q (q (q (q (w 0x1200ac0bb0009 0xdcc00240179346 0x66607800a800b 0x2a00dc9c50015) (w 0xc4614401f971e 0x1c0c1e682191322 0x2c04d86ff0052 0x7c2ae80070df6)) (q (w 0x34ac09d86550d02 0x1bec08580b318f6 0x2bc400c801b000e 0x2a00dc6f70016) (w 0xc74292402195e2 0x69c146855b0d1a 0x17f42f3825105b2 0x1ad43c789d10f3a))) (q (q (w 0x1b9433e867f0966 0x1c3400b8455027e 0x116c37f870310fa 0xdd40d1805b00ea) (w 0x6c387801f0a0a 0x842c4853d0032 0x1c34695879c802f 0x1c0c64f845110fa)) (q (w 0x39c06a80ed000e 0x8400f801b0032 0xd943624023802e 0x13e42dd800d1226) (w 0x7bc4a386cd0056 0x1c34228808703c6 0x1c0c64f80630002 0x7c1d285050016)))) (q (q (q (w 0x14f400c801b0e1e 0x8c37f83eb0042 0x48a000c0170e02 0x34ac3c9855905ae) (w 0x4b2006c70d0df6 0x1b9400686a7013a 0x1c340cb86cd12ba 0x41e688ff10fa)) (q (w 0x5c38080230dfe 0x6c387801f0042 0x1bdc00589c50032 0x23401740018026) (w 0xe00780010006 0x1441cf80150011 0x25bc0f4802b0302 0x261e88a51177a))) (q (q (w 0x72006c0110121 0x32c40058b8f0006 0x1b2001c0010042 0x2714006887d193e) (w 0xf4469580030e02 0x2e3c004870d08aa 0xcdc65881590016 0x411281490042)) (q (w 0x2c60780130e06 0x1b3469a8cea8007 0x1c3c37e80670e1a 0x1a84254814d0b0e) (w 0x1c041ec8c2907be 0x2c34002844112ba 0x2c37d80030042 0x1c00082250292))))) (q (w 0x402e800a8003 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h55 h59 h79 h95 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2533249 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u95 Z1163 95),Z2106,(R (R Z3200 u61 61) u64 64)⟩,⟨Z387,Z1375,Z2267,Z3762⟩,⟨Z615,(R u127 (R u95 Z1588 95) 127),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1901 u97 97),(R u63 (R u55 Z2821 55) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1223,(R u98 Z2154 98),Z3339⟩,⟨(R u65 Z437 65),Z1428,(R (R Z2325 u111 111) u125 125),Z3849⟩,⟨(R Z665 u79 79),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z4048⟩,⟨(R Z967 u81 81),(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2205,Z3579⟩,⟨Z504,(R (R Z1473 u31 31) u61 61),Z2363,Z3896⟩,⟨Z720,(R Z1794 u97 97),(R u55 Z2712 55),Z4075⟩,⟨Z1053,Z2039,(R Z2989 u50 50),Z1053⟩⟩,⟨⟨Z288,(R u82 Z1329 82),Z2241,Z3661⟩,⟨Z588,Z1533,(R (R Z2456 u47 47) u64 64),Z3938⟩,⟨Z815,(R u98 Z1841 98),Z2783,Z4128⟩,⟨(R u82 Z1108 82),Z2058,(R Z3016 u114 114),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1178 u119 119),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨Z399,Z1394,Z2271,Z3771⟩,⟨Z624,(R u95 (R Z1600 u79 79) 95),(R u55 Z2600 55),(R (R Z3977 u15 15) u79 79)⟩,⟨Z934,(R u34 Z1916 34),Z2859,Z934⟩⟩,⟨⟨Z176,Z1227,(R u98 Z2161 98),Z3452⟩,⟨(R u65 Z447 65),Z1433,Z2329,Z3860⟩,⟨Z671,Z1746,Z2679,Z4055⟩,⟨(R u82 Z997 82),(R u55 Z1964 55),(R (R Z2933 u59 59) u61 61),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1283 u81 81),(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨Z532,(R u95 Z1485 95),Z2368,Z3908⟩,⟨Z777,(R u34 Z1803 34),Z2736,Z4105⟩,⟨Z1064,Z2043,Z2994,Z1064⟩⟩,⟨⟨Z330,Z1337,Z2252,Z3718⟩,⟨Z597,Z1538,Z2472,Z3946⟩,⟨Z820,Z1880,Z2793,Z4136⟩,⟨(R u82 Z1115 82),Z2064,(R (R Z3093 u59 59) u64 64),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1210,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨Z403,Z1400,(R (R Z2299 u47 47) u61 61),Z3816⟩,⟨Z637,(R (R Z1631 u31 31) u64 64),Z2623,Z4022⟩,⟨Z950,(R u98 Z1932 98),(R u55 Z2869 55),Z950⟩⟩,⟨⟨(R Z188 u66 66),Z1234,Z2174,Z3496⟩,⟨Z455,Z1439,Z2344,Z3866⟩,⟨Z703,Z1779,Z2690,Z4061⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),Z2948,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),Z2223,Z3615⟩,⟨Z547,Z1503,Z2374,Z3924⟩,⟨Z791,(R u98 Z1827 98),(R Z2749 u119 119),Z4112⟩,⟨(R Z1074 u81 81),Z2047,Z3001,(R Z1074 u81 81)⟩⟩,⟨⟨Z342,(R (R Z1364 u31 31) u59 59),Z2256,Z3733⟩,⟨Z606,Z1542,(R (R Z2484 u111 111) u128 128),Z3959⟩,⟨(R Z824 u79 79),Z1887,(R Z2804 u114 114),Z4154⟩,⟨Z1126,Z2091,Z3112,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1215,(R u98 Z2145 98),Z3327⟩,⟨(R u1 Z417 1),Z1407,Z2309,Z3837⟩,⟨Z652,(R u95 Z1640 95),(R (R Z2641 u119 119) u123 123),Z4030⟩,⟨Z961,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z961⟩⟩,⟨⟨(R u1 Z200 1),Z1265,(R (R Z2195 u47 47) u59 59),Z3559⟩,⟨Z489,Z1447,Z2358,Z3876⟩,⟨Z715,Z1789,(R Z2697 u114 114),Z4069⟩,⟨Z1021,(R (R Z2010 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z1021⟩⟩,⟨⟨Z277,(R u82 Z1322 82),Z2231,Z3620⟩,⟨(R Z560 u79 79),Z1520,Z2380,Z3930⟩,⟨Z795,(R u98 Z1837 98),Z2753,Z4122⟩,⟨(R u18 Z1087 18),Z2054,Z3010,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z352 u79 79),Z1369,Z2261,Z3756⟩,⟨Z611,Z1548,Z2488,(R (R Z3965 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1894,(R u63 (R u55 Z2814 55) 63),Z4160⟩,⟨(R u95 Z1157 95),Z2097,(R (R Z3122 u123 123) u128 128),(R u95 Z1157 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1166 95),Z2109,(R (R Z3201 u61 61) u64 64)⟩,⟨Z391,(R u95 Z1379 95),Z2268,Z3763⟩,⟨Z616,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3972 u15 15) u79 79)⟩,⟨Z917,(R Z1903 u97 97),(R u63 (R u55 Z2823 55) 63),Z917⟩⟩,⟨⟨Z139,Z1224,(R u98 Z2157 98),Z3341⟩,⟨(R u65 Z441 65),Z1429,(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨(R Z667 u79 79),(R u98 Z1736 98),Z2647,Z4050⟩,⟨(R Z969 u81 81),Z1955,(R Z2911 u128 128),(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1277,Z2211,Z3589⟩,⟨(R Z510 u66 66),(R u95 Z1474 95),Z2364,(R (R Z3897 u15 15) u79 79)⟩,⟨Z721,(R Z1795 u97 97),(R u55 Z2716 55),Z4077⟩,⟨Z1057,Z2040,(R Z2990 u50 50),Z1057⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1331 82),Z2242,Z3670⟩,⟨Z590,Z1534,(R (R Z2458 u47 47) u64 64),Z3939⟩,⟨Z816,Z1850,Z2787,Z4129⟩,⟨(R u82 Z1109 82),Z2059,(R Z3017 u114 114),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨Z400,Z1395,Z2273,Z3773⟩,⟨Z625,(R (R Z1628 u31 31) u64 64),(R u55 Z2601 55),(R (R Z3978 u15 15) u79 79)⟩,⟨Z935,(R u34 Z1917 34),(R u55 Z2863 55),Z935⟩⟩,⟨⟨Z184,Z1228,(R u98 Z2163 98),Z3488⟩,⟨(R u65 Z449 65),Z1436,Z2332,Z3861⟩,⟨Z694,(R Z1769 u33 33),Z2680,Z4056⟩,⟨(R u82 Z998 82),(R u55 Z1970 55),(R (R Z2934 u59 59) u61 61),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1285 u81 81),(R Z2220 u123 123),Z3596⟩,⟨Z541,(R Z1498 u125 125),Z2369,Z3909⟩,⟨Z788,(R u34 Z1810 34),Z2745,Z4108⟩,⟨Z1065,Z2044,Z2995,Z1065⟩⟩,⟨⟨Z332,Z1341,Z2253,Z3719⟩,⟨Z600,Z1539,Z2474,Z3951⟩,⟨Z821,Z1881,Z2794,Z4139⟩,⟨(R u82 Z1119 82),Z2076,(R (R Z3094 u59 59) u64 64),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1211,(R u34 Z2128 34),Z3317⟩,⟨Z404,Z1401,(R (R Z2300 u47 47) u61 61),Z3823⟩,⟨Z638,(R u95 Z1633 95),Z2624,Z4025⟩,⟨Z951,(R u98 Z1936 98),Z2897,Z951⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨Z460,Z1440,Z2345,Z3873⟩,⟨Z705,Z1780,Z2691,Z4063⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125),(R u82 Z1010 82)⟩⟩,⟨⟨Z244,(R u18 Z1305 18),Z2226,Z3616⟩,⟨Z548,Z1504,Z2375,Z3925⟩,⟨Z792,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z4113⟩,⟨Z1076,Z2051,Z3003,Z1076⟩⟩,⟨⟨Z345,(R (R Z1366 u31 31) u59 59),Z2257,Z3735⟩,⟨Z607,Z1545,(R (R Z2485 u111 111) u128 128),Z3960⟩,⟨(R Z827 u79 79),Z1888,(R Z2805 u114 114),Z4156⟩,⟨Z1129,Z2093,(R (R Z3118 u123 123) u128 128),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1217,(R u98 Z2148 98),Z3328⟩,⟨(R u1 Z421 1),Z1413,Z2311,Z3840⟩,⟨Z653,(R Z1658 u128 128),(R (R Z2642 u119 119) u123 123),Z4034⟩,⟨Z962,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),Z962⟩⟩,⟨⟨(R u1 Z211 1),Z1267,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨Z491,(R (R Z1469 u31 31) u61 61),Z2359,Z3879⟩,⟨Z716,Z1790,(R Z2699 u114 114),Z4070⟩,⟨Z1023,Z2011,Z2965,Z1023⟩⟩,⟨⟨Z281,(R u82 Z1323 82),Z2233,Z3632⟩,⟨(R Z564 u79 79),Z1528,Z2381,Z3931⟩,⟨Z796,(R u98 Z1838 98),(R Z2776 u50 50),Z4123⟩,⟨(R u18 Z1094 18),Z2055,(R Z3012 u114 114),(R u18 Z1094 18)⟩⟩,⟨⟨Z382,Z1370,Z2262,Z3758⟩,⟨Z612,Z1551,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u82 Z906 82),Z1898,(R u63 (R u55 Z2815 55) 63),Z4161⟩,⟨Z1158,Z2100,Z3177,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1167,(R Z2111 u97 97),Z3220⟩,⟨Z395,(R u95 Z1384 95),Z2269,Z3764⟩,⟨Z617,(R u127 (R u95 Z1594 95) 127),Z2594,(R (R Z3975 u15 15) u79 79)⟩,⟨Z922,(R Z1904 u97 97),(R u63 (R u55 Z2824 55) 63),Z922⟩⟩,⟨⟨Z172,Z1225,(R u98 Z2158 98),Z3432⟩,⟨(R u65 Z443 65),Z1430,(R Z2327 u125 125),Z3858⟩,⟨(R Z668 u79 79),(R u98 Z1739 98),(R Z2670 u50 50),Z4053⟩,⟨Z970,Z1958,Z2912,Z970⟩⟩,⟨⟨(R u65 Z227 65),Z1280,(R (R Z2217 u111 111) u123 123),Z3591⟩,⟨Z512,Z1478,Z2365,Z3903⟩,⟨Z722,(R Z1796 u97 97),Z2732,Z4078⟩,⟨Z1058,Z2041,(R Z2991 u50 50),Z1058⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),Z2243,Z3697⟩,⟨Z594,Z1535,(R (R Z2459 u47 47) u64 64),(R (R Z3940 u15 15) u79 79)⟩,⟨Z818,Z1852,Z2788,Z4131⟩,⟨(R u82 Z1113 82),Z2060,Z3071,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1190,(R Z2116 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨Z401,Z1398,Z2276,Z3800⟩,⟨Z626,(R (R Z1629 u31 31) u64 64),(R u55 Z2606 55),(R (R Z3979 u15 15) u79 79)⟩,⟨Z937,(R u34 Z1918 34),(R u55 Z2865 55),Z937⟩⟩,⟨⟨Z185,Z1229,Z2166,Z3491⟩,⟨(R u65 Z450 65),Z1437,Z2333,Z3863⟩,⟨Z695,Z1777,Z2681,Z4059⟩,⟨(R u82 Z1000 82),Z1985,(R (R Z2935 u59 59) u61 61),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1287 u81 81),(R (R Z2221 u111 111) u123 123),Z3613⟩,⟨Z542,Z1500,Z2370,(R (R Z3919 u15 15) u79 79)⟩,⟨Z789,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z4109⟩,⟨Z1069,Z2045,Z2997,Z1069⟩⟩,⟨⟨Z333,Z1355,Z2254,Z3722⟩,⟨Z601,Z1540,Z2476,Z3952⟩,⟨Z822,Z1882,Z2795,Z4140⟩,⟨(R u82 Z1120 82),(R Z2088 u33 33),(R (R Z3096 u59 59) u64 64),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1212,(R u34 Z2134 34),Z3318⟩,⟨Z405,Z1403,(R (R Z2302 u47 47) u61 61),Z3833⟩,⟨Z650,(R u95 Z1635 95),Z2630,Z4028⟩,⟨Z952,(R u98 Z1937 98),Z2898,Z952⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R Z2192 u47 47),Z3524⟩,⟨Z472,Z1441,Z2356,Z3874⟩,⟨Z706,Z1781,Z2692,Z4064⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R u82 Z1011 82)⟩⟩,⟨⟨Z262,(R u82 Z1316 82),Z2229,Z3618⟩,⟨Z558,Z1510,Z2376,Z3928⟩,⟨Z793,(R u98 Z1829 98),(R Z2751 u125 125),Z4114⟩,⟨(R u18 Z1082 18),Z2052,Z3004,(R u18 Z1082 18)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1367 u31 31) u59 59),Z2258,Z3737⟩,⟨Z608,Z1546,(R (R Z2486 u111 111) u128 128),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z828 u79 79),Z1892,(R u63 (R u55 Z2808 55) 63),Z4157⟩,⟨Z1130,Z2094,(R (R Z3119 u123 123) u128 128),Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1218,(R u98 Z2151 98),Z3333⟩,⟨(R u1 Z423 1),Z1423,(R (R Z2323 u111 111) u125 125),Z3841⟩,⟨Z654,(R u34 Z1719 34),(R Z2643 u119 119),Z4035⟩,⟨Z963,(R u98 Z1944 98),(R Z2908 u119 119),Z963⟩⟩,⟨⟨(R u1 Z212 1),Z1268,Z2198,Z3574⟩,⟨Z497,(R (R Z1470 u31 31) u61 61),Z2361,Z3881⟩,⟨Z718,Z1791,Z2700,Z4073⟩,⟨Z1038,Z2029,Z2966,Z1038⟩⟩,⟨⟨Z282,(R u82 Z1325 82),Z2235,Z3639⟩,⟨Z565,Z1529,Z2435,Z3935⟩,⟨Z797,(R u98 Z1839 98),Z2781,Z4124⟩,⟨(R u82 Z1103 82),Z2056,(R Z3013 u114 114),(R u82 Z1103 82)⟩⟩,⟨⟨Z384,(R u95 Z1372 95),Z2265,Z3759⟩,⟨Z613,(R u127 (R u95 Z1583 95) 127),Z2525,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R Z1899 u97 97),(R u63 (R u55 Z2817 55) 63),Z4164⟩,⟨(R u95 Z1160 95),Z2102,(R (R Z3198 u61 61) u64 64),(R u95 Z1160 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u95 Z1169 95),(R Z2112 u97 97),Z3223⟩,⟨Z398,(R Z1391 u123 123),Z2270,Z3765⟩,⟨Z618,(R u127 (R u95 Z1597 95) 127),Z2598,(R (R Z3976 u15 15) u79 79)⟩,⟨Z926,Z1905,(R u63 (R u55 Z2826 55) 63),Z926⟩⟩,⟨⟨Z175,Z1226,(R u98 Z2160 98),Z3434⟩,⟨(R u65 Z446 65),Z1432,(R (R Z2328 u111 111) u125 125),Z3859⟩,⟨(R Z670 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2678,Z4054⟩,⟨(R u18 Z985 18),(R u55 Z1961 55),Z2922,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1282 u81 81),(R Z2218 u111 111),Z3593⟩,⟨Z522,(R u95 Z1484 95),Z2367,Z3906⟩,⟨Z723,Z1799,Z2733,Z4104⟩,⟨Z1059,Z2042,Z2992,Z1059⟩⟩,⟨⟨Z329,(R u82 Z1334 82),Z2250,Z3716⟩,⟨Z595,Z1536,(R (R Z2460 u47 47) u64 64),Z3945⟩,⟨Z819,(R Z1875 u33 33),Z2789,Z4132⟩,⟨(R u82 Z1114 82),Z2063,(R (R Z3092 u59 59) u64 64),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1202,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨Z402,Z1399,(R (R Z2297 u47 47) u61 61),Z3813⟩,⟨Z628,(R (R Z1630 u31 31) u64 64),(R u55 Z2613 55),(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),(R u55 Z2866 55),(R Z940 u17 17)⟩⟩,⟨⟨Z187,Z1231,Z2170,Z3495⟩,⟨(R u65 Z452 65),Z1438,Z2339,Z3864⟩,⟨Z701,Z1778,Z2682,Z4060⟩,⟨(R u82 Z1007 82),Z1988,(R (R Z2938 u59 59) u61 61),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1288,(R (R Z2222 u111 111) u123 123),Z3614⟩,⟨Z546,Z1502,Z2371,Z3923⟩,⟨Z790,(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z4110⟩,⟨(R Z1070 u81 81),Z2046,Z2998,(R Z1070 u81 81)⟩⟩,⟨⟨Z336,(R (R Z1363 u31 31) u59 59),Z2255,Z3724⟩,⟨Z605,Z1541,(R (R Z2482 u111 111) u128 128),Z3955⟩,⟨Z823,Z1886,(R Z2802 u114 114),Z4153⟩,⟨(R u82 Z1121 82),(R Z2089 u33 33),Z3111,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1214,(R u34 Z2135 34),Z3325⟩,⟨Z406,Z1404,Z2307,Z3835⟩,⟨Z651,(R u95 Z1637 95),Z2636,Z4029⟩,⟨Z953,(R u98 Z1938 98),Z2901,Z953⟩⟩,⟨⟨Z194,(R Z1256 u17 17),(R (R Z2193 u47 47) u59 59),Z3525⟩,⟨Z486,Z1442,Z2357,Z3875⟩,⟨Z714,Z1782,(R Z2696 u114 114),Z4067⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),(R u82 Z1012 82)⟩⟩,⟨⟨Z275,(R u82 Z1319 82),Z2230,Z3619⟩,⟨(R Z559 u79 79),Z1516,Z2377,Z3929⟩,⟨Z794,(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z4115⟩,⟨(R u18 Z1083 18),Z2053,Z3007,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z348 u79 79),(R u95 Z1368 95),Z2259,Z3739⟩,⟨Z610,Z1547,(R Z2487 u128 128),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u18 Z890 18),Z1893,(R u63 (R u55 Z2811 55) 63),Z4158⟩,⟨(R u55 Z1142 55),Z2096,(R (R Z3120 u123 123) u128 128),(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1222,(R u98 Z2152 98),Z3337⟩,⟨(R u65 Z434 65),Z1424,(R Z2324 u111 111),Z3848⟩,⟨Z664,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2645 u119 119) u123 123),Z4038⟩,⟨(R Z964 u81 81),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128),(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),Z1271,Z2200,Z3578⟩,⟨Z498,(R (R Z1471 u31 31) u61 61),Z2362,Z3895⟩,⟨Z719,Z1792,Z2710,Z4074⟩,⟨(R Z1046 u17 17),Z2031,Z2969,(R Z1046 u17 17)⟩⟩,⟨⟨Z287,(R u82 Z1328 82),Z2240,Z3651⟩,⟨Z584,Z1532,Z2448,Z3936⟩,⟨Z814,(R u98 Z1840 98),Z2782,Z4127⟩,⟨(R u82 Z1107 82),Z2057,(R Z3015 u114 114),(R u82 Z1107 82)⟩⟩,⟨⟨Z385,(R u95 Z1373 95),Z2266,Z3760⟩,⟨Z614,(R u127 (R u95 Z1586 95) 127),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),(R u63 (R u55 Z2820 55) 63),(R u82 Z910 82)⟩,⟨Z1161,Z2103,(R (R Z3199 u61 61) u64 64),Z1161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
