import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2573367 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138550948364346) (lf 90119) (lf 90119)) (lf 3288702989) (lf 113813011087502) (lf 66527500640313)) (node (lf 927837190347636870) (lf 4094107701) (lf 118761685926086) (lf 3490073)) (node (lf 84628054252200188107210760) (lf 4094124075) (lf 139103053766861) (lf 3490135)) (node (lf 160532187676712) (lf 127007486173319) (lf 129207851638955) (lf 95667712540696))) (node (node (node (lf 11208302727) (lf 131955220676686) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417102) (lf 1080987069898670280) (lf 1024059)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 66526963769369) (lf 3162407)) (node (lf 50029859676187) (lf 68723839311925) (lf 123709890961569) (lf 3506535)) (node (lf 127004935774343) (lf 15638077641) (lf 1135039063399415980) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 133055537627226) (lf 2885804043) (lf 2885804043)) (lf 62126769446959) (lf 133605361344659) (lf 16980484317)) (node (lf 47832447000599) (lf 1515577) (lf 9150593986187708924056) (lf 3424567)) (node (lf 990895282651824268) (lf 9298023808193998979228) (lf 1612345298024710182) (lf 3342709)) (node (lf 11342766217) (lf 129207314768011) (lf 1990771) (lf 123155906297886))) (node (node (node (lf 25840603750411) (lf 136355146301546) (lf 25840603750411) (lf 25840603750411)) (lf 102816619602099) (lf 14832836821) (lf 1843393)) (node (lf 118209782161559) (lf 106115288719513) (lf 53332555817037) (lf 3342661)) (node (lf 53330676293663) (lf 1745097) (lf 13282196222757367775272) (lf 1425454)) (node (lf 102816082665643) (lf 14832771277) (lf 2007157) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 53331750412361) (lf 1693419987324829752)) (node (lf 3422724115) (lf 7852236853) (lf 1777753) (lf 3359007)) (node (lf 101715094462601) (lf 3959775259) (lf 123709890863261) (lf 3375457)) (node (lf 12081004712) (lf 1035945575462789254) (lf 1062978719843958954) (lf 113259898847256))) (node (node (node (lf 13355835527) (lf 119861129461846) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 47834460741651) (lf 876635)) (node (lf 46731190542357) (lf 1396146674501730326) (lf 123709622509769) (lf 3244331)) (node (lf 50029859659787) (lf 106115557187765) (lf 1013430876934635680) (lf 3309929)) (node (lf 127005875298439) (lf 15638012041) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 5033517067) (lf 128657893703776) (lf 5033517067) (lf 5033517067)) (lf 132503030849709) (lf 1089990970954113170) (lf 139104664395965)) (node (lf 30238650327047) (lf 35737953558553) (lf 51133398212635) (lf 3277117)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 127558852821190) (lf 3449251)) (node (lf 15637815465) (lf 1679437) (lf 64329148424243) (lf 133051511095326))) (node (node (node (lf 43432789794823) (lf 138554572243056) (lf 43432789794823) (lf 43432789794823)) (lf 133602810945683) (lf 16443416725) (lf 3195139)) (node (lf 100615985488007) (lf 136901614297241) (lf 68725987057749) (lf 3162443)) (node (lf 53330676293657) (lf 47834058006599) (lf 136904835915977) (lf 1687630)) (node (lf 129205167038635) (lf 15906480269) (lf 13724936101522781667380) (lf 136351656640566)))) (node (node (node (node (lf 1006706695) (lf 133053792796736) (lf 1006706695) (lf 1006706695)) (lf 15906250925) (lf 62128917192777) (lf 16712016089)) (node (lf 5570224147) (lf 12148170901) (lf 66526963769431) (lf 3490079)) (node (lf 7969714099905612644488) (lf 12617998506) (lf 9298167940976811344076) (lf 3514795)) (node (lf 56628540203047) (lf 7047094345) (lf 68727060930637) (lf 126454038577176))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688270) (lf 120410953392339) (lf 2072701)) (node (lf 954862087250813074) (lf 101717107859607) (lf 119311441666201) (lf 3440943)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 15705358563) (lf 3375473)) (node (lf 1035927981531652230) (lf 120410416455883) (lf 1657386792527724592) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (lf 1080969475564880044) (lf 7852466261) (lf 2072817)) (node (lf 87421443301523) (lf 35737953542169) (lf 120960977617098) (lf 3473729)) (node (lf 10738720910) (lf 12953559217) (lf 127008761233574) (lf 3187075)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 134706483716307) (lf 126455514972206))) (node (node (lf 113810124955787) (lf 133603213598867) (lf 12617969311018801217558) (lf 3326211)) (node (lf 6715326495144419672198) (lf 136902151184537) (lf 68725987057693) (lf 3457359)) (node (lf 106113677910169) (lf 12027736550504451858438) (lf 1080992019110232232) (lf 1884262)) (node (lf 129205167022219) (lf 1504246261309063182) (lf 139104664576213) (lf 117660227125306)))) (node (node (node (node (lf 2617434119) (lf 119860592590926) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486540) (lf 132505178595529) (lf 1121530463204868280)) (node (lf 10134659219) (lf 16443187381) (lf 66526963769429) (lf 3227941)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 1585320401323098192) (lf 3342691)) (node (lf 96218610196615) (lf 14564270279) (lf 132507057873101) (lf 136349643374616))) (node (node (node (lf 110512261243017) (lf 123159932829786) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622125) (lf 133604958691475) (lf 8389369917)) (node (lf 30238247673875) (lf 101167352135830) (lf 136903761928345) (lf 3277107)) (node (lf 846764701413179532) (lf 139100906021021) (lf 57731273252903) (lf 3506545)) (node (lf 7046832169) (lf 120410282221707) (lf 132507057660081) (lf 105563719991326))) (node (node (node (lf 95118293049483) (lf 136354877866086) (lf 95118293049483) (lf 95118293049483)) (lf 32439284441139) (lf 14564368595) (lf 2040033)) (node (lf 100615985504407) (lf 106115288719541) (lf 120960977617098) (lf 3178821)) (node (lf 35736342749213) (lf 869298094524989600) (lf 62129454243881) (lf 3383707)) (node (lf 58827026571307) (lf 14027432139) (lf 134156727894226) (lf 113261912113206))) (node (node (lf 113811198697607) (lf 1089973376620322962) (lf 119311441748167) (lf 3514795)) (node (lf 7896026205551489900678) (lf 9150449853405433495704) (lf 139103322218715) (lf 3342675)) (node (lf 123705863938201) (lf 127008023060679) (lf 7315742795) (lf 2031736)) (node (lf 3288703019) (lf 114363102478534) (lf 1117027414004367540) (lf 128655343566906))))) (node (node (node (node (node (lf 155659) (lf 113262583201856) (lf 155659) (lf 155659)) (lf 7315267629) (lf 1712209) (lf 1693419988130267224)) (node (lf 927837191354310794) (lf 3825639445) (lf 118761685926038) (lf 3522841)) (node (lf 84122774184073) (lf 4094124059) (lf 121510733389981) (lf 3539287)) (node (lf 1417385) (lf 127008023044231) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 133054732320846) (lf 13355786375) (lf 13355786375)) (lf 1360113478899384334) (lf 1080987069898653896) (lf 942187)) (node (lf 14161436819) (lf 1499191) (lf 123709622509781) (lf 3211559)) (node (lf 32437673615379) (lf 68723839311917) (lf 15101305041) (lf 3539303)) (node (lf 100617059360903) (lf 14027399305) (lf 1080994218401956012) (lf 105563585773596))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 62126769446957) (lf 981902380739747986) (lf 16980484285)) (node (lf 30238650327059) (lf 35737953558581) (lf 1794139) (lf 3473719)) (node (lf 1302559) (lf 1581121) (lf 128108608643271) (lf 3252619)) (node (lf 15637749927) (lf 981897982156300426) (lf 7852679267) (lf 126454441230366))) (node (node (node (lf 43432789794827) (lf 138554169589866) (lf 43432789794827) (lf 43432789794827)) (lf 100617462112403) (lf 16443449557) (lf 1135043461647171776)) (node (lf 100615985488019) (lf 136902151184567) (lf 68725987057755) (lf 3162439)) (node (lf 35736342732825) (lf 1745101) (lf 13282196226605859799080) (lf 1490998)) (node (lf 96218878664843) (lf 15906513101) (lf 66528306159701) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 126456722931776) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 62127843434569) (lf 13872496542763149099064)) (node (lf 5570207763) (lf 7852171285) (lf 53332287348821) (lf 3408159)) (node (lf 119309428007061) (lf 103916399648939) (lf 139103322218653) (lf 3440993)) (node (lf 1368103) (lf 1646665) (lf 129207784521898) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 63228026216531) (lf 876603)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 136904298930391) (lf 3309867)) (node (lf 50031738740763) (lf 106115557187757) (lf 1859683) (lf 3342697)) (node (lf 819750800968704134) (lf 8560262142083443769480) (lf 62129454063665) (lf 126454307012636))) (node (node (node (lf 9597722763) (lf 131956428636256) (lf 9597722763) (lf 9597722763)) (lf 106114751783081) (lf 6241820755) (lf 139104127525053)) (node (lf 47830836371463) (lf 66524816023607) (lf 6241869851) (lf 3350935)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 127558852821158) (lf 3473785)) (node (lf 12416524425) (lf 5436448843) (lf 7718330451) (lf 136350046027806))) (node (node (node (lf 43433863536647) (lf 136355683172466) (lf 43433863536647) (lf 43433863536647)) (lf 102816619585683) (lf 1761367) (lf 3227907)) (node (lf 118208171532423) (lf 106115288703129) (lf 53332555767837) (lf 3342667)) (node (lf 88521357631641) (lf 56630687899719) (lf 136904835915945) (lf 1753174)) (node (lf 102816082649227) (lf 8707854109071898132620) (lf 139104933028083) (lf 138550679928886)))) (node (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 123709085573325) (lf 16712016057)) (node (lf 3422773267) (lf 16443154611) (lf 53332287348761) (lf 3522847)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 8265136760400524181660) (lf 3539297)) (node (lf 10846928735012546469894) (lf 7047159881) (lf 68727060930605) (lf 128653061865496))) (node (node (node (lf 92919001325703) (lf 133055269191766) (lf 92919001325703) (lf 92919001325703)) (lf 96768768655502) (lf 133605092925651) (lf 8389566557)) (node (lf 954862087519248530) (lf 100617327796375) (lf 136903762043033) (lf 3457327)) (node (lf 85837127663781805736280076) (lf 139100906021045) (lf 16242229475) (lf 3441009)) (node (lf 3825541159) (lf 129206509478091) (lf 1657386792259289136) (lf 138548935098396))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 1080969475564880040) (lf 5973385237) (lf 2072801)) (node (lf 100615582834835) (lf 66524816023605) (lf 120960977617098) (lf 3506497)) (node (lf 87971601760398) (lf 12953559201) (lf 1908841) (lf 3219847)) (node (lf 1400875) (lf 7315529805) (lf 134706483716275) (lf 136351119769646))) (node (node (lf 113811198697611) (lf 837769598330101906) (lf 1540279456911474710) (lf 3350935)) (node (lf 7895918115861830975622) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3490127)) (node (lf 123705863954585) (lf 118211393167559) (lf 1117024664621220008) (lf 1917034)) (node (lf 837765199746654346) (lf 1504246261309030414) (lf 139104664576181) (lf 119859250413626)))) (node (node (node (node (lf 4764917767) (lf 123159127523406) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 132506252353743) (lf 1024115)) (node (lf 12013707411) (lf 12685058197) (lf 53332287332377) (lf 3260709)) (node (lf 17044376608787) (lf 35738222026797) (lf 1585320401323098144) (lf 3359079)) (node (lf 127005338443943) (lf 15638012103) (lf 132507057873069) (lf 138548666662936))) (node (node (node (lf 109962438189190) (lf 126458467762266) (lf 109962438189190) (lf 109962438189190)) (lf 62125695688749) (lf 133605361377491) (lf 16980549869)) (node (lf 30238650343447) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3309875)) (node (lf 990879889489035404) (lf 106115557138589) (lf 1612345848116297798) (lf 3539313)) (node (lf 7046897705) (lf 129207314800843) (lf 16175145169) (lf 113260301500446))) (node (node (node (lf 112710479093899) (lf 138553901154406) (lf 112710479093899) (lf 112710479093899)) (lf 63225610018867) (lf 14832804051) (lf 2040001)) (node (lf 118208171548823) (lf 101717107974297) (lf 14698561738) (lf 3195205)) (node (lf 53328528793629) (lf 696397) (lf 66527500755017) (lf 1245208)) (node (lf 58827831894059) (lf 14832738507) (lf 134156727894194) (lf 117659958689846))) (node (node (lf 113811198828687) (lf 3825639475) (lf 119311441748119) (lf 3547567)) (node (lf 7896026205551422750854) (lf 9150449853405299277976) (lf 123709890977949) (lf 3359063)) (node (lf 1008911880453079196) (lf 118210990497927) (lf 7315742763) (lf 2064508)) (node (lf 4094009387) (lf 936862535504150670) (lf 1135041812513849524) (lf 131953878499386))))) (node (node (node (node (node (lf 141838208024582) (lf 117660629778496) (lf 141838208024582) (lf 141838208024582)) (lf 7315365933) (lf 53331750412365) (lf 1693419988130267192)) (node (lf 927837191354310790) (lf 7852204085) (lf 118761685827734) (lf 3244315)) (node (lf 101715094462613) (lf 3959840811) (lf 139103053766813) (lf 3244381)) (node (lf 1482921) (lf 963883583378350214) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 10134610055) (lf 136353267253326) (lf 10134610055) (lf 10134610055)) (lf 1360112928808026126) (lf 1728595) (lf 942171)) (node (lf 945853788350218387) (lf 1396146674501828646) (lf 136903762043093) (lf 3309863)) (node (lf 50029859659795) (lf 68723839311901) (lf 15101304993) (lf 3178857)) (node (lf 127005875364007) (lf 15638143177) (lf 1135037413930401964) (lf 113260167282716))) (node (node (node (lf 2885902347) (lf 138553095848026) (lf 2885902347) (lf 2885902347)) (lf 62126769446953) (lf 1089988771796639890) (lf 16980353213)) (node (lf 47830836371475) (lf 31339772813337) (lf 6241869907) (lf 3506487)) (node (lf 17044242358287) (lf 35738222010417) (lf 128108608413863) (lf 3375481)) (node (lf 12416589993) (lf 1053955576194228362) (lf 7852679251) (lf 128653464518686))) (node (node (node (lf 43433863536651) (lf 133057014022256) (lf 43433863536651) (lf 43433863536651)) (lf 133602945179827) (lf 16443482325) (lf 3162371)) (node (lf 118208171532435) (lf 101717107875993) (lf 53332555816989) (lf 3211591)) (node (lf 53328528777241) (lf 14228750536) (lf 132506789404873) (lf 1523770)) (node (lf 129204361732267) (lf 15906611405) (lf 66528306159669) (lf 131953610063926)))) (node (node (node (node (lf 9799024774) (lf 128655746220096) (lf 9799024774) (lf 9799024774)) (lf 15906218155) (lf 62128917192783) (lf 16712114409)) (node (lf 1812127763) (lf 12416622771) (lf 66526426882133) (lf 3440927)) (node (lf 119309428072601) (lf 103366643826858) (lf 139103053717661) (lf 3473761)) (node (lf 30239724216359) (lf 5973286983) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 792729753094504590) (lf 63227757748243) (lf 745531)) (node (lf 99516339658901) (lf 101717107957927) (lf 123709622509721) (lf 3326251)) (node (lf 85232590957988797898440714) (lf 106115557187741) (lf 194621209395299) (lf 3244397)) (node (lf 1035923583082487942) (lf 1663051) (lf 1657386792527921232) (lf 128653330300956))) (node (node (node (lf 11476770955) (lf 133055940280416) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 7852433491) (lf 1139544861982818492)) (node (lf 47832447049751) (lf 31339772715033) (lf 6107586587) (lf 3375425)) (node (lf 88521357582479) (lf 1441187618644951072) (lf 1044962122311188646) (lf 3506553)) (node (lf 15637881001) (lf 6241755211) (lf 7718330419) (lf 138549069316126))) (node (node (node (lf 43433863667727) (lf 138554706460786) (lf 43433863667727) (lf 43433863667727)) (lf 133603213631667) (lf 48934106488855) (lf 3285391)) (node (lf 118209782210711) (lf 136901614280857) (lf 68725987057741) (lf 3359055)) (node (lf 106113677910173) (lf 56630687948871) (lf 128108608430249) (lf 1785946)) (node (lf 129205167055019) (lf 1695823) (lf 136905641320661) (lf 105565599039546)))) (node (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 132505178595533) (lf 16711884985)) (node (lf 5570256915) (lf 12685090997) (lf 66526426882121) (lf 3178789)) (node (lf 7969822186296669536392) (lf 12550815914) (lf 9298167940976408625308) (lf 3162467)) (node (lf 10847144912192706764806) (lf 7047028745) (lf 13429788191944845393964) (lf 131951596797976))) (node (node (node (lf 110511187370119) (lf 136353804124246) (lf 110511187370119) (lf 110511187370119)) (lf 96218677297294) (lf 118211795902611) (lf 8389566525)) (node (lf 1237015) (lf 828762948696850582) (lf 123709622493337) (lf 3506479)) (node (lf 121508719763613) (lf 103916399599773) (lf 16242262243) (lf 3457393)) (node (lf 3825606697) (lf 113813212455051) (lf 132507057856721) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 131956831289446) (lf 13624500363) (lf 13624500363)) (lf 1080969475564863656) (lf 7852499029) (lf 2072769)) (node (lf 118207768879251) (lf 66524816023593) (lf 14765744338) (lf 3522881)) (node (lf 10671538318) (lf 12953526433) (lf 66528037642343) (lf 3342715)) (node (lf 32438747504683) (lf 5436448781) (lf 134706483585203) (lf 102266795671606))) (node (node (lf 96217938911367) (lf 1089971177462849682) (lf 1540279456911376406) (lf 3449251)) (node (lf 7896026205551489900690) (lf 9150449853405433594024) (lf 123709890978005) (lf 3539279)) (node (lf 123708011454623) (lf 127007486189767) (lf 1925227) (lf 1966192)) (node (lf 1053937981860438154) (lf 1504245711217672206) (lf 134706483601589) (lf 123157785346106)))) (node (node (node (node (lf 9597689991) (lf 126457662455886) (lf 9597689991) (lf 9597689991)) (lf 26941189316623) (lf 1080978823360118984) (lf 1024107)) (node (lf 14161191059) (lf 16443220149) (lf 66526963769417) (lf 3309861)) (node (lf 17044376608779) (lf 35738222026781) (lf 1585320401323032608) (lf 3424615)) (node (lf 100616656707719) (lf 13490512009) (lf 139104127639757) (lf 86871887822876))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 35737416622121) (lf 120410953375891) (lf 16980549853)) (node (lf 47830836387863) (lf 101167352037526) (lf 9150593986187843240088) (lf 3326259)) (node (lf 990895282853224596) (lf 106115557073053) (lf 1612345848116297766) (lf 3178869)) (node (lf 11879653543) (lf 120410416439435) (lf 16175145137) (lf 117658348077086))) (node (node (node (lf 112161729912970) (lf 131957099724906) (lf 112161729912970) (lf 112161729912970)) (lf 32439284424723) (lf 16443416787) (lf 1974497)) (node (lf 100615582834823) (lf 136901614297269) (lf 1810525) (lf 3227973)) (node (lf 35736342749209) (lf 178126521466952) (lf 66528037642313) (lf 1277980)) (node (lf 58827026554891) (lf 15906480331) (lf 134156727763122) (lf 119858981978166))) (node (node (lf 783713206178758790) (lf 4094074931) (lf 119311441649815) (lf 3383707)) (node (lf 1253401) (lf 1531963) (lf 139103053766869) (lf 3424599)) (node (lf 1008911880453062808) (lf 127008023109831) (lf 130307900334251) (lf 85772107743256)) (node (lf 7315234859) (lf 114363102478478) (lf 1135043461982617780) (lf 133053390143546))))) (node (node (node (node (node (lf 1138823) (lf 119859653066816) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 62127843434573) (lf 1693419988130136120)) (node (lf 1812111379) (lf 4094074901) (lf 118211594469526) (lf 3391773)) (node (lf 119307280507029) (lf 3959840795) (lf 123709890928797) (lf 3318163)) (node (lf 1482925) (lf 1035941177416278150) (lf 129758144315562) (lf 105563317338136))) (node (node (node (lf 11208351879) (lf 138552290541646) (lf 11208351879) (lf 11208351879)) (lf 97318524510375) (lf 63227757764691) (lf 942139)) (node (lf 29139004497941) (lf 1396146674501828630) (lf 119311441764505) (lf 3162411)) (node (lf 32437673615371) (lf 95509714816837451367415836) (lf 15101206689) (lf 3211625)) (node (lf 127005338427527) (lf 14564270217) (lf 1135039063399170220) (lf 119857237147676))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 106114751783085) (lf 1089990970819895442) (lf 139104664527069)) (node (lf 47832446984211) (lf 35737953558569) (lf 6241869899) (lf 3522871)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 127008828350631) (lf 3424633)) (node (lf 11879653513) (lf 1053962173263995018) (lf 7852679219) (lf 131951999451166))) (node (node (node (lf 25840603750407) (lf 136355548954736) (lf 25840603750407) (lf 25840603750407)) (lf 133603213615283) (lf 14832803989) (lf 3187075)) (node (lf 118209782145171) (lf 136901614297257) (lf 68725718605853) (lf 3342663)) (node (lf 53330676293661) (lf 1630279) (lf 132506789404841) (lf 1572928)) (node (lf 102815948431499) (lf 14832738445) (lf 66528305913909) (lf 133053121708086)))) (node (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 62128917192781) (lf 16712114361)) (node (lf 3422740499) (lf 12685058227) (lf 53332287348809) (lf 3473695)) (node (lf 6789122479188201341064) (lf 12617998514) (lf 139103053652125) (lf 3490145)) (node (lf 56628003282983) (lf 5973352521) (lf 68727060930667) (lf 123155503644696))) (node (node (node (lf 13356032135) (lf 128657222615126) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 12470512453668838203410) (lf 13946297028757492023354)) (node (lf 117108525703317) (lf 101717107957911) (lf 136903762043081) (lf 3359023)) (node (lf 1286173) (lf 139101174472891) (lf 133606435250403) (lf 3285391)) (node (lf 1035927981128999046) (lf 12175328519691929477130) (lf 1657386792527921200) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 136354475212896) (lf 13624254603) (lf 13624254603)) (lf 1080961229026328744) (lf 6241853525) (lf 2072825)) (node (lf 47832446984199) (lf 66524279136281) (lf 121510733439179) (lf 3440961)) (node (lf 10738720918) (lf 12953559225) (lf 127558852591782) (lf 3539321)) (node (lf 15637749897) (lf 7315497035) (lf 63228563054643) (lf 117659421818926))) (node (node (node (lf 96217938911371) (lf 138555109113976) (lf 96217938911371) (lf 96217938911371)) (lf 133602945163411) (lf 1540279456911474758) (lf 3293443)) (node (lf 118209782145159) (lf 106115288604825) (lf 53332555702301) (lf 3440975)) (node (lf 123705863954589) (lf 12027664488512367419398) (lf 1117024664621465800) (lf 1835104)) (node (lf 129204361715851) (lf 1504246261309063238) (lf 136905641320629) (lf 113262180548666)))) (node (node (node (node (lf 4764852231) (lf 117661569302606) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 123709085573321) (lf 136904835801273)) (node (lf 5570453523) (lf 12416622741) (lf 66526426882073) (lf 3195173)) (node (lf 7969822190145161576584) (lf 1548349) (lf 1843297) (lf 3309923)) (node (lf 100617059377319) (lf 14027399367) (lf 139104396091627) (lf 133051108442136))) (node (node (node (lf 110512261111943) (lf 138552827412566) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 133605361361107) (lf 8389501021)) (node (lf 17044108140563) (lf 101167352135846) (lf 123709622395033) (lf 3522863)) (node (lf 121508719730837) (lf 139100906021037) (lf 1892455) (lf 3482023)) (node (lf 3288670217) (lf 129207314784459) (lf 16175177905) (lf 102265185058846))) (node (node (node (lf 909820592747806859) (lf 133056342933606) (lf 909820592747806859) (lf 909820592747806859)) (lf 1466419) (lf 7852433429) (lf 2040049)) (node (lf 87421443301511) (lf 66524816023577) (lf 14765744330) (lf 3547567)) (node (lf 1318945) (lf 12953460897) (lf 62129454243913) (lf 3416479)) (node (lf 25841543503883) (lf 7315628109) (lf 133605898215603) (lf 105565330604086))) (node (node (lf 113810124955783) (lf 1089973376486105234) (lf 1540278906820018198) (lf 3482023)) (node (lf 7896026202252887867526) (lf 9150449853405433594008) (lf 123709890977997) (lf 3293523)) (node (lf 106113677893785) (lf 113812943986823) (lf 7315742819) (lf 1982578)) (node (lf 1053944578930204810) (lf 113813078204559) (lf 1135043461982863572) (lf 126456320278586)))) (node (node (node (node (lf 10134560903) (lf 128656685744206) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417126) (lf 1080987069898670284) (lf 1024091)) (node (lf 12013723795) (lf 16443154581) (lf 53332287234073) (lf 3326245)) (node (lf 32437673631771) (lf 68723839311931) (lf 1585320401054597152) (lf 3457383)) (node (lf 127005875314855) (lf 14564335817) (lf 139104127639725) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 133605092909203) (lf 16980549821)) (node (lf 30238247673863) (lf 100617260679318) (lf 9150593986187843141784) (lf 3359031)) (node (lf 990895282853224588) (lf 139101174472861) (lf 1612345848116068390) (lf 3309941)) (node (lf 12416524455) (lf 129206509461643) (lf 1085497268139327664) (lf 119857371365406))) (node (node (node (lf 1171471) (lf 133056611369066) (lf 1171471) (lf 1171471)) (lf 11289920815357093109778) (lf 14295916693) (lf 1974465)) (node (lf 118207768879239) (lf 106115288719529) (lf 53332555817045) (lf 3293509)) (node (lf 53328528793625) (lf 1679561) (lf 13282160193960348811304) (lf 1294366)) (node (lf 10994736881380184383498) (lf 13758980237) (lf 133605831098546) (lf 123157516910646))) (node (node (lf 927828394254614662) (lf 7852171315) (lf 118211661586583) (lf 3424537)) (node (lf 84628054252200188107210772) (lf 4094124083) (lf 121510733455517) (lf 3473751)) (node (lf 368681) (lf 118211393151111) (lf 130307900137643) (lf 86871619387416)) (node (lf 4094042157) (lf 114363102445710) (lf 2039929) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d84438c2410ecd 0x21d620683ee90e7 0x38415c85d50905 0x12443ca87e51062) (w 0xb0416b82cb0912 0x219c40786050c06 0x178432a86510c9e 0x21e61cf836490ef)) (q (w 0x21ee20083ff0766 0x21f6200839707f9 0x121421f80df0019 0xecc1b283730902) (w 0x21cc2d9487f877e 0x1c7c29d88551103 0x14ec42c48838e6a 0x1c6c29d8770910b))) (q (q (w 0x21cc2d987310cfa 0x221c43b884a910f 0x194c44186770e96 0x1c6a43bc6510caa) (w 0x222636688838eb2 0x1b34445c7590d11 0xd34447c147111b 0x1f0c3fb81610256)) (q (w 0x224630085551076 0x1c74449c7490d61 0x6442a0821f112b 0x1f4e42c87e90fa6) (w 0x1f4c2aa8891108d 0x21dc3e9c77510e6 0x7bc0f883fd0806 0x35406d800d00a2)))) (q (q (q (w 0x194c328864f01c2 0xdfc1be83670caa 0x1344295858703a6 0x174424180b50c7a) (w 0xdcc1b283b30b06 0x21de244863b0be2 0x2c40a8814102f9 0x2c028804d01e2)) (q (w 0x39418787d29123 0x2d40e98891001a 0x211c2aa884e8fa7 0x22662508790912f) (w 0x1d64366489b8aaa 0x51c446834a913b 0x1ec40b0812b063a 0x226c42187cb0ffe))) (q (q (w 0x1e5244fc873112e 0x2286433884b0942 0x7c40268141113d 0x39c07680b1001a) (w 0x160c29585870fa6 0x1f4e45080b50766 0x1ffc0b0812b028d 0x1f244fc8430f96)) (q (w 0x7c400648a380a2 0xff42018886914b 0x194c45086551146 0x32443c6510c9e) (w 0x224607680e51122 0x194432787d3110d 0x161c44885830a56 0x1f4e32986550766))))) (q (q (q (q (w 0x1c7c30286770e95 0x1f7c29d82cb0e97 0x1b52443c847109e 0x229e1a686d58cf6) (w 0x1a32454c4a10eb5 0x227c455c71d0e92 0x221644388a9110a 0x226642c8899108d)) (q (w 0x1a441a686790da5 0x22142aa8778913f 0x7b400680e71132 0x228444887d303de) (w 0x120c26880b510ee 0x160c29585d10ba6 0xdfc1b283b30b0e 0x17841b3837d06e6))) (q (q (w 0x195432986510c9e 0x17c431f863d0c76 0x1d1a3e9c4890be6 0x221636788778e92) (w 0x22a43bc48918c0a 0x17442c1887f0ede 0x193c24487d30902 0x1f4e2f8863b0ca6)) (q (w 0x1204456c39f0981 0x193c2c183f90ba2 0x22be2f8863b0ca6 0x32458c52f0a91) (w 0x121401288b3887e 0xe841d283ff0902 0x22de329876e916b 0x341d980510b0d)))) (q (q (q (w 0x21ec06a80df06ca 0x22e624084870962 0x21fc45dc4b106c9 0x22e42e885830766) (w 0x1aba43fc5f10c76 0x8843a288b98eb2 0x1e443c085550c06 0x182c2aa87d08f03)) (q (w 0x19d435787470442 0xd3436686cf0cfa 0x1de43c0816905ae 0x222c3a2478190e6) (w 0x22f6303814b0fa3 0x1e5416580bb02c2 0x1e0443387e50f8e 0x1e403b8027057e))) (q (q (w 0x178443d847b00be 0x22fe3a4870a8f03 0x230e28f88c18e8e 0x1f1c16581610c0e) (w 0x147a462c8670fca 0x1c2c3af88c782c2 0x155416b860a9193 0x180a305c7c30efe)) (q (w 0x4ac3fb48cb8aaa 0x51c18788cb1076 0x231c384867d0d12 0x19d43a3860b02c2) (w 0x100c46287791192 0x7c07780eb0756 0x343c08485016a 0x193c2f0843f0baa)))))) (q (q (q (q (q (w 0x1f4c31f86550ca2 0x22d42a483bb116e 0xefc2f883b306ca 0x16140e9887f115e) (w 0x94006460b8c76 0x21ec45ac09f0f03 0x182c24084870bbe 0x21fc45783bf0be2)) (q (w 0x231644587088c17 0x18b43ff48c98296 0x233e46588cd9086 0x219c3f282cb0c0d) (w 0x1a2433e8745119e 0x1eda344c1610296 0x1a24467c7bf0c5a 0x23463ac87448d13))) (q (q (w 0x1f0c0b482d71179 0x39c34488590f22 0x17c012800d01ca 0x121c186887b016a) (w 0x17442e985810902 0xefc1dd860b0a5e 0x178443f88af116e 0x17c431f86510c9e)) (q (w 0x1d64384460b8fa6 0x21ee44187448d13 0x21fe2aa88cb0a76 0x22be41f862d0ff5) (w 0x1fda45ec87f1199 0x22f4469c83b0c5a 0xd9c328864f115e 0x160c29585e106fa)))) (q (q (q (w 0xecc31e84d10c76 0xd3245ec37306ca 0x1c7a46ac607110a 0xc3c45e48d78cee) (w 0x160c2e885d30c7e 0x182c1b983650766 0x182e2f8863b0fa6 0x9c43e9c62d0fe1)) (q (w 0x6440f687ce917b 0x1f4a46cc7db04e6 0x9bc00648db84da 0xffc0f280270356) (w 0x15240e183a10312 0x1f4a46ec3750aa2 0x227435748df861e 0x18fc2ea88de913b))) (q (q (w 0x182c2c183bb1052 0x234435f48df8c76 0xb2c152860511a3 0x236c12b87db11b2) (w 0x23744168555117a 0x20a41b288df0bbe 0x16141df83bb0766 0x17cc2f885e10b06)) (q (w 0x182c418864f106a 0x1fc245ec6510c76 0x1a340f881470256 0x5841df86750b0e) (w 0x14f43de800d0e3a 0x62c05a80d901ba 0xb043c582b70572 0x155446586050942))))) (q (q (q (q (w 0x1004028878091b3 0xc343e948db8b02 0xd9c0c582bf11b6 0x19f438d853b0a7a) (w 0x155429588d90e8a 0x23661dd84d08fa7 0x1f3c3f881ed0619 0x1c6c29e81910c5a)) (q (w 0xb2c30287450cfa 0x18143e881468e37 0x5a416b87f10256 0x38c3c5830f0f7a) (w 0x14f23e7c0b501a6 0xae40c582c10e96 0x1f6c3e987cf057e 0x155446c88290e36))) (q (q (w 0x14bc2e885d3105a 0x20ac41888bd0a56 0x193c2f0860b106a 0x18fc31e86530ca2) (w 0xe842b9460b8c76 0x1d2e0e185728e37 0x182c3b947cf8742 0x1f4601283fe8c17)) (q (w 0x21e23e9c0530019 0x1cc245ec3ff07b2 0x9bc15c48db8eb2 0xd92470c0d311bf) (w 0x21f41c443b5876a 0x14429788e38802 0x1c1df85870b06 0x1dc443f877491cb)))) (q (q (q (w 0x225c443487f8922 0x21fc3bc48879096 0x14ac2e982bf110e 0xb41b283b30b06) (w 0xd9c1c08377005e 0x194c328864f0bc2 0x11ac472800d0be2 0x19ec349487f8c76)) (q (w 0x1cb2443c1490d27 0x165434c872d8e86 0x165439686dc91cf 0x7b411a459586ba) (w 0x23a60c8821e8e5b 0xae2475c64f0ef1 0x17442c148ed84da 0x18ec1dd88ef89a2))) (q (q (w 0x22e439848f18c7a 0x8840e9831091e7 0x16cc20183ff00be 0xc3247ac8730ec2) (w 0x23d40f685850ba6 0x18ec32a862d0eca 0x1db432887750c7e 0x19d4357873311e2)) (q (w 0x180c3a287470cfa 0x1dd43b884910aaa 0x19442f088eb0ede 0x1dcc305887f0ca6) (w 0x70c46e85728cfb 0x15242a885850bbe 0x21fc221867d0a5e 0x17cc2f886510c9e))))))) (q (q (q (q (q (q (w 0x11ac3b988e511e2 0xd32305c63b0c16 0x55c0a8467d8482 0x1acc39b868e8d5f) (w 0x1d1e138830e8e67 0x18b43b6487f8c7e 0x23c443f88dd8eca 0x8d40de81ae90ff)) (q (w 0x18b441c48e58462 0x23c605a82b891d7 0x1d9c3b9887f0c15 0x37c242460b8caa) (w 0x18a431587f290ff 0x22f645e840091eb 0xada47bc3bd09ad 0x23e60cf854f039a))) (q (q (w 0x1dba440c5551101 0x18042d948fb82c2 0x1c24398834d0a3e 0x69c2a748fd8d9a) (w 0x2406138800c91ff 0xa92481c0ed02a9 0x118c2ec49058596 0x17f2483c4330906)) (q (w 0xe7c24249098532 0x14c2c3490b872e 0x1ccc0a4490d8462 0x24461468272921f) (w 0x201c40484f91029 0x24562cb85869227 0x152a48bc33f027d 0x22340a54919834a)))) (q (q (q (w 0xbac0c4491b8696 0x247e19c830e923b 0x542490c0db029d 0x1bc006492380f6) (w 0x249e388870e924b 0x24ae28e89298da6 0x1bca378c7370de1 0x1cde35a86f38e22)) (q (w 0x1472496c6750d81 0x187c400492f918a 0xce442849318fe6 0x24ac1a549338fea) (w 0x24de20b8364926b 0x24da49cc37d07f1 0xbbc48e493789ee 0x14041d884d6923b))) (q (q (w 0x22ee25388ba9277 0x3249ec43b0901 0x19dc359493f8882 0x250636882230d67) (w 0xd924a1c0710019 0x1d6435f49458826 0x25264428606928f 0xaa44a5c9470d99)) (q (w 0x253e33c86c4929b 0x1bf24a8c6910552 0x255634689538e92 0x1d6437d495788ea) (w 0x1a324acc7450df7 0x19ec39d495b925a 0x253c155495d8b66 0x19ec35b495f8d22))))) (q (q (q (q (w 0x25860d282be8cf7 0x1fa24b1c50106c9 0x25963ef87db0922 0x1a424b3c6fb0e11) (w 0xb2c42746798cf2 0x622348c7df1012 0x5424b4c3290496 0x91c0c4496b80e2)) (q (w 0x97c33686b892db 0x1b641ae466d8d36 0x25be17781888d73 0x19ce0c086730d3d) (w 0xa0e1ae82830dc2 0x53a34fc06f02a1 0x92c4b6497181a2 0x88c45c870892db))) (q (q (w 0x25d6494834a92e7 0x120a4bbc1eb0019 0x7b41174979887a 0x25f6037815492f7) (w 0x5524bfc1ed0b0d 0x239c0c0498180f6 0x260e1de800c91cf 0x16124c2c5eb0bb5)) (q (w 0x25041a549878a5e 0x1d663ac86ec9313 0x26361f9898b8e12 0x14fa4c7c52f0bbd) (w 0x1bc434749918e3a 0x19d633a89909327 0x26460cd85670a9d 0x2ca360c8930d81)))) (q (q (q (w 0xa6e14d8467026e 0xffc1fc805300f9 0x26564ab814a9127 0x23d43fc862d1079) (w 0x26663a486ee932f 0x8d24cdc3bd09a1 0x9b43db499d834a 0x1f3430d86210f92)) (q (w 0x1fdc18e87aa933f 0x1eb419288629343 0x26962aa853e9347 0x2ca4d3c89f0295) (w 0x140c09d49a98522 0x88c399814a9357 0x1f0c08f87aa935b 0x9ac15c49af8fee))) (q (q (w 0x19dc39a49b181a6 0x214427388389367 0x8542c344e78f52 0xf8c2d349b58412) (w 0xd841b18422936f 0x26ee10382549373 0xbda4dec38107fd 0xf1a17bc2f9030a)) (q (w 0xbe61ff840107b2 0x36c4dfc16b029d 0x60c0c382f49383 0x136c1ed83c49387) (w 0x9ac18749c589aa 0x272603b800c938f 0x272e3ee81911075 0x250a4e6c37f0801)))))) (q (q (q (q (q (w 0x394006494380ee 0xffa4e8c0eb139f 0xa5418749d38806 0x81c0c449d5851a) (w 0x7840e2818893af 0x7d24ecc233046a 0x276e18783150412 0x1a544eec7510cc9)) (q (w 0x7744efc181000a 0x154c30241dd83b2 0x278e2f1860693c3 0x324f2c4a10c0d) (w 0x27a603c89e780e6 0x20324f5c3a70075 0xd2a4f6c8610596 0x124f7c221113a))) (q (q (w 0x32332c6670cca 0xffa333c0e901c6 0x234430449f1805a 0x81c0fb49f38552) (w 0x14520fbc2350466 0xc5c1a449f588b6 0x27e6198818893ef 0x27ee16482cb0f31)) (q (w 0xd924fec28f04e9 0xb3c30349ff8832 0x279616789e49403 0x54a501c1910a81) (w 0x19dc3614a0580ee 0xb3c0b8878e940f 0x282642782a30d22 0x162a505c3bb0801)))) (q (q (q (w 0x1822506c05100a6 0x165c2c24a0f8aaa 0x1bb646d86ec9423 0x19dc36848db8b66) (w 0xb2c3dc46778e6a 0x284e03a800c8e6b 0x13444b1c4fd12c5 0x285e21e84da942b)) (q (w 0xa9a50cc0a1029d 0x28761a48a1b9296 0x287e104820f0461 0x1c7a510c1bd0461) (w 0xa3c139471f940e 0x288e22e8444940f 0x168a512c41907fd 0x34400645b98b72))) (q (q (w 0x882514c0d7144f 0x1ec3b048f391e6 0x1ba63a886e89457 0x24da516c0c10f1d) (w 0x27dc187493789ea 0x28be120877493ef 0x176a518c8730ee9 0xb3c4094a338bfa)) (q (w 0x1dc0158154946b 0x28e61cc8386946f 0x121251dc4870906 0x136a51ec4a906e6) (w 0x163c2d84a3f8876 0x148629084829483 0xae2521c7490e39 0xdf42004a4584ee))))) (q (q (q (q (w 0x29261b98364948f 0x121a525c4f706c9 0xd92526c02b005e 0xdcc1fc4a4f88c2) (w 0x148629084d494a3 0xd92529c18704a9 0x1f5a52ac4a30952 0x295e16082cf057a)) (q (w 0x292a52cc37f090d 0x125c3034a5b89ea 0x94c0c1825094bb 0x94e12b831484a3) (w 0x1cc252fc52502a1 0x1c7c1544a61928e 0x7bc11a4a638a7e 0x105e20b894494cb))) (q (q (w 0x1ada479c8f30b61 0x6fc0d646b792ba 0xafc4aec2b9128b 0x144ee86d894cf) (w 0xa742fe46d986ba 0x4e2534c64913bb 0x176a535c059067a 0x9b415f4a6d8a56)) (q (w 0x29c6136831494df 0x1e42539c32b0621 0xe641c24a758322 0x25d64ba851a94ef) (w 0x62253cc7110e71 0x10ec2414a7b837e 0x29fe1db84d694fb 0x22ec43f4a818a02)))) (q (q (q (w 0x2a0e23285d890ff 0x32542c43709aa 0x5cc4b84a87804e 0x2a2e1dd83f89513) (w 0x120a546c4930a35 0xd32547c4870732 0x19b40c04a919296 0x2a4e13f85c70cdb)) (q (w 0x2a560a3895508e5 0x2a5e07380ef0019 0x2a6626d83db09a9 0x177a54dc0bd028d) (w 0x98c15c4a9d84da 0xe841cb854e84c7 0xa9c4ad814a953f 0x2a8e19283489543))) (q (q (w 0x17e614985d50bf1 0x16924a4c9490691 0x262c28c4aa587ca 0x147a553c40d07e2) (w 0x2aae23a8aa992ce 0x12d625b84b506c9 0x12de149829d0619 0x524556c8c50a3d)) (q (w 0x12844618608955f 0x124c4ab48c38aaa 0xf0a558ca9b017a 0x121a559c3650862) (w 0x182c2ee4ab586fa 0x28865108234956f 0x2ae633086530681 0x2aee1ff80271125)))))))) (q (q (q (q (q (q (q (w 0xecc55ec59d0b05 0x1c3e53c870e957f 0xfba53cc26d0bb5 0x1c02560c51f1316) (w 0x2b0e153894f929e 0x146a562c95b054d 0x52a37ec6fd117e 0x51a45fc47312aa)) (q (w 0x10342d64ac7955a 0x3344ab81469593 0x2b2e0f88a7092af 0x2b360cf85670a95) (w 0x7ca567c4090a3d 0xb9415e4ad1841a 0x1b841ae4ad3833a 0x1a2634486be8dc3))) (q (q (w 0x1afe2d3820d0b15 0x2402380c7110e01 0x2c0f94ad583e2 0x5cc07b4ad784e6) (w 0x2b6e1df800c95b3 0x2a8e38986d51545 0x542363c6d70d8d 0xb42414add80a6)) (q (w 0xa41fc4adf8902 0x942004ae187fa 0x16b2571ca5906fe 0x2b9620688750dda) (w 0x1202573c1870b4d 0xe22574cadf070e 0x16c2575c3f915c2 0xac0d64aed881a)))) (q (q (q (w 0x2bc615b82b915df 0xadc15c818515dd 0x51a577c9090bfa 0xb9c0c44af3819a) (w 0x1b7c383873e95eb 0x14ea57bc35d0bd2 0x71415e453b8aaa 0x1c2c4a9847295f3)) (q (w 0x2bf616f82b695f7 0x152a57fc0a10571 0x9942ed4b01833e 0x1b741ae4b038bde) (w 0x152c01783848dbb 0x1542583c549160b 0x1d2c2a84b098702 0x9c1ff474b8a92))) (q (q (w 0x15c60e185709617 0xd72586c043075d 0xedc26846df8dbe 0x177c14985fc961f) (w 0x80c2ca4b118bb2 0x2c4e46086028407 0x147458ac4c707e1 0x26364c6851e962f)) (q (w 0x107258cc0cd054d 0x2a8c28d441d86c6 0x160c02a83c29547 0x22141a44b1b8b0a) (w 0x266438e4b1d8c12 0x266627a88d88e3b 0x21d258fc32d061d 0x8240f9487586da))))) (q (q (q (q (w 0x27c0064b218616 0x2c961be84809647 0x26a2593c2c90699 0xd0c51849a98136) (w 0x29a62328a689463 0x2b4a532c06f14c9 0xb5c52b4ad381ba 0x19be337800494af)) (q (w 0x12338c6710009 0x19ac00246698cd2 0x19ae34a8180800b 0x60234ac6970301) (w 0x1a6c0c046978d32 0x60634e81808d33 0x18ba1aec6db06b9 0x1d5c343462f8eaa))) (q (q (w 0x19fe3a4867e8d0f 0x1a0a340c7110d01 0x1d4438a46838dae 0x1a763a886e28d37) (w 0x1a9a350c7510d41 0x1d4c33446a78ea2 0x1a563a986948cd3 0x121aec75306b9)) (q (w 0x1d0c34b40058e86 0x1b5e3a186dc8d2f 0x1bda34cc72f0d31 0x1c1c33746db8e0e) (w 0x1b7638386de8cdf 0x1af2356c6cb0d59 0x1b2c33846bd8d96 0x17e622e85f88ce3)))) (q (q (q (w 0x2ac22dcc3e30b71 0x17bc0c446cb82be 0x1b8e15789108dbf 0x622010c0210359) (w 0xc741a446f7841e 0x1c4601280f68e0f 0x1c5600480a114cd 0xd2a397c00b13b5)) (q (w 0x19bc35d47438daa 0x1d461d88aea8e93 0x2a0a3a9c6c7054d 0x11742ef475588b6) (w 0x14c1e347578bb6 0x19ca541c3ff07f2 0x26cc2d843238646 0x2ca605184429563))) (q (q (w 0x1c62595c1cd0ae5 0x1440fa4b2d8ce2 0xd344428608965f 0x29b612b8a6c910b) (w 0x2cc613780e30571 0x121a599c42509a9 0x125436c4b358706 0x2ce636a8348966f)) (q (w 0x121259dc20d0b4d 0x3042394b3d816a 0x2d0636e8728967f 0x2d0e34a87270abd) (w 0x325a2c3bb09ad 0xcec0c44b4781ba 0x10941d684d09693 0xd3433b85b29697)))))) (q (q (q (q (q (w 0x1c560518714969b 0x25d25a7c029090d 0x5c1b84b5182ce 0x2d560dd855e96a7) (w 0x120a5abc6710dcd 0x143c1b24b5981b6 0x5a41a4450d8a1a 0x1204050844696b7)) (q (w 0x15942a44b5d890a 0xb940c44b5f86f2 0x2d8e1bc854896c3 0x1c5a5afc52f16bd) (w 0x2d4c1f74b658db6 0x14bc5884b5387e2 0x2da6297858296cf 0xa1630482850bd1))) (q (q (w 0x2dae2f884330bb1 0x1212142c2850c05 0x17cc2ed4b6d81c2 0x10c009867096df) (w 0x1be4009c3f307de 0x11bc23a8091085e 0x1be61ee83c48123 0x180e3018b550c0d)) (q (w 0x13ca5aac0a10019 0x160a279c6d70e0a 0xfba36bc599076e 0x2cd2382c3f3161a) (w 0xf5c1014b0d81de 0x80e2aa85ad0b66 0x146a395c6730e55 0x2dc61a48b359252)))) (q (q (q (w 0x6225b9c3c109ad 0x26a408a4b758526 0x15441cd854a96ef 0xc5419b81f496f3) (w 0x2df6197831096f7 0x2d4257dcafb0a35 0xf6c58d4b51863a 0x12125bfc52f16d2)) (q (w 0x27f41884b818706 0x51a5c2c3151707 0x171c1534b87925e 0x2e2e0f883109713) (w 0x37c5c6c0d50019 0x2e461b6846e971f 0x1cba5c9c42508dd 0x7a42d3472f8146))) (q (q (w 0xc425cac58b0b06 0x2e661958b9783d2 0x2e6e1b0837916b9 0xada5cec29514f5) (w 0x2640594b9f84da 0x6225d0c1170232 0x1d025d1c333066e 0x945aa4ba58ce6)) (q (w 0x140c27f8364974f 0x162c1f28b3a89ff 0x13fc0be4b3b8b06 0x2eae37486b89753) (w 0xbc0d54bad8e0a 0x9da5d7c54b0a92 0x2ec615f82bd051a 0xd925d9c5990b05))))) (q (q (q (q (w 0x2d8a5dac4af094a 0x3bc5c04b638ad2 0x13a42458518976f 0x11841f088789773) (w 0x2eee09b811890f3 0xd2a179c2f30311 0xedc55e431f863e 0x57c05e8aaa957b)) (q (w 0x2efe33886ea977b 0xafa5e0c9c70019 0x9ac0064bc384d6 0x2f1e1308188978b) (w 0x11042ef4bc9833e 0x2f3618b8b389797 0xd925a4c33d1691 0x9b41874bcf87c2))) (q (q (w 0x2f4e5df83ae97a3 0x176a5eac9b50621 0x2bc2594c5d91652 0x1a6c3354bd784da) (w 0x2f6659d84d68d37 0x15225edc0a30019 0x116446c4bdd86fa 0x2f861d9836497bf)) (q (w 0x1f461bf87d10909 0x2f8e232845d11b1 0x186259fc493167d 0xeec5ec4be58582) (w 0x2fa614e830e97cf 0xff25f5c4ff09ad 0xefc2c58bed80a2 0x2f7e2308bde97df)))) (q (q (q (w 0x2eca2fcc5f90c99 0x285c0064bb38766 0x2306460851a97e3 0x19ca5f9c3610a25) (w 0xa9a5fac243048a 0x3340a545c98b92 0x11cc266814697ef 0x2fe61ed8a4e899b)) (q (w 0x120a5fdc3bf07f9 0x17625fec43f01ce 0x30062198bff8bda 0xfe2601c44109b5) (w 0x10544ff4c058766 0x27fe20c8a50882b 0x301e1af83630975 0x147a604c2710629))) (q (q (w 0x30362d68c0b8e1e 0x153a607c44109a9 0x2c92608c1a90702 0x304e1be84850142) (w 0x30562a483a50e95 0xd92589cb130a3d 0x1c3c2d94c1787c6 0x306e1bb83fe9833)) (q (w 0x4ec09e821300b9 0x10ae2158472983b 0x53a60fc901061d 0xdcc2404c2181c6) (w 0x2a82612c43b1847 0x1b1c1544c278176 0x30ae19481889853 0x14f2616c0d902a5))))))) (q (q (q (q (q (q (w 0xf7c02e4c2f8a56 0x30c6297874a80bb 0x18ee31d8ae70bf9 0x14c2573c02b16a9) (w 0x30ce0f68233034e 0x121261ac0eb02a9 0x15dc2964c3786fe 0x18a43f145778b86)) (q (w 0x30e60f583108b87 0x8041ea84530505 0x4c60998131036a 0x300a099c4ad0909) (w 0x13c455142018776 0x193c32989648507 0x114e16b87e887ab 0xc7a551c1ed0629))) (q (q (w 0x162a18fc4e31256 0x116445e4c3b8a5e 0x30f652c837f090a 0x1f5261fc1f10629) (w 0xb5c5b84c418c42 0x22741104c438942 0x27e619a89f8988b 0x311e09181270ce1)) (q (w 0x312616983210691 0x312e11c823d0cd5 0x8d2524ca490909 0x141c1b24c4d8b02) (w 0x8f40c045078a12 0xa3c18a45098472 0x2ad2628c311189f 0x11642ec4c53887e)))) (q (q (q (w 0x7b4188446388c6 0x315e297846298ab 0x100262cc2490461 0x259c4634c5b80e6) (w 0x31760178234918f 0x2652525c4611495 0x66c2a54995817a 0x31860b7815098bf)) (q (w 0xc32631c4dd0a35 0x2e942f44c6584ce 0x16141ee83c2974b 0x14f2634c58b18cf) (w 0x262c1f848899112 0x12f41b084be98d7 0x9042aa8884897b 0x182443d853e897f))) (q (q (w 0x22160e181ae90f7 0x1afe5b4852f0d7d 0x17be13385ef0bb5 0x30aa636c19b045d) (w 0x4840a44c2b8656 0x24ec1ba83648243 0x97c31085e898df 0x1aee13f86bb0e7e)) (q (w 0x101c1f783cf0b59 0x220c39887210de6 0x1cfe4b184d4879f 0xef41fc887909a5) (w 0x31ce20c83f898e3 0x31d62408ae70909 0x15442a9818b13e5 0x1c7c2a04c778a92))))) (q (q (q (q (w 0x1ade35b82228e3f 0x31e61b2846109a9 0xd0263dc0e502a9 0x31fe1078c7d851e) (w 0x2f3a4a6c94d0699 0x2f3e26d84d708b6 0x177c2ec829304e5 0x320e10681889903)) (q (w 0x53a642c10d02f9 0x10ec2ef4c8781ca 0x176414985de9913 0x7ec4ef42938876) (w 0xa4c13985de9917 0x7ac5c24c8d8876 0x31e654c8c78991f 0x2532648c1a50579))) (q (q (w 0x70c0d5494d8592 0x14b2649c5490aa2 0x11642424b2d965a 0x9d264ac37f14b2) (w 0x325e18883150652 0x160a64cc3e50b4d 0x1542568c58b15a2 0xe5c5e74c9b86fa)) (q (w 0xd9264ec40107fa 0xdf46494c9f86f2 0x328e1dd858a9943 0x6b40c281bf1489) (w 0x16342c34a459762 0x329e353866a994b 0x2c9a654c67b043d 0x227410f4b278482)))) (q (q (q (w 0xe941cd8484913b 0x1b344a382a49957 0x120c0148a38854b 0x8542d34a39890e) (w 0x9c0148550995b 0x120c1bc8c78995f 0xde42424c79890e 0x32ce12089ee9963)) (q (w 0x1212655ccab0add 0x11842414cb58912 0x141426b4435886a 0x32e60168550996f) (w 0x135a5bdcb7b061d 0x32ee26d844508b6 0x2c07b4cbd877a 0x199c0aa4cbf800e))) (q (q (w 0xadc0748b229983 0x116c2224cc3857a 0x331e0c88846998b 0x2892664c0a10bb9) (w 0x10dc39f4a2586ee 0x62c10f4ccb86ca 0x333e03b89bc999b 0x2522668c3990711)) (q (w 0xf742c54cd38bc2 0x1b43af43dd8b0a 0x205266bc76919ab 0x206266cc8070c3e) (w 0x33764138cdb8c3e 0x20fa606c40d1819 0x20e266fc8690c3e 0x1f7a670c8510c3e)))))) (q (q (q (q (q (w 0x31ac28f4cc7998e 0xdb44ca4c6b881a 0x3396066847299c7 0x904673c1911299) (w 0x20ec30f885a99d3 0xedc27b84d699d7 0x33be30f87ea99db 0x47c3d24cf18fba)) (q (w 0x2142679c7ef0f76 0x146a67ac7f50c42 0x2ec4d34cf789e2 0x33ee2cd858499f3) (w 0x2a8267ec8fb0ecd 0x187c3df4cff819a 0x10341f84d018f9a 0x341612088029a07))) (q (q (w 0xf742c28cad0621 0xe7c1d08618995b 0x19d633a86ee9a0f 0x1ee2684c36d10ea) (w 0x54a685c80300da 0x284a686c0d700ea 0x24940a84d0f80de 0x34460f08188924b)) (q (w 0x624689c1e10621 0x68c06e82be9a2b 0x176c3ab89089a2f 0x346e06881549a33) (w 0x8bc11981e31425 0x4340a94d1d8492 0x2304303410d96b2 0x347e05184da96b3)))) (q (q (q (w 0xea690cb790709 0x14bc2a84d23873a 0x202c1b688049a4b 0x34a6297854a9a4f) (w 0x8ba695c2950619 0x624696c1c5037e 0x34c6441853c9a5f 0x110a699c3370621)) (q (w 0xd40884d3588b6 0x8d40f281f6806b 0x34e62cf85849a6f 0x287c1884d3b83ca) (w 0x34fe0c48d3d83c2 0x1eca695c28d1a55 0x4326a0c4e309ca 0xb6c0c4410d81b2))) (q (q (w 0x1d826a2c2e51a87 0xb640c44d4783c2 0x210c250878c9a93 0x353621f8a3a9a97) (w 0x3ac6a7c07502a9 0x354e0d182be9aa3 0xc3a6aac9d50311 0x35226abc9d504ea)) (q (w 0x13c44224d4985be 0xc426a0cd410f4e 0x2c426acc15100a2 0x22d41874d5b88c6) (w 0x7144eb48b582a2 0x35761b687d893af 0x1f82215c6fd0855 0x356445a4d5f86da))))) (q (q (q (q (w 0x35660298a3e916b 0x162a634c1ed18d1 0x28644e24d6183da 0x35042734a198016) (w 0x120c56f80f089cf 0x35960d382329ac7 0x359e012802b0465 0x9346b4c2490311)) (q (w 0x344e10a8d129ad7 0x160a6b6c1e519f5 0x10826b7c58500aa 0x147220fc41f06be) (w 0x15542d74421881a 0xc426b9c2411ae3 0xe942b94d758672 0x1efa30bc617039a))) (q (q (w 0xe644584d7789c6 0x15ac2a54d79874a 0x35f62b98bae9af7 0x110a6bfc18303ca) (w 0x326c0c3850012 0x1cdc1114d838782 0x361e30982bc9b0b 0x36262cc856506c9)) (q (w 0x1e0a6c5c3bb07f9 0x1e3a6c6c7e9092e 0x213a6c7c491092e 0x363e6c787990926) (w 0x20ae41584a10f15 0x10726c8c4a10efd 0x20ac41a441d86c2 0x124c40b482b9b1e)))) (q (q (q (w 0x39c00648358f12 0x12041cd8ae89b27 0x365e028822e9b2b 0x24326ccc1970311) (w 0x365c119490d83de 0x106e20d8cd69b2f 0x366e0e481c30465 0x36761af83c710f9)) (q (w 0xc3c18881eb1645 0x137426a84e69b3f 0x146431b85b09b43 0x368e3ac87090e62) (w 0x1baa6d2c6370a31 0x1241d781df0d5a 0x19ec110861f0c42 0x16442c98da50e26))) (q (q (w 0x2eac1d745918b62 0x2ee428c804909da 0x19ec49382210c3e 0xda42c8873b0e72) (w 0x10346d183f107e6 0x164647d875e8093 0x164e3f2840d0fb1 0x4621efc3df027d)) (q (w 0x1b43ec4739815a 0x2eae206851e91f7 0x24d618e81671269 0x16e2254c4a91495) (w 0x13c02e45b98422 0x16462c8876680bb 0x354a35dc5c70d75 0x124c5de4a4b81de))))))))) (q (q (q (q (q (q (q (q (w 0x1d461af87509773 0x20e04180070109 0x21607a800901f1 0x310a07ac00b191d) (w 0x8342d140f982d2 0xcbc19485fc8b47 0x21440ad87b2977b 0x28ce3ab8a329887)) (q (w 0x13525a7c025169d 0x14bc5824c8f89ba 0xeec64e4b059162 0x368e1b6853e9aa7) (w 0x3696413836d10b5 0x2bd26d3c28f0571 0x9bc15f4af585ba 0x8c43b04da981c6))) (q (q (w 0x152c5bc85729b57 0x216c2aa886e9b5b 0x36c668781529b5f 0x14ca6d9c4e50ed9) (w 0x3640a74db58bae 0x160c02a81f29b6f 0x1cac2b04db98b0a 0x289603b8a248e57)) (q (w 0x330e66181a30019 0x169a6ddc07913e1 0x15426dec58507ba 0xefc4714d219a42) (w 0x175c26d4dbf800e 0x23043044dc18a6a 0x370e0f2822e9183 0xc3a6e2cd970019)))) (q (q (q (w 0x38415c4dc78652 0x372e1368d189b93 0x3736519819f0a61 0x17ea6e7c26d173e) (w 0x1a64364445d88ba 0x1b266c687da8d33 0xc3a6c6c5550c09 0x10ec2ec4d1f9a3e)) (q (w 0x374e21d8ade9ba3 0x47608e811b0ce1 0x136a6eac9b30b65 0xcd45e34dd78782) (w 0xc326ecc3150622 0xac15c4ddb84da 0xae26eec26d173e 0x377e015819d178e))) (q (q (w 0x293a6f0cbf50dc1 0x378e24184870732 0xaf26c9ca4b1b25 0x17ea6f2c027004a) (w 0x36626f3c26d04c2 0x28343964de9866e 0x36f410885849bd7 0x37be07382b89bdb)) (q (w 0x323a6f8c1a5056d 0x2f2415e4c8f884a 0x67c6904bc98572 0x37d62aa853c9be7) (w 0x31b26fbc0ef0579 0xdb43dd4df98496 0x2461b680909bf7 0x27ca6fec1ed1bf1))))) (q (q (q (q (w 0x27ce16784970182 0xc3a697cd2b1a5d 0x2fa453c4dff8666 0x380602a8a3e97d3) (w 0x1772609cc130019 0x6443ec4e038e5e 0x22541114e05903a 0x225644a853c9c0f)) (q (w 0x1d8c704c1910ee1 0x18ac31187fc9c17 0x76c3b94e0d8ee6 0x158e5a0856283b7) (w 0x215a5a0c62b0ec9 0x2ec3c54e0f8c4e 0x644531478b819a 0x5960b2875a94c7))) (q (q (w 0x1e2c3c180bd0fb5 0x1f6e05d87908f17 0x26b2708c15f0edd 0x1cdc1f84e138322) (w 0x64442c47378442 0x378c26a4e158fd2 0x24f270bc43b1532 0x365270cc39b074a)) (q (w 0x150c04f800d077a 0x1d546e9893d0bba 0x38641b28bf908ca 0x135454c8e17147e) (w 0x1b446445438876 0x1b41fa4d958842 0xaa270dc36d1c33 0x19042684e1d819a)))) (q (q (q (w 0x10ec70083c10b0e 0x161c32084d69c3f 0x388e1e080511c43 0x7c42c58db50629) (w 0x22241a34db589b6 0x14f42f08a6c9113 0x24b45218605120a 0x99c5b74a6d90ee)) (q (w 0x34e60f48d389c4b 0x110418a85811539 0x183c53c4e279806 0x7a46ed4e299b96) (w 0x2d3c526872c9c57 0x940a74e2d8876 0x9041a54e2f82a2 0x16142db8dec9c63))) (q (q (w 0x5541aa8de48b6f 0xaf2719c0e91c5e 0x9741554e359bbe 0x9bc66482b884bb) (w 0x33265918cc89c6f 0x206a1f4c3e90b4d 0x1b44d64e3980da 0x1af635e87409c77)) (q (w 0x38f65178873101d 0x38fe19581e71bb5 0x1772176c2ed05e5 0x286c59342f384da) (w 0x27c2414e418592 0x39161b683f29c87 0x1b72723c1990465 0xb5c5ad4e4989d2)))))) (q (q (q (q (q (w 0xc8619083229c97 0x1d02191c8b5029d 0x9c45e5474197ea 0x393602081de916b) (w 0x13a627684e90dc1 0x88a727c3c10b15 0x12da726c21f1c9a 0x2e7c5198ae703e2)) (q (w 0x29e41368a9d11da 0x127456744b79b96 0x39262768e48959f 0x39461b2818b16f1) (w 0x394e0d480dd0579 0x3712584c1a71611 0x371664881a51ace 0x652395c1bb0e55))) (q (q (w 0x395610f8221002a 0xada72bc56718bd 0x37166e28c91013e 0x6946d681c9039a) (w 0x366c6d64e599232 0x7ac18a4e5b8a96 0x362e02f8d8a9cbb 0x395272fcb7906c9)) (q (w 0x147272ac66b0d42 0x1b444d985b10c6e 0x1652730c6d3124e 0x7bc118459587ae) (w 0x3482732ca0d1cc7 0x1b9c1b84e67995e 0x39a61e08db48dcf 0x8ca735c07903ed)))) (q (q (q (w 0x39be03c8e6d8346 0x2b9a736cde51cd9 0xeec5704e71877a 0x39d667d81889ce7) (w 0x177273bc3530621 0x49c3324e798882 0x35ee0cd8d7a9cf7 0x161a73ec3b30b0d)) (q (w 0x3a062cc8e7f876e 0x3a0e2ef87570885 0x1d424b7c33d12dd 0x62c11647518826) (w 0x3a160648664845b 0x37824f0c5e113c1 0x9c4424de1881e 0x222c1838146910b))) (q (q (w 0x3a2620688c29d0f 0x3a1273dc1231cf5 0x1843374e858186 0x75410f4e8b80ce) (w 0x14bc2f88e5e83ab 0x3a363c587bc9cbf 0xae2747c7330441 0x14bc6904e919a32)) (q (w 0x3a565068c9c9d27 0x161a575c40315d5 0x3712108c2070422 0x34c0064dc5834a) (w 0x2c060e68b009d2f 0x14bc74cc26516dd 0x3a7610d82509d37 0x17a272fc59d1cbd))))) (q (q (q (q (w 0x1146302860908a2 0xa3e1478295056d 0xd225e5c26f1795 0x187c41e4e9f8596) (w 0xb2c3cf4ea18c3a 0x3a9630d88409d47 0x1d0a3a4c74904bd 0x147c1888713062e)) (q (w 0x3a9e464851e8e87 0x1dda754c61f0ed9 0x8241a04eab8c36 0x4b2756c30f062a) (w 0x892002c0050d0a 0x218a096c14b0e66 0x1e411946858c46 0x3abe0f687608e67))) (q (q (w 0x874758c2330ec1 0x87611b805f0316 0x3592049c0930e91 0x3343b1474980f2) (w 0x3ace271876c9acb 0x2bca75ac22f0ec1 0xc9a562c0cd158a 0x131454a43278d32)) (q (w 0x1a660398a20898b 0x3a9275bc2c30a11 0xc943d24ea58c3e 0x3aee1b68a029d73) (w 0x2aaa75ecd3d0ec1 0xda61b4848f0812 0x8d275fc0450449 0x12443bc4ec180f2)))) (q (q (q (w 0x3b16754877a9d87 0x3b1e3b4840d0ee9 0x21b2764c96d0ec1 0x3a9675288450c4a) (w 0x1dca765c56b0a9d 0x99c3bb4ecd8c3a 0x3b4634482a69d9f 0x379a769c61d0fd5)) (q (w 0x25dc3b04ed588ca 0xb240608a1c9daf 0x1d8c164875a9db3 0x23ee47d87b49db7) (w 0x114e4fd84530f05 0x28d64fd8a350f0d 0x1dfa76ec0c10eb5 0x3b7e235878b0182))) (q (q (w 0x1d6a770c1e919f5 0x26743b04ee38926 0x3b9e036814a9dcb 0x167473e4ee9817a) (w 0x1894314885e9cfb 0x3bb65f085829dd7 0x1de2698cd310e11 0x6845bc4eef8596)) (q (w 0x1db431287769de3 0x3bd613f80929de7 0x3bde40f86231045 0x3bac42086231079) (w 0x2064314881e907b 0x1db431487729dd7 0x3bee16587629df3 0x15fc37c4efd8ef2))))))) (q (q (q (q (q (q (w 0x90457646f980aa 0x1f2431187c495db 0x2bb438784209dff 0x10843878ac89e03) (w 0x3c0e1208d0a8e1f 0x30662068c190841 0x1474759ceb30ef5 0x3c1e1208c189e0b)) (q (w 0x1f32784c4691351 0xc944344d779aee 0x24a433e4f0b8f5e 0x20ca787c4211e1b) (w 0x1bd458a4f118c36 0x20fc314885c962b 0x13bc27586e09e27 0x3c5e24c86b89e2b))) (q (q (w 0x3c66437861f1085 0x213478dc61b10a1 0x1d94310877a909b 0x381e703853e9e3b) (w 0x36160c88d851c89 0x211204bc0971525 0x209a549c62d0c42 0xb0415e4f1f8c42)) (q (w 0x88c1a6818b1e43 0x3c964a58e1c9e47 0xd32262c4cb0989 0x2522793c1611e4a) (w 0x1332794c6390c66 0x1c4c38486930df6 0x1334262851a899b 0xd2433e8f0a898b)))) (q (q (q (w 0x32a61208ca8899b 0x3c2e0c48bc71bfd 0x862755ceab0ef5 0x18843fd4219862e) (w 0x4ac3b24f2b90d2 0x3cbe78f87ee9e5b 0x1d92798c6271045 0x70415e4f338c42)) (q (w 0x24c654989309e6b 0x2c52549c45509e5 0x153a443c4cb110e 0x3adc1a44f378706) (w 0xb6c1328dc89d6f 0x318e4938c629e73 0x161a13ec27d0125 0x1d8279dc9b50b4e))) (q (q (w 0x59c3ae4f3d99ae 0x3d0606e8e969e7f 0x3d0e3ac86fb0121 0x21726d1c1911b45) (w 0x3d1e4348f458c3a 0x3a84422862910c5 0xb2c24886089d43 0x3d2e133830e9e93)) (q (w 0x2092751cea30f61 0x2dc27a6c7d90596 0x59c3d24b718922 0x860e080209e9f) (w 0x62279acf35022d 0x16747764f518342 0x95c1554eed86ca 0x109c36c4f53861a))))) (q (q (q (q (w 0x3d560ad87a2884f 0x1d7a7abcba30621 0x188c4174f5997ee 0x186c342482f9066) (w 0x217c30e886c8d0b 0x188c3b946858d0a 0x217e5a087729067 0x2d063f7862b103d)) (q (w 0x1fdc3fd8d8d0ffd 0x139449781209eb7 0x76e0ed87648243 0x3d763ff862b10c1) (w 0x3d7e3e2862b0f6d 0x210a7b0c15b0eb9 0x1fe27b1c8610c52 0x1dec3fcc61d0c42))) (q (q (w 0x18ac30e88009ecb 0x310e62187cc9ecf 0x3da63ea862b0fc5 0x1f8a7b0cf610ebd) (w 0x1f327b5c77b1482 0x37227b6c7c50c3a 0x1eda5bbc0e116ee 0x1daa7b7c7ef00da)) (q (w 0x12444124f7181c2 0x1f2631387c89ee7 0x25ba7b9cf730a3d 0x1884436496f85d6) (w 0x186c3fe486d8c4e 0x23ca436c86d1002 0x3c72479c1d30b1a 0x23ac3fa4f75867e)))) (q (q (q (w 0x20dc31087f091d7 0x189431687fc9eef 0x5840af87868ffb 0x1e3431687849ef3) (w 0x1fcc31388409ef7 0x5a43bf47fd8ffa 0x18b43ea484182c2 0x124c2624f7d8fba)) (q (w 0x1d6a7bfc0bd098b 0x18a43c94f8182be 0x10345564f838f1a 0x18ac3c24f859dd2) (w 0x3e2631587fa9f0f 0x20927c5c36d10a9 0x1ffa7c6c7890942 0x36cc3ae4f8f8942))) (q (q (w 0x5960b2875c9b67 0x1d6a7c8c5551015 0x4ae3b2812b1536 0x3e4e3cd84a110dd) (w 0x1f327c7cf8f0f09 0x1ec27cac79b1dd2 0x13c44134f9789e2 0x3e043af4f998f4a)) (q (w 0x1e6c24988369f03 0x3e5e7cb886e9f37 0x3e5641b8f95104d 0x14747c6840d1141) (w 0x1de27cec5170a36 0x197c4344f9f8cb6 0x3e860af88271f0a 0x3e8e7b38b4510c5)))))) (q (q (q (q (q (w 0x52c1dd805f1939 0x1c4c7b3869310c6 0x3e847d184dd0a36 0x3ccc3e6815f017a) (w 0x3d9e7c2883e90c7 0x3a9a7d1c8631d65 0x1db27d2ccd71d8e 0x4ae38986930256)) (q (w 0x57c4118f8510c9 0x3e2442e4f858926 0x4ac7d1851a90bb 0x124c431815f01fa) (w 0x14bc25b412b8caa 0x218e1958e2a896f 0xc3a7c4c02514dd 0x9b46e381890656))) (q (q (w 0x186c7c24fa38256 0x338e0368ce29f0b 0x124c7d0865f1f09 0x6245e38dc69f0b) (w 0x2e640c44fa19732 0x4ac7d086849f4f 0x20627d1c6551f46 0x124c0af8f7f1ece)) (q (w 0x136c2eb8b3a9ecf 0x18ac4294fa989ae 0x2bac5894fab8fee 0x20fc421855506c2) (w 0x3d9c41d85e1177a 0x33241878f7f0b02 0x373c0058c091c4e 0x196c0cf80f31466)))) (q (q (q (w 0x23b45cf8ddd0cbe 0x11ac0af80fd04da 0x3e8c16f81850926 0x379450548ed8256) (w 0xadc04f80f30702 0x2f9c299819f1792 0x3f432f86850306 0x3e1475282df08d6)) (q (w 0x19540958fa311da 0x241c1598c888257 0x10ec2978dad16ce 0x121c0178a3a91db) (w 0xf045914aeb857a 0x2bc457580ef1f52 0x12247d248ed91da 0x177c05a8547127a))) (q (q (w 0x2ef621d82b9056e 0x52c0a3806d19e5 0xde438984ff0d26 0x1374159854f1f3a) (w 0x10ec26a8e170a86 0x121c2a38d5a9ecf 0x3d9c05a82bd14fa 0x2ef632d843b177a)) (q (w 0x3d9e484846509a9 0x2c42476c43b11d9 0x2ef65de8531150a 0x1dac32d843b11da) (w 0x57c07e821b0cbe 0xabc70b48ed8256 0x3ddc21d8f670bba 0xb8e09588ed05c6))))) (q (q (q (q (w 0x36f2476c12b0ed5 0x2bf415e8b231c02 0x60c0cf8b0d0a5e 0x136a7b3c43b05be) (w 0x3bc0738f779b06 0x10ec16f8f6715d6 0x3d9c32d8bbc9ecf 0xb7c32f88ed0876)) (q (w 0xb8e0af80fd05c6 0x28fa476cbe31211 0x31c40064bbd8776 0x2ad41be8b2501ce) (w 0x2c8c6444b0d961a 0x241c3aa8dd31336 0x2c342988b1108c6 0x241e21d8bbd0cb6))) (q (q (w 0x1daa4cdc9b70b0d 0x24c409582e3120e 0x241e316881885c7 0x175c586cc150909) (w 0x23225decab506fa 0x3cb43b648c980be 0xd8c2604be3828e 0x6146e68afc98e3)) (q (w 0x3736565800c95fb 0x35246ee876b1bde 0x121a431c26d10c6 0x29bc2a381a91166) (w 0x14c40c48e3f152e 0x371c3b5865b1466 0x373a459c26d10c6 0x371c45982df0cb6)))) (q (q (q (w 0x4ac171826d10c6 0x218e30d877a85c7 0x21ba459cf11106d 0x3d9e3ff8f2d8c42) (w 0x2196434861b10c9 0x209a7c2c06d18d5 0x2c327d1c8230c36 0x1c6c1ff4b0d86fa)) (q (w 0x2e6c73889389f5b 0x30543a5871b164a 0x2e6e6d6837d17ba 0x29125eec2e310d9) (w 0x291638a8bb1005e 0x39c6036840d1d4d 0x1532753c0b51f49 0x341c18b810c2e))) (q (q (w 0xc4413582ad03ce 0x9847d342ad861e 0x29cc5e4454d8572 0x1c4c33d822503a6) (w 0x62c66b8ec70a3e 0x14d41564fa7857a 0xb641a781891732 0x197c3b58ea71f4e)) (q (w 0x57c09582e317ba 0x2e6c7d08534855b 0x16041884b9b8ed6 0x1534456834f07f2) (w 0x2ad4242853508b2 0x2e6c3b5837d161a 0x3f428b865b055a 0x197c5ee82e30256)))))))) (q (q (q (q (q (q (q (w 0x6245cc8684855b 0x2bc657882610a9b 0xab457882d90a99 0xab65ee82e30436) (w 0xefc0f8899b1271 0x347d28c9b0a6a 0x2f2405a80ef01ce 0x153616f8183033e)) (q (w 0x3a94578ce690d09 0xae471a826b001a 0xb7c0c18fa5016a 0x197c095876b0a9a) (w 0xb8c0af8bdd055a 0x1a144528dbc961b 0x14cc0c180ef01ce 0x1a141de8db49737))) (q (q (w 0x38d4135800d1d4a 0x15345868b9b0572 0x60c16f865f0ed6 0xb8c095815f055a) (w 0x186c41b412b97ba 0x15361be8484855b 0x196c7c9861b10d5 0x4ac25082e301fa)) (q (w 0x4ae0f8858a81fb 0x1302171c9070fdd 0x241e24184870732 0x22f207ec65501f9) (w 0x3f43af4b0d86fa 0x38ac2988dca81fb 0x3f607e875a9737 0x2f76016847d14ed)))) (q (q (q (w 0x98a6dac3bb19ad 0xbc0d6426381a6 0x3e4e32a8f1c9d4f 0x6227d2c40d1c89) (w 0x2bf46e3800d1c7e 0x29ca25bc26d096e 0x7242a54dc783ce 0x3e847c94e3f833e)) (q (w 0x17fc4d884b70d0a 0x3e7c07e82e11ca6 0x33146eb4fa19f26 0x3a943428cc596e6) (w 0x2f24070800d1f4f 0x394c25b8fa10306 0x3e7c2ff8f931362 0x8827d0c0fd05c2))) (q (q (w 0x27d426d490f921e 0xedc5ec49f589ae 0x37746e68afc9f5f 0x26c42ff826d17ae) (w 0x5dc1ac42e185c2 0xb847554dcd865a 0x3e4c7cf80fd1f42 0x3b1a07ec6550436)) (q (w 0x552170c40307fe 0x85c1f44eab80e2 0xfa610d8e3c842f 0xc3a71ec2a31dbd) (w 0x9845f44edf813e 0x389e1388e2697d3 0x3e9a664c0091991 0xa546d34f9f8016))))) (q (q (q (q (w 0x380e1388e029b4f 0x17626e7c1851b9d 0x5b40a84fa18a5e 0xa0e0b382829f4f) (w 0x3eba090c15b0241 0x14c65d415b8dae 0x9b41a9830e9f5f 0xc4445286849f63)) (q (w 0xd4c187826b1c66 0xd4e07e8f1d1f62 0x30840128faf0019 0xd4c7528151029e) (w 0x2b2c57e4e3381fa 0x9b425b800d17ae 0x38cc32d8b311bba 0x12de78e80fd0436))) (q (q (w 0x12dc6a4832b0645 0xcae78e80fd06a6 0xcac0768353029d 0x189c3bb40fd81fa) (w 0x81c0fa432b8eca 0x12de32a80fc86a7 0x1dba57ec00b1f5d 0x37ec3e144b7896e)) (q (w 0x1fdc1b687ee9663 0x3526766877a97af 0x1d926fdc6250ed9 0x189c3c24e338c4e) (w 0x1e4a7d7c7971d9b 0xdb44124f879f0e 0x3ece30e88609f63 0x20e27dac0e91409)))) (q (q (q (w 0xcb41884fb78c4a 0x12de33084b69f73 0x1fd27ddc6270fe9 0x36f27dec8490c56) (w 0x92c3b04fbf842a 0x25ee0cb897a9f83 0x36b27e1c6270ffd 0x12443fa4fc5834a)) (q (w 0x125c3c847f18fe2 0x3f143b04fc7905a 0x3f266e287609f8b 0x1dba7e5cf610edd) (w 0x124441b4fcd8922 0x186c4344fcf90a2 0x3f4e30d886e9fa3 0x377c006486b90d6))) (q (q (w 0x2cf61b38b3c9fab 0x13427ebc43315d1 0x32c41b244d18876 0x3f6e31588489fb3) (w 0xdba798cf310fdd 0x1f243db436f96ae 0x20c4248884a8f93 0x1034555483190ce)) (q (w 0x1fbc7eec36d16af 0x3f744244fdf8fea 0x3f767ef862b103e 0x6227efc7f10ffd) (w 0x12dc3b04fe183a2 0x39b44bb8e76896f 0x34521abc35706aa 0xb661a782df05b2)))))) (q (q (q (q (q (w 0x2f1c15b82270619 0xd5a113c2470496 0x89e1138359138e 0x365c15b8b230579) (w 0xd446158e6d032e 0x89e25b82d9044e 0xb661df899b17f5 0x176a113c2271f25)) (q (w 0x9bc6f74357985e 0x38046ac8230896f 0x1e3430f879a92ef 0x25e607389789337) (w 0x1ee24e3c2d7097d 0x6b2617cf791082 0x3c0c1124d158382 0x343c0a84d59843e))) (q (q (w 0x30bc6108c2f02ae 0x2fa45194def82ae 0x9b456585311cdb 0x9b44ae8a6e9cef) (w 0x145c113866292bb 0x9ac0738a669e07 0x3f9630d87969fc7 0x36c60ab80d91b61)) (q (w 0x34c4d889451785 0x55c4b88db0928b 0x18d431989749363 0x205431087ec9b63) (w 0x3a0c32484d69fcf 0x14c402a8a791fd3 0x3fae565830f062a 0x3fb618883371e15)))) (q (q (q (w 0x10aa7f7c2270ecd 0x30e45e0442b89ca 0x5f27f9c3391fe3 0x18fc6644ff58672) (w 0x188c4064ff79b3e 0x201c65d83c11ff3 0x10ae40288110856 0x4527f5c26d1fd5)) (q (w 0x24ec26b88bb0536 0x79c7854ffb877a 0xb5c3ad41e79fda 0x3fb63b88f0b897e) (w 0x1d827f5c00b1fd5 0x52a7f6cfef1fda 0x103403688fd1116 0x16343264ffd8482))) (q (q (w 0x20ec31288569fff 0x22a64548feca003 0x1df47f6c3390645 0x55c0b38169185e) (w 0x3fbc78182271152 0x14476387428efb 0xc5c4f7474380e2 0xc54187900383a6)) (q (w 0x17c3a18bc5200b 0x1d8412080d902aa 0x3847f58ef28e87 0x2b02803cf030efa) (w 0x20bc77b840d06da 0x32ec1d683c1077a 0x3fac00590072013 0x402e781877d01c2))))) (q (q (q (q (w 0x3ff440e8cbd200d 0x3847f5900b0f86 0x1df43a18761016a 0x1d0e0058f031fde) (w 0x32f618881f11079 0x26cc6b9858d1add 0xc5c1a5883d0da2 0x1d848008241197a)) (q (w 0x2c8044d738a66 0x135c63186b4a00f 0x318e0e98055043e 0x135c5bb83b91175) (w 0x25d457584dd0862 0xc446ba83171ff6 0xaf40c58d1518c6 0x90425f82c1200e))) (q (q (w 0x25746b9800b0ec2 0x3c0c7f7877d0e86 0x318c0c582bc9a2b 0x13745b9885298c7) (w 0xc4418b89750c46 0x215c0f382e518c6 0x1d0c4ae8d731a2a 0x1d847f782411e06)) (q (w 0x251400647438efa 0x20623a1c77d0e86 0x10345f788230c4a 0x15544d985b30806) (w 0xd2c800883d0da2 0x25742998cbd062e 0x1d847f782411ee2 0x318e3a184910efa)))) (q (q (q (w 0x32ec7fe83bd102d 0x38406c8feb0f7a 0xc4265ec00b016a 0x14c02884d70c8a) (w 0x3c8433e4d1582aa 0xb9401c8b769ae7 0x10c428281e712c6 0x15465d84db09ae)) (q (w 0x5ec79a4b778016 0x2ddc6ba81e705ca 0x318c65e895d1a2a 0x3c0c3b08517044e) (w 0x1244244877d1fde 0x22e466647438e86 0xd2c17286cd056a 0xc5c19b81d30312))) (q (q (w 0x9ac5e083151bfe 0x3c0c3a18e97001a 0x1df43b08fef0482 0x7c41368efe8e87) (w 0xce4188830f1782 0x1df47818db70f3a 0x1d0c0b0816702ae 0xd2a3a1c7751fde)) (q (w 0x2d443ae477d913a 0xef426b84dd0a0a 0x2bea44ec7650ed2 0x136c26b842509ba) (w 0x124428b8fdc95f7 0x2bec1e083bd1f56 0x3843b5849111ba 0x22a63a180b51152))))))) (q (q (q (q (q (q (w 0x2d4678584a11ef5 0x1e4428f82d71e19 0x2d4628b8b511132 0x220439d86d51ae5) (w 0x139449a4b778ec2 0x2ddc3fb883b0f56 0x88c0c58b5102d6 0x1d843b388fd1172)) (q (w 0xd2a49ac87300be 0x26cc440880b1342 0x1474389870d0daa 0x24d465b84d709ba) (w 0x1c402988731d8e 0x21ce113814f02aa 0x2372440cc0b0b65 0x103444e49358e86))) (q (q (w 0x22762aa82411102 0x120c242843b1489 0x227424484910ed6 0x26844ba489d8ec2) (w 0x2072522c4dd0a0a 0x135c1d683bd1f0a 0x383a522c241148a 0x12443b584830876)) (q (w 0x1fdc3e18a450912 0x21cc49a8767113a 0x1d8478182271152 0x36dc3ad48738e86) (w 0x145c3b381690b22 0x21ce113887302ae 0x3244ecc210b21 0x8047c348a997fa)))) (q (q (q (w 0x80600687891f5e 0x383449ac3bb15a1 0x343b488df0a66 0x103446e82011d2e) (w 0x12fc44082c105ae 0x8063b085550482 0x32454c8a90ff9 0x12443b588a912f2)) (q (w 0x1d0c3b882010912 0x32100cfef10e6 0x1d0e0ab8517113a 0x22764678c210019) (w 0x22743e48505181d 0x1d0c10047c99842 0x1daa100c22710e6 0x3d543dc47438906))) (q (q (w 0x1224248874290e7 0x80610087748e87 0x3fac7f9842b0f45 0xf0457d442b8016) (w 0x18b43158807101a 0x240c402842b0fda 0x10ae0378155016a 0xb8a44ecff51b3d)) (q (w 0x36fc454c2d71d12 0x237e4cb88d31ef6 0xf041de8fdd1f55 0x22743b588df15f6) (w 0x2d406c882b0856 0x1bc0aa890302a2 0x8047818517044e 0x65c6f58ff88857))))) (q (q (q (q (w 0x9b429981891022 0x79a44ec1eb062a 0x365a46fcdeb032e 0xc4418b834b046e) (w 0x14c11a4a4583d6 0x249c21084dd09ae 0x1a6477b8a450da6 0x237c41e81e7032e)) (q (w 0xcdc1368533113a 0x7ac18883150666 0x1d042284699844e 0x18141a4834d0512) (w 0x2ec415e85c10582 0x11462aa89a50316 0x135c0f786410b0d 0x201c40687418782))) (q (q (w 0x22763f6862d0c56 0x2bec1e083bd1fb9 0x1d047af48df8a2e 0x14f42bb8d70948b) (w 0x1a8c38c81930486 0x19c416a82d30cd6 0x232c30486650cd2 0x1c2c44189b310ee)) (q (w 0x15de2aa87090e1a 0x135c1e083bd1681 0x147c28d840d09ba 0x32c06285768cd3) (w 0x15de334803d11be 0x1a8e7d78e1f1f0d 0x10ec7068a811175 0x11441b38485090e)))) (q (q (q (w 0x15dc3b586a301c2 0xa8c2aa860905ae 0x1b54005821b0c62 0x21dc38488830e26) (w 0x3eaa228c6690e16 0x237452284510e82 0x7bc7274451913a 0x10ec2998e0d0aef)) (q (w 0x237435180e10e86 0x114424884a10ed6 0x3c0c113842b0d32 0x10cc2ee442b8402) (w 0x19a6135831488a3 0x36645e1469983da 0x2042351ca9d0142 0x1e5a3a0c80d0c46))) (q (q (w 0x137407c87930c46 0x1d0e06980a109aa 0x1d0c15a82c11639 0x65c3a0849104d6) (w 0x1a8c41e882f0312 0x37fc2988317066e 0x1d0613586991782 0x1d0e3f6862d100d)) (q (w 0x2847bd8ab71151 0x1ff413788f501a6 0x220c3058356905f 0x18241b6874505c6) (w 0xae40c582c110f6 0x9bc3a1882f057e 0x12442aa87fd11ea 0x135431e85dc86af)))))) (q (q (q (q (q (w 0x20f6137882f8882 0x20463f686271022 0x22a62988bcb1c19 0x1c243ac88751e61) (w 0xeb41dd84dd0a36 0x28c13784db09aa 0x232c417832a9197 0x1dac24883571152)) (q (w 0x37a21abc5550e82 0x9ac5e08bc31bfe 0x2adc51d474181ce 0x1ff447a826f087e) (w 0xeec51d47fd81ce 0x1ff421e88a909b6 0x215a3a0c0e70e82 0x214c19b86230d46))) (q (q (w 0x1a645e08dff0a62 0x20f442b462384d6 0x188c3fb88d30c4e 0x89c006874106ae) (w 0xd5e21582011e06 0x21cc0b381610f39 0x37bc4d88ff30857 0x1a8e28284d48c47)) (q (w 0x43a3a0c3391781 0x24923cec11313d6 0x233a3fec1571842 0x188c44e8161148a) (w 0x58440887428c47 0x188c00687410f92 0x1d0a311c42b02ae 0x1ff4311474182c2)))) (q (q (q (w 0x804781822706ae 0x1ec2100c7790eea 0x38c4c043578a0a 0xa5c08582fa8c47) (w 0x2ff415f80a5032e 0x39c137843f096e 0x12de0b58db68217 0x2fb23e4c36d1045)) (q (w 0x3f8c00647fd80aa 0x208e34c800c9023 0x7b429886511cd9 0x215a417c26d062a) (w 0x16dc73247c98f92 0x42c00645b783de 0x9340cb822e8217 0xb5c470878c907b))) (q (q (w 0x194475248578582 0x1f34262879a90e7 0x20443338945106e 0x2d430f8e77001a) (w 0x1944100882f12ba 0x80443988dd0402 0x33246a58cd2898b 0x39dc006894510ae)) (q (w 0xc3c18b882f12ba 0x21cc46e865104da 0x80411384c5100e 0x20be0058cc4898b) (w 0x12443b589791eed 0x28c57f48578912 0xe641ce811490e7 0x22a673b800c913b))))) (q (q (q (q (w 0xbca465cd271005 0x22a4187844114d2 0x1c5400648df84da 0x23d634284d516e6) (w 0x232c30d80f90f2d 0x199c06984751f2a 0x4dc1a04797816a 0xc5410480a51b4e)) (q (w 0x3c447ca40a584d6 0x1c2434986fb0f2e 0x34c333851b0e26 0xc5c05280d31056) (w 0x2f04408800d0776 0x21b43428dd709b6 0x131447a84dd0ec2 0x1f22052c2270a2e))) (q (q (w 0xd9c6398da50c36 0x22cc24886fd08de 0x14540f88beb1022 0x1094267845b0b16) (w 0x145c47a84dd014a 0x80434286d710da 0x208a052c533098a 0x1a1405286fd8aee)) (q (w 0x29629984c510da 0x2923cbc8330eed 0x22a2052c2010ca2 0x14c47b28b110882) (w 0x1f2432882008f93 0x14c405284c5150a 0x22a446f8c0e8f93 0x17742328aee9023)))) (q (q (q (w 0x136c1e0800d04de 0x131405287c909aa 0x22a620a83f89047 0x22ce6d2862117ad) (w 0x1bec23783671152 0x135c26e851b0e12 0x343b583c10922 0x1094220843b086e)) (q (w 0x119448488f091bf 0x22cc37d85dd08ea 0x343b5870904de 0xf041dd851b0216) (w 0x136c42b882309ba 0x89c40888df09aa 0x1f2405284c50402 0x1d6a052c2010ca2))) (q (q (w 0x1d9c06c810b82d2 0x89c2c88157029e 0x233a052c0a50a2e 0x3cfc3b344c58e82) (w 0x1d0605287788a2f 0x54a213c42d084d 0x2f3c545442d82de 0xa5415a47c98776)) (q (w 0x20466e58ddc856b 0x60c15d8bc904ed 0x9de2b98617030a 0x2464a844714b1) (w 0x11462f884508577 0x177a2f8c05307fd 0x32ea411c26f087e 0xee426b48578016)))))))))) (q (q (q (q (q (q (w 0x19f412089408773 0x233e0388bfa9167 0x295246fc43d09a9 0xef442b48f18762) (w 0x23d671e8e8c90af 0x1e22492c1911209 0x58c3ae4941892e 0x1f944928854928b)) (q (w 0x25e665f8154924b 0x344d8c0d71409 0x281664f893c93d7 0x1202522c1eb11c9) (w 0x2740584aff872e 0x2dde03b815496a3 0xe045054bb181d6 0x45c14b80b29793))) (q (q (w 0x25143ad4bd78222 0x2fb651a87d6928b 0x342c4058e130fad 0x942424bfb8f72) (w 0x5643ae4c0b8052 0x1e3c70887c098c7 0x5844064c739f02 0x5844034c9f9092)) (q (w 0x327c3e24cbd8f7e 0x33160758b228f8b 0x31da666c2490ec1 0xd842884d15859e) (w 0x42c3b7451186be 0x32f665e88388217 0x3652371c09f0dc5 0x21fa693c15f0176)))) (q (q (q (w 0x5643e0437b86f6 0x10ae21588090f52 0x120c640809f0bbd 0x2ac06a811090ff) (w 0xf945b585129ae7 0x2fca6cccb7f0a5e 0x10343e34bf386be 0x42c3b34dcb8f76)) (q (w 0xd1e12083469bd3 0x20e642486291071 0x2de4242802b1925 0x1f0a6f7c52f06f2) (w 0x244439c453b8a76 0x3a1c3a9473984e6 0x200a3a9c7130e12 0x114c1a649119e9e))) (q (q (w 0x383675c88269bff 0x1f92707c9450ecd 0x3442708c7950592 0x390c6b14d1184ce) (w 0x387e6b38b809c27 0x2e0260fcc39183d 0x34441874e3d81be 0x24044ed4d118622)) (q (w 0xcb40b683229c87 0x393e1c188fe82db 0x2c9a73bc19b1d95 0x1e240b48b35966a) (w 0x206c40188210fb2 0x3a3605d8ee69d0f 0x1d6a74bc9270841 0x3ae63b18ea58176))))) (q (q (q (q (w 0xc42765c2ef1b99 0x31a277bc349062e 0x30e41868adf0bae 0x25fa77fc1ed183e) (w 0x29b2781c3e507b6 0x11845744a6d8596 0x14ac44a4f0b88b6 0x3409a8ede912b)) (q (w 0x30d661a815102aa 0x3c3642a81910fc9 0x3b9a6f7cd791bdd 0x18a4406495192a2) (w 0x1b3a790c8071e23 0x126436c4f318cfe 0x146c0358065011e 0x88c48282a90ab6))) (q (q (w 0x22e44a38a6d124e 0xd3436686cf0da6 0x1f72047c2cb0322 0x194c6cc455b8b86) (w 0x194c76245c39d8a 0x19f453686ce8db3 0x20742aa87d91c0a 0x3cd605d89509b33)) (q (w 0x20947a68d991041 0x212c1f4808e9b33 0xf2426e886710aa 0x644536408f9b32) (w 0x19f442388970d9e 0x1de41e4c2cb1e1e 0x23e6cc84dd011e 0x1f843f285551e0d)))) (q (q (q (w 0x23c3f48f078fbe 0x3cfc3b7408f9b32 0x30662aa8c189e7f 0x194479f84dd011d) (w 0x3c2c2898f030ec2 0x3b142e186d917e6 0x23e3b388dd1df2 0x144e1658f0f1e25)) (q (w 0x170e42988c30f25 0x18a441d88c30f19 0x20e4789840d0b86 0x3c4a2e1ca351ec6) (w 0x249251ac4dd0792 0x1c5c12b852d0e3e 0xf40f8866f0626 0xdec242800d06ce))) (q (q (w 0x378c3ca843f0962 0x2d405d80c90186 0x21543e3819112a2 0x170426e82cb0792) (w 0x1b44b943c98aea 0x38543e582410842 0x3c1a38fc867109e 0x8d21e4c71f0792)) (q (w 0x15b46058e1f1376 0x307c0d38e4f074a 0x3d8c2898eea924b 0x143449287611072) (w 0x2dfc285833909ba 0x1d8c76286510c82 0x1c7a289c08f11ba 0xdec60f8761146a)))))) (q (q (q (q (q (w 0x143477585c31382 0x142c19c85130ca2 0x23740478ec50a1e 0x28e22e1c55b09ba) (w 0x30d4187814d0bae 0x1d846cc83c90646 0x2c6c1e1850d12fe 0x137428985c31716)) (q (w 0x142c46e83390a1e 0x3b143208651011e 0x55c1918590829b 0x237419c814d0793) (w 0x536762808f0a16 0x3c446bc8eff1bdd 0xf0c4bf4513900e 0xce42878c390c82))) (q (q (w 0x1c7e2958d308b87 0x203c58d84210aaa 0x1d840c886510c82 0x144c4058f110b86) (w 0x237419c850f09ba 0x1f5c4098803100e 0x534286850b1012 0xce41e48ec5011e)) (q (w 0x3b14047850b11ba 0x5360c88f34811f 0x23a1e4c2cf12a1 0x53a047cec50caa) (w 0x193c047450b82fa 0x269c3dd408f9d8a 0x1914187450f9006 0x23c76288dd04da)))) (q (q (q (w 0x144e4468e30811f 0x38aa2e1c3171235 0x318c3af4839866e 0x25ce6c982be924b) (w 0x1e2e3c588f50f69 0x11da36fc6df1651 0xdb423b48f592aa 0x28d661487029377)) (q (w 0x8c25bfc027035d 0x24e2442c22f110a 0x2cf41f94bf38762 0x2f365e68712967b) (w 0x126e24d849f0dc1 0x24a428f449f879a 0xb0411b8fc89853 0x30d61a58e310692))) (q (q (w 0x16c261cc88d0291 0x1c24398851d07ae 0x3bc61b4c63881e 0x1014270851c986f) (w 0x364e4c98d029a63 0x3ca6ccce8f0295 0x87a6f7c0070016 0x3cc407f4e1f8366)) (q (w 0x6cc6454e4f8cfa 0x88404680450032 0x19ec0a581490446 0x19c2645c2810d26) (w 0x8840468019008a 0x22e477381490446 0x147200cc06d1116 0x1c5451d498b9316))))) (q (q (q (q (w 0x387c72a47158012 0xd34645834a9c3f 0x21c0a34c8b8daa 0x3c8a043c0b701fe) (w 0x3d2205bc6d50cf6 0x1bc62c4e558aa6 0xa2c2078af698b3 0x146c2ae8db108aa)) (q (w 0x249c30486070a3e 0x393c36786d310ee 0xa2e12082d70cfa 0x3ffa2aec40d1319) (w 0x26cc1a58aed062e 0x147c389870d0daa 0x97a4c6c40d0482 0x38c212fc5e90d7a))) (q (q (w 0x5c40a745e9864a 0x1a344968e1c8d7b 0xe7c1cc8a8a9b63 0xbcc14c89d88733) (w 0x3a3e37d84729c9f 0x20224f3cec113cd 0x2944094eeb8a3e 0x34f451081889dff)) (q (w 0x4d426b4f0383d6 0x14c47f58e830682 0xfc2783cbd104da 0xb9c15c46ed8dda) (w 0x3c460d285509e17 0x2f4415c82091739 0x2e761368a6f14e2 0x8c2791c9811389)))) (q (q (q (w 0xb6c15c4f3198fe 0xa9c4a784749e7f 0x3d5612687609e9f 0x1d82661ccc30ec1) (w 0x114c5f64f71846a 0x246648c876088a7 0x7da5f6c72d0ec1 0x35ac3b04f879a1e)) (q (w 0x11dc5a583f49f2b 0x1a3434789530de2 0x20225a5cbf7019a 0x25327d7c1650216) (w 0x2d327eec0bb02ba 0x3d344014feb8482 0x125c05e84729fe7 0x2a6e0ae8a9a817b))) (w 0x146a7fac3bb09b5 0x391c3b04ff989c6 0x1ff7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,27202970889757340920266758),(9,123624987840968476690931730),(12,124836680667673518697349151),(16,126455515504777),(26,65289410570967669760229511),(36,20771479608897131179524977966769889294),(46,13624508557),(65,113261375897743),(66,963870386419859607),(67,708186330525489717430808944659),(71,1094496220117393614),(72,56831271426894235342291427456484769871),(73,34456525915544701768908806),(75,4316911943906366947368),(82,9150620989088540336225),(91,1072111387911702669827462397966),(94,12618117929806504124441),(122,1089973926376104075),(124,4464548965583463874585),(126,1135013221251162159),(133,123155503390753),(134,64987511270063823201181838),(142,1841989291971141638),(144,3579078221848289452046),(149,1058470170803527819),(150,14206428078128464511811598),(152,386576056749472643801173466243810168381466),(153,1013428126947156118),(166,255039526444008785631066185753),(173,1135036313882026189),(178,85772108308513),(182,106115422740637),(192,222104838832168),(234,11142099159290017587238),(237,128655343083563),(238,32340684347767820887670790),(243,1139513522344231051),(251,8633913992245169733770),(256,9150666050926625734753),(257,61147003124512628533347499552801423432),(264,129206173704365),(267,138554573168781),(268,8707655931444491026493),(270,3288653839),(275,1581239),(278,792729753094307879),(296,131954281685166),(297,12550750259),(302,11437247068317056942099),(303,307044495029234019142147137554),(305,828762948898070675),(315,337600322000798704219003710184697560744082),(318,34456636623030741790441478),(321,4612122915974116999197),(322,931043344219167655751412547668),(325,20106885910745437444639725447406624790),(327,103916131229862),(329,1094498968963571893),(333,121508719665298),(338,1445686270402904102),(342,138552827338838),(346,6973693518111768363158),(349,8929206034605582499975),(364,623994324019910590635405590667),(368,1080972771750322257),(369,119860593377358),(374,136901614207129),(377,1099011913835569335),(379,1116998273120780440),(380,8634058125027579117706),(399,309514329630138468605683433504),(400,1842040971433844776),(401,103366643679391),(403,37478951172067865624117276),(405,1982650),(419,11806425149670160793647),(425,1053939631262097546),(427,9335169515515353694236),(430,216059672625224),(436,3579060206902842753046),(439,25994783138088232987738118),(445,968386083560824967),(460,1058466323519627465),(474,954876934080757899),(476,120960977576075),(484,2454367173192523396179511424000022),(487,13245271208861257801798),(490,1139528365683449910),(494,129207784546474),(495,8117490741968861659293),(500,131954280636463),(522,132505379938511),(523,123709286916303),(525,8892344068353730928655),(526,131955691233486),(527,131956429430990),(528,12987016787981905813536),(531,34759827421229969580310534),(533,1008911880251736097),(534,1013397337870090382),(538,995413729444282515),(552,1139544310817661106),(553,1116998272919207993),(558,1135041812513841332),(561,133605831155925),(589,1837521980254421017),(591,15052980064444113051673),(596,1013431426891849943),(602,123709622419609),(603,100615985537177),(606,1117015867454570648),(607,299615645461891771489036132384),(610,8043645209531005018145),(614,792357796324418850233786949664),(616,1094495670428688586),(627,1135030266030686301),(628,1837537373954220104),(633,37480131907821365445066780),(639,121510733349021),(643,123709890822301),(644,1819489987075645487),(645,8265006123571978895510),(646,139103053611165),(647,4178651795082777512440015679045646),(648,1135030266232520905),(649,10588940040805330313248),(651,105563586043937),(656,8302021239699286532246),(669,886434587192676242981432901662),(673,133606300934359),(678,1040450275608486038),(685,128657491673142),(686,34155733468823776454246414),(689,36271907132035531643879464),(696,1080992019110232231),(699,1058470171944280203),(712,123158188507169),(713,8855364996965891448886),(714,37480722275694266527842348),(721,1080994218401956011),(731,1135036313881665675),(732,130307833077937),(737,57124143269711187126960142),(740,93696068076206599713513494),(756,96718677764131256539545629),(759,1121529913046163637),(760,936862535571259531),(764,76473708738656327737770163),(769,931039717331005828323848421448),(773,1139545412208287850),(779,131957033476281),(785,932345739924988051),(791,15053101673180065120314),(797,9150688574425945243852),(818,213856219643910),(819,100615985488010),(820,102816619511955),(821,213308745809960),(822,34456525915544702910005266),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,1508763056686546982),(827,3023169),(828,3514655),(829,3547439),(830,11806425149669892284448),(831,3449113),(832,3514649),(833,3547417),(834,16913416426),(835,3416349),(836,2892087),(840,9150593972441799458873),(841,3547423),(842,216057524879400),(843,218256548134952),(844,1058448729051619475),(845,195166803951656),(846,3187015),(847,96218006151307),(848,3186983),(849,139102919475357),(851,3186987),(854,3350827),(855,10671472673),(857,3481903),(859,34155991687194967395319822),(860,213310893555784),(861,1819518576525467666),(862,106113543643286),(863,76171292834334579537576138),(864,2548015),(867,3547447),(868,9150548930945954291766),(869,3579060201952221806617),(874,3547457),(875,1085496717980950733),(876,1843418),(877,3318099),(878,222656742391880),(879,616567590146571189319584022696),(880,224306009833544),(881,102266997989527),(883,15053002578592818323462),(884,3187019),(886,1661872248267030542),(888,3481935),(889,3514703),(891,103915929870504),(892,130305953980587),(893,3383639),(894,71032730817071915745009798),(896,3514711),(898,827043686533867342118183862342),(899,11806208973589243494429),(903,34156139369260889183739936),(904,7896026202252887867535),(906,69521167655635012883234963),(909,1117024664621293736),(910,2941263),(911,1589895470011703334),(917,36271648864101102483046444),(918,1058448728514674830),(919,1053958323832209555),(921,932341891634348167),(922,7084261359569871495198),(923,24181431311148993462222862),(924,4381461043096104420541146531512456),(927,139102919475400),(928,1117019163707097185),(929,119859653853248),(931,133603280773267),(932,1040445325188653191),(933,9150666051479267770566),(936,8486515704233438339277),(937,106689880549023540245159958),(938,133605831188693),(939,133605831123122),(940,3383631),(958,19647258394225192691089440),(960,83022926962826),(965,963870386419859479),(971,1982698),(974,55616786528941771532173446),(994,8634085138376321482785),(996,1058466322848481478),(999,1117024664621293735),(1000,972895730972352647),(1001,111610229284998),(1005,8486186877128538316823),(1016,8265105217604838694970),(1020,15704998013),(1022,114363102224523),(1032,76171477315281164759916679),(1041,1094498968694874259),(1045,1117015867252736089),(1047,1090000317138518155),(1048,9150666047630171045977),(1049,1917043),(1050,7896134288640320413774),(1052,9335147005211651268781),(1054,1085468127255675049),(1056,711652310518341665),(1062,138554707279968),(1067,1089991520709894283),(1070,131957100331120),(1071,1917114),(1073,2064499),(1074,138554707411056),(1077,138555110080632),(1078,16913416378),(1080,105560699969583),(1081,116010826260627),(1082,100949475365906288218857546),(1083,3449209),(1084,14832836817),(1085,36573843430029008950460454),(1086,113813011112078),(1087,73450582442805770187129014),(1088,34155991763778153507848224),(1089,3383655),(1090,8597218666330316988586),(1091,28110882973792946496987150),(1092,257522661627068779292225044518),(1093,3383583),(1094,2629919),(1095,1445673074652561430),(1096,1445722008624889912),(1097,7674777888649368551558),(1098,1364715488643178534),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,69518842983037269615321177),(1102,7416487435122425118868),(1103,1292568830941724704),(1104,9150666047626010296409),(1105,783720354011013254),(1106,1058448728246075526),(1107,1950094376537817120),(1108,1085484072322023622),(1109,2941215),(1110,9150593986187708997784),(1111,131956026589296),(1112,1094503917638443206),(1113,34154552733070276633559054),(1114,1094498968963342483),(1115,2072672),(1116,3383599),(1117,119311441690777),(1118,977397681265098894),(1119,26599578134303431016497166),(1120,36573843403009611417452576),(1121,299615645461932312132019552281),(1122,2892063),(1123,12654903332112488210463),(1124,1589849285690908694),(1125,8486466157489234174016),(1126,136354073100408),(1127,1058460275534192779),(1128,3088695),(1129,126458468450406),(1130,36574286084320138245832736),(1131,3481959),(1132,1058466873409683663),(1133,1508768004556062768),(1134,1786042),(1135,120960977658003),(1136,1094475876802961555),(1137,8486466158039661658246),(1138,8486322025257252274310),(1139,37480722275684918531293224),(1140,11142297321521979711530),(1141,123159933567072),(1142,76171477324293313964662969),(1143,74055672631994579234283722),(1144,8302021240799134081227),(1145,71635164107590728847581198),(1146,1292580927314640918),(1147,120960977592459),(1148,1040440377856114857),(1149,7600878300365559554063),(1150,1020099166546597742856454406176),(1151,1044962120431952007),(1152,1094477525801844870),(1153,118209782210702),(1154,11437526296992653131814),(1155,74961665925842512922214550),(1156,1135043461982617785),(1157,118211527385238),(1158,1062978716488294539),(1159,14508844018487257410519054),(1160,7600923335265207566369),(1161,8154325639884241059904),(1162,1139543212648120490),(1163,9335043399328665411724),(1164,1044962122311065646),(1165,19647258394216945615552526),(1166,106115288629401),(1167,139100771729565),(1168,118208238706841),(1169,113811198836895),(1170,86871888109601),(1171,3514721),(1172,2892097),(1173,1445708812874547232),(1174,3449143),(1175,1292586425543950368),(1176,16913219770),(1177,8264992611671437213754),(1178,71032730817082911062605962),(1179,1013431426891784399),(1180,1040449725382910154),(1181,139102919450829),(1182,1094495120471548102),(1183,1094495120135372934),(1184,7600743172038122463310),(1185,113810124980367),(1186,85772108046369),(1187,3383607),(1188,36574286084320138514333728),(1189,2629943),(1190,19647073926779507122053142),(1191,2810167),(1192,195611453197918226425913270294),(1193,3449175),(1194,2810143),(1195,26599578080272879938953242),(1196,3088727),(1197,2547999),(1198,73450729886136376067539078),(1199,1292563332980850710),(1200,1040432131183337622),(1201,139103053766856),(1202,9150593984536427307062),(1203,2892119),(1204,7121294495597676847276),(1205,113810192195723),(1206,106114953126063),(1207,869298644347756697),(1208,87971601784979),(1209,7932924208295196278922),(1210,29319845722916825407553568),(1211,8966104026350548803723),(1212,7896026206101245640843),(1213,8670811988390934077609),(1214,96217938968715),(1215,1062978718233223343),(1216,113811198828694),(1217,986402131471908998),(1218,1139547611231699122),(1219,1094504467595583658),(1220,19647258394225192422604814),(1221,1508759207657734176),(1222,42041784819369028507202486142413168672),(1223,1094503917571162290),(1224,1085494517078286505),(1225,2744607),(1226,26599578080260235488075790),(1227,15705260218),(1228,8670983144970466771151),(1229,138553096077336),(1230,1040432130981970062),(1231,1135007723425087518),(1232,8486340029205837258813),(1233,9298212941231439749181),(1234,13208413754460270542886),(1235,19647110820264355939139598),(1236,116560246309013),(1237,8080597230179862085772),(1238,14508844000472858901004302),(1239,8486340030308973068315),(1240,932333094467477639),(1241,3481969),(1242,129206173802669),(1243,1135039063399211180),(1244,131956429463761),(1245,12618036865013211848726),(1246,1040445877024571527),(1247,87421711753366),(1248,118208171581593),(1249,1116998273120780461),(1250,1053962723422486666),(1251,299615645461891771488432029721),(1252,932332543839166602),(1253,8486484158686758821927),(1254,968387732895285383),(1255,968361341193633926),(1256,118208171532426),(1257,113812742193233),(1258,12550873269),(1259,101716906614955),(1260,6899915548466227757198),(1261,1053945129088696458),(1262,1135043461982617789),(1263,1918659564040838266886),(1264,1693488165703065656),(1265,13872496542212319518776),(1266,13872496542762679066649),(1267,7637740269920173834383),(1268,113811198722191),(1269,7637672709877576908938),(1270,9150639008432972570679),(1271,19647258394225192691040270),(1272,936862532081139847),(1273,4464580488031405129753),(1274,9298167939876360110236),(1275,11806758478165328724000),(1276,103916399558813),(1277,1116976274834137143),(1278,1089975025887764626),(1279,1085485721589465289),(1280,13872496542762075086873),(1281,13208332681418425950255),(1282,73450766923757856256327884),(1283,851282596369686674),(1284,74961665682618988334882871),(1285,1058466322848465038),(1286,129207784038539),(1287,13872496541113814548536),(1288,1139543212648317098),(1289,788217355763310730),(1290,1139531116342493384),(1291,120410953302163),(1292,8634062628074900676755),(1293,1445686270402904086),(1294,19647258430258388293386262),(1295,103915594293390),(1296,96218677321870),(1297,1103514963975757970),(1298,1085481323139948679),(1299,716156463526002822),(1300,87421443301514),(1301,113810124955694),(1302,8264825944947636494359),(1303,131945757810735),(1304,131953072807985),(1305,9298276039463032750258),(1306,1544765462204956694),(1307,113810661957767),(1308,8486470663288824971407),(1309,8486470663288824971398),(1310,1013428127551529110),(1311,133605361377482),(1312,13577366650333239574576),(1313,3449191),(1314,69520134529876093897367686),(1315,1040449725315760270),(1316,7969961830324536705174),(1317,968374537145409671),(1318,118211594215559),(1319,121510599164104),(1320,968388282987135177),(1321,1080969475833340072),(1322,123709622509772),(1323,7084297404314104045593),(1324,968389382498336903),(1325,123709890977992),(1326,13872496542762007986201),(1327,123709890486414),(1328,3023159),(1329,31435871654542306642878486),(1330,1058442130840871051),(1331,8486326530506415587462),(1332,136355885326525),(1333,7121222423158889545867),(1334,1042418959786412277015595376678),(1335,1094477526070509718),(1336,133603213631658),(1337,106115422855338),(1338,8486186851289478258712),(1339,977398780709625990),(1340,1099011914909311159),(1341,101716906573991),(1342,1094495120471548054),(1343,129207382008013),(1344,139103993290957),(1345,8634058125577939419334),(1346,133605831172309),(1347,91819019985034),(1348,123705729687699),(1349,1058466322915647686),(1350,12986944727638752886809),(1351,118211594494102),(1352,1400655221998616608),(1353,37481017365051000920539164),(1354,26599578134303431016529942),(1355,118209782145162),(1356,14698561741),(1357,10551929459065653248025),(1358,1094498968359362743),(1359,127007620407462),(1360,16926990841650492131688462),(1361,129205167079599),(1362,1135037413930541228),(1363,34155733486843123370377230),(1364,1544788004408262688),(1365,29319698144468883111936022),(1366,1292586425275514912),(1367,29319698112917294823981070),(1368,1914091971287842864),(1369,64987548258139110620332170),(1370,1040449725517127830),(1371,9335146991469098057834),(1372,1013413832088191132),(1373,7674777888649368625310),(1374,1139539913509396685),(1375,1139539913509298381),(1376,29319698112943136233275424),(1377,1544765462205054998),(1378,26296202859679909463449626),(1379,29319698112917294823981078),(1380,13577312604388730871887),(1381,1094503914618151051),(1382,1085494518957400233),(1383,12987052816778052313120),(1384,8670987639222433071242),(1385,100616656593031),(1386,8966176068551625236614),(1387,56221766037669437796352171),(1388,557137701925110516157045162118),(1389,1058459725509836934),(1390,111611168940171),(1391,118761685926023),(1392,114363102478471),(1393,968389382498762887),(1394,34156139369260888311283782),(1395,116009685147786),(1396,8486475169637500305608),(1397,69521167673662056447795350),(1398,111225344855148633803726895),(1399,623996742240588306150480822446),(1400,9298249010717973241995),(1401,10551929453568162258970),(1402,136901614297260),(1403,37481017459623294560436276),(1404,824256049930616982),(1405,66196141545404274179309590),(1406,1089991520709369995),(1407,972895731106586825),(1408,1040455771153162409),(1409,1121529913046130869),(1410,73450914556265487358607560),(1411,8560329705974331457736),(1412,1040455772629491847),(1413,936862535235461255),(1414,8523373161384681005198),(1415,1058466873409683661),(1416,9298276039463033012434),(1417,36574286156395326617550880),(1418,15938405764483546472462),(1419,871610736541923756916582121486),(1420,11437373169657520209951),(1421,8707921672962785788108),(1422,36573843362462369485094944),(1423,106115422896285),(1424,851278747542053002),(1425,98416425255046),(1426,1040450275608510671),(1427,96718234826095207838384153),(1428,9003105606939157643476),(1429,1117024664621220025),(1430,4206335084793312657414),(1431,1053937981860438159),(1432,8486430102296889712670),(1433,14765744211),(1434,2292152473388800892537029227970585),(1435,299608391316660265001536274438),(1436,1950094376806318112),(1437,9298240006267967611082),(1438,100953275899579284265820174),(1439,12618009843415447429145),(1440,128656686399566),(1441,33853797224871843798024232),(1442,129207382008015),(1443,824242854582960266),(1444,106115557032093),(1445,4462672356837625967292844391784462),(1446,34155991687204313848217632),(1447,118211594018951),(1448,954879131560116373),(1449,827042477460455760500823244872),(1450,116008611299462),(1451,279803768576640410460558196758),(1452,36574286124867380446691360),(1453,11806353092076122865689),(1454,8929206035155875692742),(1455,8966203116541158547657),(1456,833266548458487961),(1457,1121523315976626377),(1458,2908499),(1459,76171477315286115515269330),(1460,1094504467595583690),(1461,1139544311555875029),(1462,972895730301067417),(1463,1139544311555596466),(1464,299610809352780439751368310816),(1465,129207382007947),(1466,134702188298408),(1467,113810125013127),(1468,127008761258150),(1469,9335106446426121814154),(1470,139101174456490),(1471,1035927981128999055),(1472,1040450275608019079),(1473,8929066404873313271954),(1474,1089973926376063122),(1475,29319845686869884500394006),(1476,11437508310082001494038),(1477,129205234262155),(1478,968358042658750598),(1479,118207768879242),(1480,12618036865563303231567),(1481,1540347076943732806),(1482,76171182131347189529133243),(1483,129205234262189),(1484,129205569806509),(1485,5111781311830436386093232746324141),(1486,133603213631638),(1487,1094477526137757862),(1488,534854176828936409132123234440),(1489,139100906021032),(1490,37481017459623292949594152),(1491,116008611340426),(1492,67708000345698095848497304),(1493,12987016787981637378080),(1494,6774587278111916776881606179225670),(1495,8560329705972183711912),(1496,118211392823431),(1497,1085496717980852429),(1498,136903762043084),(1499,1040450275608289415),(1500,3579060207452397232153),(1501,547234786332095281645961289864),(1502,614091710584567810178229362838),(1503,181970382438406),(1504,846779546564903046),(1505,842273746773524627),(1506,842273747645841542),(1507,842273747646120104),(1508,8671010166567827783815),(1509,1094498968963309715),(1510,1589874576673144864),(1511,120410550649032),(1512,133603280773303),(1513,32039854976035745423245318),(1514,1058456975657246890),(1515,534854175943384603354314457224),(1516,9298240006267967594698),(1517,116010490347654),(1518,119310837670039),(1519,1058466323519676623),(1520,1058462474557808840),(1521,10552519497137359413270),(1522,1121530463204868153),(1523,9298240006267967594703),(1524,1094498966815826101),(1525,120410080870557),(1526,1058448727910498350),(1527,1058470171206344843),(1528,986406529451245702),(1529,8523382168583667310797),(1530,1842034374364004401),(1531,10551929453568162258958),(1532,121510599155912),(1533,38219483530618670629929661365341126678),(1534,1094493471136735379),(1535,1121529913046376658),(1536,1121529913046393045),(1537,133605361270931),(1538,1058460275534569670),(1539,1117015867454570701),(1540,133603213525139),(1541,118761685377159),(1542,34156139369260888915304480),(1543,133605428519059),(1544,1044962121035997319),(1545,8523368657784717525126),(1546,9150666051479267909830),(1547,130306356682952),(1548,299615645461932318730632953888),(1549,936862535436583047),(1550,8117486214727653818506),(1551,1094478076094832774),(1552,100616052662419),(1553,972895731106570441),(1554,8966104026902922125513),(1555,16926990841650492131713038),(1556,1445708812606111776),(1557,106115557187752),(1558,824246703410585742),(1559,864778000075071521),(1560,74962367014719950362837190),(1561,68613440138143526198296711),(1562,96722588789153246367678496),(1563,972895730905047175),(1564,1445673074652561422),(1565,1094503917571096746),(1566,968387729405624455),(1567,129205167079563),(1568,102266796220470),(1569,9298167906338033598497),(1570,1445681871819456526),(1571,1842004685268148230),(1572,11806479223652350337056),(1573,1747432393037717551),(1574,8670992143371077992590),(1575,103916399665322),(1576,12550840490),(1577,8966158069548157419667),(1578,129205234262191),(1579,1094503917571219669),(1580,8892118868581959327883),(1581,932356186829086859),(1582,896312544523829383),(1583,1044962122311000233),(1584,123705729720462),(1585,15200626076826045120544),(1586,1094478076094881962),(1587,71032730812578762820239498),(1588,71032730812578761746538634),(1589,34155733468823776722681870),(1590,1040428282691272873),(1591,9335092953221707718855),(1592,9150593986187239162008),(1593,123155906756641),(1594,972895730300936330),(1595,571996609764109550677930729494),(1596,1040451924875952278),(1597,118208171499662),(1598,9298023808193931870364),(1599,9298023808193931911324),(1600,8966135548799832473746),(1601,130304208887976),(1602,8265118731706551247004),(1603,118208238706835),(1604,1094498968963571890),(1605,130868618266211813188427790),(1606,73450582456316567458594962),(1607,14697603155),(1608,1040432681274695830),(1609,8523413684433464967302),(1610,968391031765778567),(1611,8929093429220057890962),(1612,1135039063399309484),(1613,1040455773166624934),(1614,120410416431246),(1615,8634085138372831223839),(1616,69823804979453883109982342),(1617,1058470171944542378),(1618,129206173646957),(1619,164380478373928),(1620,15975389310327646928934),(1621,9150666052579047956630),(1622,9298240006267967332522),(1623,127008760782983),(1624,1040450275608436886),(1625,34154552751084675411476494),(1626,118210788769881),(1627,139102919409821),(1628,1040455769877831815),(1629,1089991520709853330),(1630,8265123235304366096417),(1631,963870386017198219),(1632,100615985414282),(1633,6789226065277897228334),(1634,968372336846889098),(1635,8486511180284925698087),(1636,1099011909875818634),(1637,1139544311086022856),(1638,132503030833198),(1639,1040445877024710791),(1640,1035947225669755014),(1641,74051170959814380025741344),(1642,86866720579599),(1643,113260301246479),(1644,138553096405056),(1645,119860592877646),(1646,138553096519758),(1647,138554573013104),(1648,138553499271264),(1649,255042247670909137507758366745),(1650,12617969311018801094687),(1651,255035295166715121084143968278),(1652,279805581116675472230868787222),(1653,138553901924454),(1654,129207717552333),(1655,138550679658550),(1656,138553096323126),(1657,7600896314770914394139),(1658,138553499009120),(1659,12987070831177165439005),(1660,160949132097932079029763121166),(1661,1085496717980573866),(1662,123158187483167),(1663,26296202859679909463449614),(1664,138553096126494),(1665,12322934001327489499150),(1666,7600923311624432263215),(1667,1121530461661241528),(1668,279805884750272098667825020966),(1669,7600923336362504347663),(1670,788217906391621767),(1671,96217938935951),(1672,1094478076094832808),(1673,130304678682797),(1674,571996609764109550677863374870),(1675,824256600088977543),(1676,9298276039463032791218),(1677,87421443268750),(1678,8892118868581690892434),(1679,986399381686542483),(1680,8523413693231168536710),(1681,109412682375302),(1682,1094503917571063974),(1683,279803768724178321057532600345),(1684,1094503917638443174),(1685,102816753819818),(1686,101716571013289),(1687,842274846889312426),(1688,12986944727088460570656),(1689,139100771688618),(1690,995415378779332754),(1691,6862977020473640075402),(1692,1139539913509134509),(1693,1139539913509036205),(1694,102816082665614),(1695,842272098110210190),(1696,1135026963334570077),(1697,833266547921584281),(1698,101717107900569),(1699,102815948431406),(1700,2064618),(1701,9150566928848098377817),(1702,73450730012249808406995078),(1703,96217938968711),(1704,118209245339783),(1705,129207314800782),(1706,102816753746088),(1707,8929070911222122463378),(1708,747778050492341194612722188326),(1709,9298276039463033053394),(1710,7600878270131204579382),(1711,8486321976872633163830),(1712,1058470170803527855),(1713,65289927304997658451706002),(1714,100061396852759),(1715,96768768532615),(1716,1085466478122492072),(1717,132503232192687),(1718,1085496717980590253),(1719,129758144512139),(1720,13577348635934797389872),(1721,65289927079803932852248712),(1722,139100771664029),(1723,9298140884736309698590),(1724,1094503917571219657),(1725,1121523315976298665),(1726,614090803558139179633424580776),(1727,5030631863957386563715866889134251),(1728,65894353330339971014918343),(1729,1058466322579603590),(1730,255041945181199821217651351566),(1731,1121524412602171542),(1732,8892398125847945208020),(1733,1058466322915647503),(1734,13872496542763753201720),(1735,1117015863091470423),(1736,5829855740962542395422),(1737,10588940058398791647246),(1738,279803768724178316658479456278),(1739,96768768655499),(1740,14508844018487257410486286),(1741,128104850071694),(1742,8634058125027780444298),(1743,846779546028138630),(1744,1135030265493815389),(1745,108202698242195238399959087),(1746,9298194954321929101383),(1747,103916131229846),(1748,1094475325906346131),(1749,96768432914478),(1750,9150666051479267508390),(1751,9298276032309361516649),(1752,10588822942266880737311),(1753,119857237205085),(1754,8670956114572917202959),(1755,100616052662425),(1756,8707921672960638042284),(1757,936862533691826311),(1758,9298240006267967209642),(1759,8671005660219421343883),(1760,1053967122072944819),(1761,1058442681200779430),(1762,1040432681274704047),(1763,106115422855307),(1764,968375087236792473),(1765,8855364983771751915550),(1766,7121285486749087408281),(1767,623996742166819330510323900585),(1768,1099011914909573335),(1769,1094495120471548039),(1770,1914091971019407408),(1771,129207314825355),(1772,842273747042107549),(1773,1094478076094898346),(1774,1094477526137757831),(1775,6899911046515666509959),(1776,279803768429039432424491483185),(1777,995413729243398294),(1778,101167351849095),(1779,9298262511619103187123),(1780,123158188458017),(1781,8670987630975357599883),(1782,9298240006267967250602),(1783,963857191877664907),(1784,1040432681274720431),(1785,69823804974949733793865862),(1786,13208413754460270772262),(1787,968375087236694151),(1788,1040437628540108969),(1789,1785971),(1790,8671010152272834715817),(1791,96723215973969593341706272),(1792,1094495120404078731),(1793,9003105611335123452051),(1794,8486430115490425069607),(1795,31435871654537908059422734),(1796,126447528566823),(1797,126456051392551),(1798,9298086840439994327101),(1799,105563586494497),(1800,8855256894083166642233),(1801,65289927304997659861041304),(1802,9150620988537844391975),(1803,133605361377430),(1804,12322780866295170981919),(1805,100949106358957323512569887),(1806,11437373169657520111647),(1807,6125540257300004097690147737665578),(1808,1139539913039495338),(1809,1139539913039011979),(1810,1139544311555645621),(1811,8966176086144348250259),(1812,9298253512116429856951),(1813,8966176069101918019757),(1814,73450914497709894297575559),(1815,10738720903),(1816,11806425149670160719904),(1817,1523827),(1818,6899911046515666370695),(1819,1099011912090706067),(1820,8265069139324829949967),(1821,23878056036510077672480790),(1822,1040450275608043655),(1823,1040455771018895529),(1824,279794095952431733781381193750),(1825,8966171564951662051462),(1826,12322888959833724805134),(1827,792729753027199111),(1828,1824026575072108616),(1829,11806461196059701379097),(1830,747805852612901954708832616486),(1831,601702334598140131748141645966),(1832,1040455772965273639),(1833,1040432681274515591),(1834,113647623771502378138214455),(1835,1085494518957334697),(1836,9150666051479267631279),(1837,74962256293718159898493070),(1838,102816284008587),(1839,76473598089726430331855014),(1840,97020909219052508233990176),(1841,1058442681200525451),(1842,1058470169058599051),(1843,8523413693231168536719),(1844,1058472370967634059),(1845,70729798237268071574225031),(1846,76171477315281164759916722),(1847,932345739992227975),(1848,279803768576604364068803043350),(1849,1058466322915647623),(1850,8892389113697330872488),(1851,1121523314097250473),(1852,1099011914439475347),(1853,1751932692720738310),(1854,1139539912234213546),(1855,1062978719374221482),(1856,1085496717511073962),(1857,8966135553199758000274),(1858,1751930493697449994),(1859,39881383643388025501506792008601681967),(1860,299615645461932311582263738393),(1861,1823983689688825871),(1862,86441110935733452277014553),(1863,1860035030454779926),(1864,76171477315281164491440278),(1865,73450914551752541345202310),(1866,8670987648569691422859),(1867,15827815375333176762400),(1868,1139544311555612853),(1869,9335147005214604058805),(1870,131954281685039),(1871,11806461178467179749408),(1872,16913350874),(1873,9150404801458388541468),(1874,83566574952471),(1875,1035937327380496551),(1876,1785981),(1877,113810125013131),(1878,9298023807094487400604),(1879,129205167022126),(1880,96768164479022),(1881,138553095626845),(1882,96768433111086),(1883,1000352268206503408252211290144),(1884,100065758928919),(1885,108202661326189092844003375),(1886,102815948193838),(1887,11142045110595588571147),(1888,932341341542989959),(1889,136345952133207),(1890,2064602),(1891,131955220553809),(1892,106114953125934),(1893,7121285482350571135129),(1894,102264782872600),(1895,102816485367922),(1896,1589801458478759958),(1897,138550679789622),(1898,9298262516566905512115),(1899,842267148361449518),(1900,26296534923593984359268377),(1901,100065759207481),(1902,83568722632727),(1903,103366643605651),(1904,1085496717980688557),(1905,83569393999959),(1906,1040432130646196270),(1907,10551893420373096783894),(1908,86441406191725022686732313),(1909,106393737132171901589258272),(1910,9335110971468507898056),(1911,136343804387383),(1912,1040455772226789511),(1913,1982682),(1914,35365286342613526883942406),(1915,11806758473767282212896),(1916,1917146),(1917,100063678832697),(1918,136351656190009),(1919,74961887183172657987985472),(1920,279807093454708262015361998880),(1921,842272098109997195),(1922,12987642854850899345440),(1923,22199165617246654666798821398578661615709298245771),(1924,134702188167317),(1925,1121496924475957398),(1926,8855473083357954695207),(1927,279803768724178326555694850080),(1928,1040455772025577647),(1929,131957100593264),(1930,1837521980522823709),(1931,14315218390085811142728),(1932,138555109884024),(1933,138553498427488),(1934,2064570),(1935,138552290164795),(1936,128657491755072),(1937,70730241067212231190691978),(1938,11843201539279130247199),(1939,240186664156269352916145717279),(1940,37783396393906147640672288),(1941,138554572750960),(1942,138555109081147),(1943,138552291049550),(1944,623979815212848661163731550350),(1945,1523837),(1946,195611453197918226425913270297),(1947,1044962121572728967),(1948,1094492919233421465),(1949,76171182131335094766903466),(1950,113261375897615),(1951,824258249557745814),(1952,100615582834826),(1953,8376917447770257617167462351634511),(1954,131957099831408),(1955,138554573144176),(1956,113643491624268673533354039),(1957,133603280773301),(1958,9150512902143969075257),(1959,26599578080273431238426646),(1960,1040430481513177223),(1961,93698687838172068329078806),(1962,132503030800430),(1963,139100771664040),(1964,10552249226735435120654),(1965,931005871798895159290219675704),(1966,136355146842232),(1967,128655343992862),(1968,86871888371745),(1969,136355147104376),(1970,16913350842),(1971,138555109621880),(1972,128655344189494),(1973,911200039874571547719789625392),(1974,138554169868318),(1975,7600896314764337471503),(1976,93469629595694),(1977,871584748658219275904130596896),(1978,106115557179549),(1979,1058466323049365638),(1980,864774697848676383),(1981,119859250921496),(1982,119859251167286),(1983,3579078225696647274521),(1984,86871619936289),(1985,128657491427352),(1986,279803768576604378913216659487),(1987,70729023424472431599960202),(1988,8965959893569615552647),(1989,8855473044873370263623),(1990,9150512885652569923662),(1991,9150422813660022513722),(1992,8486367031562886520896),(1993,1581242),(1994,132503232192558),(1995,9298275991627162722397),(1996,9298086840441269624910),(1997,9298122867041077305433),(1998,871584749913088801011032358944),(1999,138554707198091),(2000,1099011915513651410),(2001,138554707132494),(2002,100949475365906288218857486),(2003,106113543676046),(2004,76171292834334578732253363),(2005,128658297012326),(2006,74962256302714915336290446),(2007,1008911880117485601),(2008,9150512868060786516039),(2009,136355146342520),(2010,932345738918355079),(2011,123159932985440),(2012,106115422830749),(2013,123157785501792),(2014,128657894359136),(2015,76171182140359338062487722),(2016,106114751733806),(2017,136351925076083),(2018,74962256293718160435380270),(2019,8486466127797655748697),(2020,1040432681274703918),(2021,123155906789409),(2022,123153423212631),(2023,9298167937122211668057),(2024,138554572169328),(2025,138555109081203),(2026,56524071293056340049674378),(2027,73450730016758360065032392),(2028,8523368657785053610134),(2029,128657893621819),(2030,2398324453952576544793),(2031,9150593984536695742522),(2032,70124486750212318741971080),(2033,69521167570066619963170950),(2034,133051108532248),(2035,138551351525440),(2036,5132056293793704887384777843687570),(2037,34155991687204313848209440),(2038,1139513520800653469),(2039,1499200),(2040,846779546565206150),(2041,9150512907648506642489),(2042,129207314825423),(2043,626471109021814504346476429446),(2044,12987070831177367224352),(2045,792726452680319022),(2049,57128054056024804384047118),(2050,56523849400634521730416654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573367,get4 s2573367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18241a685ab0a3d 0x222c43b86cd0e12 0x3adc48d45ab8d1a 0x3ade0a5888b0d9a) (w 0x25e60fa8b2f12f1 0x31127fec1e114e5 0x3116120867d00da 0x2dfe1188b7f045d)) (q (w 0x3bda7ffc0a304e9 0x6145294ef783da 0x279e4f3823494a7 0x2d0a508c1ed1421) (w 0x32408e41b98372 0x2a1a5a1c1490296 0x2f3c26d8a9f0882 0x3d7a543c3f90802))) (q (q (w 0x3d7e35a867917ee 0x31ca0edc1db0449 0x76c7af8157022e 0x62c0d581bf062a) (w 0x1dac07d83a3153e 0x28fc5e78dc10ec2 0x324c43c89371876 0x2c02880710ec6)) (q (w 0x17c1fc8a87000e 0x123c37041db8802 0x283c3f04a878916 0x101c3704f5f8fd2) (w 0x10ec13a440b8816 0x7b46045001887a 0x18a431287e30fce 0x1c1400986eaa00f)))) (q (q (q (w 0x3d0c237835b0852 0x18b431587590df6 0x4e1b6851f0e12 0x440ff828713bd) (w 0xd3404380ff036e 0x6de1a4814b0202 0xd220ffc2551b2d 0x14c454e4287911e)) (q (w 0x7b45cf81a515ce 0xb2c3f6435b83d6 0x3de440444298ffe 0x30fc0f88b82911f) (w 0x8543258aa493bf 0x2e0e5bf8760954b 0x1d7a7a1c241043d 0x40263498f798296))) (q (q (w 0x2bb2805c24d18d9 0x7bc2c546778cee 0x10c47ec500d877e 0x243c18189ee9fb3) (w 0xc2461c834aa01f 0x30e6036900f0602 0xeec74a50118482 0x52418085129d2b)) (q (w 0x2852289c241201e 0x405645d9013876e 0x2712376c6ed0b61 0x38c2397c00b0e5e) (w 0x30a472546778cee 0x40661dd887ca02f 0x108480dcc8b0e25 0x33e280ec06d0482))))) (q (q (q (q (w 0x125c4e34cf98592 0x8c40de872ca03f 0x2a44482502183da 0x5746134a918596) (w 0xe9c52750238592 0x3902527c10f0226 0x101c1d750258182 0x409e20a8082880f)) (q (w 0xae2802c2412009 0x3ac2814c2db04c2 0x2fda815c2370482 0x1a1247ac0cd11ea) (w 0xacc13685331bd6 0x379c1b185a69bd7 0x14d45ee86190b0e 0x37ac6bd8e770ad6))) (q (q (w 0xabc1368183107a 0x379e039805303d6 0x7fa6f5cec70edd 0xacc7f88d97041e) (w 0x35a66b4822e83ff 0xacc1308de703fe 0x7fe11381eb004a 0x35a6130883d1ad1)) (q (w 0x1e3c3e0815d111d 0x9b47794d97985e 0x3f967f2879a9bcf 0x3f942498e711f45) (w 0x267c34288651416 0x195c327876b185e 0x379405a826d0cb6 0xb407780dd055e)))) (q (q (q (w 0x21963b78bc501d2 0x1cb44cfc64f0d09 0xacc13688650ec2 0x3bcc5e282af1bca) (w 0x267a432c65904da 0x3b41368de7105e 0x383448d482f90ca 0x2052617c7bb1006)) (q (w 0x20826f3c8690482 0x3b9c3dc4d059a0a 0x383636a86930696 0x38626bbcd770f81) (w 0x3bca4c9cee71326 0x3b54130845d09aa 0x8d222ec26d0c9e 0x219415981eb03fe))) (q (q (w 0x20bc04181ff8c9e 0x14cc65686849dab 0x3fc603687c29f47 0x2f742a7864f1f45) (w 0x3bcc2b58af097bb 0xfc2578c64f1bb2 0x30bc70686f51bd6 0x15c1d683e919ae)) (q (w 0xc5c5788c7d0426 0x195c05a826d0622 0x16440ff87610c9e 0x20bc32d86591daa) (w 0x2f7430c4af190ca 0xacc157826d15e2 0x1d7a157c45d0cae 0x16441f48cd71b32)))))) (q (q (q (q (q (w 0x7fc3b082af03a6 0x195c05a865b0cb2 0x7c434241ff905e 0xabe327886504da) (w 0x15ac0c482150621 0xefc2c3812b0a66 0x98413682af133e 0x3e7a157c1ff10ca)) (q (w 0x4ac299854f06fa 0x2194159826d077e 0x1a14157864f03fe 0x32b20ffc26d0c9e) (w 0x186c40a42af83e2 0x1a160f6858488bb 0x2142417cedf0019 0x1572432c8490c3a))) (q (q (w 0xe44395499f86da 0x242478586de95e3 0x3a0c3ab80a110e6 0x24261368a79153a) (w 0x11d20dfc1bf1aa9 0x30be2498bdd8182 0x355602a8f0702a1 0x1d825e1c19f1785)) (q (w 0xf641ff4e0d834a 0x3a9c5854ed58802 0x15142b841ad835a 0x15c60ff82bc8a8b) (w 0x209c585c61d103d 0x39b61368e6c9e0f 0x34488805515f5 0xa541318331016a)))) (q (q (q (w 0x205c24882272052 0x195c412865d1036 0x373a131cbd114e2 0x824131818905ca) (w 0x2942978a7117a2 0x39b4412865d1036 0x2e6a131c6510cae 0x6240d487a5066a)) (q (w 0xb0416d82bf0506 0x24465698ddd01ba 0x89c401826d04c6 0x205c2488651104e) (w 0x195c412865d1036 0x200c136891084c7 0x2f42488c827044e 0xa0c0c487a5066a))) (q (q (w 0x89c40182c105ca 0x2c2e2978b0a9b9f 0x39b6413826d1466 0x39b40c38b0b1211) (w 0x209c1318911014a 0x206c40b84910ca2 0x98e32b88250cba 0xbcc488c3671725)) (q (w 0x1b342f088f90df6 0xcc472589490312 0x2945e88317066a 0xa0c3d2816904da) (w 0x1244131878905ae 0x209432e881b102e 0x200c32888270cae 0x160457d4b0b844e))))) (q (q (q (q (w 0x14c47bf881914e2 0xb4074854f0f76 0x6740e68a6f016a 0x3774113880302d2) (w 0xbee4ea82fa9c97 0x2c2c6ee88111c96 0x205c24882630f12 0x1944113865d1036)) (q (w 0x336a131c657104a 0x3bc15f8a4d0876 0x98c328882704da 0x392e21d84d49617) (w 0x3e426e84e31032 0x89c4018bd1062e 0x373c2a38cb49cdb 0x37240708a33057e))) (q (q (w 0x29473687891e72 0x209c41282631616 0x194432e826d1036 0x17c445442638cae) (w 0xdf45928433082a 0x38472e8a669617 0x3458580a50f32 0x3eca070c26d17fa)) (q (w 0x344708e290a5e 0xa3c5b048e190de 0x10043ab8547173e 0x8240288055082a) (w 0x23845e88a710ffa 0x1dac41584910e82 0x1944136848901c2 0x42c55540e18cae)))) (q (q (q (w 0x2d40c482e50f0e 0x1dac5378b9f051e 0x291c3ab83670a8e 0x15420184150802) (w 0x9b43fe820900a2 0x2c2e136831517a2 0xb043c3884119a5 0x188c5cf80d31992)) (q (w 0xc5c13681a512c2 0x14bc484462397a2 0x11ac31189db1c4e 0x29c45e8820904da) (w 0x10fc07384868c47 0x23843cc484186fa 0x34420876b0c46 0x38432b86511616))) (q (q (w 0x3863b786570e82 0x405a311c7fd0629 0x2f4431183170806 0x1ff6250816904da) (w 0x332471b81bf057d 0xc5c4a485e11083 0x345388bd10412 0x9b425082d70ffa)) (q (w 0x9b442047fd82d2 0x21065e88a710412 0x1d9c32b87fd0ef1 0x26f2070c76f01c2) (w 0x29bc2a780250b76 0x16423fec1a90702 0x55c0b4875b1362 0xb453748e18ece))))))) (q (q (q (q (q (q (w 0x2f346ed4909805e 0x100c2c08b0b8a3e 0x9441583ff0802 0x377416080dd01de) (w 0x12445854bcd9212 0x1004201876b0b02 0x68c01381ad187a 0x1d9c5e682bf033a)) (q (w 0xb04136877911c2 0x20443fe85311bba 0x38448486510cae 0x89c32e82630ede) (w 0x2a7c309857281c3 0x2f420d6c8f90a9e 0x98e2ed8e290c7e 0x1ff66ee826d0a62))) (q (q (w 0x3a0c408c5810629 0x10040d687fd1416 0xac077802507fe 0x24246ee800904da) (w 0x20461368810835b 0x20442ed860b1c51 0x6a420087fd0aea 0x9b40d682bf004e)) (q (w 0x3e220d6c9091bba 0x18fc18747fd804e 0x98e13682629023 0x23e42a7861305f5) (w 0x89c13682630a62 0x207480f882485f7 0x8240c488f905ce 0x1d845388bd113aa)))) (q (q (q (w 0x1eec0ae82fb0e5a 0x3bc0748789102e 0x24241368a6f01ba 0x200c41087fd1bba) (w 0x22547a142fb844e 0x34ac14c81d314f2 0xc5c29588888533 0x62441c8b9b1c52)) (q (w 0xb0441285550532 0x89c4018241103a 0x38ac19a87a48533 0x31d441388350506) (w 0xba4327881b0312 0xa6432c82dd0c2a 0x37741608909000e 0x6740c588031042))) (q (q (w 0xbec0d481a30ec2 0xa660708227035a 0x18140e98ca90e9d 0x18fc4128ddb0aaa) (w 0x176c71485e10c1e 0x1d8440e82990a62 0xbec0c581a30352 0xb040d688211006)) (q (w 0x38413682271bba 0x19a41048ede835b 0xbee24b89488533 0x1b543848c351dd5) (w 0x109423887030df6 0x363c331863f05e6 0x318455c4471862e 0x291c3b58def08e2))))) (q (q (q (q (w 0xa3c05a82630a62 0x3c4c5cf8af517a2 0x11c43578dee88e3 0x32741318531148e) (w 0x154200836716c2 0x100c10481f100a2 0xa3c5cf826d0c46 0x1874406426397a2)) (q (w 0xc52311c81508e3 0x2a72131c26d04c6 0x1004471853108fe 0x151c5f481888d5f) (w 0x15420086af033e 0x29c4565820900a2 0x6fa131cbd104c6 0x38a20dfca710412))) (q (q (w 0x1abe13685db0c7e 0x98c15f81bf0571 0x2e7a0dfc26d17a2 0x98e54e86af15ce) (w 0x1abe2c0807d11c5 0x2e7c1ad819f03ea 0x62433480e3152e 0x34420829d0532)) (q (w 0x6fc5ce882f04c6 0x7d429786ae86b7 0x204c52e87868d5f 0x222c43b86cd0692) (w 0x30740ab8f790d1a 0xd8c35789d900be 0xac43078a690bfa 0x18fc756835b0582)))) (q (q (q (w 0x26414c85e1053a 0x34c420866901c6 0x98c54b800d0ed6 0x2e7405a882f062e) (w 0x89c0d68769037e 0x355204cc0e104da 0x29c41368c3f00a2 0x224433e40e1801a)) (q (w 0x6fe0d38b78835b 0x1e41bf83b10801 0xd6e036900484c7 0x146a152c2a50cf9) (w 0x124428f460f8922 0x20be0368c8a8d5f 0x1cfa15bc571056d 0x2d2a2b8c3610862))) (q (q (w 0x3a40aa473f86da 0x68c3b0484180ea 0x224676f81549113 0x135c44ac13502a1) (w 0x3a841a0843b01e6 0xa640fa48e18f2e 0x14c400681a50cd2 0xa663cb8ae7153a)) (q (w 0x5660ac806d0259 0x55c4288f9b15f5 0x1f340a880d914be 0x135c413883702b2) (w 0x1ecc7508c9d1c02 0x79c1948331102a 0x74c05a818b0312 0x1443cb8bd10412)))))) (q (q (q (q (q (w 0xa640f5876100aa 0x2e7c3b9861d033e 0x79e3cb8ddd0572 0x54407e817510a1) (w 0x3a0c26b864901c2 0x2fa42ed8bd11206 0x13fc25c8bba81c3 0x2bbc47084d7026a)) (q (w 0x8240058ea10682 0x2fa454e802100a2 0x14c42ed8757044e 0xa640f5805503ce) (w 0xae46ee8bd1173e 0x56404c40218f2e 0x135c3d388070f7e 0x89c01083390c92))) (q (q (w 0x79c29885db01c2 0x82402880550ec2 0x187431481d303d6 0x2f4405a818b0ee6) (w 0x2e7c15c82990016 0x1e5c53887971bba 0x38653887968043 0x276a07ec61d0ef5)) (q (w 0x1c3fe89d513b2 0x56601082b10f2e 0x5640f58ff70019 0x1db20f3c0e10f2e) (w 0x79c4ed8def1c02 0x1e5c07087730c52 0xa667f485da83cf 0x201c421816305f5)))) (q (q (q (w 0x13543d388291f06 0x1e5c2f085d10c92 0xbee19c832f062e 0xd2424b8e8f0d99) (w 0x3e0c403884302c6 0x1daa0b1c7a71052 0x12e636686fb08e6 0xd244028afb1011)) (q (w 0x13e40ab882b0972 0x10940b184d702a2 0x15414c82fb05e6 0x3b4071800d00a2) (w 0x18a4197833903ce 0xc5c05a82c10ee6 0x8240c482e505ce 0x3840ac8bd1052a))) (q (q (w 0x136a0b1c0210f2e 0x199c028805511c2 0x1e5c5e8820901c6 0x10ec07940e39d42) (w 0x15426c40f38882 0xbcc7278a6913b6 0x222c0a5805f01e6 0x3db40ae83490d9a)) (q (w 0x3a843cd881501c6 0xb9c172816305be 0xc5c14a82090312 0xac4070815917a2) (w 0x1dcc30e8797016a 0x1e5c5ce80210582 0x1fb4315880c8043 0x12447ed8fde81c3))))) (q (q (q (q (w 0x10aa071c5ff0ed6 0x8442f40f38d46 0x56614481b88043 0x58e3d0862b0f59) (w 0x19140288c0f0019 0xc3c18a8e2f02a2 0x55c32a891f0856 0xa66492876683cf)) (q (w 0x217c3cb865303cd 0x21420f3cd491df2 0x327c30e881502c2 0xb7e0058cc88563) (w 0x3f8a172c5eb0bb1 0x78c62c42f38012 0xbee0b5897083c7 0x33e21bdc35f06f5))) (q (q (w 0x344c34244b982ba 0x56e55e815a89b3 0x3dfa3d3c0071125 0x2c4ef47ad82be) (w 0x20a60b0901c8f7f 0x8c2145c4a10515 0x17fc05248e183da 0x1c560738714814b)) (q (w 0x9da471c06f1e05 0x12b46e94277874a 0x11cc04b8606874b 0x23e676987e2812f) (w 0x3bd2481ca6909a9 0x387458c8607002a 0xfc5fb4015807e 0x8542d249d9800a)))) (q (q (q (w 0x277e03c8e468b4b 0x21ba52ec0d71a9d 0x5f252fc8610c3a 0x3524187832f0ca6) (w 0x2bbe0a88d49123e 0x11cc06090070fb9 0x843cb85dd084a 0x1bec0068f63092e)) (q (w 0xd244a486cd0bc2 0x3e0c7b184971e42 0xc540f5831703ce 0xc3c197802108a6) (w 0x24fc4e24af59a92 0x2bbc03d807515ea 0x7ac6a487970c9e 0x22412f493f862a))) (q (q (w 0x3fc153827f08ae 0x125c06082cf1402 0x1d1438186c70d06 0xcdc4bc40898df6) (w 0x8449f830f062a 0x1dba12fc46b1a92 0x1b3437d84731d86 0x124457d44578692)) (q (w 0x130c4098913127f 0x244c77e84569227 0x2d40b984250c9e 0x5540a884db09ae) (w 0x845bd8b2f00aa 0xc5c12f863103ce 0x3524187832f066e 0x11047914457862a)))))))) (q (q (q (q (q (q (q (w 0x7ac52e800d01a2 0x97c3cb831508ae 0x18a4429425f9df2 0x97e12f885e88af) (w 0x244e0c8855513e5 0x2d624bcc6551a91 0x25b41a94aef8922 0x25b63278d4886a7)) (q (w 0x1e47d64af58ef2 0xe0447f87490392 0x1c0c36a89f68e93 0x364c0a548ff99ca) (w 0x2c2e010876293ef 0x1ed2597c651101d 0x8e40dc47358e6a 0x2d2e494860e8373))) (q (q (w 0x2d863dc8b710f81 0x2fda4ddc0cd1375 0x26443b04015802a 0x352424888b69323) (w 0x2eac3e04b7195ea 0x25e64bc876696f7 0x217c0f38b3311fd 0x843b18b7112f2)) (q (w 0x25e457a80211df6 0x1a4c363801491ff 0x10946728a950e06 0x170430385e10bba) (w 0x217c17e81e70f2e 0x25e458582cb019a 0x5c13e401595ea 0x2bcc58c8475007e)))) (q (q (q (w 0x1b1c37d834917ee 0x1d3c3a286d50d26 0x79c3cb85c1002a 0xb2c066885f05fa) (w 0x3f3457a89791616 0x23fc6a484f915ea 0x79e4a58904802b 0x5612f80150ebd)) (q (w 0x3be210ec21d1c39 0x5ec08b4015802a 0x6246cd8c5e84bf 0x23fe43c893884fb) (w 0x10ec2ee88111a91 0x3be43cb80150ed6 0x2c3463a481190be 0x326c657837d000e))) (q (q (w 0x305c1fe49799942 0x9b44cb4af590fa 0x65c3b040218042 0xe6e1cd85449617) (w 0x15161b686751c89 0x1e3233ac053179d 0x14742498f9b09c6 0x40825b8c46b0a3e)) (q (w 0x2c6a5cdcc69141a 0xb5c3ff4bbb8b4e 0x7246364bcd8f0a 0xc7c3b64be998be) (w 0x3b1c3b287670ef6 0x7960f28b7e863f 0x2ff621f82710bbd 0x1dba57cc1bd15f1))))) (q (q (q (q (w 0x2c03f431f863e 0x9ec0494c598012 0x9ee15582a90127 0x1f5239ac7350f95) (w 0xb2c43344298852 0x230a630c7e5101e 0x3a244074c9b85ae 0x200c40588130f0e)) (q (w 0xfa44874c9f9012 0x340c3b7490f99ae 0x25ec0e28b9e9943 0x187c3c64197832e) (w 0x32a671c87c092f7 0x1e244128f8d138d 0x209a65ac81d1042 0x1b44104cc989c6))) (q (q (w 0xb3c7444cf98f8e 0x64467789ca9a27 0x332440c4cef99d6 0x34ae1388e789993) (w 0x115e0c884571395 0x156a6a7c2cb1439 0x3bcc408826d08ae 0x320c2c54457932e)) (q (w 0x3cec5c54c838b06 0x26926aac3bf03e2 0x11da38ec3f30e3a 0x20824a7c2ab129e) (w 0x3343e14d939f16 0x189c3f34dc98fc2 0x31043f547e78faa 0x373e06087909883)))) (q (q (q (w 0x37be5c884730fc2 0x3c7228bc5170edd 0x10344014e2b8c9e 0xf0451f4e37901e) (w 0x1e8431087b29c73 0xf361e68bac8f43 0x11bc6728d5d1b91 0x35762378b3108e6)) (q (w 0x103440e8d711049 0x259c5c84dc98b62 0x38ac46649679756 0x391e03c9018919b) (w 0x13a2727c16b02a1 0x13a628d851f0812 0x39763bf82d70f95 0x27fa098c38f0261))) (q (q (w 0xe3e1b984150be2 0x1daa2f8cddd12b9 0x257624484911ba6 0x37146f882651ad5) (w 0x155446d8e4493ff 0x1dc46c2876891b7 0x1b247af4dc58ec6 0x39b622b8a908d93)) (q (w 0xa5e08b82970221 0x1d8273cc2571021 0x89c3b14c6d98da 0x366e6cd87609d13) (w 0x153a747c9090709 0x3ab60cf8b9f039a 0x16c229dcb310a75 0x14c6094ed38482)))))) (q (q (q (q (q (w 0x3bae3e8893907fe 0x1d6a77ac37317c1 0xba4729415d82ba 0x84c1058dda9df7) (w 0x3986730834c8427 0xd2428e81310a35 0x1a1c36687090696 0x4c618e868b1116)) (q (w 0x353218eca3f011d 0x75433546878012 0x75616182c71896 0x11ca12ec0c704b9) (w 0x1a2e37d89470b92 0x99e3cb82671021 0x120a580cb011b59 0xd926a6c433094e))) (q (q (w 0xd92781c399157a 0x1d82791cbdf0732 0x10ec5a74f3980f2 0x3de64808aa29e77) (w 0x11e02383cb17a5 0x14c028891507d1 0x169c2be8bd48797 0x3d2a2becb3b07ca)) (q (w 0xca463249158652 0x160c479858a97a7 0x2f561df8c5a91e7 0x3052609cc1306fa) (w 0xd92308c5490c22 0x193262bcc571af2 0x2643cb4c658c16 0x361c5954d7987da)))) (q (q (q (w 0x282c2dd80251bca 0x6a41c08c11153e 0x32ea595c3bb15c2 0xfb404c8d790776) (w 0x361e22c81109af3 0xc9642d83250f55 0xada6bcc0091af1 0x2647794f4b8c26)) (q (w 0x16426bccd7907da 0x3dfe11381571f6a 0x20b442c86af108d 0x860108ef2905b) (w 0xaf415f81cd178d 0x271e4e3878e9f13 0x85e02e82170b05 0x2b421edc3db15c1))) (q (q (w 0xf841ed4f8b8766 0x3e366bc8e2a87b7 0x27c27cfc2c11699 0x282c3cb49f1804a) (w 0x38ac04c8de50576 0x3e341bf80ef07da 0xaee7c68c370c2a 0xd341a482370431)) (q (w 0x18560778c3c8433 0x361a7c6d01b0a35 0x167c6324d8788be 0x12fc7d54c658aea) (w 0x38e42e8f5d01c6 0x403c42ec3090a25 0x3e8e42587c10fea 0x3e347ef885d1061))))) (q (q (q (q (w 0x17c5188fa30ebe 0x403c3e5485d8ec2 0x1ad4493860f0ffe 0xc043db4fab8442) (w 0x1de424889751f1a 0x3cec61e49759f56 0x1e5c04c885e9f1b 0x10645e74fad87da)) (q (w 0x2b861dd841995c2 0x2647d9c6511261 0x2b861f68ae11de6 0x3eb27dac26d10bd) (w 0x3ed44084ae195c2 0x194c7bf4fad8f2e 0x3f6e12088809f6b 0x12ee5ef8f8d0975))) (q (q (w 0x3f6c11b8e6f0ec1 0x147c38689b30b66 0x11640778a5897bf 0x116615d88ad097a) (w 0x154c2aa8c1111a5 0x23344758bdf097b 0x3ed47f784bb115e 0xe7c329845901ba)) (q (w 0x3eb457082bb0912 0x12f445744598806 0x2f7a25dc8cd15c2 0x233447584bb0922) (w 0x1dac7f78ae1115e 0x25743bc44bb9efe 0x116461b84bb0576 0x329476944bd8806)))) (q (q (q (w 0x2852456c76103e6 0x1e472384011222 0x1c3437d89b3115a 0x3fbc25e851f0e12) (w 0xeec7bf876b000e 0x100c22c8c370976 0x2b843b787751f5a 0x22b6477864c897b)) (q (w 0x17c03b8a3112e9 0x22b426e89632032 0x26d42cf8e6f0ec2 0xeec3b784bd0422) (w 0x2b8415d8f7f0976 0x1dac7f784031f5a 0xcac3298459186e 0x84473988dc8423))) (q (q (w 0x14cc78142119f5a 0x325404c84471656 0x35e461b80ef14b2 0x3eb400483ed0422) (w 0x198c20b8a8a8423 0x296464a8099088e 0xfb46bc80ef06fe 0x3c7415d8009044e)) (q (w 0x8467d6821115c2 0x2a7474180a11739 0xfb404c42bb84da 0x1914454857c88b3) (w 0x7c423f84310b0e 0xeec42b84db16e6 0x12f6334800c8977 0x84425d8b5509b5))))))) (q (q (q (q (q (q (w 0x11643cb8ef30776 0x15f6108800c8977 0x12ec5c584bb1dbe 0x355225dc4590f2e) (w 0xf9449c8073204e 0x14cc1888d530c8a 0x4ac75584310b0e 0x215c26d8b7303e2)) (q (w 0x2f0c29946698776 0x13ec052884c90af 0x2e541a0886b159a 0x215c2c1815b0c96) (w 0x28c6d381891e16 0x136c26b8bc1001a 0x19a425e81e9044e 0x84477983bb0976))) (q (q (w 0xcac0adc4590f2e 0x20442ba8ab68657 0x1166195826f0882 0x116425dc8ed0571) (w 0x56c71584410bba 0x1166195826f1022 0x258432980a511d5 0x24c4466826f0422)) (q (w 0x18f463244bd82b6 0x844533852f0bb6 0x12f40f982091022 0x56c13784591262) (w 0x826108800d0656 0x17742c386470975 0x38ac22083bb11b2 0x824006826f1022)))) (q (q (q (w 0x237222cc21102b6 0x116622c84bb82b6 0x21b477983bb1c41 0x56c10484590f2e) (w 0x28c44ba876a8413 0x17c0388bbd0ec2 0xdd443e88a918b6 0x58c7de8167014a)) (q (w 0x13f44b1850509f2 0x20440708f651eba 0x56c7158211044e 0xcac47b84dd077a) (w 0x21747d540e18412 0xf2c2cb89251f46 0x1374715850509f2 0x1cc3b0807100be))) (q (q (w 0x1dac1de80510b0e 0x1d9c70b8f1d02c7 0x89c47b80e11aa6 0x2374195820902b6) (w 0x2847fa40e182b6 0x38425d857d02cf 0x1d9c61281628413 0x3c744b190190732)) (q (w 0x12ec0ad822711ee 0x388c52341638412 0x21b42998cbb0776 0x59c1048e9502c6) (w 0x12ec070815b0776 0xdd454f83f882c7 0x258c27c8fbd014a 0x38ac7ae8f6511ee))))) (q (q (q (q (w 0x3844c182b302b6 0x204413784bb0422 0x9bc00681630f2e 0x8440b187971022) (w 0x1c0398a4481c3 0x58e753848482b7 0x59e1f083e50b7d 0x68c0f08249045d)) (q (w 0x2a8c63e8c548413 0xcae6b387608423 0xf2e4c386430621 0x23d21f2cadf0ed5) (w 0x152a22cc36700be 0x69c65782330b7a 0x135431e8b108977 0x12f62208a850bb2))) (q (q (w 0x32e22becd5b15bd 0x69c72d45978056 0x2c0415e45bd995e 0x7346d646478352) (w 0x73c2b941cd8a96 0x8745fb43a98752 0x1b5434986c7069a 0x122424883e4843b)) (q (w 0x19f44948baa87cb 0x21367df85848cd3 0x177242bc4d91b79 0x3242eca0714d2) (w 0x11fc640486b995e 0x7ac62748ad9926 0x3246ccd9f11c6 0x1dc03889d118a6)))) (q (q (q (w 0x1af606d86bc91db 0x3f5a477ced506c9 0x2ba2488c361094a 0x23b4586492595fe) (w 0x23be1be88ee91db 0x1a645328a130e59 0x24a60b78c208d33 0x3a0a49cc1731b6d)) (q (w 0x2d40aa497584ca 0x1e3c4f9884e9427 0x1b6c2174a458fbe 0x95c61346db8d76) (w 0x7b442b4a47859e 0x1e5c7fa8ef290af 0x24d674a893494cf 0x2a761b6849108e9))) (q (q (w 0xeb426e898b07e1 0x158a4c5c4db09aa 0x158e0dd83930c02 0x1cb21e9c3d311cd) (w 0xaa2300c02b004a 0x125c5ee48e7859e 0x2b8617482b895bf 0x21b2236c46d07e5)) (q (w 0x2582574c79718aa 0x694052428d851a 0x41d749618346 0x1a74374837116a6) (w 0x13bc10186b9175a 0x147c28e8acf0932 0x1b4c3ac89b3124e 0x80e20686cd0da2)))))) (q (q (q (q (q (w 0x1e5c0708fff1fe9 0x2dcc00643719de6 0x7240de854e875f 0x29542098c04837b) (w 0xc341078d2e8827 0x1a760d2822f1be2 0x1d82374c9d9028d 0xd841c742298452)) (q (w 0x24b412982aa871f 0x3be2129c2230d62 0x27665c28a3f1876 0x1dda57fc6010ec1) (w 0x138435c4b019a4a 0x141448b46b989be 0x2cae6448776922f 0x3d4a5cac4f91bf5))) (q (q (w 0x4b434681d3125a 0x29125d6c1910296 0x331c423884b0aaa 0x39c46c94a45909e) (w 0x1e5406087e4977b 0x28b651687de9787 0x88a5eecdb30a35 0x24b40c68e1d036a)) (q (w 0x63634786b30d1a 0x284a0daca3902a9 0x13e426a4a1380be 0x177e2ef877697bf) (w 0x173e212852b0b9e 0x7b462890211a7d 0x20444808796980b 0x1dda3cbc00b0012)))) (q (q (q (w 0x1a1c3bb4c099812 0x18fe31f89dc8d0f 0x9c42ed87570e8e 0x30de55187609823) (w 0x313e3c9861d0f35 0x3694429c61d10a5 0x1e1a629cf0706da 0x5743af4c5b8216)) (q (w 0x2d9c2fa8fa082bb 0x31961248dc28beb 0x134e1de84ff09a5 0x1f2a4c3c9870eed) (w 0x10ec3bb4c7d9b22 0x99613287768877 0x1dda134c2690eed 0x176c3bb45f38be6))) (q (q (w 0x17662ec87768bb7 0x1dda2eec5dd0eed 0x17042fb452f8a5e 0x17ee2e085fa8bef) (w 0x14d2480c9010eed 0x174c3bb45358b82 0x175e2eb87768ba7 0x9d22e8c5d10eed)) (q (w 0x170422342758b82 0x17ae2f58776888f 0x1dda305c60b0eed 0x10dc3bb44338866) (w 0x10e621c8776886f 0x1122222c5c10889 0x11043bb44498b82 0x10fe21f87768883))))) (q (q (q (q (w 0x9e22eac5d50eed 0x9b43bb42798b82 0x17b62f6877684db 0x1dda138c2710eed) (w 0x28fc3bb426f84de 0x288e2e08a22947f 0x1dda299c5c10a65 0x2c443bb4a85950a)) (q (w 0x2b5656a87769623 0x1dda565cacb0eed 0x2adc3bb4a6f94de 0x2d9e5b38776956f) (w 0x1dda5aec5c116b9 0x2d7c3bb4b6b96d6 0x22c6458877696bf 0x1dda3aac7550eed))) (q (q (w 0x30043bb47578eae 0x2da65b487769803 0x1dda49ec93d0eed 0x300c3bb4b299652) (w 0x30c661887769807 0x1dda231c4630eed 0x303c3bb4c25984a 0x32266468776981f)) (q (w 0x1dda149c2930eed 0x17bc3bb46bf8d7e 0x323666587768bdf 0x3d264ac5c1192d) (w 0x1d1c3bb40f58b82 0x325e2e08d568e8f 0x1dda652cd190eed 0x28cc3bb4985930a)))) (q (q (q (w 0x2c1658287769467 0x1dda65ccdd30eed 0x37743bb4ccb9ba2 0x29e653c87769a33) (w 0x1dda692cddb0eed 0x2dbc3bb4b9f973e 0x3206640877696df 0x1dda69fce010eed)) (q (w 0x150c3bb4d559c5a 0x355e70b87768a87 0x1dda6adce250eed 0x380c3bb4d919c52) (w 0x36ce71387769b4f 0x1dda45ac8b50eed 0x3a6c3bb42df85be 0x370e74c87769b6f))) (q (q (w 0x1dda6e8ce830eed 0x3a443bb4c3b9876 0x376e72f87769ba7 0x21b26eecfa10eed) (w 0x3ea43bb486d8b82 0x2bf62e08afc9c03 0x1dda411c8230eed 0x11443bb4bcb9796)) (q (w 0x9de2e0827688a3 0x1dda4bbc9770eed 0x307c3bb408f811e 0x21fe43f8776983f) (w 0x1dda268c4d10eed 0x20e43bb4d119a22 0x27f62e089fc9073 0x1dda502ca050eed))))))))) (q (q (q (q (q (q (q (q (w 0x390c3bb4a6d94da 0x29c653887769c07 0x1dda36fc6df0eed 0x263c3bb42e585ca) (w 0x34a66948776931f 0x1dda0edc1db0eed 0x17043df4bd197a2 0x26604c87768f7f)) (q (w 0x2e125cecb9d0eed 0x17047f24b858b82 0x1ff63fe87769c2f 0x1dda581cb030eed) (w 0x2ffc3bb49099212 0x32ee2e08cba97ff 0x1dda710cead0eed 0xc743bb4e239c96))) (q (q (w 0x1f9e2e087e6863b 0x1dda4aec95d0eed 0x2ff43bb4e259c72 0x34ae695877697fb) (w 0x1dda2f8c5f10eed 0x3a3c3bb42138426 0x65e0cb87769c4f 0x1dda1e5c3cb0eed)) (q (w 0x2f4c3bb4915922a 0x25d64ba877697a7 0x1dda62bcc570eed 0x21743bb48ed91da) (w 0x22b6456877690bb 0x1dda1d2c3a50eed 0x29f43bb4e299ef2 0x35366a6877694fb)))) (q (q (q (w 0x1dda716c5c11ffd 0x1704533457d8afa 0x2446488877694cf 0x1dda15dc2bb0eed) (w 0x36a43bb44bd897a 0x38e679d87769b53 0xdc2574c5c115d1 0x27fc3bb43718b82)) (q (w 0x27fe74987768b83 0x1dda608cc110eed 0x3bf43b345f58bea 0x390e0fe88e88eef) (w 0x130423c83a70061 0x2e8c18643a7920e 0x37f42998e2888f3 0x31447fe818911c6))) (q (q (w 0x10ec4e24e4783da 0x10d432285149c97 0x237c09a8a990a42 0x2a8c62a8dfb0146) (w 0x39464387971c52 0x10d66a8800d1aa2 0x10d44be8d5111b1 0x1bc0f788e4886b)) (q (w 0x2bc42d74521800e 0x10446f04af18b62 0x397e2068ac09bc3 0x20ba638c35f18e1) (w 0x1d43b04e6f8482 0x5d40b984529d07 0x3ba42498aac82eb 0xd8c2338a4e955b))))) (q (q (q (q (w 0xa5614a82f49d1f 0x12047758433082d 0x3a461db84d085eb 0x215a749c857175d) (w 0x63c35b4e998a5e 0x2dfa0c7c23f0ab2 0x1dba0f0c18303c2 0x195428b423f82ca)) (q (w 0x343c7314b7f972a 0x2e5600681850356 0x177a079cbdf01e5 0xa7c78480b3013a) (w 0x27c6ab409d88d2 0x180a14fcc891656 0x3c8c6fd47298e52 0xa041934c899066))) (q (q (w 0x38c47ed82050376 0x1b542068aed0cfa 0x2eac38689b30e26 0xa4404d82748377) (w 0x183a148c30f027a 0x69c68e46898d12 0x43a68ec0090312 0x69c11a40338066)) (q (w 0x20d440d4e6380ea 0x3a6e771876e906b 0x193c72c86990a69 0x3234cc651034a) (w 0x3ab60f68ea79cc6 0x3ab429a85bd0019 0x396c03d8d209d5b 0xe14697889c9cb7)))) (q (q (q (w 0x26c5d181bd0a16 0x8bc6ba807b1646 0x7b43968aa318aa 0x3ab40048e5b0a6a) (w 0x194434c80f50caa 0x142e3b0864f0ca6 0x3d5c1158ba31121 0x142c0cd81a7001a)) (q (w 0x142e3b0869901ea 0x1a66188822b1121 0x206a448cc510311 0x4084448489d87e2) (w 0x3ab603d883303da 0x25f465f81710d3d 0x1cb434c8ea69da7 0x3b4c4b4883303da))) (q (q (w 0x23844194699844e 0x37f441946998d32 0x14d2194c3290312 0x8ac18848e19c8e) (w 0xca403a88e11a42 0x20ca194cead0d32 0x17ec30c469983da 0x29dc1c2866306c2)) (q (w 0x53c0e481bd02de 0x84459181891ad6 0x14d46978aa318a2 0x1bc03a8ead1a42) (w 0x1a64194850b045e 0x66c115889080eb 0x844419407580ea 0x408441943318662)))))) (q (q (q (q (q (w 0x1d457483310312 0x1d8403ac50b0652 0xcc65a58e9e8653 0x1352285c1fd03bd) (w 0x163c78045fb89f6 0x256430444e389c6 0x22a234cc4730b1f 0x1d9a1c7c38f076a)) (q (w 0x10dc1b2415d82ba 0x27c476a8535153e 0xed601285511416 0x1daa2a8c4fb11ed) (w 0x20cc21b489188ee 0xb450589f1082e 0x38405080fb004a 0xb4505896c91c3))) (q (q (w 0x38405080fb004a 0x2d2e7e7886e92d3 0x3b042dc830b0c99 0xac0038e6b1ace) (w 0xc442d1864c8b73 0x1d9c50e87629acf 0xce40bd8ba10582 0x2d46ad8d67062e)) (q (w 0x359e40882570b22 0x359c3f6842901c5 0x18ac2ea85b90ec2 0x105445e8d491022) (w 0x3b5400f8085086e 0x14c420084cf13e2 0x3ec012802d1416 0x16444b480e10142)))) (q (q (q (w 0xb4505883311c2 0x38405080fb004a 0x16e6554847281c7 0x38c43088490922) (w 0x1dac21280b50b22 0x2384012802d1416 0x28407d89f10806 0x1dba071c96901c2)) (q (w 0x1bec2398ec311c2 0x10943b589690e12 0x19544324d67816a 0x359c3bc8fcd0a3e) (w 0x100c4708a0b0ed6 0x3ec012802d13e2 0x38c4b480e10142 0x3ee41a98dcc92d3))) (q (q (w 0x2b408286551eca 0x25a40ab8fcb183a 0x2384003808501c6 0x282c20084cf1daa) (w 0x28407d8025005a 0xb401583b501c2 0x38e07080a101f6 0x1b621a9c7330ec1)) (q (w 0x108c4f848e181c6 0xd8407080fb11c2 0x284071844306c6 0x2386782876e8847) (w 0x194476249698e12 0x38e0718423183b 0x24c2211c8c708e5 0x161c4da859f0626))))) (q (q (q (q (w 0x1a3c5588f0c8627 0x1642463c14b135a 0x231e02f88c70caa 0x1f2c0c885550d6d) (w 0x231c3da87c30f8e 0x24740e846b780be 0x26dc35b823707d2 0xd941d083130312)) (q (w 0x6c4201858d07c6 0xfe42c385d70ec2 0x28341c7807300a2 0xc4e219800d077e) (w 0x231e609852f1925 0xefc1d18c170b0d 0xe8e03e88931146 0xc4a558c0a113d1))) (q (q (w 0x28405a8ab10746 0x11fc06f88c70866 0xc4e07080e308f6 0xfa43b389a71a01) (w 0xb04178864f0b22 0x17441f183651a0e 0xefc506838f0b0e 0x1d8403e88931146)) (q (w 0x27a4178c05f0866 0x11fc05080b50626 0x1ada189c0e301be 0x26dc2c6865507d2) (w 0x161c3b082f10806 0xe3c039805107f2 0xc4c0c3800d077e 0x231c21980a1016a)))) (q (q (q (w 0x38c23d847f01be 0x2b6c20042f181c2 0x11fc05080df05e2 0x34e40c442f181c6) (w 0x356c12882f703a2 0xc4e32788dd0caa 0x94417b81d108f1 0x23742c085d70caa)) (q (w 0x7c762864f0626 0xe8420a84010056 0x11fc0128ed506ca 0xbc407887d10866) (w 0x38c23d80a101c2 0x9462c08ec0803f 0x294c139860b0bb5 0x94439986550aea))) (q (q (w 0x24c421987d1082a 0x11fc01284010056 0x7c30080e308f6 0x28407082f101e2) (w 0x1f4460e89b8803f 0x2d7405080e101e2 0x38c23d847f003e 0x304c0ad800c84a3)) (q (w 0x1474464840085e3 0x343b78eb3077e 0xbc617888930806 0x25a209dc1770275) (w 0x2f8c449888b0806 0x2f5400643138436 0x1d7c17883130ec2 0x1004025813a85e3))))))) (q (q (q (q (q (q (w 0x16447e5800d077e 0xffc4f488928627 0xc4c17886511372 0x38405a825101be) (w 0x2d7422d845f0142 0x38c23d847f003e 0x14748048712803f 0x26dc2828fcb0ede)) (q (w 0x2a7c26e81ab0306 0x19d429984d70b0e 0xeec74a8bd500a2 0x2a2c2018a0b00be) (w 0xeec01288a9001a 0x7c21d84311416 0x11fc07080a1016a 0x20cc21d401f81c6))) (q (q (w 0x7c77c801f01c6 0x105c4198432803f 0x2843c0825187fe 0xbc600f80e308fe) (w 0x105c189cdfb0865 0xbc45d38a0b07fe 0xbc600f80e308fe 0x1e9c20b84310625)) (q (w 0x38c00f82f108fe 0x2f5403982508627 0x11fc00f82f10626 0x38bc006401f81c6) (w 0x7c050896b01c7 0x194c43642518a4e 0x54423f8ad885e3 0x27c45aa807107fe)))) (q (q (q (w 0x384128801f0142 0x37a474d85b884a3 0x34d2189c4250806 0x9443b7438f899e) (w 0x11cc2018aa88747 0x1dac07b882b13e2 0x9440508425016a 0xc4c4f8441581c2)) (q (w 0x313a189c76b01ee 0x1dac20a8b3f0c9e 0x24f477c4479884a 0x1c0423c847b08fe) (w 0x204412b82a70d8a 0x11e61d180b51066 0x11e4293c0e10ec5 0x11e432b845288f3))) (q (q (w 0x2d4189447981c2 0xe8c07082510142 0x7c23c83bf13a2 0x7c0758b548627) (w 0xef41df8ef888f3 0xed41e3447988f2 0x7c03b802b1daa 0x38407b8cbf005a)) (q (w 0x1e6a1dac4790142 0x1fac42d881519ce 0x20341648e608b73 0x3d1430e87e30f26) (w 0x100c32783e90b72 0x50418588108b73 0x1744dc817d16a2 0x248c3998d3d14a6))))) (q (q (q (q (w 0x16e43b08e6b046a 0x94405a83ff082a 0x1dc015838f0746 0x28407b802d003e) (w 0x11e465f8313076a 0xec4221431381c2 0x25ec7cd43b586c6 0x1c2437d8473167e)) (q (w 0x10543278b710ec6 0xc4c1dd83ff0806 0x1dac07b8077005a 0x109405a83a308f2) (w 0xc4e070801f0142 0x213c44b82cf0d31 0x20ac3ef878f1096 0x109405a865b082a))) (q (q (w 0x197c070876b04a2 0xc4c1dd84491602 0x38407b802d0056 0x39e415343a38142) (w 0x1b1c20a87df1412 0x2d441584730e06 0x1dac128801f084a 0xe8c0a8865b01c2)) (q (w 0x38405080f700ee 0x260a07bc01f0626 0x7c07582518142 0x2742189c0f71df2) (w 0x7c07b8313077e 0x3dc1df8a2881ef 0xc5c6a74313803e 0x95c32783111ec6)))) (q (q (q (w 0x156c75089971e42 0x2d40a881711022 0xf1c02a807101c2 0x7c07b80db076a) (w 0x35c12883130142 0x327407bc01f01ee 0x94600f80a11286 0x2d41b3847f1121)) (q (w 0x5ac34f4313884a 0x3d8c1658f208747 0x95c3278655054e 0x2d4408855b1d42) (w 0xc4c38186c704a2 0x193c35f43b581c2 0x6ac5d785b51b5a 0x2fbc0958273030a))) (q (q (w 0x2da400681ef0eae 0xed41b18c3b0a5e 0x112422183610712 0x384050847f005a) (w 0x1002128c25101ee 0x7c07b825100e2 0x2d5403b84008713 0x94407b801f0712)) (q (w 0x946380831281ef 0x7c5aa807702a1 0x25aa189c0f702ae 0x7c18980f702ae) (w 0x3de6fd887e803f 0x56c47281ef0a62 0x7c0038227164a 0x129c45e41ef80e6)))))) (q (q (q (q (q (w 0x134c0f7431388fa 0x2c94472805510fa 0x1c11380730626 0xef426d41ef803e) (w 0xe2600f8c228627 0x4e21dac01f0901 0x5dc113813b10ba 0x7c1898dfa878f)) (q (w 0x2c44232813e882b 0xc44298804d0bb2 0x1772224c32d1716 0x40c05685fd0e72) (w 0x119e09f813908ce 0x164026804b05b1 0xd440818fe085b3 0xf1c19d89b5069e))) (q (q (w 0x21fc29882d908ce 0x196c32a856f0892 0x7bc59281b102ee 0x7c1138389000e) (w 0x3ec078865f082a 0x3da0d8c227000e 0x14c402a83131f72 0x7c59281b1077e)) (q (w 0x3de113800701f6 0x4ec1968dfb10b9 0xc4c0bb82270272 0x41c25988bb00b6) (w 0x3c407d801f01ee 0x24c207bc227000e 0xcb44d581b1867e 0x7be02d81770272)))) (q (q (q (w 0x3c407d81071176 0x6c2083c227000e 0x13fc26a41b1865a 0xd6419f89310862) (w 0xe40e383651b9a 0x42407d81ef02ee 0x7be113800701e2 0x9e428285f70541)) (q (w 0x111c0474279927a 0x89c64a82788543 0x1954330851084f3 0x17432d831d04f2) (w 0x4e401d8361073a 0x1340c48177027a 0x7bc5a4813900b2 0x3c40bb80fb0212))) (q (q (w 0x41c07b8227000e 0x464535891c8213 0x1c07881770212 0x23a084c107044e) (w 0x3ee47b241199bf6 0x15c08c89170782 0x1641038083027e 0x15e0bb8359048e)) (q (w 0x1a8c027865b08cd 0x10ec51f8d3f1f72 0x38ca02cc177044e 0x2b402c8275163e) (w 0x64438e4059844e 0x234c45788cd05c6 0xeac1b383791efa 0x107c6f5831106ca))))) (q (q (q (q (w 0x4fc330804d00b6 0x335c02c8dfb011e 0x6240e4824b0ec2 0x5dc07d835900ae) (w 0x40c082810701ee 0x3c408480af015a 0x24c2026c227000e 0xcb419f881116e6)) (q (w 0x89c5038109026e 0x13632f804d065a 0x153202bc0c111cd 0x2ed402ccb25003e) (w 0x3de53485dc80b7 0x332c1b284651c45 0x40e2978b5f0dae 0x24d2082c1a11601))) (q (q (w 0x12ac02c41078a5e 0x16423189788213 0xe6461241378a5e 0x72621d83bb142a) (w 0x20cc6fd83bb1ac1 0x34e45f4818883df 0x14bc74c81ed1ab6 0x7c591898e840f)) (q (w 0x14bc584900d1302 0x14bc103829e848f 0x93612682328497 0x1bf213cc8ff00b1) (w 0x171458942d98346 0xc4e206855512ce 0xcfe42886551011 0x2d9a1a7c6530ef5)))) (q (q (q (w 0x31d41a8c3610886 0x197432c86111862 0x240038b010a5e 0x16dc63a43998ca6) (w 0x2c0432e86530c22 0xeae1cc852f1926 0x18ec2c2822b07fd 0xd8435f8b290786)) (q (w 0x16dc2b9871b06be 0x70c32e86590ca6 0x14bc6498b011162 0x2d9a1d5c3ab0732) (w 0x167c32c8c3106c2 0x17642ef8b7519f6 0x2c0445881c30a5e 0x33ec61843c7930e))) (q (q (w 0x10cc4ba81890cb2 0x22c40e1852f06c2 0x10561d583c71602 0x15a4159863b0bb5) (w 0x110c1b28d89090a 0xf7462b83c7082a 0x22c4580852f130e 0x1afa1e3c00b0756)) (q (w 0x1d5c6c4857306be 0x320c1328b031b86 0x14bc1e3805516d2 0xeac58088b10386) (w 0x61c3298a328387 0xaec00681f304de 0xe642978c1518ea 0x70c58083ab034a)))))))) (q (q (q (q (q (q (q (w 0x320f9c6590cba 0x2ca21e3c75704de 0x315c6c482f50c76 0x261c61d83dd0786) (w 0x70c1e3865903e6 0x14bc45883990756 0x194c32c8b668387 0xde41e1800b0886)) (q (w 0xf7461d836506ea 0x2c120f9c1c30a5e 0x15cc017800d077e 0x14bc2d381831b5a) (w 0x10e4219865d05eb 0x70c1ee8c3b130e 0x196429781f306c2 0xacc7498c808733))) (q (q (w 0x60c2418dad0ae6 0x261c32e85a705ea 0x70c1ee8c571876 0x14bc0f9875706c2) (w 0x35f21ccc3990cb2 0x169c6f682310306 0x9bc1e183f70cba 0x30ec4c383990016)) (q (w 0x1d5c1b081c307ba 0x194c32c852f03e6 0x8c61ba8be083e7 0x321ccc2bd04e5) (w 0x36041c183ab887e 0x2c6c1af865916ce 0x194c0e1852f0462 0x8c60f98b6900aa)))) (q (q (q (w 0x9a46bf827d15ad 0x2b54006865904de 0x2c6c32e83f70702 0x8c41b083630eae) (w 0x70c2978b6900aa 0x197435f423183e6 0x15fc329836304df 0x2eba13ec1f30462)) (q (w 0xf0e297818504ca 0xf0c641819f04e5 0xe621e1c52f1a52 0xe6c2b981cd030a) (w 0x35f21ccc52f0786 0xe645198dd3030a 0x10fc00685b703e2 0x2d9c6c0847f0706))) (q (q (w 0x14bc1b285990cb2 0x8c42bf86530386 0x9ba1ccc27d03e6 0x8c42bf865306be) (w 0x23d43b1426f83e6 0x19642fe439b8ebe 0x3e2c15d81ab030a 0x2fbc1c086530456)) (q (w 0xdf4594836507c6 0x9bc1cc8af50a5e 0x7cc118857f0386 0x15ac2fe41ab84fa) (w 0x1b7c6d642bb830a 0x6ac594854b0576 0xd941cc8bb306fa 0x8c4106827d04de))))) (q (q (q (q (w 0x14bc0e181f30ca6 0x70e28a84d48357 0x18c094c1290291 0x7ce0cd824c80c7) (w 0x3a1a106c8c51ff1 0x2b4c6a142319992 0x1e2454d8816849b 0x9f644f814884df)) (q (w 0xad60c482b50619 0x21dc4968b890c09 0xe6627d85288577 0xf0e0f881e91fa9) (w 0x1c5421e80e718f1 0x146c2e38ed0878f 0xb3c05d815f16b2 0xfde02f815487c7))) (q (q (w 0x6ba20ac4cf1bc5 0x6be3b0872d2042 0x37ea21ccff11c09 0x11261fb88331b6a) (w 0x7b439681a31709 0x237c00684490ec2 0x20cc6fd83b7082a 0x14ca20ace3300be)) (q (w 0x1cb40068d61034e 0xfdc4e68cd68893 0x37ec50b84490ec2 0x20cc02f8e33082a) (w 0x37ec20a8a17001a 0xeec5518f3c882b 0x20cc6fd8b2317e2 0x112620a89cf082a)))) (q (q (q (w 0x13747dd84a107c5 0x2f7c3f387b71d9a 0x39c07280d509aa 0x38ac7e1800d087a) (w 0x112443186271bf6 0x167473f40e7882a 0x3cf21f1c8331bf6 0xb450580eb0c02)) (q (w 0x37ec419841501ce 0x39e313876500be 0x2dcc2c3864b0621 0x39c1e08e3303e2) (w 0x39e43188331bf6 0x24a0f2c18303c9 0x2fdc1558e1d007e 0x24e34986c715e6))) (q (q (w 0x105627084df15ed 0x3a82224c52f1465 0x27842ed44638356 0x62c408852f1a52) (w 0x21dc15382a904ae 0x355c77c4465925a 0x29f455e8c5688cf 0x315c65844798a5e)) (q (w 0x2e041d5447d86ca 0x185c08743ab8906 0x6240ab8c5f039e 0x22bc6bf8e5f1b72) (w 0x9a404d83670ca2 0x177c24388eb05c6 0xd7c21f8bfd1046 0xeac6388489075a)))))) (q (q (q (q (q (w 0xecc32783dd00aa 0x11e40d5859d16d2 0x119c2978b6b08fa 0xe0c3288c308137) (w 0x154327809b001a 0xd7c2ce83dd16d2 0x119c2978b6b08fa 0x121c21d8ec50137)) (q (w 0x10cc24141cf8706 0x2292134cc5708fa 0x355c04d893117fa 0x14bc0e7826907ba) (w 0x1ac03286648137 0xeae265851a84d3 0x1d821d9cdf10ec1 0x17cc6ee4479886a))) (q (q (w 0x124c28f447d8bea 0x12ae74286b8894f 0x133e5fb805f1809 0x134e153895b028d) (w 0x137427c860f1095 0xac1c18b0089bf 0x8e40ac41cf839e 0x35cc0e581128707)) (q (w 0x44e05584ad02f2 0x32b20e5c335172d 0x1d82270c1f10a5e 0x2344303454d983e) (w 0x15be6f5851c8ad3 0x100c20b851d1095 0x354c22c8a8a8ae7 0x158e245856288b3)))) (q (q (q (w 0x26a2bfc1a51b51 0x64402b40e581ca 0x3a7c4468bf68b0b 0x9fc1c884148b33) (w 0x181c304851b1ff2 0x1a3444588770e12 0x9fe0a38ac709a6 0xafa1c8c0d50905)) (q (w 0x2e8c331441581de 0x16d632f87668b3b 0x34d2026c00b0099 0x7c41e542a18542) (w 0x57e0af8aac8797 0x23622dcc2271da5 0x10d403a45c5800e 0x12630e804880eb))) (q (q (w 0x1f2a2e8c143121d 0x32722eec73516c2 0x32722f9c3bd00e6 0x3ee478e45f5877a) (w 0x3f2c2c8891700a2 0x55c2fa804b00e2 0xa622a8c5510bef 0x1c42fb85510cc2)) (q (w 0x2a2c6a445518bea 0x17de47b84f9126e 0xd9c212839b0ed5 0x17c03885510bee) (w 0xef426d80e10bea 0x23dc52d893714a2 0x3a54419439b877a 0x28fc26b82790a66))))) (q (q (q (q (w 0x22fc3e04279877a 0x2f5c3c58d8f15f6 0x31bc668839d0c9e 0x1dac1cd855100be) (w 0x1c4070800701f6 0x109413c800b0bea 0x14144b184db08b6 0x26b22fbc3bd09ae)) (q (w 0xfa402f80cd1c16 0x22a40ed875f0ec6 0x141432a817b0bee 0x17d403885f30ec2) (w 0x3843b5839b0aa2 0x116c13c800b1976 0x35241de84db09ae 0x2fdc201892e83b7))) (q (q (w 0x1dac3b1845988b2 0x135c26e81db0ebe 0x154413c84db084a 0x3842fa805f00e2) (w 0x76e1cd876f077a 0x30f213ccbfd053d 0x1724303407980f2 0x9940c4439b8596)) (q (w 0x116e3298f1c877b 0x82441e8d690569 0x83c18842098346 0x8245298d2d0312) (w 0x7b41178227004a 0x7b66f281a308b6 0x194c0f6872d1e39 0x323c28d41ed8346)))) (q (q (q (w 0x1b4c37d892708e6 0x4400242098d9a 0x4601f8101010e 0x8be41282cf0f11) (w 0x320203dc07b0ed1 0x5843db42b58a5e 0x58440a45518fda 0x10344c541618f9a)) (q (w 0x17ce05a82aa8b93 0x17d61b684931329 0x3c8a2fbc0fb022d 0x1caa300c05918e2) (w 0xd345d582810726 0x185e36687090696 0x12aa146c28d1921 0x19e44938063159e))) (q (q (w 0x170e05a85c28957 0x90c2b085951591 0x14247e44561848a 0x199435c4509846e) (w 0xfbc1f88017071a 0x5e03181250992 0x3e9c71787d309b5 0x55c0b28c870876)) (q (w 0x49632a8f811d8a 0x4940b2c65510c5 0xe363a48760824b 0x49633081250edd) (w 0x3dd21f7c863011d 0x1b04154432d865a 0x189e2978bae8993 0x18ee06a804d0019))))))) (q (q (q (q (q (w 0x61c0c2865f049d 0x3f2c175833b06b2 0x93e0ab81250cc2 0xd660c28b8d0f39) (w 0x13fc1508023090d 0xdec03c810f1d1e 0xd62150c00901be 0xbac0c2879d009a)) (q (w 0xa8409e404d815a 0x2b419d824f009a 0x3f2c092815705d6 0xcc0c4404d8cc2) (w 0x492019c0df123a 0x2b63308fcb0c76 0x1212127c96f1f95 0x55c09e40238046))) (q (q (w 0x3f2c0d886611f96 0x1745f541b18cc2 0x1e7408780390276 0xcf401980ad049e) (w 0x19847e5812502ae 0x55c09e81b1009a 0xd2019c6611f96 0x121201ac4b101be)) (q (w 0xd40568111073a 0x4940ab84ff0962 0xd601986611f96 0x24c201cc6550a21) (w 0x143417781c71b9a 0x3f2c09280390076 0xe601a80330cc2 0x44445d83e70271)))) (q (q (q (w 0x43c1278fcb0066 0x49433080ad0072 0x22ec242403982ae 0x46406f837f07b6) (w 0x49401980350072 0x49406f80ac8067 0x71c7658f32806b 0x45c242839d0076)) (q (w 0x3f2c0928157006a 0x55c08b80230cc2 0x3c72011c035024a 0x13fc74840359b8e) (w 0x218c30e8ec50ee6 0x22ec25880398c62 0x19847e581250046 0xdec01c83648047))) (q (q (w 0xcc3308fcb015e 0xd40064039824a 0xbbc0c486310072 0x3f2c09280330156) (w 0x8e0118661009a 0x8e01186550ef5 0x8a019c8bb14f9 0x1d82011c1250d7a)) (q (w 0x26c23340359a1e 0x3ac0ab814e8073 0x1763298862809b 0x572056c0230b21) (w 0x43e02680af8046 0x8d2088c5510fe9 0x3aa208cc23313ae 0x194c3bd88631972))))) (q (w 0x23aa087c10f095a 0x43c2c84125898a 0x1dea026c023009a 0x43e011843d01e6) (w 0x9cc16110a1 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,27202970889757340920266758),(8,26127463994133958726140578275525758645027588980751),(9,18943588268311194510422012578471608343),(10,15704932439),(11,454664764074847113837390175494599036100635),(12,124836680667673518697349151),(15,14161666199),(16,15705260215),(17,14429986849),(25,8080642290365123182706),(26,87420973473838),(28,127008022642802),(35,32039854998553744164143110),(36,2535581004225035443403865492676622),(38,14429511713),(43,11437526309087280939033),(44,127008090284239),(45,1121523315238363340),(46,1843315),(49,10551947481160811274251),(58,69822365953252905672663086),(60,968387731083411591),(61,96217938911310),(65,113261375897743),(66,963870386419859607),(67,708186330525489717430808944659),(68,6957173539756478022558477596229657),(71,995415378846400626),(72,56831271426894235342291427456484769871),(73,71946777681972486200700469567958466566),(75,511841506800300719987525046715560516452374),(76,102816619053134),(77,1058472920454709362),(78,1103506163989913714),(82,1035928528602734689),(86,123159732011041),(87,118208104431649),(91,1072111387911702669827462397966),(94,12618117929806504124441),(112,1695927),(113,87971601727626),(114,8671010164365583343730),(115,14429347855),(121,9335038905077034369057),(122,842273197621600371),(123,9150580471538992431218),(124,4464548965583463874585),(126,2064491),(129,8892389116448727556210),(130,8671010155020405497970),(131,71032915284523648158122098),(132,1121523315909517519),(133,123155503390753),(134,64987511270063823201181838),(135,8080642265075952877601),(136,8265006138415519318049),(137,68010010214469245141696659),(140,833264898855452814),(142,1841989291971141638),(144,3579078221848289452046),(146,8265123235306245701665),(148,10551947455322220773387),(149,1058470170803527819),(150,14206428078128464511811598),(152,710606902395427608525661249562),(153,1013428126947156118),(155,71032915266509249380204658),(156,9298167925029865488417),(166,255039526444008785631066185753),(172,289711822990003856170797113388),(173,8486434621845811880075),(174,105563720712225),(175,29319661219454987001913369),(177,69521204589650608743833750),(178,1581171),(179,1085495068377850032),(182,106115422740637),(186,9150598470542459920441),(192,222104838832168),(198,86743637538542289527496718),(199,4169428075403597389838),(203,8670811988390866919538),(213,1058472921126355058),(214,299616552525263421529146122272),(215,71032878246906565814698030),(218,8486470663288825045142),(219,435608955238943130092068502454892681674762),(220,277330306866150151540777033775),(221,20605326087138375573040540156894117916),(222,127006882013353),(223,1040455772226838663),(225,76170591763471540606828700),(228,9335110967620418527346),(229,129205167038621),(230,9150666051479267647654),(231,1058472920454586482),(234,960732746783178471124440047654),(237,14698537099),(238,32340684347767820887670790),(240,8486344547104082747565),(241,1085463729074856075),(242,8671005642625155195053),(243,11843354666614263267366),(246,1058469619772547207),(247,1017927327789998195),(249,1085494515534733454),(251,8633913992245169733770),(255,1121499123834839191),(256,9150666050926625734753),(257,436943164614871021813846915700792884461597),(259,8855495628299160641650),(260,97024377134875824259072022),(262,10588994101595125514272),(264,76170997470230226033541276),(265,842273747243212914),(267,9298240006267967209613),(268,792352958149339777467081490464),(270,130869429999517199419834399),(275,1581239),(276,97317987409966),(278,792729753094307879),(279,9150512885651294593079),(280,2810220603309908574118997187653465000548876335),(287,123155772538913),(291,8671010159968610672754),(293,594282251772267059997515833458),(294,833266547921461383),(296,235859405758615),(297,463040956069423891283435503630),(302,11437373171306787553299),(303,4543794599350173914218779511013512),(305,8080642292017880490119),(306,100617462112370),(307,15705006261),(308,1751943688910684175),(310,102816619585650),(311,708166387603330048300157231130),(312,102816350888050),(314,819754100241612915),(315,41210936224587150240700897138117329011),(316,8338914727844826472562),(317,6287829244992428595538186706436102),(318,19647110820264355939172366),(319,164715609056293214607258474154170909933590),(321,4612122915974116999197),(322,931043344219167655751412547668),(323,19647258430245742634549270),(325,2454453846526542553223684694417430),(326,1040432131384664214),(327,103916131229862),(328,66497856896849516015362163),(329,1017933926738862194),(330,9150449855604658192552),(331,7969808679346279465096),(332,105563720744993),(333,121508719665298),(335,8338914727845095194738),(338,279794095989347741577211330592),(342,138552827338838),(343,9298240006267967332491),(344,9298212978620606193695),(346,71032915243979706371031154),(347,1121499123901980838),(349,127243907144476693860114454),(364,71032730817071915745009831),(367,134150553231474),(368,1080972771750322257),(369,119860593377358),(370,1139547610090717298),(374,136901614207129),(376,15101018227),(377,8486470650642897944723),(378,23021416407076794149391889443272594995096633622642),(379,1116998273120780440),(380,8634058125027579117706),(381,87421711753363),(393,2454456322406842629050850762940448),(398,995413728974946418),(399,5111761499046967536049118888984608),(400,1842040971433844776),(401,103366643679391),(402,9298194926832661831741),(403,37478951172067865624117276),(404,69823362131476081516896302),(405,96767157788718),(406,12953559197),(408,299610809352780439751368302624),(415,123153624596544),(419,11806425149670160793647),(423,1843324),(424,5111781309412621775474955117543538),(425,932341891030114350),(427,9335169515515353694236),(429,463043376061025054576750100511),(430,216059672625224),(436,3579060206902842753046),(439,25994783138088232987738118),(440,113811534536819),(445,118210990121095),(449,2373319253934111589753369781477423),(452,972895730905194647),(454,9150666051477992169518),(455,995413179554685074),(456,972895731106128019),(460,8302021240248908120221),(461,7626953570371634206016490975977494),(465,788217356501590155),(466,8302021239695461113970),(467,41210611666414574669019477041283711111),(468,136355549880457),(469,12986944727089064181787),(471,1058466873409159302),(473,1040432681274720302),(474,972895730905170071),(476,120960977576075),(478,824257149643587698),(481,71031291813405979613388946),(483,8080642291466648273043),(484,2454367173192523396179511424000022),(485,9335110974215608688754),(486,55497418989722276008234279252146061382),(487,13245271208861257801798),(489,37480722275687667310362664),(490,1139528365683449910),(494,129207784546474),(495,8117490741968861659293),(497,139101979623539),(498,945830146903646297),(500,131954280636463),(503,1135028616763728078),(507,10671538191),(515,817074581993870206836018864138),(517,1837530776011939919),(521,8670983143871089336518),(522,968374537145335943),(523,123709286916303),(524,1085487920612720775),(525,8892344068353730928655),(526,131955691233486),(527,131956429430990),(528,12987016787981905813536),(529,240186967199498103152007438358),(531,34759827421229969580310534),(532,9150449853955188408377),(533,1008911880251736097),(534,1013397337870090382),(537,118211795902578),(538,118210050777247),(539,120410819158130),(540,569514684466311547505743290383),(541,120410953375858),(543,118211661160562),(544,120410684416114),(546,963886882650996851),(547,981901281160478835),(548,76171477279255116050219122),(552,1139528917520367730),(553,1116998272919207993),(555,1053968771272007719),(556,319901816720765743859613968165253381611534),(557,1843386),(558,138551350943808),(561,1135034114791653490),(562,127247965455200005283831830),(566,100948589850123809736286222),(568,128655746375744),(572,118210050646062),(574,9150643533480057020530),(589,1837521980254421017),(591,15052980064444113051673),(595,12986944724889504055321),(596,1013431426891849943),(597,71282305685716634040921000708099268631),(602,123709622419609),(603,100615985537177),(604,2398324453952106733582),(605,1085494518957334663),(606,1117016967099867250),(607,299615645461891771489036132384),(612,1364621477110136854),(614,792357796324418850233786949664),(615,708172733763010338040922243103),(616,990912328974811250),(617,16926990841650492131721238),(620,1058470169796796589),(623,7140034650688970015761707878244384),(624,76171182131349937166835826),(625,2535581007247682051848164851703840),(627,1135030266030686301),(628,123323420671523352985853984),(633,37480131907821365445066780),(643,123709890822301),(644,122110031005602541570785329),(645,10994750418568285085706),(647,4178651795082777512440015679045646),(649,279794096099992167325771186190),(651,123158188490785),(656,8671005642625087955083),(659,1695798),(663,129208120270962),(665,15436898419),(666,15705333875),(669,7261672152790878712977948169396254),(673,128107803238514),(674,31435871731116696058249230),(678,846779543276372014),(685,128657491673142),(686,34155733468823776454246414),(688,275403177668988906174441378036495929162387592833409073),(689,33853797202363193859080249),(692,1400686012351053880),(695,106394327572162320697884704),(696,139102919516373),(697,871582331028445444661406564384),(699,1058470171944280203),(702,76171477238713925323776114),(703,8523220017003560591474),(706,93696215596118192817561625),(711,1544801199621603384),(712,123158188507169),(713,8855364996965891448886),(714,37480722275694266527842348),(715,127008760848519),(716,299607786041985620508739362830),(718,74962256262174271748923560),(721,1080994218401956011),(722,1135037413930401981),(725,710614156725252678529719926816),(730,1974336),(731,1135036313881665675),(732,963876434874720395),(734,9150666051479267565703),(736,8892371076209278574706),(737,57127316186261854995341326),(738,842269348257259659),(740,66196436765371994835517454),(743,97863179329587),(744,594273485620454101932923150362),(745,134705409581170),(746,134704335839346),(747,124808731189362),(748,134155586912370),(749,134155586650226),(750,41210611604507597074156980532410581022),(751,124258908258418),(756,96718677764131256539545629),(757,139104933027954),(758,136905641074802),(759,1121520564580032626),(760,69520134538887693346193522),(761,1396198901304148006),(762,255044967754003262176997089294),(763,35893496777464856511355678580290945158),(764,76473708738656327737770163),(765,123709756686493),(768,614089292400855664595276783768),(769,931039717331005828323848421448),(773,1139545409791606890),(775,12987052816778924843040),(776,1080990919330308294),(778,968387731620216967),(779,560805281397815644977811022260677948833824),(785,138554170146880),(787,71032952232041246404968562),(791,15053101673180065120314),(799,136355885252797),(803,74962256293718160435232903),(818,213856219643910),(819,100615985488010),(820,279803768576604373966018437152),(821,213308745809960),(822,34456525915544702910005266),(823,222652312666118),(824,224851335921670),(825,224853617901608),(827,279807093454649707523289243680),(828,3514655),(829,3547439),(830,11806425149669892284448),(831,3449113),(832,3514649),(833,3547417),(834,1062978719843836079),(835,8486470661086043594866),(836,11474419802734741610528),(837,1022573837773095336522956595222),(840,9150593972441799458873),(841,3547423),(842,216057524879400),(843,218256548134952),(844,36573843362474465589395478),(845,195166803951656),(846,8523238035801391882410),(847,96218006151307),(848,3186983),(849,139102919475357),(851,3186987),(854,3350827),(855,12987052816778589241376),(857,3481903),(861,1819518576525467666),(867,3547447),(868,7626800098753644282063944331755574),(869,3579060201952221806617),(874,3547457),(875,1085496717980950733),(876,1843418),(877,35365286486746860660088850),(878,222656742391880),(880,224306009833544),(881,102266997989527),(883,15053002578592818323462),(884,389297983337219435691833900675521799405574),(886,34156139261164601313984526),(888,3481935),(889,3514703),(891,103915929870504),(892,130305953980587),(893,3383639),(896,3514711),(898,827043686533867342118183862342),(899,11806208973589243494429),(903,34156139369260889183739936),(904,7896026202252887867535),(906,8486470661088258408595),(909,1117024664621293736),(911,1589895470011703334),(916,1000369195234265582234898202696),(917,36271648864101102483046444),(919,8634062628076712738963),(922,9150449851754554531870),(923,24181431311148993462222862),(927,4462672361673624434188937089769486),(928,1117019163707097185),(929,119859653853248),(931,103366643572850),(933,9150666051479267770566),(936,8486515704233438339277),(937,106689880549023540245159958),(938,124259646742642),(939,124259109585010),(940,3383631),(955,136352328237113),(958,19647258394225192691089440),(965,963870386419859479),(971,15705006227),(974,55616786528941771532173446),(976,138550948626460),(979,7674777888649368551563),(982,436899197472727065),(991,1058448728984215667),(994,8634085138376321482785),(996,1058466322848481478),(999,1117024664621293735),(1005,8486186877128538316823),(1016,8265105217604838694970),(1020,15704998013),(1022,842273745229897842),(1032,1917106),(1044,34155733486838174628306975),(1045,1117015867252736089),(1046,871584749544235018415329902624),(1047,130869134851607621483626527),(1048,9150666047630171045977),(1049,1917043),(1050,8265105228602035347534),(1052,9335110950026084720754),(1056,100617059295367),(1062,9298240006267967348906),(1065,128658296512614),(1067,9298240006267967332527),(1071,1917114),(1073,2064499),(1074,138554170409056),(1077,1040455768535589002),(1080,105560699969583),(1081,116010826260627),(1082,100949475365906288218857546),(1083,3449209),(1084,14832836817),(1085,36573843430029008950460454),(1088,34155991763778153507848224),(1089,3383655),(1090,8597218666330316988586),(1091,28110882973792946496987150),(1092,100616522227758),(1093,3383583),(1094,2629919),(1095,8265006119717513207839),(1098,995399432169300110),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,69518842983037269615321177),(1102,100953571006960863132860430),(1104,9150666047626010296409),(1107,1950094376537817120),(1109,2941215),(1110,38386042735230309766337391595998986354),(1111,131956026589296),(1112,1058473471284658290),(1113,34154552733070276633559054),(1114,1017933924859535474),(1115,2072672),(1116,3383599),(1117,119311441690777),(1118,977397681265098894),(1119,26599578134303431016497166),(1120,36573843403009611417452576),(1121,299615645461932312132019552281),(1124,1589849285690908694),(1125,8486466157489234174016),(1126,14631256184),(1127,1058460275534192779),(1129,126458468450406),(1130,36574286084320138245832736),(1131,3481959),(1133,299615645461887276137289482254),(1134,1786042),(1136,12987642858157554401312),(1137,842272098110136459),(1138,8486322025257252274310),(1140,11142297321521979711530),(1141,123159933567072),(1142,69823472938063306794721394),(1143,8523364152535823220878),(1144,8302021240799134081227),(1145,581900130225930512271197724686),(1146,26297162157928485549760526),(1148,138554170064950),(1149,7600878300365559554063),(1150,1020099166546597742856454406176),(1152,842271545871089778),(1153,1117027412460847293),(1154,11437526296992653131814),(1155,74961665925842512922214550),(1156,896319142465953906),(1157,118211527385238),(1158,1062978716488294539),(1160,9187514494833447780466),(1161,36574175471421784959868953),(1162,106115422920818),(1164,1044962122311065646),(1165,19647258394216945615552526),(1166,106115288629401),(1167,139100771729565),(1168,118208238706841),(1169,113811198836895),(1170,8486475169637500330190),(1171,3514721),(1172,1013410532143898771),(1173,1445708812874547232),(1174,3449143),(1176,16913219770),(1177,8264992611671437213754),(1178,8670987648569691291822),(1180,123707340349593),(1181,139102919450829),(1183,66196141653495613038526486),(1184,7600743172038122463310),(1186,85772108046369),(1187,3383607),(1188,36574286084320138514333728),(1189,2629943),(1190,19647073926779507122053142),(1191,26297162157928486757777430),(1192,195611453197918226425913270294),(1193,3449175),(1194,2810143),(1195,26599578080272879938953242),(1196,3088727),(1198,8080281956762583310425),(1199,1292563332980850710),(1200,824254950284402785),(1201,139103053766856),(1202,9150593984536427307062),(1203,279805582297415733729571758112),(1205,113810192195723),(1206,2040042),(1208,87971601784979),(1209,7932924208295196278922),(1211,8080642274973436698738),(1214,96217938968715),(1215,1062978718233223343),(1216,113811198828694),(1218,1139547610090455154),(1219,1062978720179241074),(1220,19647258394225192422604814),(1221,66196436693305054948753422),(1222,42041784819369028507202486142413168672),(1223,1058472920119394418),(1224,1085494517078237230),(1225,23879015370789649801011222),(1226,26599578080260235488075790),(1227,15705260218),(1228,8670983144970466771151),(1229,138553096077336),(1230,1040432130981970062),(1231,279805582297415733729370046478),(1232,8486340029205837258813),(1233,9298212941231439749181),(1234,13208413754460270542886),(1235,19647110820264355939139598),(1236,116560246309013),(1238,14508844000472858901004302),(1239,8486340030308973068315),(1240,932333094467477639),(1241,3481969),(1245,103366957998188231465033759),(1246,1040445877024571527),(1247,87421711753366),(1248,118208171581593),(1249,1116998273120780461),(1250,1053962723422486666),(1251,37221467107853044957138850601087918112),(1252,932332543839166602),(1253,8486484158686758821927),(1256,118208171532426),(1257,113812742193233),(1258,12550873269),(1260,69823399092526471227719826),(1261,1053945129088696458),(1262,1135043461982617789),(1263,932341891634372743),(1265,13872496542212319518776),(1266,13872496542762679066649),(1267,932341341542989970),(1269,7637672709877576908938),(1270,9150639008432972570679),(1271,19647258394225192691040270),(1273,4464580488031405129753),(1274,9298167939876360110236),(1275,279803768244540444497489870862),(1276,103916399558813),(1277,1116976274834137143),(1278,851280397144834163),(1279,71032915262005098922950770),(1280,13872496542762075086873),(1281,13208332681418425950255),(1282,69823546729544850863652978),(1285,1058466322848465038),(1286,129207784038539),(1287,13872496541113814548536),(1288,9335137998015013806255),(1289,10670497807),(1290,1139531116342493384),(1291,120410953302163),(1292,8634062628074900676755),(1293,1445686270402904086),(1294,19647258430258388293386262),(1295,103915594293390),(1296,96218677321870),(1297,1103499570611110003),(1298,1085481323139948679),(1299,716156463526002822),(1300,87421443301514),(1301,113810124955694),(1302,8264961083723387428887),(1303,131945757810735),(1304,131953072807985),(1306,1544765462204956694),(1307,113810661957767),(1308,8486470663288824971407),(1309,8486470663288824971398),(1310,1013428127551529110),(1311,120410953302130),(1312,13577366650333239574576),(1313,3449191),(1314,5030631862445970836595770831593519),(1315,54103894787536067051593742),(1316,7969961830324536705174),(1317,968374537145409671),(1318,118211594215559),(1319,66800678634040638034854036),(1321,131954281717937),(1322,123709622509772),(1323,7084297404314104045593),(1324,968389382498336903),(1326,96217938993287),(1327,138555110015096),(1328,3023159),(1329,31435871654542306642878486),(1330,1058442130840871051),(1331,14094557299),(1334,1042382087290659613793833115686),(1335,842273746773524594),(1336,102816619511922),(1337,106115422855338),(1338,8486186851289478258712),(1339,977398780709625990),(1340,1099002566443196530),(1341,101716906573991),(1342,986407080079573106),(1343,129207382008013),(1344,139103993290957),(1345,8634058125577939419334),(1346,124259512524914),(1347,1837521980254511180),(1348,123705729687699),(1350,12986944727638752886809),(1351,118211594494102),(1352,36572404367797585294180384),(1353,37481017365051000920539164),(1354,26599578134303431016529942),(1355,118209782145162),(1356,14698561741),(1358,103367622153040725921095702),(1359,127007620407462),(1360,16926990841650492131688462),(1362,130307833176253),(1363,34155733486843123370377230),(1365,29319698144468883111936022),(1367,29319698112917294823981070),(1369,64987548258139110620332170),(1370,1040449725517127830),(1371,9334998371030180708458),(1372,1013413832088191132),(1373,7674777888649368625310),(1374,1139539913509396685),(1375,1139539913509298381),(1376,29319698112943136233275424),(1377,1544765462205054998),(1378,26296202859679909463449626),(1379,29319698112917294823981078),(1380,13577312604388730871887),(1381,1058448729051324530),(1382,1085494518957400233),(1383,12987052816778052313120),(1384,8670987639222433071242),(1385,100616656593031),(1386,8670811986191574941810),(1390,111611168940171),(1391,12618117929805699014681),(1392,1121496924475826326),(1393,968389382498762887),(1394,34156139369260888311283782),(1395,116009685147786),(1396,138551082999923),(1397,69521167673662056447795350),(1398,111225344855148633803726895),(1399,36574286124867380379582496),(1400,7464223873909382567510261274902572),(1401,10551929453568162258970),(1403,37481017459623294560436276),(1404,100617193595030),(1405,66196141545404274179309590),(1406,986405975736017011),(1407,1058448726903808046),(1408,1058472919313989746),(1410,71032952232058840738758770),(1411,8560329705974331457736),(1412,1040455772629491847),(1413,100616656707630),(1414,8523373161384681005198),(1415,1058466873409683661),(1416,9298276030116244635762),(1418,15938405764483546472462),(1419,871610736541923756916582121486),(1420,11437373169657520209951),(1422,36573843362462369485094944),(1423,106115422896285),(1424,851278747542053002),(1425,98416425255046),(1427,96718234826095207838384153),(1429,1017933926738837618),(1430,4206335084793312657414),(1431,139101106733120),(1432,8486430102296889712670),(1433,14765744211),(1434,2292152473388800892537029227970585),(1435,299608391316660265001536274438),(1436,1950094376806318112),(1437,9298240006267967611082),(1438,100953275899579284265820174),(1439,12618009843415447429145),(1440,128656686399566),(1441,123623216840921568749264910),(1442,129207382008015),(1443,824242854582960266),(1445,9298276029016866521177),(1446,34155991687204313848217632),(1447,118211594018951),(1449,827042477460455760500823244872),(1451,279803768576640410460558196758),(1452,36574286124867380446691360),(1453,11806353092076122865689),(1457,1121523315976626377),(1458,2908499),(1459,76171477279255118197964914),(1461,1139534964968824946),(1462,972895730301067417),(1463,1139534962686836850),(1465,129207382007947),(1467,113810125013127),(1468,127008761258150),(1469,871577493332486215196691660830),(1470,139101174456490),(1471,1139532212229529633),(1473,8486322025807008301102),(1474,842273197286113395),(1475,29319845686869884500394006),(1477,129205234262155),(1479,118207768879242),(1480,12618036865563303231567),(1481,1540347076943732806),(1482,581886831267435274867204833414),(1484,129205569806509),(1485,71032730812578761746538665),(1486,102816619348082),(1487,842274297670320242),(1488,534854176828936409132123234440),(1490,37481017459623292949594152),(1492,67708000345698095848497304),(1493,12987016787981637378080),(1494,3813556026193075980536481566605326),(1495,8560329705972183711912),(1496,118211392823431),(1498,136903762043084),(1499,1040450275608289415),(1500,3579060207452397232153),(1501,623994324019996184319509495980),(1502,2676402517830830543467554402369686920184979478),(1503,181970382438406),(1504,846779546564903046),(1505,8855256894083166822423),(1506,842273747645841542),(1507,842273747646120104),(1508,8671010166567827783815),(1509,1017933924591100018),(1510,9150422813657874776121),(1511,120410550649032),(1512,103366643867762),(1513,869297544567799922),(1516,9298240006267967594698),(1517,116010490347654),(1518,12987489698378708353056),(1519,139103322202322),(1522,1121530463204868153),(1523,9298240006267967594703),(1524,1040455770481967273),(1526,1058448727910498350),(1529,8523382168583667310797),(1530,1842034374364004401),(1531,10551929453568162258958),(1532,121510599155912),(1533,38219483530618670629929661365341126678),(1534,1017931725836279922),(1535,1121520566325100658),(1536,1121520566459342962),(1537,120410080436338),(1538,129205167054990),(1539,1117015867454570701),(1540,102815746908274),(1541,118761685377159),(1542,34156139369260888915304480),(1543,120960977100914),(1544,1117016964952383602),(1548,299615645461932318730632953888),(1549,936862535436583047),(1550,1974490),(1552,100616052662419),(1555,16926990841650492131713038),(1556,1445708812606111776),(1557,106115557187752),(1558,824246703410585742),(1559,12618009843414642122777),(1560,74962256311735308865028210),(1561,68613440138143526198296711),(1562,96722588789153246367678496),(1563,129205167079470),(1564,23878683279857277890461727),(1565,1058472919582457970),(1567,129205167079563),(1568,138550948839478),(1569,9298167906338033598497),(1570,279798327561762288056119066655),(1571,1842004685268148230),(1572,11806479223652350337056),(1573,1747432393037717551),(1574,8670992143371077992590),(1575,138554169819160),(1576,12550840490),(1577,9298212981920081043527),(1578,129205234262191),(1579,1058472920589369458),(1580,113260302065807),(1581,1008911879848075288),(1582,896312544523829383),(1584,9150666030035837517881),(1585,15200626076826045120544),(1586,1085496714558021798),(1587,71032730812578762820239498),(1588,71032730812578761746538634),(1589,34155733468823776722681870),(1590,1040428282355720238),(1592,1117015867454496920),(1593,123155906756641),(1595,571996609764109550677930729494),(1597,118208171499662),(1598,9150296712870456139806),(1599,9298023808193931911324),(1602,8265118731706551247004),(1603,118208238706835),(1604,119310904819827),(1605,130868618266211813188427790),(1606,1139531115939823730),(1608,1040432681274695830),(1609,8523413684433464967302),(1611,6936818046562150269043),(1612,1135039063399309484),(1613,299615645461932312132623532057),(1614,120410416431246),(1615,41210936217157393979016444960349552672),(1616,12323433909682220646414),(1617,1058470171944542378),(1618,9298276030114432434290),(1619,164380478373928),(1620,8265069173412978876431),(1621,9150666052579047956630),(1622,9298240006267967332522),(1623,127008760782983),(1625,34154552751084675411476494),(1626,41210936217151951820151936521968410656),(1627,139102919409821),(1628,986407080079450226),(1629,986405979695497331),(1630,8265123235304366096417),(1631,963870386017198219),(1632,100615985414282),(1633,6789226065277897228334),(1634,968372336846889098),(1635,8486511180284925698087),(1637,1099002568590942322),(1638,132503030833198),(1639,1040445877024710791),(1641,74051170959814380025741344),(1642,86866720579599),(1643,113260301246479),(1644,138553096405056),(1645,119860592877646),(1646,138553096519758),(1647,138554573013104),(1648,138553499271264),(1649,255042247670909137507758366745),(1650,12617969311018801094687),(1652,279805581116675472230868787222),(1653,138553901924454),(1654,129207717552333),(1655,9298194960922890854439),(1656,138553096323126),(1657,7600896314770914394139),(1658,138553499009120),(1659,12987070831177165439005),(1660,8855364983772758269967),(1662,123158187483167),(1663,26296202859679909463449614),(1664,138553096126494),(1665,12322934001327489499150),(1666,8855365002462174257199),(1668,279805884750272098667825020966),(1669,7600923336362504347663),(1670,788217906391621767),(1672,846779546028277874),(1673,299615645461932311582196629529),(1674,571996609764109550677863374870),(1675,824256600088977543),(1676,842274297670066290),(1677,87421443268750),(1678,72846303838287613058605191),(1679,986399381686542483),(1680,8523413693231168536710),(1681,109412682375302),(1682,846779546565165170),(1683,279803768724178321057532600345),(1684,1058473471284396146),(1685,1098998718152204402),(1686,101716571013289),(1687,842274846889312426),(1688,12986944727088460570656),(1689,139100771688618),(1691,6862977020473640075402),(1692,1139539913509134509),(1693,1139539913509036205),(1695,986406527370879090),(1696,1135026963334570077),(1698,101717107900569),(1699,102815948431406),(1700,2064618),(1701,9150566928848098377817),(1702,968391028141899890),(1703,36572404390318332344270870),(1704,118209245339783),(1705,129207314800782),(1706,71032472544640484764606578),(1707,120410952876146),(1708,747778050492341194612722188326),(1709,1139534963089514610),(1710,846820507706706249576388157522),(1711,8486321976872633163830),(1712,1058470170803527855),(1713,65289927304997658451706002),(1714,100061396852759),(1716,72844680538322124993282214),(1718,1085496717980590253),(1719,129758144512139),(1720,13577348635934797389872),(1721,65289927079803932852248712),(1722,139100771664029),(1723,9298167939323516395550),(1724,963884132261617799),(1725,1121523315976298665),(1729,1058466322579603590),(1730,255041945181199821217651351566),(1731,7859263322892843270280),(1733,1058466322915647503),(1734,13872496542763753201720),(1735,1117015863091470423),(1736,9298176929482153582706),(1737,8855473096552094556231),(1738,279803768724178316658479456278),(1739,1008911880251703329),(1740,14508844018487257410486286),(1741,128104447197230),(1742,8634058125027780444298),(1743,846779546028138630),(1744,1135030265493815389),(1745,108202698242195238399959087),(1746,9298194954321929101383),(1747,9003065053099081228402),(1749,96768432914478),(1750,9150666051479267508390),(1751,9298276032309361516649),(1752,10588822942266880737311),(1753,8670956105778502721650),(1755,9335110974215340597362),(1756,8707921672960638042284),(1757,936862533691826311),(1758,9298240006267967209642),(1759,8671005660219421343883),(1760,1053967122072944819),(1762,569514684465991779837639254030),(1764,911198830801286066893874798640),(1765,8855364983771751915550),(1767,8486186877130685997079),(1768,8338910223695174844530),(1770,1914091971019407408),(1771,129207314825355),(1772,842273747042107549),(1773,76473598062703732787036274),(1774,1099007517198532722),(1775,6899911046515666509959),(1776,34155733450810477121011761),(1778,101167351849095),(1779,9298239982621621100591),(1780,123158188458017),(1781,131956429406289),(1783,846820506821127387566534443087),(1785,69823804974949733793865862),(1786,13208413754460270772262),(1787,968375087236694151),(1788,1040437628540108969),(1789,1785971),(1791,96723215973969593341706272),(1792,76171182131343341104029810),(1793,8633918495293162176626),(1794,8486430115490425069607),(1795,31435871654537908059422734),(1796,126447528566823),(1797,126456051392551),(1798,127005875298350),(1799,105563586494497),(1800,8855256894083166642233),(1801,65289927304997659861041304),(1802,9150620988537844391975),(1803,138548666589208),(1804,12322780866295170981919),(1805,100949106358957323512569887),(1806,11437373169657520111647),(1807,6125540257300004097690147737665578),(1808,8523287577596651708530),(1809,120960977657970),(1810,1058466323384852594),(1811,64685132308770368613965938),(1812,8670811983990337093746),(1813,2039994),(1814,950359589014364275),(1815,10738720903),(1816,11806425149670160719904),(1817,1523827),(1818,6899911046515666370695),(1819,8855365002463449587776),(1820,986406525491798130),(1821,23878056036510077672480790),(1822,1040450275608043655),(1823,1040455771018895529),(1824,279794095952431733781381193750),(1825,91277921235013572783104045),(1826,12322888959833724805134),(1828,1824026575072108616),(1829,8634062633025789837426),(1830,747805852612901954708832616486),(1831,87421711753358),(1832,1040455772965273639),(1833,1040432681274515591),(1834,113647623771502378138214455),(1835,1085494518957334697),(1836,9150666051479267631279),(1837,5030631862748276222603560121262214),(1838,9150296712868308394014),(1839,34155733468823776722993184),(1841,1040427732599824519),(1842,1058470169058599051),(1843,8523413693231168536719),(1844,1058472370967634059),(1846,38884584370696058699427461822308278304),(1847,130870389293264374365159455),(1848,279803768576604364068803043350),(1849,1058466322915647623),(1850,8892389113697330872488),(1851,1121523314097250473),(1852,1916979),(1853,1751932692720738310),(1854,1139539912234213546),(1856,1085496717511073962),(1857,87420772081710),(1858,1751930493697449994),(1859,39881383643388025501506792008601681967),(1860,1581110),(1861,1823983689688825871),(1862,86441110935733452277014553),(1867,15827815375333176762400),(1869,123155503587415),(1870,131954281685039),(1871,11806461178467179749408),(1872,16913350874),(1873,9150404801458388541468),(1874,83566574952471),(1876,1785981),(1877,113810125013131),(1879,129205167022126),(1880,96768164479022),(1882,96768433111086),(1883,8194254430216298598464748829982734),(1884,100065758928919),(1885,108202661326189092844003375),(1886,102815948193838),(1887,11142045110595588571147),(1889,136345952133207),(1890,2064602),(1891,131955220553809),(1892,106114953125934),(1893,7121285482350571135129),(1895,102816485367922),(1898,113813212414094),(1899,842267148361449518),(1900,26296534923593984359268377),(1901,100065759207481),(1902,83568722632727),(1903,103366643605651),(1904,1085496717980688557),(1906,1040432130646196270),(1907,10551893420373096783894),(1908,86441406191725022686732313),(1910,9335110971468507898056),(1911,136343804387383),(1912,1040455772226789511),(1914,8670938105125499658439),(1915,96722736381154319414001696),(1916,1917146),(1917,1121523313090437255),(1918,136351656190009),(1919,74961887183172657987985472),(1920,279807093454708262015361998880),(1923,138554170261582),(1926,8855473083357954695207),(1927,279803768724178326555694850080),(1928,1040455772025577647),(1929,131957100593264),(1930,1837521980522823709),(1931,14315218390085811142728),(1932,138555109884024),(1933,138553498427488),(1934,2064570),(1935,138552290164795),(1938,11843201539279130247199),(1939,240186664156269352916145717279),(1940,37783396393906147640672288),(1941,138554572750960),(1942,138555109081147),(1943,138552291049550),(1944,623979815212848661163731550350),(1945,1523837),(1946,195611453197918226425913270297),(1947,1044962121572728967),(1948,113809051148334),(1950,113261375897615),(1951,824258249557745814),(1952,100615582834826),(1953,11142342363015744405542),(1955,138554573144176),(1956,113643491624268673533354039),(1957,1121524412870746278),(1958,9150512902143969075257),(1959,26599578080273431238426646),(1960,1040430481513177223),(1962,132503030800430),(1964,10552249226735435120654),(1965,931005871798895159290219675704),(1966,136355146842232),(1967,931005871429744064899861381174),(1968,86871888371745),(1969,136355147104376),(1970,16913350842),(1971,138555109621880),(1972,128655344189494),(1973,911200039874571547719789625392),(1974,138554169868318),(1975,7600896314764337471503),(1976,93469629595694),(1977,871584748658219275904130596896),(1979,1058466323049365638),(1981,119859250921496),(1985,128657491427352),(1986,279803768576604378913216659487),(1987,70729023424472431599960202),(1988,8597025012095827361942),(1991,9150422813660022513722),(1992,8486367031562886520896),(1993,1581242),(1994,132503232192558),(1995,9298275991627162722397),(1996,9298086840441269624910),(1997,9298122867041077305433),(1998,871584749913088801011032358944),(1999,55916988589755603762937888),(2002,100949475365906288218857486),(2006,1917111),(2007,1008911880117485601),(2008,9150512868060786516039),(2009,16175022266),(2011,123159932985440),(2012,106115422830749),(2016,106114751733806),(2018,74962256293718160435380270),(2019,8486466127797655748697),(2020,1040432681274703918),(2021,123155906789409),(2024,138554572169328),(2025,138555109081203),(2028,69823546729544850796544150),(2029,279805884528870633537433624608),(2030,2398324453952576544793),(2031,9150593984536695742522),(2035,138551351525440),(2037,34155991687204313848209440),(2038,1139513520800653469),(2039,1499200),(2041,9150512907648506642489),(2042,129207314825423),(2044,12987070831177367224352),(2045,792726452680319022),(2046,106115422871725),(2048,8080642294215360282803),(2049,57128054056024804384047118),(2050,56523849616816649693036558),(2053,1085494515534741673),(2056,34155069282443334821085215),(2057,9335110967620082966728),(2058,626468692350956082178488336537),(2060,1058466322848489614),(2061,106690101873919229694304270),(2065,2398324455051618361358),(2066,279800745413397015364444094489),(2069,747675611052908593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c0ab89211289 0x2b7426b413b8046 0x13409d800d09f6 0x145a09dc157190e) (w 0x2a3c1b241618046 0x8ce21984808363 0x1a1a11ac3891479 0x4ec46e424f81aa)) (q (w 0x2be0118de9015e 0x2bc06d8d5711b9 0x13ec71140af9c66 0x8c14c86531262) (w 0x3894006413b815e 0x1884315810f0f8a 0x38cc09d8111024a 0x2be0268023015e))) (q (q (w 0x35cc0898d230265 0x12b414c800d01aa 0x2b4026802302ae 0x3aa206ac02302ba) (w 0x2b41a780d503b6 0x44632980ac821f 0x111c5c2805509ad 0x388c75441138016)) (q (w 0xe5c5b684810226 0x4443bd80d5015e 0x148c011815d095a 0x43c056865d083a) (w 0xd941dc8ea88227 0x43c32e841d0226 0x1dec06a80ad0a46 0xfbc29440d58222)))) (q (q (q (w 0x57425680d50732 0x444087802302ae 0x2b60118299015a 0x321c12989d91c15) (w 0x54402f84350ec2 0x53c0768763016a 0x1440568157015e 0x8c0a883e900a6)) (q (w 0x2b421a876102ae 0x321c026800d015e 0x13632e80ad02ae 0x27046f440af82c2) (w 0x8c056804d015e 0x13616482a88047 0x8c0ab8d870885 0x2be06f8a58815b))) (q (q (w 0x2bda06ac0b50071 0x2a4053839507a2 0x146c67b8a010c12 0x1d1407f81010a3e) (w 0x1b144a38681124e 0x20444198257054e 0x1d82053c4a1059e 0x39dc3b040a99ffa)) (q (w 0xaac12b85ce8203 0x1d82087c1911d76 0xc6c1a541119dce 0x4e0098aaa8227) (w 0x2bba099c5bd0ec1 0xb5c79480f90c6a 0x4ee232870a81f3 0x1d8477b888d099d))))) (q (q (q (q (w 0x94e602876082c3 0x11ca088c4cf0221 0x21dc49689530736 0xbae323800c8543) (w 0x313a103c2070ec1 0x10dc5ff42ef8caa 0xcf677b87608677 0xa9a1acc425117d)) (q (w 0x35843b043898592 0x122c24783cc872b 0x21d41b68421081a 0x78612481e08737) (w 0x183a124c1191921 0x5ec3ce439d8e16 0xf363bb83488773 0x20921edc6fb1ab9))) (q (q (w 0x2fda1f3c4210c1e 0xa3412443ef9b62 0x1b8c6524249834a 0xe12146c52f0136) (w 0x3c445bc828d0976 0x69629781a50b82 0x1daa146c1ab132d 0x107605a80cd0136)) (q (w 0x1dd221ac5651161 0x1647ef44439f66 0xdf420944478912 0x185c2d9441380b2) (w 0x9243b04467881a 0x123e2978e588493 0x1d847b788871051 0x1fd42068997091e)))) (q (q (q (w 0x1d82262c62d0286 0x131417144cf891e 0x5c5d544c58eda 0x1c2c37781470842) (w 0x265c20e84650d1a 0x1f5421487f5081a 0x13143168dfb0ffe 0xb8c7d98dfb0886)) (q (w 0x3a7c1818146802f 0x107423286cf0d1a 0x210c3ee82cb132e 0x3ecc26280170fe6) (w 0x37ec14684431bf6 0xeaa146c0e1002f 0x1074232827f0e16 0x1f5421487f5088e))) (q (q (w 0x6ac14680170ffe 0x5e4cb862d1bf6 0x51c36783031d3d 0x1db213fc5ab08ca) (w 0x49200bc767002e 0x5c6fd81430356 0x167c4c34017932e 0x67c7a1818903a6)) (q (w 0x1472092cdb70316 0x13a2146c40509da 0xb4433983ab8936 0x249c35742d1851a) (w 0x80e20686d30406 0x1ca2221c73108cd 0x2b3c30786331c92 0x3afa223c7130e9e)))))) (q (q (q (q (q (w 0x3143508665032a 0x52411e8c4b0196 0x1a4c4178c491dce 0x3dbc22386d50cf6) (w 0x50c15181a50ec2 0x20042d487ff0a6e 0x3ca4232839c888f 0x111c3ea84291aca)) (q (w 0x19443b58fdf1002 0x1ffc71980170206 0x1bd4681439d8fea 0x9044798c8b075a) (w 0x10340a18f6f088f 0x107409d86ae88cf 0x92c3ea84290ed6 0x10342338761091e))) (q (q (w 0x1ffc3fa839d0ff6 0x4ee719852f002e 0x2a14065835916cd 0x183a1acc52f1cf6) (w 0x1c2436e860308aa 0x222c204840510ee 0xd640a48aaf0d1a 0x142462586950e4e)) (q (w 0x1b429b82c105a6 0xe7611c823d0922 0xe2c43b855f0509 0x19ac1b286cf0bce) (w 0xd244a487250e7a 0x14dc1818359150a 0xd22142c6210a5e 0x1b34303860902b2)))) (q (q (q (w 0x1a34445840910ee 0xe741428149155e 0x124461c823d0472 0x1de40d2876100da) (w 0x1b5c2d4813b0a6e 0x1944081876b0a5e 0x2bca0acce33002e 0x1b3c3468e9f0606)) (q (w 0xa161658465034b 0x5646b28f2d1882 0x5c32881030ed6 0x111a081c13b1c66) (w 0x5660368867081a 0x123c3b08a311871 0xd66081813b1c66 0x6fc2828c0f0019))) (q (q (w 0x6fe08f8c8d0f62 0x44e36681130885 0xc6412c82c31439 0x90c12287270d2a) (w 0x122c4d981130ac2 0x2b1c5c3868f1116 0x1d842bb81bf15e6 0x10343188abd02b2)) (q (w 0x14dc3f488671e5a 0x5661b4852f0aea 0x1b543518e9f0f3d 0x1c4c212811f0606) (w 0x10345d58423158e 0x1dac0ac84910eea 0x6fe00b852f053e 0x3cac16587531755))))) (q (q (q (q (w 0x56424881bf1882 0xd6414f876b1aca 0x38cc29780170206 0x194467a41038276) (w 0x40443b041598206 0x1daa0dfc84b091e 0xa7c20e8465034a 0x5640df87df0d22)) (q (w 0x5c09d8103109e 0x3cba081ce330a5e 0x150c694413b8ca2 0x14bc04d8b2b0566) (w 0xc0c18085d082b3 0x1aba0d2c48f0ec2 0x30d436989271bd6 0x1dac4108825034a))) (q (q (w 0x1fbc40d813b02b2 0x6967198103002e 0x10743b5849104fd 0x6943ec8ff3053e) (w 0x209440d813b1042 0x38cc29781030fde 0x100c6c54103802e 0x342208ff48277)) (q (w 0x38cc29789351612 0x1d9c00b810303b6 0xdf425887c88207 0x197408141a580b2) (w 0x2cec1c78b66837f 0x36e212cc52f09ea 0x2de46d682f50306 0x341db81a91602)))) (q (q (q (w 0x14bc5e5815915a2 0x194c12c8b73091e 0x40c0ac8bcb037e 0x566719852f002e) (w 0x1b3a0dfc52f1509 0xace74f827f88ca 0x1d9479682850ec5 0xa7c3b58d650ca6)) (q (w 0x5c71981590a5e 0x116c67e87670206 0x40e7888760802f 0x56630783e710cd) (w 0x7de4ce805503ed 0x2b3c370849909d1 0x3240a54285851a 0xc666ab876a85eb))) (q (q (w 0x13d427b84a91409 0xe3e00b885e86b3 0xd641cec8f109a1 0xd5c26b43e780b2) (w 0x8b43b04357823e 0x16cc10283d2845b 0xb4c16a83451ae2 0xb5c3ca87910aaa)) (q (w 0xd164b082bc840b 0x2aaa1e9c0ef0149 0x1244206855d028a 0x10761e98d568813) (w 0xd2c4f781450411 0x1156328877a888f 0x1b5415e82c10691 0x21d46c786f501ba))))))) (q (q (q (q (q (q (w 0x68c0f6884f12ce 0x10943b0876b001a 0x1a8c8088e23181e 0x219c1d683c10a0a) (w 0x3d741ab87b1104a 0x384181811f10b2 0x1ebc1b6840886af 0x119e0a189af19e6)) (q (w 0x31ac20681450845 0x150416a8192828b 0x1bc446b83491c36 0x1c0c37f852d0daa) (w 0x19bc5c887190d4a 0x51442a8d93188e 0x1e220a2c123024e 0xb0416b834501ba))) (q (q (w 0x1d8412184468327 0xb4c16a81930302 0x20742aa866f163a 0x10941d681451042) (w 0x119c28286a309ae 0x10744ae800f0ed6 0x48c093811f014a 0x18ac1ab88b70546)) (q (w 0x48e07083090606 0x13ec0f68c0f075d 0x3cbc80887610cc6 0x48c3d988691eca) (w 0x38cc1c780e108aa 0x48e3b2811f11ba 0x287405a80cd0631 0x516751879f024f)))) (q (q (q (w 0x21bc62082cb024d 0x3a7c2c986ae824f 0x1c0c37d86d50e12 0x1d8a0c0c4911aba) (w 0x1dac3bc8d651a9e 0x51409385051c46 0x47c18383030246 0x47e71988dd0eca)) (q (w 0x292c15e82650231 0xef2091c0ef0346 0x68c68b8ad31a6e 0x258408c4127800e) (w 0x99415f4145868a 0x3cfa0a2c961028a 0x1e43b041a384ca 0xa1c17f84d280f3))) (q (q (w 0x90e27c8e2283db 0xa1e60685791cbd 0x22dc1008e390245 0xdec80981b08607) (w 0x32d410083d31a9a 0x40442898ca9104a 0x1dd412183030ec2 0x6c607081430876)) (q (w 0x219c722840d116d 0x52434786f110b2 0x22dc76386ae8607 0xc1e445870901c2) (w 0x5240d8876b0606 0x25740c985aa8607 0x144c3b088b70402 0x52418188251042))))) (q (q (q (q (w 0x1b2c3cc430381c2 0x49e42c812706da 0xc1c0a280b5028d 0x1d8445b8201024e) (w 0x51a093c05f00da 0x257405a81930b56 0x209445b81450402 0x49c79e80e11042)) (q (w 0x6c43b5830300be 0x1dcc3b2814301c2 0xe3c3b2862b0ca2 0x3c7446e8e33023e) (w 0x4c609887b0824f 0x51643385c9109d 0x7b43fa85c90ff5 0x5141658d57016a))) (q (q (w 0x388a0c9c7630876 0x1e620d8c42109ba 0x2ec53e8a8f202a 0x1c4c3498147016a) (w 0x10ec433884f0362 0x6c43fd43038486 0x355c05a81ed0fea 0x1d8c16582430e12)) (q (w 0x28540178c4c860f 0x2d454784871476 0xc0c183888b028e 0x64c02f806d0ec2) (w 0x10ec3b1829f0486 0x3bf40f6419387da 0x47c09387ff0fd2 0x2a745d588548487)))) (q (q (q (w 0x1a440f643038922 0xc0c32987f50fbe 0x222c4a987090486 0x1dac6b281470d1a) (w 0x49c08f838f0326 0x64e3288e3311ba 0x213c26e85050261 0x1dac5798b4509f2)) (q (w 0x1ffc3f488250392 0x2a3c80a87888263 0x7b405a80bb14fa 0x1d8c0e482cb0fde) (w 0x35940f642438876 0xc0e3ec87ef1fe6 0x3a7c1a6828917e9 0x10a43fd862f1eb6))) (q (q (w 0x1b3434688770faa 0x183c3ef43079116 0x1c245a284dd09f2 0x7b2184c1471116) (w 0x51c18383090596 0x15d42618e33071e 0x183c26e8b44860f 0xc0c6b283068613)) (q (w 0x64c09882430ed6 0x38cc46e8127023e 0x2b143b541318ca2 0x3da414f82570596) (w 0x64e2988f5d1022 0x1c4c121c6d50e0d 0x1374281851b0f42 0x22ec42883b709a2)))))) (q (q (q (q (q (w 0x1e6c53e8489095a 0x2d406680bb0ed6 0x21bc3f582cb03da 0x49c0c981311002) (w 0x38cc1c7811f11ba 0x391402383f4823f 0x3ccc08f40478196 0x2d6431a8330823f)) (q (w 0x3bd41ff41279e52 0x22ec524413187fa 0x33f408f87668327 0x7b62448398823f) (w 0x38ac08fc45b023d 0x1b4c49388e08607 0xb1c122834c860f 0x1a603482f4848b))) (q (q (w 0x1c4c3498b3d0295 0x3cda17ac7090eb2 0x12bc50243198352 0x3862198c35f06c2) (w 0x3f642414345875a 0x33401c876a86af 0x1294477438f816a 0x232458643af80b2)) (q (w 0x388c26e84610a36 0x2ad405a80590912 0xeec49f43bd8876 0xf9c1de876e87fb) (w 0x111e4a088248847 0x315a1abc8bb06ad 0x14145bf4461980e 0x120e1b3854e88cf)))) (q (q (q (w 0x14bc0df86d706c9 0x100462e88e4891f 0x50c6a98cd68803 0x137422c414380be) (w 0x30c1b74459884a 0x9ea064c0cd0192 0xfe01f819100ce 0xdcc45d83b50325)) (q (w 0x2afc5b5819386ca 0x51c01f814a84f7 0xca0a3c6930d8e 0x111c50740339d02) (w 0x208440e8825045e 0x210c6fa883e86df 0xf8426843b59076 0x129a1f0cbf30762))) (q (q (w 0xf0465d44478806 0x10f41c844998016 0x6c438f829e8723 0xa9c04586da853f) (w 0x1612045c44d01fe 0x54a07fc7030d8e 0x22620a9c597195e 0x279224dc48900b2)) (q (w 0x1e2411780c10d16 0x12961628672845f 0x4a254ce730019 0x22c4f2401386da) (w 0x1e4442c82cf0182 0x21dc1b780131bde 0x1c2c34186c70df6 0x20ac28f87130e12))))) (q (q (q (q (w 0x304053408b8ed6 0x2cfc6f7878886df 0x126e24d882a895f 0x542258c2730bb5) (w 0x69c3b044c580be 0x6660cc8760834f 0x1f2040c21b0101 0x86c0fa407d8436)) (q (w 0x7ae0f5876083eb 0x1d82037c06f0ec1 0x1cc3b0422b8456 0x66e0cd876080e7) (w 0x1d82274ca1f0ec1 0x28843b044ed94ca 0x142610d8aba89ff 0x2eba286c21b1641))) (q (q (w 0x25fc3b045118436 0x148e61987608a27 0x1d822a8c21b15a1 0x86c64940f581ea) (w 0x158668687608abf 0x1d822bbcd2d0ec1 0x35b43b045ab98d2 0x17066cf87608b7b)) (q (w 0x20a2e7c9810ec1 0x36ec3b040838436 0x179e48687608ba3 0x1d82301cd550ec1) (w 0x86c6d346179a5e 0x199672b87608c77 0x36e233ace650ec1 0x86c179468b8436)))) (q (q (q (w 0x1a5610d893485e7 0x1d8234fc69f0ec1 0x16dc3b046b792ee 0x1ae64be87608b6f) (w 0x1d8235ecd110ec1 0x86c4ed46bf9af6 0x1b2e10d8e028d83 0x1d8236dc9730ec1)) (q (w 0x86c38a46df910a 0x1bbe62a87608dc7 0x1d8237ecf310ec1 0x238c3b044d989b2) (w 0x78e0f187608e2b 0x1d8238ec9230ec1 0x34ec3b046858d0a 0x1c9650887608e3f))) (q (q (w 0x1d82393c21b0e5d 0x21043b04729a016 0x1cbe6b487608e5b 0x1d82399c21b0f4d) (w 0x29743b0426384c6 0x1cf64ef87608e73 0x1d823a4cb9b0ec1 0x86c2f8475393ce)) (q (w 0x1e065f487608be3 0x22b20cbc1970ec1 0x3e1c3b0479d8436 0x58e10d81628f43) (w 0x1d823d3ce290ec1 0x17143b0415b82b6 0x1ec642b87608b8b 0x1d82108c2110ec1)))))))) (q (q (q (q (q (q (q (w 0x35443b044bb8976 0x1a7634e87608f6f 0x1d823e2cae90ec1 0x396c3b047c998ca) (w 0xe8e1d187608fa3 0x1d820f0c1e10ec1 0x34743b045218a42 0x1f9e73187608fa7)) (q (w 0x1d822dcc5b90ec1 0x86c09b407580ea 0x7be0f78760826f 0x1d82123c2470ec1) (w 0xb643b0424b8496 0x7ce0f9876085b3 0x1d821e3c21b078d 0x15fc3b041e583ca))) (q (q (w 0x46608c87608aff 0x189a3f9cdf90ec1 0x1ec3b046278436 0x41e10d810680f7) (w 0x1d820fbc1f70ec1 0x48c3b0421b8802 0x1006011876a8247 0x32038c0711b7d)) (q (w 0x28a40a742fb85f6 0x53c38881508ec3 0x32388c02302ae 0x47c3af415382a6) (w 0x112c5c8411f9f26 0x2eac28c84010122 0x1d343ac86fb124e 0x2462aa86090e8a)))) (q (q (q (w 0x3ac228ccf930ecd 0x1b3a3a6c18b046e 0x1fb433e880194da 0x15547c982a30852) (w 0x145a406c1910ffe 0x173a411c3bb196e 0x1bec5c9483d93a2 0x282c3848a1506ce)) (q (w 0x12441dd83092032 0x148441e876b11ba 0x1dbc08f8a2b0546 0x20f40ab871c907b) (w 0x1554536483d823e 0x7244e588d3107f 0x12fc46948418546 0x21043b583090922))) (q (q (w 0x19f436786d3124e 0x38cc31687750596 0xc2641e85190eca 0x22cc5a6813b11d5) (w 0x212c66388970482 0x146416582a30612 0x208c46e413b907a 0x4ee3bc813b1f26)) (q (w 0xc2663d87b70019 0x1b1c482874d0699 0x2c743a782ff0daa 0xc243b584911e92) (w 0x11044c543098596 0xd403d8deb0e9b 0x1ee2aa830900be 0x2934389902b114d))))) (q (q (q (q (w 0x31ec21d81b1001a 0x1c4c12187aa8613 0xc24045882d1c9e 0x47c15185211c66) (w 0x4ec40e840d0c5a 0x3a0c3a6800c8117 0x2074206808b00be 0x1464165876500f6)) (q (w 0x4ec15185211c66 0x1dd43b788dd023e 0x15844b8800c80f7 0x1ec28c81570216) (w 0x1de408f82a30a42 0x22e248801280f7 0x6443a1829f100a 0x203c71b88030aaa))) (q (q (w 0x3e4c3f6880b1012 0xc14152410b8546 0x9040c8880d11d2 0x90e33e86cd1172) (w 0x234c20681b11059 0x1b4c4938243103a 0x1ec09d8e330cfa 0x38cc08582cb0eea)) (q (w 0x212a14fc07b0276 0xb2c14f88470486 0x1ec09d8e330216 0x1c1412e8bbe8217) (w 0x1c841e786c70de6 0x18b4021806b0e46 0x6446848545134a 0x38dc40188cb0aaa)))) (q (q (q (w 0x1fb44058809101e 0xbfc48240439f26 0x1b5436387ef068e 0x3d2443d874f06da) (w 0x124416585550322 0x100402187710eea 0x4ec03d810b0046 0x123459b406b8aea)) (q (w 0x31c0678065079e 0x298c7038da310f6 0x206c44b824106da 0x1ac423884b198e) (w 0x8c20080430596 0x4ec2ba82a30216 0x10e328877900f6 0xd9c035c0b5090d))) (q (q (w 0x33e6a6819280f7 0x220c154807b1405 0x3c7203dc191128e 0x2d9421740438086) (w 0x181c29680c7089a 0x1d1475d847508de 0x1b144a388d70e02 0x125c2c740c78d86)) (q (w 0x194c021410b95be 0x4ee7c98fe68087 0x3c72085c36d0215 0x3ce400640438086) (w 0x10e71580428327 0x3fd426b805f08b1 0xa82121c3bb1aa6 0x11fc68a429f8182)))))) (q (q (q (q (q (w 0x36c15a8f8f0f0a 0xa8c04d80e5016a 0x14bc7c980170ebe 0xa863ff80431c66) (w 0x22841548a610b5d 0x62c11b858d0aa6 0x19d46b788b118ee 0x34229847f09da)) (q (w 0x39405a80db056a 0x14bc09982a30136 0x10c00b8e330ebe 0x9545ca43099f26) (w 0x62423e8b6f0146 0x4cc38f87d10336 0x23321e7c52f0ca2 0x19441e7824b0612))) (q (q (w 0x3e4c00b875f0ca6 0x92e71982a30086 0x176c66788cf17b5 0x1fbc2f084031bba) (w 0x249c33486070a3e 0x1b3c3698fdf10ee 0x1fec3fa867d0542 0x5c3af87ed0852)) (q (w 0x92c32882a31f26 0xa860218e330a5e 0x73c04d80e50f39 0xd9c2af43098a5e) (w 0xf3e05a80d708ea 0xa9417f83050ef9 0xf4454943058482 0x147c30787070c0e)))) (q (q (q (w 0x251c49386cd0e8a 0x334c2ed44298d8a 0x10a4482825705fe 0x62c182884b1062) (w 0x2af41b2838b16f2 0x194431884c3037e 0x92c184876b0a5e 0x38cc7c980170ebe)) (q (w 0xb2c15082a30086 0x395469442ff8a32 0xc14367818b10ee 0xbfc45788eb0cfa) (w 0x1dac32885190596 0x5c3af824b0612 0xa8c0218e331f26 0x2af472842a18542))) (q (q (w 0x1ffc4668305037e 0x38cc297865110ce 0x3e4c409824b0086 0x974134822285ff) (w 0x22e44a3818b03aa 0x3fcc1b2811316f2 0x233408381bf157a 0x219c427824105fe)) (q (w 0x14dc15087ff1026 0x5c3af83090ed6 0x92c29786511f26 0x194c15180431c66) (w 0x7566338c3a820f 0x348457381550456 0x12f40c4824708fa 0x12ec332800d01ca))))) (q (q (q (q (w 0x6aa123c52f0b7a 0x4cc331800d097a 0x91e29785b7048e 0x124479586691e5d) (w 0x9761658cf50ed6 0x4ec12e86951261 0xa8c12383090a5e 0x10c00b8e330ebe)) (q (w 0x41c7b38f93020e 0x614139844884bb 0x2d9c2b284410a22 0x91c29781bf091e) (w 0x9a67c980170ebe 0x41c12e82739262 0x97615180431c66 0xd945bc8ae702a9))) (q (q (w 0x154400683b7195e 0x2d9c220825916e6 0x9740d581bf04d2 0x1d7c08382470612) (w 0x10c2978f93002e 0x34a2083ce330546 0x144212ec18b0aa6 0x14bc1d48d290382)) (q (w 0xa5c4e18a7a8543 0x28d41e74297822e 0xa8c0c58297016a 0x3d244ac83ce85ff) (w 0x34a40e68553022e 0x5a42488c5b05fe 0xa8420081570a5e 0x1b1217fc2cb0546)))) (q (q (q (w 0xaa415a855f04a2 0xa5c05a80d101ae 0x3e4c00b875f0316 0x1944150810702ae) (w 0x10c719824b0a5e 0x376c25842518546 0x60c08b868b01a2 0x9446d681cd030a)) (q (w 0x55c7c980170ebe 0x14bc32882a1020e 0xa8c0218e330496 0x11847c982cb1bd2) (w 0x38cc02181070046 0x34632987790a32 0xbfc67a413b8276 0x4ec083802308c2))) (q (q (w 0x5c3af80d1048e 0x3d9c0218e331f26 0x10c719827301a2 0x38a09dc0d10546) (w 0x2d9c220825916e6 0x4ec0d581bf04d2 0x41c0ab802301a2 0x3e4c00b8e330ebe)) (q (w 0x15ba00bc0430546 0x38ac00b4043924e 0x3462c68af0802f 0x1202071c18b0905) (w 0xdfc131801f176a 0x25c46f4407980f2 0x1112083c157006a 0x1a8c09e845f0156))))))) (q (q (q (q (q (q (w 0xd8c47640ab8a0a 0x217a09dc05b00b2 0x12cc02c4017802e 0x3b5402f84b8837f) (w 0x16c1be879b0f9a 0x23a20dfc1bf0276 0x149a0ecc1d90472 0x5c3b1424b802e)) (q (w 0x16c1af83ae84a3 0x211c41589c684b3 0x1f480c42639096 0x1f60ed8b4512c6) (w 0x1d7a134c0171881 0x38c1f942738606 0x249c0d840e38446 0x9ce7c98272856b))) (q (q (w 0x48e1008e830245 0x15fc124806f0f41 0x3b409184cf1c1a 0x9cc71982511c56) (w 0xbfe01a82488247 0x330c15f82650231 0x2444480e91d06 0x9441398201000e)) (q (w 0x2bec3b542659c66 0x2d406c8d8f132e 0x1e84037824903ee 0x15fc70681230ed6) (w 0x99412884cf04e6 0x32d2091ce2b1c66 0x43424482c10cd2 0x10ec53e8e3915d6)))) (q (q (q (w 0xaf2086c20101da 0x2b4c24482c102c6 0x15547bd8fdb1fd6 0x234c466840d1936) (w 0x1464086824b05c6 0x38cc12880ed0402 0x436125812304e6 0xc7a0b1c0ed1aad)) (q (w 0x146412081630c9e 0x9cc7c98251021a 0x43612581231c66 0x4c134864f12c9) (w 0x1f543ec85930fc2 0x1dac719824b002e 0x22c4094163821a 0x1fb44018e371016))) (q (q (w 0x3f6a045c24b1f26 0x207424885551bd6 0x15547ed41f7904a 0x9263ff87f10fee) (w 0x4e2068ec30025 0x26844df86210409 0x19a436a89b31c62 0x124431587130e1a)) (q (w 0x9240098859105a 0x3a404581f7081a 0x92c0918e330402 0x9cc0b1810d0ed6) (w 0x3b401c40139c56 0x4c719827304a2 0x62c1808f428117 0x22e436a8d291c62))))) (q (q (q (q (w 0x23f438985531ed2 0x25943f48bab1fb6 0x5c3ea87d90b26 0x22c009824b1c66) (w 0x3b609185190482 0x14bc5b98c0f05d5 0x58e1258b40821b 0x35bc00684bd05c5)) (q (w 0x92c6f981890b3e 0x191a0fbcdb70a5e 0x58c29781f701d2 0x92c71987ef1e3e) (w 0x19046b7416384e6 0x12f4323800d021a 0x2da086c52f0cc6 0x3d74357871307ee))) (q (q (w 0x1dac7198f93021a 0x58c20682730482 0x4c045851901da 0x23f4089410d8246) (w 0x4944ff4113881a 0x3e4c29786630c8e 0x44c45c89970496 0x14dc7198765021a)) (q (w 0x146407681630482 0x43609180130116 0xa0418d83011c3d 0x1c4c36a867b1c62) (w 0x363c3348bab179a 0x3b40b1810d01b2 0x4c29b8273002e 0x1464120808b0ed6)))) (q (q (q (w 0x1dbc3ba8e2b0246 0x34074842c8027 0x5bc494869f006a 0x135c02980808117) (w 0x5bc27d81511c5e 0x18841a7801281db 0x21c446d40138eca 0x37ac616805f020e)) (q (w 0x1da46f487790ee2 0x10040ab824b1f26 0x47c00b80130ec6 0x44e3298d48821b) (w 0x37a2086c45b0219 0x3e4c091c517096e 0x47c00b80130ec6 0x251406c82fe824b))) (q (q (w 0x55c7f7808b1842 0x47c49c81248117 0x4920b1c0170ec6 0x3b40d5416f85e2) (w 0x2514329877b0ff2 0x22c0b1816f0a32 0x92c08f810d024a 0x1dd400b80130ec6)) (q (w 0xa341d540139c56 0x22e07c877a802f 0x4e78e86510025 0x39c5a1410d85fa) (w 0x1cec4658f150d26 0x2b24572870f093a 0x1e8c7c88803181a 0x204c40487d70856)))))) (q (q (q (q (q (w 0xeec32a880f0f72 0x162c2c68d75075a 0x3abc29986850f62 0x19543b3411f8026) (w 0x30dc1e08e00824b 0x3f0475a81990f4e 0x3abc0548bd30312 0x47c09287670026)) (q (w 0x178c6f0411f9fde 0x36346e485ad0bca 0x1b3c36888771366 0x209440d833d0aaa) (w 0x1a142c68f4d1042 0x340a0b1c0130a66 0xdb43ac876b01ce 0x15545648ae50e62))) (q (q (w 0x36342f1840a82df 0x1d6443b8b4307e2 0x1b3436780e71116 0x1a440b0833d0ed6) (w 0x5bc3ef87c10f52 0x1de400983430856 0xeb41dd877502c6 0x10ac342858d0b16)) (q (w 0x3abc29987b11aea 0x58e009811f0686 0xb2c0b7c2030679 0x216440e88470f56) (w 0x10ac3ba81630fc2 0x162c3188d750776 0x15d426185330f62 0x4c08f83431d5e)))) (q (q (q (w 0x86c601819282c7 0x4c757815b0776 0x180c02f81ae8327 0x1b3440b888b1686) (w 0x1eec3d2833d02c2 0x64c1a18ff30fb2 0x5bc3ae41af8026 0x15d426187630596)) (q (w 0x35d431887790026 0x1dbc00987751d5e 0x35d4317842b035e 0x3abc2ba84c30c62) (w 0x4c0b1811f0686 0x47c1a18663021a 0x2bfc1608e3482c7 0x22dc36a8201067a))) (q (q (w 0x1c7c3ba8d710e76 0x14cc342858d0f62 0x1034376416f8026 0x10ac0b78847103a) (w 0xeec02f8779046e 0x2fb475a8d75075a 0xb643d8858b0b1a 0xd0c75785330d0a)) (q (w 0x4c0b18775023e 0x34940cb859c82df 0x47c1a1816302de 0x64a08fc0131d5e) (w 0xeec1ca85330132 0x1ec20b1c01307da 0x4c08f85330c9e 0x64e0b1876882df))))) (q (q (q (q (w 0x175c6f5898b0edd 0x58c1298c3700be 0x193c3d881930026 0x1644009816f023e) (w 0x17e208fc11f0cb6 0x247c28286a30df2 0x5be0098339196e 0x27120c9cfb90025)) (q (w 0x314418a80f51c5a 0x98400941978026 0x7de7678012835f 0x4a101c3330025) (w 0x7c400941e983d2 0x816757801283e3 0x4a10dc9010025 0xc440094249861a))) (q (q (w 0x94618780128497 0x4a130c3390025 0x4340ef4265862a 0x9a6136801283bf) (w 0x4a136cd470025 0xcbc00941eb83d6 0x9c6138801284e7 0x4a135c26b0025)) (q (w 0xcdc009428d8616 0xb8e19a8012857f 0x4a175c10d1265 0x2b5400942f194e6) (w 0xbfe565801285fb 0x18ba180ca6f0025 0x2e640094303821a 0xc262898012860b)))) (q (q (q (w 0x4a185c5230025 0x32b4009430d9812 0xc466158012861f 0x4a18ac5ef0025) (w 0x2df400940f581ea 0xc7e64b80128637 0x4a197c5ab0025 0x3af4009433397da)) (q (w 0xcde6ba8012866b 0x4a19cc9d50025 0x2f1c00943638b82 0xea66ec8012872b) (w 0x4a1d5cddf0025 0x29e400943af9dbe 0xfde5cf8012879f 0x3932205cd1f0025))) (q (q (w 0x39a40094429821a 0x10be71a8012885b 0x4a224cd5b0025 0x185c00944599b22) (w 0x117e31d801288b7 0x4a23fcdb30025 0x4341934483916a 0x160868004864f)) (q (w 0x4a246c9f90025 0x2f0400942f385e6 0x12762a68012891f 0x4a258c6bd0025) (w 0x5b400944b79d96 0x12ee360801282db 0x4a25ec6cb0025 0x29c4009412b8256))))))))) (q (q (q (q (q (q (q (q (w 0x13b63778012899f 0x4a288cc3f0025 0x13640094513986e 0x146638a801289b3) (w 0x4a191c3230025 0x1c9400945238d0a 0x15165e880128a4f 0x4a2a6c7270025)) (q (w 0x2a4009433d867a 0x15463df80128153 0x4a04bc10d012d 0x26400945619716) (w 0x15be48f80128133 0x4a2c5cd390025 0x7fc00942b7856e 0x1636397801283ff))) (q (q (w 0x4a2c7cb9d0025 0x434336459d970a 0x16ae77080128b3f 0x2222d6d0050025) (w 0xd6c0094089821a 0x16be3fe801286b7 0x4a2dbc9090025 0x388400945c19a66)) (q (w 0x17963a480128bc7 0x4a133c2670025 0x34ac00945ef97fa 0x17c62f880128bf3) (w 0x4a109c2130025 0xf2c00946039c4e 0x185e48a80128797 0x4a310cf890025)))) (q (q (q (w 0x56c009462b8f4e 0x17162e2801282b7 0x4a316c7b10025 0x844009462f963e) (w 0x18ee7a580128423 0x4a332cd790025 0x434374466d8f2e 0x1a1660880128ceb)) (q (w 0x4a345c69d0025 0x20e4009469598a2 0x1af67f680128d3b 0x4a360cd190025) (w 0x3b5c00946c3975a 0xa4614880128d97 0x142a0ddc10d0375 0x784009450b821a))) (q (q (w 0x11e623c801283c3 0x4a03ac0750025 0x7bc00943298652 0x81e103801283df) (w 0x4a16cc2d90025 0xf0c00946e9978a 0x94e12980128787 0x4a049c10d0125)) (q (w 0x138400941cb8396 0xabe157801289c3 0x42376c7470025 0x4440094011821a) (w 0x4e0b080128223 0x51a01fc10d007d 0x13fc0c4410d821a 0x58634a8147866a))))) (q (q (q (q (w 0x193219ac11f1065 0x24ec35185a30baa 0x13fe130856f0a0a 0x1416665863d1c45) (w 0xc445e8ba10109 0x32340bd836106ee 0x24ec28281c5038e 0x62479c873d0332)) (q (w 0x13fc3368267001a 0xcd408f85310caa 0x1cf2042c1eb04da 0x127430b84b11d92) (w 0x11042ef41c5865a 0x1cf4282c6cb0436 0x9b430b81891f82 0xb2c40a45a383d6))) (q (q (w 0x168c331463d8c3a 0xcd408f8531010a 0x11dc29c8770810b 0x26cc2d98675012a) (w 0x1c3434980930df6 0x2e1c09787130e12 0x135426e85150a3a 0xddc01882e1003e)) (q (w 0x33464e83b106ca 0x23e47a388651eda 0x6643b58237038e 0x3c79c80790e7a) (w 0x6243278483001a 0x130c04283150676 0x9b419a811f0a62 0xf6c384403183d6)))) (q (q (q (w 0x37ac3bc86af0922 0x271421288b700f3 0x7ac0188e4b0ed6 0x255a042c11f066a) (w 0x297c62984910812 0x3d1c4328f071eda 0x392c3b5808511f2 0x47c19a81eb0062)) (q (w 0x186402f8d9a810b 0x10942ea82ed11ea 0x2aac4e28c4f0912 0x314c20680cd1772) (w 0x21947838f6d1022 0x62432788f91e8e 0x392c3b58085062a 0x14c413681eb0062))) (q (q (w 0x51a018c335023e 0x204410d80859e72 0xc419a811f04ce 0x15f4006409583b6) (w 0x32097c43b04f2 0x29347b84085810a 0x51e21d821b1c72 0x1c26a86490939)) (q (w 0x14c421d8ccb028e 0x47c4088031066a 0x15541b68286828f 0x1f843ec87e312ca) (w 0x9e63b587e50fd2 0x372c39a84910121 0x1f1c3dd87c30f96 0x38dc4658ac08123)))))) (q (q (q (q (q (w 0x2bec6a783ad1006 0x1de41258491062e 0x130c13c8091019a 0x2463b5881104ae) (w 0x353c143c3170495 0x1f044278809019a 0x204412b80910fbe 0x17c11640918ed6)) (q (w 0x19543278090845b 0xc419a811f028e 0x1d5426a4031812a 0xa4c665843b0bfa) (w 0x2fdc11682aa8123 0x2563638693019a 0xc608f80311a91 0x195414c84ff066d))) (q (q (w 0xac40e28f60828f 0xc40a388651eda 0xa620a3c11f066a 0x35220e2c65502de) (w 0xc40a381c5023e 0x64c30e8c42828f 0x51c2c887730caa 0x16420a3c031023e)) (q (w 0xc601881470cb6 0x51e3328f390c29 0xc608f8fad0061 0x47e1738b0b056d) (w 0x20920e2cf550e79 0x12443e588591376 0x8b63b58d5d12ca 0x20ca149c2051021)))) (q (q (q (w 0x2fdc7b642b1840a 0xb86381869311f2 0x1944170822d0edd 0x392c02f84250ed6) (w 0x3e540e28ffb138a 0xac410d81f70962 0x8140f58293051a 0x149c43141c58062)) (q (w 0x18aa173c0310a66 0x62475a8199085a 0xb9c13281f71f2a 0xb9e0e2803103c2) (w 0xa5c3c742ed9066 0x4d405e822d073e 0x197c2ee82e10b7e 0x59c55283650a2a))) (q (q (w 0x109421b84dd0ca2 0x1dac07d84db09ae 0x340ad86b700a6 0x7043bc831700be) (w 0x92c6d586df0332 0x9c47ca81891d6a 0xb9c176881103ee 0x2f601881e1038a)) (q (w 0xc405e865f0b21 0x2f432b8030817b 0x163429982d8817b 0x3eb41028513099e) (w 0xc605e8031038b 0x3ce41a9802f05f1 0x7860188dfa817b 0xa5e01882051df1))))) (q (q (q (q (w 0x1d4c15f81990311 0xc3434a824b001a 0x6660f0815b052e 0xf3216cc0311df1) (w 0x1d9c1f28deb1852 0x190c1848053001a 0xc5c12985e50bae 0xc343bc81991df2)) (q (w 0x62418d842b04ca 0xafc34a803104c2 0x1dbc0f082970496 0xc41028ea08333) (w 0x1a5404242978332 0x56c14b8085861a 0x10c39042e783c2 0x3ad4295818b0a7a))) (q (q (w 0x337c675862d0aaa 0x64c7648d411df2 0x1de417381990062 0x66433182970d2a) (w 0xb9e0c98f608087 0xb9c09c861f1979 0x66401882970086 0x3d419740438ede)) (q (w 0x1b8408e84f28273 0x10e32780428333 0x3b12017c02f0665 0x1212021c0430062) (w 0x2eaa017cc0b005e 0x17c12942978736 0x37ec04242e78296 0xbb6102803102b6)))) (q (q (q (w 0x146a09cc5330271 0x34c42558e851e2e 0x249c1738063159e 0xcf436686d31116) (w 0x209c43788150596 0x146a031c7eb108a 0x3401784891e52 0x30c3388687007a)) (q (w 0xb9c0348285016a 0x1b4c3b5888b124e 0xb2c19e80130d9a 0x1f7440c8843100e) (w 0x194468080630c3e 0x10c176865f0272 0x195c3288ce10062 0x197c2c880430062))) (q (q (w 0x1d02009c2d90086 0x1c3a0402f828e 0x3eda017c02f065e 0xc4299802f0062) (w 0x4c10284cf0026 0xbe00980310042 0x8ac0c482dd056d 0x144a021c11f04da)) (q (w 0x2614750406384d2 0x9a401880630a62 0x4e009802f03c2 0x53c32f81350421) (w 0x27c32185a709aa 0x13b42ce86951c5a 0x136428983dd0a46 0x4c2998833040a))))))) (q (q (q (q (q (q (w 0x3a0c129402f9bf6 0x2192018c5210c56 0x5f46ff86a30412 0xcac39c82371056) (w 0x7c3b385df0436 0x1c742e785a3016a 0x11e43b581db010a 0x4c01780310a62)) (q (w 0x12bc05a8ac280c7 0x3a0c39c815508a6 0x1dac4e2821b084a 0x4d612b803108f2) (w 0x37ac74f88cb1555 0xd8c05a83170412 0x4d400386b90ef2 0x18c32a865104f2))) (q (q (w 0xbc0188ec31022 0x1e00984790ed6 0x3d1c32f85190269 0x11bc37d87091756) (w 0x2c4447c8c53084a 0x99c76180071e0e 0x11e43b58a851022 0x4c01780310a62)) (q (w 0xd2003c76f00c6 0x1c7401ac1511432 0x4c018800702ae 0xc40094007805e) (w 0x22456f402f805e 0xbc0038ef880c7 0x714100876e800f 0xbe00380130e5a)))) (q (q (q (w 0x144c741806f0dd1 0xbc010813584a6 0x32003c0070026 0x58c0ed80218cda) (w 0x1d9c1c48c4e805f 0x204432d864f04ae 0x1c4c36385cf016a 0x1ce42e884030a3a)) (q (w 0x7c26a84dd005e 0x1c0b185cf0ec6 0x195c6de402f8026 0x136429184d50c96) (w 0x13b434a85331c5a 0x1c10280310a26 0x193c37e41398026 0x16e40378cbf0746))) (q (q (w 0x86c24e86cb0d72 0x11e440888330cda 0x1be09c8013000e 0x313c7a3849316ad) (w 0x2d43278c531e0e 0x3a0c39c81550cae 0x1c017813900de 0x1dbc00984790ed6)) (q (w 0x1be3278ec4805f 0x41a017c02f000e 0xbc0ab81510cb6 0x3302017c0070026) (w 0x1ba209cc1eb0086 0x4e413281ff0d72 0x4c003802f0e5a 0x4e29981ee800f))))) (q (q (q (q (w 0x136455c8e2d0bf5 0x65c34a824b04ca 0x4c29980070562 0xbe32980908027) (w 0x4e620b8c1b06c9 0x51e27a843709a9 0x14143a88f390271 0x58c0428531005e)) (q (w 0xbe003814703b6 0x84431685d70bf5 0x3ad4764820f1f2a 0x194c216862b004e) (w 0x94c28984ed0d2a 0x2e0a09cc007040a 0x13ec55c8c7f0306 0x19840b0805309ae))) (q (q (w 0x20420b1c2650d2a 0x4e40894197851a 0x622009c0070026 0x4c6fd41138d2a) (w 0x8140098ef8838b 0x24c0348ff283c3 0x1a606686c71c3a 0x24e14689dd0bb5)) (q (w 0x254173806b0ed5 0x155429e87230d26 0x1d7c75a818b19d6 0x179c2d3835f070e) (w 0x9c3b1862b02b6 0x95c3bc81e51d6a 0x1dd42eb852b04a6 0x99400986530c5a)))) (q (q (q (w 0x1ae0e2800703c2 0x12b40bc89250a51 0x23c5a78a3901e2 0x1d7c2cc8766812b) (w 0x1d4c3b180950ed6 0x1984035822918fe 0x17c329862d0bae 0x1de4009800704a6)) (q (w 0x92c18b8265061a 0x212035c1c503c2 0x1ac77c408582b6 0x4e003865d0026) (w 0x3ad2035c653000d 0x3b1204ac1c70382 0x1984003406b80d6 0x70631e89ec82f3))) (q (q (w 0x13b432e86531099 0x4e410280070a66 0x786419806b80d6 0x4f42ec84691621) (w 0xb4283815d015a 0x62417c8d9d038e 0x7dc1468f39017a 0xa643428dd1001a)) (q (w 0x214017826d0cc2 0x1ac298802302ae 0x1c009865302b6 0xf7c1e2408583c2) (w 0xfd2049c1eb0126 0x357437f86f118a6 0xf643b485290912 0x58c0b083c500be)))))) (q (q (q (q (q (w 0x10941d680930496 0x13ec2fd84d70ca6 0x10040ab8007028e 0x2140bc82990a62) (w 0x4e00981e100d6 0x1c00986531d41 0x4e003865900d6 0x313c56f80c11585)) (q (w 0x194c52f88f918a6 0x5cc0ba881104ae 0x11e43b58007006a 0x4c0e28139005e) (w 0x7140188012805f 0xc636487e48027 0x4e009802f1df1 0x4a017c5131021))) (q (q (w 0x1ac7d680070cb2 0x4e2b78298800f 0x1f944078e9f10cd 0x175c4e28ef8806b) (w 0xac410d838d0266 0xbc0f58205000e 0x1a54054818880d7 0x3162042c0070fe6)) (q (w 0x167434a825306e2 0x24e419802f00d6 0x313a054c5c10225 0x114c7b688f9184e) (w 0x2cc07d8525149e 0x51c51f84d709ee 0x81c12b8ea10cc6 0x270c02f802f03ee)))) (q (q (q (w 0x14c17182f1057e 0x3ad40d3800d02c2 0x92c107830d000e 0x3be2056c09300d6) (w 0xa400680531b82 0x5841868c6d037a 0x2b40c48781040e 0x1c049802f03ee)) (q (w 0x1fcc18840ad80d6 0xa453b85f68167 0x2543a981bd02ba 0x6240cd8c6d0aee) (w 0x8c059829905c6 0x92c0b080ad02ae 0x1ac049830d03ee 0xd22017c007005e))) (q (q (w 0x186c3f5406b9e4a 0x11742cc85dc8127 0x10ac6d080930ed6 0x16f432e8547090e) (w 0xc5c0c481cb0f92 0x21402f80a3013e 0x144c27686950b3a 0x1ca4054877904a6)) (q (w 0x20cc1588007005e 0x25616583ee8127 0x2b622080f7181d 0x2642059c66d0d95) (w 0x16fa05ec1f30052 0x2f425840f78b4a 0x7ac003828d0436 0x44e01780930526))))) (q (q (q (q (w 0x114c3c5882b0d31 0xa6c0b383b90aa6 0x27d43b580fb084a 0xa5435b84db09ae) (w 0x4f60f38e9e8273 0x14c09c87670ab6 0xa640c581a70436 0x8541718eb5130e)) (q (w 0x6247ca82570ef2 0x1a541328161062e 0x44c394830d0496 0x24c32f865d0ca2) (w 0x3f22017c007005e 0x38347e281cd1c7e 0x169c6768dfa8127 0x14c18486430cc6))) (q (q (w 0x116c57c8de51646 0x294c125820f0312 0x81434582271d6a 0x383404985350666) (w 0xb7a089c007005e 0x180c00683610c7e 0x62408c85e30b5e 0xfdc18085450672)) (q (w 0x1b6c136809907da 0x4e60f58e0d04d2 0x24c089852f1f59 0x32049c007005e) (w 0x1884016828f075e 0x2b342a581030312 0x81413681eb0a6a 0x1c01780931c1a)))) (q (q (q (w 0x333422d83b28207 0x38340818eb50b1a 0x24e003802f0126 0x24c13481390d15) (w 0x1fa017c007005e 0x99407a816106e2 0x92a03fc2b10d2a 0x40432d8255041e)) (q (w 0x69c7b88eb50052 0x1c01782b100fe 0x1fc103866c80ff 0x2042049c6cb000e) (w 0xe0475089c50bae 0x62435f81010126 0xbc327826d03d6 0x24e003807f040e))) (q (q (w 0x29dc5da831d07d5 0x15ac2bb85d30c32 0x12342d086bf0202 0x14c125864f05c6) (w 0x1cc32c841f0096 0x1c0b082650436 0xd942eb8b6281eb 0x2ed400382330902)) (q (w 0xde460083648207 0xc741f581030a8e 0x3a6c6724103800e 0x184c17081170ebe) (w 0xe14583803b0c22 0x27d4212835f11f2 0x3a843b58dc109b6 0x85475a810301f6)))))))) (q (q (q (q (q (q (w 0x5ec1a08c7f0306 0x14c025841f01ea 0x1964327821b00e6 0xc34103802f0cb6) (w 0x58402f824b04ca 0xee03f80070126 0xa475a81010ded 0x92c0b0803b034e)) (q (w 0x1644003802f0126 0xa6017865b0cb2 0x1c01dc20704cd 0xbc32b807f0052) (w 0x13b41d48c7e8053 0x2462025c2270a26 0x3ad402585350c76 0x10c267864f023e))) (q (q (w 0x383415b82dd0232 0xa60148007005e 0x3f047588e830165 0x81413681890336) (w 0xbe0428029000e 0xbc0c380750c2d 0x6f2017c029000e 0x4cc0aa830b005a)) (q (w 0x9b40c480b31d06 0x10e0148007040a 0x17040c1848d0f89 0x28ac274824a8097) (w 0x1fe09e845c80e7 0x83c12b8eb50316 0x92c2898763062e 0x11e419485c10ef2)))) (q (q (q (w 0x1c014802f0086 0x251431140859066 0x2c8c00685131512 0x55c0a7869f0a2e) (w 0xca42e0804b010a 0x10c3f3802f08f2 0x32017c029000e 0xbc025c30d0a32)) (q (w 0xa400380430fce 0x61c03a803a805f 0xbe0148007005e 0x262c413403b8cb6) (w 0x37ac6fd861b10a2 0x94c32c8e2d00be 0x9b4039864f0a26 0x20cc23c8329030e))) (q (q (w 0x10e0038029005e 0x41c1718a891c1d 0x1a7c0a8824b001a 0x1f9c01d804302ae) (w 0x11e4003832904da 0xb40aa403b8052 0x65c24e402d9d06 0xbc0c48101005a)) (q (w 0xa4003803b040e 0xec103826704da 0x1a54025402d800e 0xa4003802d0fce) (w 0xbe32f802d8076 0x1d8c18b825700fd 0x62c2e0824b0a26 0xca41368ccd1d6a))))) (q (q (q (q (w 0xee3bc883308f2 0x92c171894508b9 0xbc01d815712e2 0x170432b87d3001a) (w 0x61c0c1826d03c6 0xa423c80070652 0x3dc376402f805a 0xe14365835f153e)) (q (w 0x3d544c880bd1456 0x6240cd81f30ace 0x197c123847904da 0x1c01786510cae) (w 0x3201dc02d0052 0x146401d87e7061a 0x99c01780070052 0x194432b865f048e))) (q (q (w 0xa4003802d005e 0x28ac29a8e66805b 0xca41368ee5026a 0xb4706802908f2) (w 0x1714006402f800e 0xbc2bf83010e5a 0x1c014802d1c1a 0x1d9c0738cb2800f)) (q (w 0x32ec1bd800c8053 0x342c0c08824805b 0x3345fb81111952 0xee1bd8ab2805f) (w 0x1a4c718802f0f71 0x1dac11687030daa 0x10f401d800c805f 0xf544b387d88077)))) (q (q (q (w 0xa43b5802f0fc2 0x160c26a83bb084a 0x14cc32186450ede 0xa3400981d3062e) (w 0x892014c653000e 0x1ac45c876b01ce 0xd44078c610d9a 0xa43e387e51e1a)) (q (w 0x1c18b828d0026 0x1b4553401383a6 0x38142e5853b0922 0x220c6ac822d1c2a) (w 0x1c4c384867b0df6 0x28ec3b5876f02b2 0x2f7c26a83ad09ba 0x2420580f31fea))) (q (q (w 0x94413a8e2d013e 0x59400981d3000e 0x1ee447a87d68027 0xa63b58d0b1196) (w 0x37ec41980130ee9 0x88447484388027 0x218a017c2411e86 0x5943b340138026)) (q (w 0xb2c70488b2806b 0xa1c4c44043800e 0x1c12080431c2a 0x4c6fd8ca319ae) (w 0x1d8c00380350a66 0x99201ac8330eea 0xd46fd80f31c5a 0x4e431801302ca)))))) (q (q (q (q (q (w 0xd60fd8ca70851 0x3862009c64f0025 0x1bac1b383f3080e 0x2d40228019090a) (w 0x19f44d3827d0d9a 0x220c501404b8482 0x19f415286cd0b9a 0x329c28540738322)) (q (w 0x4c431407583fa 0x1fe13080aa8027 0x55c329842b1b2e 0x106c47040858046) (w 0x1152049c3ff0806 0x193c43140ab8c36 0x4e05580128167 0x216432a80431015))) (q (q (w 0x207205ec8550c9e 0x1c02f806d1aa6 0x3cc32880bc81e7 0xfe205ec85b0f86) (w 0xeec1b988f30806 0x2a60c280a881e7 0x51421e803b0059 0x3d3405481f10ca6)) (q (w 0x193c433879901e6 0xd943b3834d0596 0x334366876b0ae2 0x26b432a88b90176) (w 0x6444318a810446 0x50c4198dfb000e 0x1c4198dfb0a66 0xee3278734805b)))) (q (q (q (w 0x64432a87b91166 0x1ca054c7c7000e 0x195459887b90076 0x17c0738d530ed6) (w 0xb43e387cd0152 0x186c05e80070156 0xb60098dfb1066 0x218c003865507d1)) (q (w 0xb63b1802d0156 0x119c32982910855 0x218c10186551bf6 0x4e01681570026) (w 0x38c2016c10f08ed 0x9041228f43006a 0x1bcc4938296806b 0x1ce33e87748077))) (q (q (w 0x2a62448a5516f5 0x154c45c875901c5 0x90433e8feb0d9a 0x38e5e4807c817b) (w 0xf04079c1f10b0d 0x3de540835681eb 0x1d6c07dc3e306ad 0x2ec3ba8c4503a6)) (q (w 0x4066fd8007016a 0xaec30383930371 0x9042e3825b10ee 0x52c4d38aa10d1a) (w 0x40600385370202 0x74c3cc80b501f5 0x90462284b9134e 0x37ec003810110ce))))) (q (q (w 0x4065408dfa81f7 0xf40fd807515e1 0x2d40068d991236 0x22ec1ab8e3d0722) (w 0x904645873b0202 0xb2c16382c313f6 0x15d429b80fb18c2 0xf66fd80070caa)) (w 0x143c3c480b501ed 0xf46828ff30972 0x19446fd8655000e 0xf600988330ebe))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,3320540048901900681222),(3,46),(8,3189387694596430503603068560057932088762089487),(9,126456052301939),(10,15704932439),(11,123323420671523352381489177),(12,124836680667673518697349151),(15,14161666199),(16,15704604806),(17,1761313),(20,38219645824560844143699809809333608480),(22,59489890163013391590610494728813535254),(23,50183022305175722226365433067197554730),(24,7626800101776549271042559341690934),(25,596758131408097923638817374322),(26,53175245398903425531660500433637785632),(28,127008022642802),(29,8701433526455779793781003018428448),(30,344406965753087208510244320104350220550158),(31,6287829258592844106737360927113231),(33,69517699248849510969114638),(35,3724368744993824620565539639617852106329964558),(36,2535581004225035443403865492676622),(37,249948204666270947511558294147600240297794127607881742),(38,11437274089914821189654),(43,11437526309087280939033),(44,127008090284239),(45,1121523315238363340),(46,1843315),(49,307045703955067151167474892825),(52,4828500659719883984879414827332607612526264351),(53,215421214094086426219935694879),(55,2040026),(56,8671005660219421483147),(57,11806997106822568337440),(60,337599989490953371475733809273451131322400),(61,1022603459960624828984276213807),(62,76473229046742067241336879),(63,76472638728387871808626803),(64,927820147581829167),(65,113260302032943),(66,9335038895179147665441),(67,708186330525489717430808944659),(68,849264348114804446112893894681),(69,623958353384939715981673234457),(71,995415378846400626),(72,9298276030116714438770),(73,479159448195149100312825702514530428649487),(74,299607786041963093164753674254),(75,62480652685583583982843168605641965590),(76,12281856078),(77,1058472920454709362),(78,1103506163989913714),(82,1035928528602734689),(83,579392511970517377058615795734),(84,7139945511449727631767999143477278),(85,1974387),(86,9150571452794127147122),(87,968389382498361479),(89,2039923),(91,1072111387911702669827462397966),(94,4685516417073845634494937111461902),(99,28409287425890310251487321304264585782441577734191),(100,23576710133417695275835402),(103,7933032308978427805810),(104,7464513553994379998260925821222956),(106,127008022347799),(112,1695927),(113,626468692793686942745235669039),(114,8671010164365583343730),(115,14429347855),(118,8302021234748061622319),(121,129758144315531),(122,129758144454795),(123,76473229100791863664910486),(124,309521583406453126157295681561),(126,2064491),(127,103669853607938883508887577),(130,8671010155020405497970),(132,1121523315909517519),(133,299612925378793142670347132953),(134,1072090532207275337998464704534),(136,708172730073229160141054795798),(142,1841989291971141638),(144,3579078221848289452046),(145,1008911881929482273),(146,2072640),(147,2535600811265664009480567834206240),(148,10551947455322220773387),(149,129207784521867),(150,14206428078128464511811598),(151,623996741539562493402816790642),(152,8670938105125566800014),(155,71032915266509249379713071),(157,9187518998432672112754),(163,123709756711026),(166,255039526444008785631066185753),(169,8523413663541200306314),(172,871584749913088770774127009824),(174,105563720712225),(175,29319661219454987001913369),(178,1581171),(182,12953313437),(183,9335169514414970069149),(198,86743637538542289527496718),(199,4169428075403597389838),(201,12953403549),(204,2515249074904044549947286211485702),(209,824258247879999602),(210,8671010166568365187225),(213,1058472921126355058),(214,299616552525263421529146122272),(215,12282405043),(216,871575984278145038657843224608),(218,8486470663288825045142),(219,435608955238943130092068502454892681674762),(220,277330306866150151540777033775),(221,2515298594621383736943424573800476),(223,41875732759209444812566014132010541104),(224,76171477274730071985692727),(225,76170591763471540606828700),(228,9335110967620418527346),(230,9150666051479267647654),(231,1058472920454586482),(234,581901642269121693334019063922),(236,91277847448042775972798509),(237,14698537099),(238,32340684347767820887670790),(239,1342130966025822218),(244,15772000427),(246,8302021235847640359001),(248,15771984011),(250,1053936882281431087),(251,12148170866),(256,9150666050926625734753),(260,97024377134875824259072022),(262,10588994101595125514272),(265,100616924930162),(267,9298240006267967209613),(268,792352958149339777467081490464),(269,98415552807026),(270,130869429999517199419834399),(275,1581239),(278,56829527426906984994210541569772888146),(279,4605615709386669192257265234823796636101754935),(280,2810220603309908574118997187653465000548876335),(282,1013428677844263113),(287,123155772538913),(289,581898014790141573661959913503),(292,12617924778),(293,1540266),(294,833266547921461383),(295,8486470661086244921458),(296,1540274),(300,1121523315238363278),(302,1058472913676345383),(303,4543794599350173914218779511013512),(304,16980091037),(305,337599989490953373892478477224549462433824),(306,1458346),(307,1917109),(308,12282388594),(309,12282388627),(311,708166387603330048300157231130),(312,12013690994),(313,16980123837),(315,41210936224587150240700897138117329011),(316,337599989572097870612158911638599652261920),(317,76473229078271665967931506),(318,19647110820264355939172366),(319,97024819964834275916177430),(321,4612122915974116999197),(322,123323420671536547729367072),(323,1392701),(325,2454453846526542553223684694417430),(332,105563720744993),(335,1042382087327481035551121268761),(336,614090803705735640322612805679),(338,279794095989347741577211330592),(342,138552827338838),(343,1135039063265132683),(345,4685536234389827135951622015025174),(346,1062218750328093600992308355104),(347,136901547188390),(360,58488567355921001171205125268318715929),(370,1139547610090717298),(373,1008910230916923488),(375,128655813705752),(377,1035946124077326383),(378,874050957662197947152369704974),(379,1116998273120780440),(381,716158662683476102),(382,1058444330199466098),(383,129204898324594),(384,100616455241842),(385,1837536825339363418),(386,15772164269),(387,11843944725587562201120),(391,1135039063265132714),(393,2454456322406842629050850762940448),(394,136904365744242),(396,1044962121572868231),(399,846778446986231923),(400,1842040971433844776),(401,12617777311),(402,9298194926832661831741),(403,4575067278447493840924),(406,12953559197),(408,9187519000632232583282),(411,16979935389),(415,123153624596544),(418,12323339315397743992863),(419,11806425149670160793647),(423,1843324),(424,5111781309412621775474955117543538),(428,8523409193480704680050),(429,53801368292831764477640735),(430,216059672625224),(436,3579060206902842753046),(439,579392511970661504891276730393),(445,118210990121095),(449,2373319253934111589753369781477423),(455,1040394189776609303),(456,986407080079597715),(458,100617327837352),(460,8302021240248908120221),(462,68010194907122953115787378),(466,8302021239695461113970),(467,41210611666414574669019477041283711111),(469,828762948294205575),(474,886440030384621486984829550630),(478,571994494771501847447356047391),(481,8670798477591716356242),(483,8080642291466648051759),(484,2454367173192523396179511424000022),(485,1139539913844285554),(487,134155586691186),(489,8486470648441726771297),(494,129207784546474),(496,8523382168583600185458),(499,8523409192380924551282),(500,131954280636463),(503,26296202859673312393682958),(507,101167352037490),(510,581898014790249665552722427926),(512,704545),(517,120410080772243),(521,1058472921126330575),(522,968374537145335943),(523,123709286916303),(524,1085487920612720775),(526,69521315270119995648917601),(528,12987016787981905813536),(529,69823546725036846611693599),(531,34759827421229969580310534),(533,1008911880251736097),(534,129208053096587),(535,828762948294066311),(537,118211795902578),(538,8892389116447519457394),(539,120410819158130),(541,120410953375858),(543,118211661160562),(545,68457675951880885720917222853313921056),(546,963886882650996851),(547,12987449133545797451801),(548,139103388999794),(552,1139528917520367730),(553,1116998272919207993),(555,1053968771272007719),(556,1135031363327942770),(558,138551350943808),(559,1099006961804787759),(560,74962071826276326110314610),(561,1135034114791653490),(562,127247965455200005283831830),(566,100948589850123809736286222),(568,128655746375744),(574,9150643533480057020530),(575,1058466321237434482),(577,124259511984242),(583,103366375063686),(588,1058466323317743731),(589,9150593980686123450457),(591,15052980064444113051673),(594,15089693387712696221721),(595,12986944724889504055321),(596,8670956117324985417866),(599,56829162284100301369451494536578220087),(602,123709622419609),(603,869291496448434329),(604,2398324453952106733582),(605,128654806958127),(606,1053918188100534319),(607,299615645461891771489036132384),(610,10738720783),(612,1364621477110136854),(614,792357796324418850233786949664),(615,12282314866),(616,990912328974811250),(617,16926990841650492131721238),(623,7140034650688970015761707878244384),(624,9298240006268302483570),(625,2535581007247682051848164851703840),(627,1135030266030686301),(633,37480131907821365445066780),(639,626470204061641925474833899634),(644,7674777888648898789423),(645,1342132619454013450),(646,851278747340455983),(648,15772041355),(651,123158188490785),(663,129208120270962),(665,15436898419),(673,128107803238514),(674,12617965682),(678,1053962723153567791),(680,129204831215731),(685,128657491673142),(686,34155733468823776454246414),(687,8523413684433464639535),(688,15772123275),(689,33853797202363193859080249),(692,1400686012351053880),(695,16980000925),(696,139102919516373),(697,871582331028445444661406564384),(706,93696215596118192817561625),(709,139103993348269),(711,12282151026),(712,123158188507169),(713,8855364996965891448886),(714,37480722275694266527842348),(715,127008760848519),(716,299607786041985620508739362830),(718,100066967830643),(719,4206091864026900660242),(725,132506923581613),(726,6567549832735775522830),(730,1974336),(731,109413688991858),(737,57127316186261854995341326),(740,66196436765371994835517454),(747,124808731189362),(748,134155586912370),(749,134155586650226),(756,96718677764131256539545629),(757,139104933027954),(758,136905641074802),(759,124259243548786),(760,8486331036853211119663),(761,1396198901304148006),(762,255044967754003262176997089294),(764,134155116634226),(765,123709756686493),(768,614089292400855664595276783768),(773,1139545409791606890),(775,12987052816778924843040),(785,138554170146880),(787,71032952232041246001872943),(791,12953469085),(797,136904835522726),(803,74962256293718160435232903),(819,100615985488010),(820,279803768576604373966018437152),(821,213308745809960),(822,1917075),(823,222652312666118),(824,224851335921670),(825,224853617901608),(827,279807093454649707523289243680),(828,3514655),(829,3547439),(830,11806425149669892284448),(831,3449113),(832,3514649),(833,3547417),(834,136354609651826),(835,8486470661086043594866),(836,11474419802734741610528),(840,9150593972441799458873),(841,3547423),(843,218256548134952),(844,36573843362474465589395478),(845,195166803951656),(846,1139539910623338610),(848,3186983),(849,139102919475357),(851,3186987),(854,3350827),(855,12987052816778589241376),(857,3481903),(861,1819518576525467666),(862,139098959634589),(864,101167351783538),(865,465496586640511594948123082766),(867,3547447),(874,3547457),(875,1085496717980950733),(876,1843418),(878,222656742391880),(880,224306009833544),(881,8486470661088258187311),(883,15053002578592818323462),(884,100617327558790),(888,3481935),(893,3383639),(896,3514711),(904,819742553557581857),(909,1117024664621293736),(917,36271648864101102483046444),(921,7674777888648294653999),(922,9150449851754554531870),(923,24181431311148993462222862),(927,4462672361673624434188937089769486),(933,9150666051479267770566),(939,124259109585010),(940,3383631),(944,87971601784970),(955,136352328237113),(958,19647258394225192691089440),(965,963870386419859479),(982,436899197472727065),(999,1117024664621293735),(1005,8486186877128538316823),(1024,794794079433583558814008270886),(1032,1917106),(1044,34155733486838174628306975),(1045,1117015867252736089),(1047,130869134851607621483626527),(1049,1917043),(1050,8265105228602035347534),(1055,1042382087290700146190479450150),(1062,9298240006267967348906),(1065,128658296512614),(1073,2064499),(1074,138554170409056),(1077,1040455768535589002),(1081,116010826260627),(1083,3449209),(1084,14832836817),(1088,34155991763778153507848224),(1089,3383655),(1093,3383583),(1095,8265006119717513207839),(1098,995399432169300110),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,69518842983037269615321177),(1102,100953571006960863132860430),(1109,2941215),(1112,1058473471284658290),(1113,34154552733070276633559054),(1115,2072672),(1116,3383599),(1117,119311441690777),(1119,26599578134303431016497166),(1120,36573843403009611417452576),(1121,299615645461932312132019552281),(1125,8486466157489234174016),(1130,36574286084320138245832736),(1133,299615645461887276137289482254),(1140,11142297321521979711530),(1148,138554170064950),(1149,7600878300365559554063),(1153,1117027412460847293),(1155,74961665925842512922214550),(1157,118211527385238),(1160,9187514494833447780466),(1161,36574175471421784959868953),(1165,19647258394216945615552526),(1166,106115288629401),(1171,3514721),(1173,1445708812874547232),(1174,3449143),(1187,3383607),(1189,2629943),(1190,19647073926779507122053142),(1191,26297162157928486757777430),(1192,195611453197918226425913270294),(1193,3449175),(1194,2810143),(1199,1292563332980850710),(1202,9150593984536427307062),(1205,113810192195723),(1206,2040042),(1208,87971601784979),(1219,1062978720179241074),(1221,66196436693305054948753422),(1222,42041784819369028507202486142413168672),(1223,1058472920119394418),(1225,23879015370789649801011222),(1226,26599578080260235488075790),(1228,8670983144970466771151),(1229,138553096077336),(1231,279805582297415733729370046478),(1233,9298212941231439749181),(1235,19647110820264355939139598),(1236,116560246309013),(1238,14508844000472858901004302),(1240,932333094467477639),(1241,3481969),(1246,1040445877024571527),(1248,118208171581593),(1252,932332543839166602),(1256,118208171532426),(1257,113812742193233),(1262,1135043461982617789),(1265,13872496542212319518776),(1266,13872496542762679066649),(1269,7637672709877576908938),(1270,9150639008432972570679),(1271,19647258394225192691040270),(1273,4464580488031405129753),(1275,279803768244540444497489870862),(1277,1116976274834137143),(1278,851280397144834163),(1279,71032915262005098922950770),(1281,13208332681418425950255),(1286,129207784038539),(1289,10670497807),(1291,120410953302163),(1293,1445686270402904086),(1294,19647258430258388293386262),(1297,1103499570611110003),(1298,1085481323139948679),(1299,716156463526002822),(1302,8264961083723387428887),(1303,131945757810735),(1307,113810661957767),(1311,120410953302130),(1312,13577366650333239574576),(1313,3449191),(1314,5030631862445970836595770831593519),(1315,54103894787536067051593742),(1322,123709622509772),(1323,7084297404314104045593),(1324,968389382498336903),(1327,138555110015096),(1331,14094557299),(1334,1042382087290659613793833115686),(1338,8486186851289478258712),(1341,101716906573991),(1342,986407080079573106),(1343,129207382008013),(1344,139103993290957),(1345,8634058125577939419334),(1346,124259512524914),(1347,1837521980254511180),(1348,123705729687699),(1350,12986944727638752886809),(1352,36572404367797585294180384),(1354,26599578134303431016529942),(1355,118209782145162),(1356,14698561741),(1358,103367622153040725921095702),(1360,16926990841650492131688462),(1363,34155733486843123370377230),(1365,29319698144468883111936022),(1367,29319698112917294823981070),(1371,9334998371030180708458),(1374,1139539913509396685),(1385,100616656593031),(1392,1121496924475826326),(1393,968389382498762887),(1398,111225344855148633803726895),(1399,36574286124867380379582496),(1400,7464223873909382567510261274902572),(1401,10551929453568162258970),(1405,66196141545404274179309590),(1406,986405975736017011),(1408,1058472919313989746),(1410,71032952232058840738758770),(1415,1058466873409683661),(1416,9298276030116244635762),(1418,15938405764483546472462),(1419,871610736541923756916582121486),(1420,11437373169657520209951),(1425,98416425255046),(1427,96718234826095207838384153),(1429,1017933926738837618),(1430,4206335084793312657414),(1431,139101106733120),(1432,8486430102296889712670),(1433,14765744211),(1434,2292152473388800892537029227970585),(1436,1950094376806318112),(1443,824242854582960266),(1445,9298276029016866521177),(1446,34155991687204313848217632),(1449,827042477460455760500823244872),(1453,11806353092076122865689),(1461,1139534964968824946),(1463,1139534962686836850),(1465,129207382007947),(1467,113810125013127),(1468,127008761258150),(1479,118207768879242),(1490,37481017459623292949594152),(1492,67708000345698095848497304),(1493,12987016787981637378080),(1496,118211392823431),(1498,136903762043084),(1499,1040450275608289415),(1501,623994324019996184319509495980),(1502,2676402517830830543467554402369686920184979478),(1505,8855256894083166822423),(1511,120410550649032),(1516,9298240006267967594698),(1518,12987489698378708353056),(1522,1121530463204868153),(1523,9298240006267967594703),(1531,10551929453568162258958),(1532,121510599155912),(1533,38219483530618670629929661365341126678),(1537,120410080436338),(1541,118761685377159),(1543,120960977100914),(1548,299615645461932318730632953888),(1550,1974490),(1555,16926990841650492131713038),(1559,12618009843414642122777),(1560,74962256311735308865028210),(1570,279798327561762288056119066655),(1575,138554169819160),(1577,9298212981920081043527),(1581,1008911879848075288),(1584,9150666030035837517881),(1585,15200626076826045120544),(1592,1117015867454496920),(1593,123155906756641),(1595,571996609764109550677930729494),(1597,118208171499662),(1598,9150296712870456139806),(1602,8265118731706551247004),(1604,119310904819827),(1605,130868618266211813188427790),(1612,1135039063399309484),(1615,41210936217157393979016444960349552672),(1616,12323433909682220646414),(1620,8265069173412978876431),(1621,9150666052579047956630),(1623,127008760782983),(1626,41210936217151951820151936521968410656),(1627,139102919409821),(1628,986407080079450226),(1629,986405979695497331),(1631,963870386017198219),(1632,100615985414282),(1634,968372336846889098),(1635,8486511180284925698087),(1637,1099002568590942322),(1639,1040445877024710791),(1642,86866720579599),(1643,113260301246479),(1644,138553096405056),(1645,119860592877646),(1646,138553096519758),(1647,138554573013104),(1648,138553499271264),(1649,255042247670909137507758366745),(1650,12617969311018801094687),(1652,279805581116675472230868787222),(1653,138553901924454),(1654,129207717552333),(1655,9298194960922890854439),(1656,138553096323126),(1660,8855364983772758269967),(1663,26296202859679909463449614),(1664,138553096126494),(1665,12322934001327489499150),(1666,8855365002462174257199),(1669,7600923336362504347663),(1673,299615645461932311582196629529),(1674,571996609764109550677863374870),(1677,87421443268750),(1683,279803768724178321057532600345),(1684,1058473471284396146),(1695,986406527370879090),(1698,101717107900569),(1700,2064618),(1701,9150566928848098377817),(1705,129207314800782),(1707,120410952876146),(1711,8486321976872633163830),(1713,65289927304997658451706002),(1723,9298167939323516395550),(1729,1058466322579603590),(1730,255041945181199821217651351566),(1735,1117015863091470423),(1737,8855473096552094556231),(1738,279803768724178316658479456278),(1739,1008911880251703329),(1740,14508844018487257410486286),(1745,108202698242195238399959087),(1746,9298194954321929101383),(1751,9298276032309361516649),(1760,1053967122072944819),(1762,569514684465991779837639254030),(1764,911198830801286066893874798640),(1765,8855364983771751915550),(1767,8486186877130685997079),(1768,8338910223695174844530),(1770,1914091971019407408),(1771,129207314825355),(1779,9298239982621621100591),(1780,123158188458017),(1781,131956429406289),(1787,968375087236694151),(1789,1785971),(1791,96723215973969593341706272),(1792,76171182131343341104029810),(1794,8486430115490425069607),(1797,126456051392551),(1799,105563586494497),(1800,8855256894083166642233),(1801,65289927304997659861041304),(1802,9150620988537844391975),(1803,138548666589208),(1809,120960977657970),(1816,11806425149670160719904),(1819,8855365002463449587776),(1820,986406525491798130),(1821,23878056036510077672480790),(1824,279794095952431733781381193750),(1825,91277921235013572783104045),(1828,1824026575072108616),(1829,8634062633025789837426),(1831,87421711753358),(1833,1040432681274515591),(1838,9150296712868308394014),(1846,38884584370696058699427461822308278304),(1847,130870389293264374365159455),(1848,279803768576604364068803043350),(1849,1058466322915647623),(1850,8892389113697330872488),(1852,1916979),(1854,1139539912234213546),(1859,39881383643388025501506792008601681967),(1860,1581110),(1861,1823983689688825871),(1862,86441110935733452277014553),(1867,15827815375333176762400),(1870,131954281685039),(1872,16913350874),(1874,83566574952471),(1877,113810125013131),(1883,8194254430216298598464748829982734),(1884,100065758928919),(1885,108202661326189092844003375),(1890,2064602),(1891,131955220553809),(1898,113813212414094),(1900,26296534923593984359268377),(1901,100065759207481),(1902,83568722632727),(1907,10551893420373096783894),(1908,86441406191725022686732313),(1910,9335110971468507898056),(1911,136343804387383),(1912,1040455772226789511),(1916,1917146),(1917,1121523313090437255),(1919,74961887183172657987985472),(1920,279807093454708262015361998880),(1923,138554170261582),(1926,8855473083357954695207),(1927,279803768724178326555694850080),(1929,131957100593264),(1932,138555109884024),(1933,138553498427488),(1939,240186664156269352916145717279),(1940,37783396393906147640672288),(1946,195611453197918226425913270297),(1952,100615582834826),(1953,11142342363015744405542),(1955,138554573144176),(1956,113643491624268673533354039),(1958,9150512902143969075257),(1959,26599578080273431238426646),(1960,1040430481513177223),(1964,10552249226735435120654),(1967,931005871429744064899861381174),(1969,136355147104376),(1973,911200039874571547719789625392),(1974,138554169868318),(1977,871584748658219275904130596896),(1979,1058466323049365638),(1985,128657491427352),(1986,279803768576604378913216659487),(1995,9298275991627162722397),(1996,9298086840441269624910),(1997,9298122867041077305433),(1998,871584749913088801011032358944),(1999,55916988589755603762937888),(2002,100949475365906288218857486),(2006,1917111),(2007,1008911880117485601),(2008,9150512868060786516039),(2019,8486466127797655748697),(2021,123155906789409),(2024,138554572169328),(2025,138555109081203),(2030,2398324453952576544793),(2039,1499200),(2041,9150512907648506642489),(2044,12987070831177367224352),(2048,8080642294215360282803),(2049,57128054056024804384047118),(2060,1058466322848489614),(2061,106690101873919229694304270),(2065,2398324455051618361358),(2066,279800745413397015364444094489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c30284950371 0x19f42e3825b10ce 0x21dc0668cff134e 0x2fdc44586cd0d1a) (w 0x110c329884e80eb 0x9047188d9903f6 0x1d47a68c610596 0x3345fb888b0d9a)) (q (w 0x195429b803d0ed6 0x1c328875f0026 0x1c66b86550ece 0x39c424f89f6807b) (w 0x193c01e40fb9a4e 0x37ec0d28600807b 0xf400988330826 0x194c0bd41018c9e))) (q (q (w 0x9400e8c89022e 0x2a0416089fb196e 0x1d41dd807d01c6 0x193c01e85371bf6) (w 0x4043b5875f024a 0x1c00988330caa 0x17c0718dfa80eb 0x4c419800700ea)) (q (w 0x4e3b18651007a 0x1a9c0ca800103bd 0xb4c0fd866b0d42 0x269c48d8d990366) (w 0x5fc0ef40019c76 0x19bc35286ab032a 0x3114459827d008a 0x4c431403d8482)))) (q (q (q (w 0x11635581de8027 0x15c24b82cf0ad1 0x1d61b3809280af 0x1f61d684dd09ad) (w 0x1c4c37a8d030842 0x108426e8b728127 0x10345db82f5001a 0x1b9a071c5c9087a)) (q (w 0x1d74260811d0716 0x6c1d68cb701ee 0x39c42ae8f85155e 0x10c4071848908f6) (w 0x14dc003840d0b92 0x3d200dc76b0c9e 0xc62071cb730c82 0x6a40778bb704ee))) (q (q (w 0x202207bc26b0dd2 0x3dc2d688030036 0x89c3b5877501ce 0x6e071864f000e) (w 0x135c65d86450815 0x1ba2080cf85075a 0x2f41ad82c11ca6 0x404248882b1026)) (q (w 0x89c003806d081a 0x394c3c440bd88d6 0x89c40182c105ae 0x278c0cc827c8203) (w 0x1abc20784110202 0x1c4c3a7800f02b2 0x200c2d68c8b0dd2 0x124400382271a0a))))) (q (q (q (q (w 0x5bc19b4103904a 0x19c40628a94820f 0x10443708427023a 0x56435784ef09d6) (w 0xc5c247410f8922 0x1b5433e8e310202 0x184033810f0e26 0x2f440188250206)) (q (w 0x130c3188227000e 0xf205ec1070eba 0x2d406282bd0582 0x1ba4000800f0352) (w 0x213c2d682410003 0x2f440d8ca9067e 0x14dc2ba82a3000e 0x6c071864f0c62))) (q (q (w 0x6e6fd87750026 0x3d412582151931 0xc6201ecb7303e2 0x3205ec1a90c76) (w 0x2f600380bd078e 0x57c3748efb1c2d 0x209c40a840d06b6 0x3c6c11380070c36)) (q (w 0x2f43b587750026 0x89c00d8663007a 0x105200dcdfb0026 0x3dc1e3800d0352) (w 0x194c01e8659000e 0x194c113845c817b 0xd6a07ac01b0026 0x3f4c413806d0002)))) (q (q (q (w 0x90429b82a30c36 0x3d43ba8575000e 0x194c01e80bd0ed6 0x37ec009801b0cb2) (w 0xeac52b40018ebe 0xdec64f87870582 0xf4c2e4843106ca 0x200c4098809014a)) (q (w 0x20c1d3401b844e 0xb04622804b0ae2 0x2b4c05b8df70dea 0xbcc00680ef033a) (w 0x32d201ec0070482 0x16b41ca803d15a6 0x1dbc55e858b0036 0x37ec07380e3001a))) (q (q (w 0xbcc29985750c4a 0x2cc00980070002 0x218c32988630eea 0x20bc37a8fa48037) (w 0x379c428883700da 0x216c4348827102a 0x89c003861b0c9e 0xf600d80010026)) (q (w 0x202440284910625 0x202c40788031026 0x20e131884e8097 0x288c22284fd1319) (w 0x1b441580830b92 0x9ac374818915a6 0x14cc2c5835b035e 0x20e0038dfb01c6)))))) (q (q (q (q (q (w 0x37425f82c1085d 0x205c65a82010922 0x20c40e881b104a 0x12c299858b000e) (w 0x40098775044e 0x2142025c03d0036 0x216c4138b4b0626 0x186c7e88fd3055a)) (q (w 0x400d803d0096 0x20cc3af88630ca6 0xb4419083488003 0x1c2400b8239047a) (w 0x2ac00040178d9a 0x3b9c4aa8a9c8003 0x2341b680468037 0x11e157800c807b))) (q (q (w 0x600980e10001 0x2022009c3bf0255 0x223a025c2271dfe 0x55c32a842b00fe) (w 0x186c000877b0046 0x1fe6fd861b069e 0xd0c43180850001 0xada000cdfb00fe)) (q (w 0x1604124407f85d2 0x6000875e8107 0x5440a780250101 0x2045918154810b) (w 0x124c555408d800e 0x331c74b8e048157 0x400c12840b78da6 0x2dc3be40bd84ca)))) (q (q (q (w 0x5f205bc2411c62 0x204006856f1a36 0x1c0008085011a 0x20463d800c811b) (w 0x3860008551000e 0x28c077c05f0179 0x2ddc00f8a668147 0x55c35e851681eb)) (q (w 0x37a2080c00101ef 0x20ca081c96b144e 0x1532087c00d0aa2 0x2052070c00701c2) (w 0x236005861b011a 0x20943ec8877045d 0x37fc33486cd0d9e 0x44e1208d8f08a6))) (q (q (w 0x2e00580811a35 0x213c3ef829f0f1d 0x363c6ff81130d9e 0x1dd4059808d0482) (w 0x20600380010016 0x2043b580e11bf5 0xc7c08a4081821e 0x5f445d89fd1352)) (q (w 0x2a042b880bd003a 0x39c0aa814f020e 0x400380eb10c6 0x1da200ec8330012) (w 0x37ac0aa805f0e6e 0x1d9c120811301ae 0x1dac65d83ad0ede 0x1d9c0038241003a))))) (q (q (q (q (w 0x242ce81d30166 0x37ec3ba80010102 0x299c0518d52803b 0x1dd412080071066) (w 0x37ec00381db001a 0x7407a801d0ece 0x2067f7801d8002 0x39c07186e90179)) (q (w 0x236419800710c6 0x1ba405e805f1981 0x4003808d0932 0x2040038a2f1066) (w 0x3212040cdfb003a 0x218c6058df7020e 0x205a046cdfb004e 0xfc428f88250922))) (q (q (w 0x92a051c6f50e26 0x38c4110831703a6 0x227205ec6d50cf6 0xeb405e86f50146) (w 0x246fd808d1976 0x55402f814f16ee 0x2ddc6f583e901d2 0x2043ba80e90ece)) (q (w 0x740598001000e 0x2a9c30d82ea8013 0x13541d684dd1d0e 0x2847d7882b09b6) (w 0xc8c57e800d0016 0x17c01180b3000e 0x55c0a78151004a 0x3f446fd80010012)))) (q (q (q (w 0x48c08180090202 0x40a78151004a 0x1e22000c00902ae 0x2004ce05009a) (w 0x12ea000c8630ca2 0x7600381db1646 0x37a2026c36d0059 0x544012851705f6)) (q (w 0x960ab896b029e 0x285a000c1650001 0x5c465f40818776 0x2361138eab12d6) (w 0xaa2050c1711361 0x17400040a39c16 0x17bc05680828003 0x355c6eb80f11646))) (q (q (w 0x176000843b147e 0x1c29783790abd 0x17bc07840838002 0x2c5a056c52f0136) (w 0x19a463e8d4b00da 0x2ce45b8cb5081a 0x1b343698759124e 0x1740568c9f0cfa)) (q (w 0x365c3278453000e 0x2a202ec0010eea 0xc0c05a80090032 0x355c3b18a991972) (w 0x90400084c30876 0x249c0598947000e 0x19f436686d30eb2 0x1c02e81cf193e))))))) (q (q (q (q (q (q (w 0x193c22986310aea 0x2600087751b2e 0x1a4c03488fb0295 0x62c1b384750e06) (w 0x14bc3af89ff0abe 0x663b58001000e 0x33e43f28f0d07dd 0x291465a86690f8e)) (q (w 0x1766cb8453193e 0x1d1477386091049 0x11d438186fb0d26 0x34a4580855306ce) (w 0x11242c581890342 0x174297875f0032 0x243b5878b1056 0x193c2298001000e))) (q (q (w 0x73c05640099b2e 0x2632880088033 0x1f5c401814d1015 0x194c004405d8f72) (w 0x17602e87868013 0x1a1400685970c8d 0x4328852f0796 0x327c16086c080d3)) (q (w 0x31f4334404b8096 0x74c26740a98f82 0x2640548c45015b 0x170a054c0070002) (w 0x39742f8854500da 0x1c12080a90582 0x12c3ba80010132 0x163a025c0011b2e)))) (q (q (q (w 0x2640038ee7016a 0x194c02540a98002 0x193c004865100d2 0x1e1c71b815e8013) (w 0x12025c8091006 0x1eb413780870506 0x19fc3c48835104e 0x19c0368ca91116)) (q (w 0x269c36686cf00c2 0x1e2c3b582410cfa 0x269c4458016800b 0x1e5443487e517ee) (w 0x1467c884b1042 0x261a002c78b0ed6 0x7ec14089b301a2 0x366448d868f03a6))) (q (q (w 0x14dc000806d1dce 0x1f62033c0070482 0x3842059c7890592 0x12c00280b300ce) (w 0x1dac3af8009000e 0x365c00080190f16 0x12a059c5ff0cae 0x166cb876b000a)) (q (w 0x2c12025c4650d19 0x11f41b081890ace 0x34629785ab1622 0x1a4c34181b70f11) (w 0x1c0c030806d0daa 0x3442128473117e 0x114c41580050ece 0x240038d970166))))) (q (q (q (q (w 0x643c5876b0ebe 0x11943f240058002 0x269c346824110ce 0x4003806d1dce) (w 0x38613f867c8167 0x2cc41087d9104a 0x43af80070ece 0x114c0ae865d01c7)) (q (w 0x643c580050cb2 0x1c240d840058002 0x38ec4458cef198e 0x39e00080071dce) (w 0x25341548947002d 0x167c00181de802f 0x24b434b82ab0d52 0x2fec346812d03f2))) (q (q (w 0x3a941628e8d0322 0x342c405805d059a 0x1ee43eb88030f0e 0x2542001c0070002) (w 0x1c75c87631c16 0x3b6c3af80050ed2 0x5742ba80050006 0xa7473a884c8007)) (q (w 0xfdc2a283c3033e 0x263c1e7845910e6 0x1600082690a5e 0x2a5c00685b7090d) (w 0x1b8c40382ff0876 0x2642fa88050c3e 0x342c40580070002 0x1c3dc88090f0e)))) (q (q (q (w 0x2400180050ef6 0xc5c2a2405d9b2e 0x2a444586cd0692 0x2b411240e98002) (w 0x1c00083f70316 0x2b416080e8815b 0x1b4054868f0d66 0x3a600380010132)) (q (w 0x19f468082b50da5 0x1f2a075c001000e 0x1f1c32b8d01083a 0x14000809901d6) (w 0x195c3e540058f82 0x124c33480f90f8e 0x3ae00380010132 0x1dec07580050f79))) (q (q (w 0x1df2002c7c10efe 0x1f1c12084cf03a6 0x151432b818b062e 0x141608e5d07ee) (w 0x46cb805d01d2 0x160048003000e 0x1b3405682c100e5 0x2a4347888b0d66)) (q (w 0x404c800700da 0x2632e87670ebe 0xe0ae8003000a 0x408a002ce791c81) (w 0x1d8c3b4806d1cf2 0x1d6c00380030ece 0xc7d6405d8ebe 0x62c1fb400380ba)))))) (q (q (q (q (q (w 0x90433e82230582 0x1acc3668001000e 0x2a4036868f1116 0x1760008099000e) (w 0x39432781cf008d 0x11e00086570a5e 0x10ec6ab8dd713a1 0x355c12b85f280e7)) (q (w 0xf2c00640ad9656 0x1822072c0e5039e 0x1b1c3a282a904ba 0xd9c61787030df6) (w 0x3a6249852f1a2a 0x33bc4cd894d19e1 0x90401180b501d7 0x1c077815481e3))) (q (q (w 0x5f410b814081df 0x2c418781e90a1a 0x3bc2eb81f7141a 0x8c0a78155036a) (w 0x1dd4120864f1222 0x1cc04780070ece 0x400180470d0e 0x1dd43b3800701e2)) (q (w 0xc03980470c9e 0x3bc40c440478002 0xedc0f4800d06ca 0xc3c18a8483150a) (w 0x429784e117b2 0x82431b8f9a811f 0x1c05b8e310cee 0x5a462d40b18ed6)))) (q (q (q (w 0x74c3b380b1016f 0x2c6128831704ca 0x331c16484c91e85 0x74c058878f0fbe) (w 0x2c63b3800704ca 0x124c7208d5f1555 0x1dac003875b081a 0x1e3c72087de81e3)) (q (w 0x95c04f871101e2 0xc00387670162 0xb2400b409f816a 0x27e04f8774802f) (w 0x1034078846d1755 0x2f438986f50ed6 0x2c600381570482 0x2c43c790250fbd))) (q (q (w 0x1c12080ef04ae 0x55c0aa805f0ed6 0x5c43440b1829e 0x212c3ca8bc31e1a) (w 0x53c0ab80b10fca 0x1dac3b38007013e 0x82459340178006 0x20d441080c102d2)) (q (w 0x5c40d87890fb2 0x1dac3b38007011e 0x2c1200bc0470c9e 0x2eec0c4835f0ad6) (w 0x754297831503d2 0x3aa04fc52f09c2 0x1d9c05b80070482 0x36146e740b199c2))))) (q (q (q (q (w 0x17c516840d19e2 0x90405880b502aa 0x337c3b38003000e 0x206c41a82308163) (w 0x193c00b809f0162 0x1c00080470ed6 0x11e00080e4802f 0x226c2ca8e430fd1)) (q (w 0x2d3444c844f0726 0x3e7420686691b92 0x26cc36688b90482 0x19f436989270da2) (w 0x213c44b8a6c813f 0x1c3ef8cc7108e 0x27c65a40b18002 0x15d431880470162))) (q (q (w 0x1dd4011867d0d9e 0x1d9c0018663000e 0x552023c01708a6 0x1a140068caf0b2e) (w 0x429783cb01cb 0x364c031886681d7 0x32d404f87e50f2a 0x2dc0038a450002)) (q (w 0x1c31880eb148a 0x114c2ba87670006 0x198c023876b002e 0x2f947874017802e) (w 0xd9426e8bf90bda 0xcc471185431532 0x4003843b147e 0xc1c33e40478046)))) (q (q (q (w 0x33c2031c40d0046 0x138c3c6409f8592 0x18c04f879b0f26 0x1dd40118007008e) (w 0x1d9c00b876f0c9e 0x26cc7638a40808f 0x209c40f8b270da2 0x11c40d87890fb2)) (q (w 0x90401180170c9e 0x11e00387670eea 0x14c0e188950495 0x388c7258a9900aa) (w 0x193c77c843b147e 0x5c00180471222 0x30400240478002 0x18e3c787df00ab))) (q (q (w 0x1c3416489b31ed5 0x90424984a70cd2 0x21947838c4f081a 0x5c6f4864f1e8e) (w 0x11c3b580070ece 0xeb426b8ef8808f 0xe4c1ae86e516a6 0x2d3426e83d7089e)) (q (w 0x10347878aed1756 0x1b343ac824108d6 0x1b444d986d3124e 0x1204fc0230cfa) (w 0x1e3c3ef80d581aa 0x3c600380230002 0x27c3c480d50fb1 0x1c3b3853701e2)))))))) (q (q (q (q (q (q (q (w 0x8c0238453002e 0x27a06ac0010eea 0x32d43b180ad0322 0x35429880b11df2) (w 0x19f436686cf128e 0x1d9c00080230eea 0x11c2298017000e 0x1e2402a87d8813f)) (q (w 0x1eba02ac0630cd2 0x3c4c4338107014e 0x212c3ca8bc31e8e 0x37a441580550fca) (w 0x11c229809f0ed6 0x5e3b38007002e 0x1cc60e40478cae 0x34fc14340558002))) (q (q (w 0x95c66280b5143a 0x44088ef90072 0x34fc72540238046 0x8c3b140638496) (w 0x11c2298055013f 0x2b60018767002e 0x4004665890300c5 0x35640882671df2)) (q (w 0x402a80ad0a62 0x15602380170006 0x6840068d830255 0xd942b28b790c4e) (w 0x1a140038a850dae 0x2c12056c0010a5e 0x7dc0c4856706a2 0x16ac34280ad1ba2)))) (q (q (q (w 0x3d600086510a5e 0x1e6207cc651002d 0x12ba080c79b024e 0x2c4436284250e02) (w 0x160412b8a85054e 0x2d6c18b824b04a2 0x404060820915f6 0x16141b680c68203)) (q (w 0x1e3c40d884f108e 0x402081c001000e 0x1d9c0008103016e 0x15d4415876b08a6) (w 0x5c023805501ea 0x2de3b180f90986 0x11d46d2836d19b5 0x30415486c50e02))) (q (q (w 0x19446778ceb1336 0x20ac3b58453000e 0x5c023805501ea 0x313a00bc763016e) (w 0x20ac4328a5f0116 0x11c3b5876701f2 0x5e02a80171bd2 0x5a023c0a3000d)) (q (w 0x382c7a140558cb2 0xac01381548117 0x13843428b79001a 0xd94329852f015a) (w 0x9e000814719da 0x3b746ff894b008d 0x1c229876707d2 0x11e4ee85f88057))))) (q (q (q (q (w 0x4039802b0ed5 0xc00b8055004e 0x36ba013c0170cba 0x2cb41da853d0c3e) (w 0x22cc05c80bf0082 0x33bc675894d043e 0x1b3445c88830ca6 0x15d43ba82410cfa)) (q (w 0x197400080070356 0x114c00b87670eb6 0x1c42013c02700aa 0x194c1918147008e) (w 0x42a015c1570002 0x187c40c88430aaa 0x10043bd8cdf19d6 0x114c00b86531336))) (q (q (w 0x9c01581ab0cba 0x15400b80030002 0x95c81240278ec6 0x3b6407e89a28057) (w 0x194c00b4041989e 0x41ac8e22808f 0x10412b801480ab 0x1dac3888767008e)) (q (w 0xc013854d01da 0x23e2020c017000e 0x1060138041008e 0x1dd46ab80b50009) (w 0x4020875b0ec6 0x9c2a687110ece 0x5c32e8003000e 0x55c35e8e0e802f)))) (q (q (q (w 0x3c4c0158f828083 0x9c77c402b802a 0x42c74017802e 0x14447d64027802e) (w 0x9a400180270cce 0x2f72001c001002e 0x5e1bf84850912 0x5c00683bf01e5)) (q (w 0x10fc12882610c86 0x15d40e48ab7003e 0x1f6c3e140178002 0x12247af807b054e) (w 0x1c29585d71ac6 0x41388257128e 0x142474e81d0804f 0xdcc48580371956))) (q (q (w 0x3bb410d8189003e 0x2dac009858b0bb2 0x182c00b81f7004e 0x1b4c43b80b1124e) (w 0x9046ff86cd0d9e 0x4dc3ba85750ece 0x193c17b8453000e 0x400183ed0132)) (q (w 0x295411a8364802f 0x17c11081d31cfa 0x9e00384170262 0x10cc22884a31c25) (w 0x19f436688b9004e 0x114c00b87670482 0x26400387750c9e 0x5e000800307da)))))) (q (q (q (q (q (w 0xdd45bc8f510abd 0x2dbc3ab858b1dda 0xfb404c80070a5e 0xe0408240278002) (w 0x4c2c5821b0312 0x429780270892 0x202c4898812804f 0xde3c387d7101e)) (q (w 0x269c0438e8b0d75 0x1f0c3c88473089a 0x38540c88fc711aa 0x19fc01882a70552) (w 0x222c4a386fb10ee 0x90433e86cd0d9e 0x1dac22980370f16 0x5c32787750063))) (q (q (w 0x41f68099000e 0x5e3288003004e 0x1ee440483bd1df1 0x303c71c800c808f) (w 0x1374541873307fe 0x249c28f851b0806 0x11c33e80f10da6 0xdf4003877518e2)) (q (w 0x26422980590912 0x11e000800307da 0x193c02383e71df1 0x11e00080170006) (w 0x14c42f58ccb1df1 0x1ee0008017008e 0x1554250874f0c11 0x202c40980bb021a)))) (q (q (q (w 0x1ee43c387d71012 0xfb404c8453000e 0xa9a043c0010006 0x10ec4a38907016a) (w 0x3be436682570ec6 0x1c043867d1022 0xc1f6809908a6 0xe7470940878002)) (q (w 0x204477c843b09f2 0x14c45b5807b010e 0xfb404c8775008e 0x194400080170006) (w 0x1e8c21286a2808f 0x201c04480a719ca 0x1f5c40488130f5a 0xfb404c87b90f0e))) (q (q (w 0x19f42b9407b8c62 0x1b341ff84dd09fa 0x251c02f84d5124e 0xa9c55083810d8a) (w 0x5412b821b0bae 0x21e0ed80070002 0x1f943ef828b0fd1 0x2de00080070f06)) (q (w 0x2e63bf80050f8d 0x1d2c1ff856d0e35 0x86c1c08caf0a92 0x400a81db010e) (w 0x2dc05c802b010f 0x1e2c3b5882b00f6 0x193c2298017000e 0xc1f68099008e))))) (q (q (q (q (w 0x2e9200bc6530002 0x8f4672844d0512 0x125c04480570472 0x219c7868fdd00d6) (w 0xc43e387e50f2a 0x5c3278453006e 0x11c3b58631000e 0x400183ed0132)) (q (w 0x52a00bc15d0ca2 0x201c40a80bb041a 0x1ee43c387d71012 0xde80d8ff88063) (w 0x6fc25c878f0f1a 0x16c1f08109000e 0x122412c805f0002 0xdc3f5404780b2))) (q (q (w 0x1c02387dd0fbe 0xf8408483ed0132 0x96402f800100b6 0x1f0201bc0590912) (w 0x1dfc3da8d77166a 0x12240188241006e 0x1643ba83e100be 0x1c084805b04b2)) (q (w 0x400183ed0132 0x14bc5f34031802e 0x11e0028f46806f 0x1d8c02ccc4f000e) (w 0x41f6809900b7 0x1e2c00b80370ece 0xc1f680990062 0x195c00b8ec50002)))) (q (q (q (w 0x1ae21d8ae28063 0x300c0068bcf1ce5 0x1ee0ed80010776 0xfa44d684b914e9) (w 0x1c03d901900be 0x1e2c3b387630006 0x76c601800d00d6 0x41f680990776)) (q (w 0x1f0a03dc0030062 0x1dfc3da87c719d2 0x1ac3c5876700f6 0x2641dd8c03001a) (w 0xc0ed800107da 0x134203dc031000e 0x38e41d883fb10f2 0x358c10d8bb506fe))) (q (q (w 0x26421d85ef1656 0x2260ed800107da 0x1e2c02d80170c45 0x26403d85310112) (w 0x5c000800307da 0x5c76286570062 0x421180028063 0x354c601886a80b7)) (q (w 0x76c000852f0776 0x100c357876e80f7 0x408c02f89bd0cba 0x119412b821b0e16) (w 0x16452f8c4f002a 0x1e2c03d88f90002 0x5c0ed805b0ed6 0xfb404c803108a6))))))) (q (q (q (q (q (q (w 0x3b143b380010006 0x3202dc75f002e 0x76c1dd808100d6 0x3b14001806b8002) (w 0x3a82040c01700f7 0x204044c5310122 0x4018805b002e 0x254c24b80968103)) (q (w 0x63470a823910ee 0x33fc1f789a70d1a 0xfbc53a809797ee 0x114c0038d5300be) (w 0xc1f680990ed6 0xfb404c87630002 0x5c76280010006 0xc4040878b00b6))) (q (q (w 0x400183ed0132 0x111c1ff40b78ece 0x1b141b38865124e 0x17c58c8f4f0cba) (w 0x5404b849704ae 0x1c02c8a5f189e 0x23e400083ed0132 0x2043b5878b016e)) (q (w 0x16c3b38453002e 0xc1f680990062 0x296400640158002 0x57400a875e802f) (w 0x336401b8470802b 0x18346944031902a 0x253412b818b0bb6 0x14bc00382411c82)))) (q (q (q (w 0x337c4cd80c10002 0x1dac32b864f006e 0x30402340598002 0xc402c8c4f000e) (w 0x4ec3b586570c9e 0xfb404c80150ec6 0x1f3a018c0010006 0xe044588b010b76)) (q (w 0x4c342800d199e 0x92a009c0010a5e 0xc5c01587af09fe 0x219c42582b3014e) (w 0x194c00380c1000a 0x1d9c32880230ed6 0x1d8c01884530026 0xc1f68099002a))) (q (q (w 0x2d45bb40238002 0x1b3c0ed8465001a 0x1e5433e8f830cda 0x1c32880230f32) (w 0xfb404c876308a6 0x5401880130002 0x27a011c7670006 0xae00083ed0132)) (q (w 0x28dc7a385bb0a9d 0x340028ccf0702 0x313c33681db0182 0xac3b580071d42) (w 0x1d8c00987670046 0x26400a803108a6 0x16000800307da 0xeec6a98c031391))))) (q (q (q (q (w 0xae00081db0047 0xc64598a131299 0x266c67782410592 0x1d8c002800719be) (w 0xac00083ed0132 0x195c3b38003002a 0x2ddc00640478c9e 0x7c77c805983b6)) (q (w 0x1c2f582e508be 0x3d1a02dc0010a62 0x20647c8c4f1c82 0x12ec5bb8257016a) (w 0xfb404c81db097a 0x16c0008657000e 0x5400280470ece 0x5402d8ea10006))) (q (q (w 0x11e00280470006 0x20440ed8bb10435 0xc202dc0011df2 0x1dc2018c2411c2a) (w 0x1c01884a1097e 0x1e440c8883e8063 0x1dbc36780310f32 0x1c3ba86530cfa)) (q (w 0x11c2298005002a 0x1d9c00083ed0132 0x401140318006 0x1d8c32880308047) (w 0x400183ed0132 0x25e0398ec48063 0x3b1203dc03100f5 0x1ec038809f8046)))) (q (q (q (w 0xc40018005002a 0x289432e8ba880e3 0x54400f808109aa 0x1dac03b8b770182) (w 0x76c04882570436 0x1c7508c4f1022 0xfb404c8047002a 0xc43b380010006)) (q (w 0x1d8c00280710a62 0x400183ed0132 0x7e3368710800b 0xc600a80410009) (w 0x140ab896b013d 0x7c0188003002a 0x400183ed0132 0x1722001c005002a))) (q (q (w 0x2074423800580da 0xa00ac0070f86 0x39c4427401f8caa 0x1e52018c82510ce) (w 0x1063c4878f1ce2 0xd9c0748ca91329 0x1d7c0038d15059e 0x1f7a023c0010a5e)) (q (w 0x11c3ec87e51ce2 0x1e2c41580310082 0x197c00c86610ed6 0x4003865b0ebe) (w 0xa00cc003044e 0x8ec25240318cb6 0x39c79a80fb031e 0x2ec003840d00da)))))) (q (q (q (q (q (w 0x14f42aa8897104a 0x405d810d0e46 0x14ac3ad80070322 0x10ec6eb8015025e) (w 0x1dd400c801f044e 0xc400080030cbe 0x33741e48f18802b 0x266c00380bb19de)) (q (w 0x64018801f002a 0x1f0200ac003044e 0x1eec3e187cb1a26 0x1dd400c80150efe) (w 0x1d8c01880030cbe 0x30ba00ac003044e 0x1a344a98493177a 0x13442340419dd2))) (q (q (w 0x24b44a98a430082 0x1060038ee90d1a 0x1cfa023c76b0ed2 0x1e3c0368d9509ba) (w 0x11c3c487950f22 0x3372023c76b000e 0x1dac023899b0082 0x1f046e580aa8083)) (q (w 0x1f7a023c77f1662 0x1f643c187e10bea 0x11c020804d91f6 0x1dac00f80070cae) (w 0xc11380150f16 0x18cc4f240418032 0x216443b87090c1e 0x1a34445885b108e)))) (q (q (q (w 0x183a023cee919c6 0x15c08686330e26 0x2074412881b104e 0x1c00080471c0a) (w 0x1e4400d878e808f 0x1c02387890f32 0x30ba023c003044e 0x1f0c3e587c101fe)) (q (w 0x1c023877f1662 0x1343da4047803e 0x1e2c020882b008e 0x89c00380150ed6) (w 0xc33080190006 0x663308002802b 0x313a020c85310b5 0x1b452f8811148e))) (q (q (w 0x5400f8763000e 0x3c1c00182270062 0x563af8015003e 0x22c461883a107fd) (w 0x374410d8381195e 0x14bc01b84e10d0a 0x19541138007026e 0x11e000865b0cbe)) (q (w 0x1a3436286810021 0x309c15384d3014e 0xb3c12b80bb08ca 0x204462788650c52) (w 0x126c023877314be 0x195432d86610a6e 0x1d7c00080150006 0x4600182270ec6))))) (q (q (q (q (w 0x2ec304810d0e9d 0x266c2aa82cf0942 0x1dbc0358ceb1e32 0x44018801f000e) (w 0xc00a865f0eea 0x4400080890002 0x331a023c031003e 0xfba026ce1507fa)) (q (w 0x213c1678d5300be 0x1c02682430f1e 0x1e2c3b58011002a 0x1360188003044e) (w 0x11d402f807519bd 0x1c0c38983ef0aaa 0x33bc08682cf13e6 0x1346758f191336))) (q (q (w 0x7c00a8001000e 0x89c3c5876b0022 0xc4023882b0006 0xc330801f1a92) (w 0x230c32f87c6808f 0x1f040068e730806 0x76c1dd86611806 0x1f2c7b68d01059e)) (q (w 0x4023877f0f86 0x7c00880150006 0xc11387630062 0x14bc27080e48023) (w 0xc000865f0caa 0xb3c25088c0802b 0x266c2738ce10aaa 0x1dd400f8ceb1e32)))) (q (q (q (w 0x40b680730cbe 0x4401880150006 0xb3c0638584803f 0x1c7cc8f9706da) (w 0x3ec423a40478002 0x1c2436386fb0b0a 0x1dc40238a8d0e26 0x15d40b680070182)) (q (w 0xc3b58655002a 0x130c018801f1056 0x40a023c75b0022 0x11c3c7884f059e) (w 0x1dac00880150aea 0x130c018801f1056 0x11c0468022808f 0x8e00f80110006))) (q (q (w 0x139c67086890b09 0x8c6758f191336 0x5400f86550ed6 0xc008816d000e) (w 0x29c3d940158062 0x9cc627886514be 0x16c01c8063016a 0xc4000801102da)) (q (w 0x543b9861d1df2 0xdbc3d9401f8006 0x1dac177833f14be 0x1dcc30e83430caa) (w 0x35400f85308047 0xc400a802300b6 0x4008816d044e 0x3a2400186610006))))))))) (q (q (q (q (q (q (q (q (w 0x198463980118006 0x5b411f40158006 0x640018011002a 0x73c6eb821a8007) (w 0x4297843b1656 0x29f46eb8b8e8023 0x400184b30876 0x212c12089ac802b)) (q (w 0x1f044048cc71952 0x269c0368e048033 0x22ac501401f9e4e 0x33e46c9885517ee) (w 0x10942e440238f8e 0x1c68588030052 0x10346ea868e8053 0xec39040318222))) (q (q (w 0x7e4161869a8077 0x4b471d89510a5a 0x8c0668bf7031a 0x203c67c88211e1a) (w 0x8e00380010f8e 0x24a023c50314fd 0x1f9447d87d91cde 0xb2026c7d70fbe)) (q (w 0x1a343818723125a 0x202c4658bf7021a 0x40038d0b1006 0x2e3c53e402d819a) (w 0x421d8dd70006 0xb2c70a8e3a80af 0xa4120801f1fe6 0x1dac00380cd0032)))) (q (q (q (w 0x16e24884be8053 0x1f043e187c70f96 0x202a031c7b90e6a 0x1c640188130036) (w 0x3d2400f83830c0d 0x216416584910b32 0x1a3443b806d06d2 0x11d203ac0cd1dce)) (q (w 0xdb46d189510ac6 0x262c20280750322 0x254c521822d084a 0x1c0368ee70d1a) (w 0x2ce203ac76b019a 0x146c57787130c6a 0xf40a440779e52 0x1c4c38486930eb2))) (q (q (w 0x1ee0eb89ee807b 0x1caa040c64f011d 0x246c6cc8d8503f6 0x1b420683690062) (w 0xc61618241019a 0x251c01fc03f15e5 0x33400080071116 0xc84543851a8113)) (q (w 0x318c718808d8c72 0x43438980890d9a 0x381440e8827135a 0x90400f82c70062) (w 0x334011802d0032 0x17fc00385750002 0x54003804d0ed6 0x1df200cc0810c9e))))) (q (q (q (q (w 0x1ab41908f010a16 0x1c5c38c80651c92 0x14b46c285570ab2 0xec75d82411b46) (w 0x1eec6e587cd0322 0x1ed43e087c30f8e 0x1dac04080190f72 0x15d400080150c9e)) (q (w 0x97a00ac0070986 0x6242cb81a1039a 0x120c2c58449001a 0x4415084610796) (w 0xc00080070a5e 0x2c3a00cc663020e 0x10ec02b88bb0a02 0x8a00fc0030002))) (q (q (w 0x236a011c76b0052 0x1f8447d82410b26 0x1f7c3f487e50fb2 0x8c03140298fae) (w 0x6400f876b0052 0x15d400380150cc6 0x66121876e802b 0x7e278892b0bd1)) (q (w 0x1ac3b580190ec5 0x34200ac75f002a 0x204c24888bf084a 0x1d7c00388091a16) (w 0x10d200cc76b0002 0x254c23b836506ce 0x262c3468425086e 0x1b5c003806d1dce)))) (q (q (q (w 0x1da011c0010a5e 0x122c28d40298922 0x23475b8e490dba 0x10140c6888b0e12) (w 0x21bc0368ee706d2 0x11d2016c0cd104a 0x31dc10e83670e06 0xc606682cb0922)) (q (w 0xc4412802d0045 0x14bc32b8651000e 0x2fda011c0cd0002 0x1a444278ca90096) (w 0x1c06680190046 0x1dac000875f0ca2 0x1d8c00a86570022 0x3406f8d568033))) (q (q (w 0x10b40018001049e 0x3fcc01488248047 0x1dbc0388075104e 0xb63b58007019a) (w 0x19c4339823900f5 0xa1416a82d30642 0x314065803d0052 0x1f8447d87eb0036)) (q (w 0x1f5c3ef87e90fb2 0x15d4011876b005a 0x1c32885a90986 0x1d7c00a86570032) (w 0x300c20c800c8033 0x5400c83bb03b6 0x2d1c57040158002 0x6600082690006)))))) (q (q (q (q (q (w 0x1a74006824d0d81 0xc00080190cc6 0x222c05487ca8033 0x864366876f0052) (w 0x166c019876b0b6a 0xb6c0c4821303d2 0x1b0406e8ad30582 0x194432b800d0ef6)) (q (w 0x5423f82ff0032 0x3200ac0030002 0x429781cf0bde 0x6e00a806e8033) (w 0x1ad44968679007d 0x33400080070d62 0x22436680350047 0xb679389ad0586))) (q (q (w 0x2d46ca84c713ed 0xc600080070136 0x1dac06684911ce1 0x1c68588030062) (w 0x3362018c7d70ebe 0x204c4038031004e 0x6c00a8809101e 0xd940f883dc8063)) (q (w 0x17bc5b58083001a 0xce000852f039e 0x38c7f982cb00cd 0x1dac013875f019a) (w 0x4840dd403d8066 0x1f7447d89650b26 0x1c01e87df0fb2 0x18c4018875f002a)))) (q (q (q (w 0xf600d8033004e 0x1f9463080cd01c5 0x9c019876b007a 0x264a013c75f0036) (w 0x4ac1b38cdd075a 0x73c00c80b50abe 0x14bc003809b026e 0xb2c07040198002)) (q (w 0x33400080071e32 0xc401380190ed6 0x33c400a801b0ebe 0x9c66f8015004e) (w 0x38ec4124019802a 0x381415440279c2a 0x269c366806d128e 0x90401382cb0cfa))) (q (q (w 0x1b344a380a2804f 0x1c3bc82cb0cfa 0x20bc58a88288063 0x210c412806d081a) (w 0x10a019c241109e 0xf6003881900da 0x9f470284cb1051 0x11201fc2411166)) (q (w 0xf401f80611d16 0x26cc0178dc903fa 0x1b3c36888b90162 0xcc165867d0d9a) (w 0x4a2017c0070482 0x155c76a80c900be 0x19e42a0853d06ce 0x23a435886b51486))))) (q (q (q (q (w 0xfb442c8e151086 0x1b3445c808a8067 0x74c01982cb0cfa 0x9ec067852b1cfa) (w 0xc405a80c3005e 0x542ba80030002 0x1d9c12080190036 0xb4427402f800e)) (q (w 0x1c12088591c2a 0x132c307402d819a 0x249c57988471076 0x1b34369888b0112) (w 0xb4165867d134e 0x15d4017876b019a 0x90400d8019002a 0xb63b180070ece))) (q (q (w 0x644017c5551001 0x1cd43e187cb0cfa 0x401687b90f6a 0xb600380190036) (w 0x19f4677802f19d5 0x40038f190596 0x1dd40168cf119b2 0x6600a801b0032)) (q (w 0x20244038e37162d 0x1c03683ed00ba 0x1a3c37880010132 0x6e054888b0e12) (w 0x212c6a286c10149 0xb6001800110ce 0x8042aa8f9f0d81 0x1f0c3e58dcb0482)))) (q (q (q (w 0xb400d87b90f82 0x5434e864f00d2 0x400c809907da 0xf0c267401b800e) (w 0x2b84174807f01a6 0x198c00082690006 0x3b1432880190036 0x6632c8015802a)) (q (w 0x318200dc6530029 0x38c1658ff300ce 0x1d9c3b18019019a 0x443b5865d006e) (w 0x6e00d80150002 0x3dda016c4371331 0xe94256843b0722 0x1de2017c0030002))) (q (q (w 0x335c3b88191012a 0x12a2018c763000e 0x76c601802d082e 0xbc3b580310776) (w 0x54000801b0ece 0xb2c70a40198032 0xb64d389ad0037 0x1d7c00a80190db1)) (q (w 0x6400480148033 0xa00ac5910013 0x68c53d40199e82 0x7a400c83010572) (w 0x413484cf03e2 0x36143b840198006 0x22c43b48cd507d2 0xe641d083970806))))))) (q (q (q (q (q (q (w 0x51c25a83bb06ca 0x1c27d804709ae 0x19743b1840102ae 0xa640018019002a) (w 0x5436c80010012 0x1600280068013 0x7ec2bd873b15e1 0x246c6cc8c8b0586)) (q (w 0x5612080cd19fe 0x25b200cca1b0699 0x2477c402f8012 0x86c0ed8ff28063) (w 0x2d406f80050032 0x1dd401c843b0482 0x95c0018001000e 0x3fcc03680148067))) (q (q (w 0x90400c89ed0596 0x56066881104ae 0x544108c610165 0x5606680070a6e) (w 0x33400a8eef010d 0x5640880330ed6 0x1a44120838f0031 0x204412b80151096)) (q (w 0x3be43b38001000e 0x563b18009005e 0x188c408803310c9 0x95c12080188067) (w 0x297c4088f470596 0xcc3b580cd006f 0x1d8c75080070c46 0x560178009002a)))) (q (q (q (w 0x152c1b383451b81 0x1bc4155818b0a9e 0x3b9c346868f125a 0x194400a403384ae) (w 0x3c1c2a18032802b 0x1c01c80b5077a 0x297a019c8110002 0x274c35740398382)) (q (w 0x1b438583671e0e 0x33fc2328f4f00be 0x1dac06684910072 0x204443282570066) (w 0x24000800714be 0x3a843b18015005e 0x3b9a00ac009002a 0x14597403392be))) (q (q (w 0x5a01ec0010876 0xf440181db171e 0x421d80031012 0x3fcc70282a4802f) (w 0x2a82002c007000a 0x6e03680330036 0x225c42786910359 0x10ec3288775000a)) (q (w 0x5c12b8ccb0bc2 0x14c400085ef1656 0x540048007005e 0x76c057821a800b) (w 0x421d8b2b000a 0x2400a85310006 0x19e408e8af2800b 0xf4436284f30dc2))))) (q (q (q (q (w 0xaac007844b06d6 0x339423a860f0d5e 0x1c0c3898257001a 0x434408866d03b6) (w 0x202c03884910322 0x400388091026 0x208200bc0cd0986 0x204412b801b0ca2)) (q (w 0x6e0668007004e 0x38c4193811b03b9 0x1b340ec8f4315e6 0x1b144a380230cf2) (w 0xaac01682c70586 0x219c70a8241054a 0x334003885910c2 0x2cca011c81104ae))) (q (q (w 0x1c044938ce509be 0x2c6400c86c50482 0x1c01182cb0922 0x204412b80cd0c62) (w 0x204410d800f0ca2 0x6c3b781db0002 0x24002876b002e 0x1d8c318802f002a)) (q (w 0xe4014877a800b 0x23e43118a5f10ca 0x400280910ed6 0xbc00a80090a62) (w 0x3eb2002c75f0062 0x1644002800f8012 0x3a8200ac653000b 0x197401b401780aa)))) (q (q (q (w 0x196400b876b019a 0x188c47c8005000e 0x3d1a00bc009002a 0xbc01c82a50cba) (w 0x188c00b80410322 0x14003801511f2 0x1d7c004881104ae 0x13c10581f4802b)) (q (w 0xd1c18b813f0496 0x188c52f84650d9e 0x400380391e8e 0x194c3b184fb09ae) (w 0x5414c865d02ae 0xbc2318009000a 0x33400280010ca6 0x5e00a84010ec6))) (q (q (w 0x314c34c841703d9 0x109421b894f0aaa 0x17ec0c8803914be 0x3a8402082570cb2) (w 0x2400388111e8e 0x414c86530cba 0x1d8c066800502ae 0x3db400b80150802)) (q (w 0x3c00280090ca6 0x2632b8080800b 0x14bc001897102a5 0x3b12007c00109c2) (w 0x1472004c64f0012 0x1bd43898ca100fa 0x2dda00ac241017a 0x244b6401781ae)))))) (q (q (q (q (q (w 0x1407586628013 0x3d406d809a8037 0xc00080130036 0x15e42d84013800a) (w 0x1bd439d88491942 0x6e12080bd002a 0x1d8c3bb80b50031 0x95c00d805f02aa)) (q (w 0x1da400cc2411022 0x4c3b380071bd6 0x6e3ba80050012 0x6c02c80d70039) (w 0x4c33680050006 0x240098ef90012 0x6c3288d488037 0x12f2004c0090026))) (q (q (w 0x27aa00bc1db002e 0x5c003401b92d6 0x352200bc0030002 0x240ab864f001e) (w 0x2200ec657000a 0x4c6a4800501ee 0x108440e4009803a 0x1b4c2aa84e5124e)) (q (w 0xb2c33e8b4d0eba 0x1f842728c188027 0x1db400987d90f3e 0x1cc3ba876f0ef2) (w 0x1400180011382 0x243b38deb07d2 0x2c006401d800e 0x1622005c0070006)))) (q (q (q (w 0x2dcc0f885d70c96 0x14442b08dd70782 0x543898f728047 0x35c0aa805f017a) (w 0x400380230016 0x4c3f0400b8006 0x1244440876d0aaa 0xfa4002800b0ef2)) (q (w 0x1dac3b787671bd6 0x24003864f003a 0xc0b586bc8017 0x4c00587748027) (w 0xbf4077400b800a 0x36c5d880cf1cfa 0x16a009c0030002 0x1dbc3b887790eee))) (q (q (w 0xfa43b380130ed6 0x2c00480070c9e 0x2a42005c775000a 0x3d8a009c8251c0a) (w 0x9e400980191cda 0x35412b876f0eea 0x46f587671022 0xfa40048531000a)) (q (w 0x4e003864f0016 0x115c2ad82571521 0x5c3b388111ec6 0x193c00583e90026) (w 0x2e0048007000a 0xa043b181910069 0x19ec266834b064a 0x1c28e87130daa))))) (q (q (q (q (w 0x338400180051382 0xc4e0807309ce 0xfa40008575000a 0x1d9c00380090016) (w 0x393c02f8dc48027 0x1c00f80030eba 0x4c3b5877b0ede 0x1d9c00383e9000a)) (q (w 0x1dd4004800b1bd6 0x2c0158ec48027 0x2c6a480050026 0x37ac2628d848017) (w 0x943b883e90ed2 0x2c0ab84010ec6 0x2e0048005000e 0x19440028001012d))) (q (q (w 0x1ddc01440138016 0x195c3b3876f0ef2 0x1944009877b0ed6 0x564b680138016) (w 0x1daa005c6510015 0x23e401c877b0052 0x297c432862301aa 0x4c00a800b0a62)) (q (w 0x3a8200ac0090002 0x540058013002e 0x136c762400b800a 0x99412b894f084a) (w 0xdb405a805300a2 0x1da40a7808502a2 0x1d8c01286bd0322 0x1dc428b81570802)))) (q (q (q (w 0x1400380090016 0x6aa005c6530013 0x432c800f015a 0x212007c00302e6) (w 0xc0b98007085a 0x3b140028009001e 0x2c6a4400f8016 0x5cc544801b001e)) (q (w 0x2600180050012 0x1400480d90b1d 0x1954002c0030002 0x45c182891c8013) (w 0x89c32f82a10006 0x14000852f0b2e 0x10dc4d4400b800e 0x45404e85db0bb2))) (q (q (w 0xc000817706aa 0xa842cb800b000a 0x196c241800d08c2 0x1c29784e10022) (w 0x1432f8009044e 0x246a4400b8002 0x14fa005c00b001f 0x2cc40c885550076)) (q (w 0x1eec3e187cb0f8e 0x1c26187b50f82 0x4600282270016 0x1c243ae84f10a39) (w 0x4e66b8f591116 0x22ea00ac65b0009 0x421d80571532 0x262c40e40178006)))))))) (q (q (q (w 0x1e419684250d86 0x37ac66b8013019a 0x1411380070ede 0x25944cf40138016) (w 0x4c3ec87e50fc2 0x335c004877b0022 0x1dac3b780150aea 0x141138007002e)) (q (w 0x8dc25b400b8016 0x1240fb81e90312 0x1da4248862f0326 0x1dec3bc8fcb0eea) (w 0x5c3b5876f0016 0x335c00480030002 0x197c0028015000e 0x24762800f000a))) (w 0xf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,152),(2,192),(3,15034073246),(4,253),(7,234),(16,15704604806),(53,129207314866383),(80,932351236409335943),(87,968389382498361479),(237,14698537099),(275,1581239),(289,581898014790141573661959913503),(306,1458346),(541,120410953375858),(747,124808731189362),(791,12953469085),(944,87971601784970),(1205,113810192195723),(1208,87971601784979),(1286,129207784038539),(1700,2064618),(1792,76171182131343341104029810),(1890,2064602),(2021,123155906789409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1d82005c0091d89 0x46001800502e2 0x136c2eb8a0d1a91 0x44028805304ca) (w 0x5c4000800902a2 0x2c0038003000a 0x1ac0578020800f 0x76c00180010876)) (q (w 0x1d7c12187628023 0x1c008876b0ede 0x2c0078005044e 0x3c1dd8e008017) (w 0x2400280010c5e 0x3b140058fcb000e 0x6002865f0012 0x25ac4b880a10019))) (q (w 0x1c002800302e2 0x286610002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h8 h59 h61 h72 h77 h95 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2573367 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4064,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨(R Z349 u72 72),(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3437⟩,⟨Z590,(R u61 Z1456 61),Z2363,Z3722⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1791,Z2745,Z3922⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2062 u72 72),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u65 Z447 65),Z1337,Z2242,Z3498⟩,⟨Z622,Z1513,Z2474,Z3791⟩,⟨Z953,(R u98 Z1837 98),(R Z2801 u114 114),Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1191,Z2109,(R u128 Z3217 128)⟩,⟨Z522,Z1394,Z2275,Z3575⟩,⟨(R Z722 u77 77),Z1552,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R u82 Z999 82),Z1898,Z2912,Z3972⟩⟩,⟨⟨⟨Z314,Z4160,Z314,Z314⟩,Z1262,(R u98 Z2154 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z548,Z1426,Z2331,Z3641⟩,⟨Z787,(R u98 Z1736 98),(R Z2671 u50 50),(R (R Z3900 u8 8) u72 72)⟩,⟨Z1051,(R u98 Z1942 98),Z2965,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2016,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z414 1),(R u18 Z1306 18),Z2223,Z3460⟩,⟨Z599,(R u61 Z1467 61),Z2370,Z3758⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1796 u97 97),(R Z2751 u125 125),Z3928⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,Z2068,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z472,(R (R Z1366 u31 31) u59 59),Z2254,Z3521⟩,⟨Z633,Z1527,(R Z2483 u111 111),Z3799⟩,⟨Z963,(R u98 Z1841 98),Z2859,Z3952⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4136,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1212,(R Z2116 u97 97),Z3222⟩,⟨Z529,Z1400,Z2285,Z3602⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨(R u82 Z1009 82),Z1905,Z2922,Z3978⟩⟩,⟨⟨⟨Z318,Z4164,Z318,Z318⟩,Z1271,(R u98 Z2163 98),Z3319⟩,⟨Z555,Z1430,Z2341,Z3661⟩,⟨Z796,Z1751,Z2681,(R (R Z3906 u8 8) u72 72)⟩,⟨Z1058,(R u98 Z1950 98),(R Z2990 u50 50),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1115 82),Z2028,(R u128 Z3114 128)⟩,⟨(R u1 Z421 1),(R u82 Z1322 82),Z2229,Z3465⟩,⟨Z613,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2376,Z3763⟩,⟨Z935,(R u34 Z1811 34),Z2767,Z3934⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,(R (R Z1179 u95 95) u119 119),Z2091,Z3177⟩,⟨(R Z509 u66 66),Z1375,Z2258,Z3539⟩,⟨Z694,Z1532,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨(R Z969 u81 81),Z1880,(R (R Z2883 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1232 u72 72),(R u34 Z2131 34),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z539,Z1406,(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u128 Z1647 128),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z1021,(R u34 Z1916 34),Z2946,Z4028⟩⟩,⟨⟨Z341,Z1280,(R Z2192 u47 47),Z3327⟩,⟨Z559,Z1439,Z2345,Z3684⟩,⟨Z809,(R Z1770 u33 33),(R Z2696 u114 114),(R (R Z3912 u8 8) u72 72)⟩,⟨Z1069,(R (R Z1982 u47 47) u55 55),Z2997,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1126,Z2043,(R Z3121 u123 123)⟩,⟨(R u65 Z434 65),(R u82 Z1329 82),Z2235,Z3491⟩,⟨Z617,Z1501,(R (R Z2456 u47 47) u64 64),Z3774⟩,⟨Z949,(R u98 Z1827 98),Z2782,Z3938⟩⟩,⟨⟨⟨Z187,Z4124,Z187,Z187⟩,Z1184,Z2100,(R u61 Z3187 61)⟩,⟨Z515,(R (R Z1390 u95 95) u123 123),Z2269,Z3559⟩,⟨(R Z718 u77 77),Z1536,Z2604,Z3831⟩,⟨(R u18 Z983 18),Z1887,Z2901,Z3966⟩⟩,⟨⟨⟨Z281,Z4156,Z281,Z281⟩,Z1236,(R u98 Z2145 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z544,Z1421,(R (R Z2327 u77 77) u125 125),Z3632⟩,⟨Z780,(R Z1653 u95 95),Z2654,Z3881⟩,⟨Z1027,(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4038⟩⟩,⟨⟨Z345,(R Z1287 u81 81),Z2198,Z3337⟩,⟨Z563,Z1445,Z2358,Z3706⟩,⟨Z816,Z1780,(R u61 Z2708 61),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),(R Z3015 u114 114),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4067,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1089 18),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z350 u72 72),(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨Z593,(R u61 Z1457 61),Z2364,Z3724⟩,⟨(R u82 Z906 82),Z1792,(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4111,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2063 u72 72),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u65 Z452 65),Z1341,Z2250,Z3500⟩,⟨Z630,Z1515,(R u128 Z2475 128),Z3792⟩,⟨Z960,(R u98 Z1838 98),(R Z2802 u114 114),Z3946⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1197,(R Z2112 u97 97),(R u128 Z3218 128)⟩,⟨Z524,Z1395,Z2276,Z3577⟩,⟨Z724,Z1606,Z2623,Z3854⟩,⟨(R u82 Z1000 82),(R Z1900 u97 97),(R u61 Z2917 61),Z3975⟩⟩,⟨⟨⟨Z315,Z4161,Z315,Z315⟩,Z1264,(R u98 Z2157 98),(R u128 Z3316 128)⟩,⟨Z550,Z1427,Z2332,Z3642⟩,⟨Z789,(R u98 Z1739 98),(R Z2673 u50 50),(R (R Z3901 u8 8) u72 72)⟩,⟨Z1052,(R u98 Z1943 98),Z2968,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4073,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),Z2017,(R Z3097 u64 64)⟩,⟨(R u1 Z415 1),(R u18 Z1308 18),Z2224,Z3462⟩,⟨Z607,Z1478,Z2371,Z3760⟩,⟨Z917,Z1799,(R (R Z2752 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,Z2076,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),Z2255,Z3524⟩,⟨Z634,Z1528,Z2488,Z3800⟩,⟨(R Z964 u81 81),Z1850,Z2878,Z3955⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4137,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1213,(R u34 Z2122 34),Z3223⟩,⟨Z530,Z1401,(R u61 Z2286 61),Z3613⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3862⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),(R u61 Z2929 61),Z3979⟩⟩,⟨⟨⟨Z319,Z4165,Z319,Z319⟩,Z1273,Z2170,Z3321⟩,⟨Z556,Z1432,Z2342,Z3670⟩,⟨Z804,Z1754,Z2682,(R (R Z3907 u8 8) u72 72)⟩,⟨Z1063,Z1955,Z2992,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2039,(R u128 Z3115 128)⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2230,Z3467⟩,⟨Z614,(R (R Z1498 u77 77) u125 125),Z2377,Z3764⟩,⟨(R Z938 u17 17),(R u34 Z1813 34),Z2768,Z3935⟩⟩,⟨⟨⟨Z175,Z4121,Z175,Z175⟩,(R (R Z1180 u95 95) u119 119),Z2093,(R u61 Z3183 61)⟩,⟨(R Z510 u66 66),Z1381,Z2259,Z3540⟩,⟨Z695,Z1533,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3828⟩,⟨(R u18 Z972 18),Z1881,(R (R Z2884 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1233 u72 72),(R u34 Z2132 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z541,Z1407,(R (R Z2324 u77 77) u111 111),Z3618⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1648 128),Z2647,Z3868⟩,⟨Z1023,(R u34 Z1917 34),Z2947,Z4032⟩⟩,⟨⟨Z342,(R Z1282 u81 81),(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨Z560,Z1440,Z2354,Z3686⟩,⟨Z810,Z1777,(R Z2699 u114 114),(R (R Z3913 u8 8) u72 72)⟩,⟨(R Z1070 u81 81),(R (R Z1983 u47 47) u55 55),Z2998,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z2045,(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),Z2236,Z3493⟩,⟨Z619,Z1502,(R (R Z2458 u47 47) u64 64),Z3784⟩,⟨Z950,(R u98 Z1828 98),Z2783,Z3939⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4127,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1186,Z2102,(R u128 Z3214 128)⟩,⟨Z518,(R Z1391 u123 123),Z2270,Z3560⟩,⟨(R Z719 u77 77),Z1538,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R u18 Z985 18),Z1892,(R u128 Z2902 128),Z3969⟩⟩,⟨⟨⟨Z282,Z4157,Z282,Z282⟩,Z1239,(R u98 Z2148 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z545,Z1423,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3633⟩,⟨Z781,(R u34 Z1723 34),Z2655,(R (R Z3895 u8 8) u72 72)⟩,⟨Z1038,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4039⟩⟩,⟨⟨Z346,(R u18 Z1290 18),Z2200,Z3339⟩,⟨Z564,Z1446,Z2359,Z3716⟩,⟨(R Z827 u72 72),Z1781,(R u61 Z2709 61),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u18 Z1081 18),(R Z2006 u111 111),(R Z3016 u114 114),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4068,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1094 18),Z2013,(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z351 u72 72),(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨Z594,(R u61 Z1465 61),Z2365,Z3745⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1155 u31 31) u55 55),Z2064,(R u63 (R u61 Z3136 61) 63)⟩,⟨(R Z455 u77 77),(R (R Z1363 u31 31) u59 59),Z2252,Z3505⟩,⟨Z631,Z1516,(R u128 Z2477 128),Z3793⟩,⟨Z961,(R u98 Z1839 98),(R Z2804 u114 114),Z3949⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4132,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1200,(R Z2114 u97 97),(R u128 Z3219 128)⟩,⟨Z525,Z1397,(R u61 Z2282 61),Z3578⟩,⟨Z735,Z1617,Z2630,Z3858⟩,⟨(R u82 Z1007 82),(R Z1901 u97 97),(R u61 Z2918 61),Z3976⟩⟩,⟨⟨⟨Z316,Z4162,Z316,Z316⟩,Z1265,(R u98 Z2160 98),Z3317⟩,⟨Z551,Z1428,Z2333,Z3644⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1053,(R u98 Z1948 98),Z2969,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4074,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1109 82),Z2019,(R u128 Z3108 128)⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2226,Z3463⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),Z2374,Z3761⟩,⟨Z922,(R u34 Z1801 34),Z2753,Z3930⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u95 95),Z2080,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z497,Z1369,Z2256,Z3525⟩,⟨Z643,Z1529,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩,⟨(R Z966 u81 81),Z1852,(R (R Z2880 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,(R u34 Z2125 34),(R Z3228 u125 125)⟩,⟨Z531,Z1402,(R u61 Z2295 61),Z3614⟩,⟨Z755,(R (R Z1631 u31 31) u64 64),(R Z2644 u123 123),Z3863⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R u61 Z2930 61),Z3980⟩⟩,⟨⟨⟨Z320,Z4166,Z320,Z320⟩,Z1274,Z2179,Z3324⟩,⟨Z557,Z1436,Z2343,Z3680⟩,⟨Z806,Z1763,Z2683,(R (R Z3908 u8 8) u72 72)⟩,⟨Z1064,Z1958,Z2994,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2040,(R u128 Z3116 128)⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),Z2231,Z3488⟩,⟨Z615,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2381,Z3765⟩,⟨(R Z941 u17 17),(R u34 Z1815 34),(R Z2778 u50 50),Z3936⟩⟩,⟨⟨⟨Z176,Z4122,Z176,Z176⟩,(R (R Z1181 u95 95) u119 119),Z2094,(R u61 Z3184 61)⟩,⟨Z512,(R Z1388 u95 95),Z2262,Z3542⟩,⟨Z713,Z1534,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3829⟩,⟨(R u18 Z981 18),Z1882,Z2897,Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1234 u72 72),(R u34 Z2134 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z542,Z1412,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3619⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u128 Z1651 128),Z2652,Z3872⟩,⟨Z1025,(R u34 Z1918 34),Z2948,Z4034⟩⟩,⟨⟨Z343,(R Z1285 u81 81),(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨Z561,Z1442,Z2356,Z3688⟩,⟨Z813,Z1778,Z2700,(R (R Z3914 u8 8) u72 72)⟩,⟨(R Z1072 u81 81),(R (R Z1984 u47 47) u55 55),Z3001,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4108,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1135,(R Z2060 u72 72),(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2240,Z3495⟩,⟨Z620,Z1503,(R (R Z2459 u47 47) u64 64),Z3787⟩,⟨Z951,(R u98 Z1829 98),Z2787,Z3940⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,Z1187,Z2103,(R u128 Z3215 128)⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),Z2272,Z3561⟩,⟨(R Z720 u77 77),Z1540,(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R u82 Z997 82),Z1893,(R u128 Z2903 128),Z3970⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4158,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1247,(R u98 Z2151 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z546,Z1424,Z2329,Z3635⟩,⟨Z783,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2664,(R (R Z3896 u8 8) u72 72)⟩,⟨Z1039,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4040⟩⟩,⟨⟨(R Z347 u72 72),(R u18 Z1293 18),Z2205,Z3341⟩,⟨Z565,Z1447,Z2361,Z3719⟩,⟨(R Z829 u72 72),Z1789,Z2733,Z3918⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4069,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2014,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨Z595,(R u61 Z1466 61),Z2368,Z3756⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4113,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1156,Z2067,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z471,(R (R Z1364 u31 31) u59 59),Z2253,Z3517⟩,⟨Z632,Z1525,(R u128 Z2481 128),Z3794⟩,⟨Z962,(R u98 Z1840 98),(R Z2805 u114 114),Z3951⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1210,(R Z2115 u97 97),Z3220⟩,⟨Z528,Z1399,(R u61 Z2284 61),Z3579⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2636,Z3860⟩,⟨(R u82 Z1008 82),(R Z1903 u97 97),(R u61 Z2919 61),Z3977⟩⟩,⟨⟨⟨Z317,Z4163,Z317,Z317⟩,Z1268,(R u98 Z2161 98),Z3318⟩,⟨Z554,Z1429,Z2339,Z3651⟩,⟨Z793,Z1746,Z2680,(R (R Z3903 u8 8) u72 72)⟩,⟨Z1057,(R u98 Z1949 98),Z2981,Z4047⟩⟩⟩,⟨⟨⟨⟨Z88,Z4075,Z88,Z88⟩,(R u82 Z1113 82),Z2025,(R u128 Z3110 128)⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),Z2228,Z3464⟩,⟨Z612,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2375,Z3762⟩,⟨Z924,(R u34 Z1810 34),Z2755,Z3931⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2089 u33 33),(R u61 Z3149 61)⟩,⟨Z498,Z1370,Z2257,Z3536⟩,⟨Z671,Z1530,Z2525,Z3823⟩,⟨(R Z967 u81 81),(R Z1877 u33 33),(R (R Z2881 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4139,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1231 u72 72),(R u34 Z2128 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z532,Z1404,Z2307,Z3616⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u128 Z1645 128),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),Z2932,Z4023⟩⟩,⟨⟨⟨Z340,Z4167,Z340,Z340⟩,Z1277,(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨Z558,Z1437,Z2344,Z3683⟩,⟨Z807,(R Z1768 u33 33),(R Z2694 u114 114),(R (R Z3909 u8 8) u72 72)⟩,⟨Z1065,(R (R Z1979 u47 47) u55 55),Z2995,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4103,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2042,Z3117⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),Z2233,Z3489⟩,⟨Z616,Z1500,Z2435,Z3773⟩,⟨Z948,(R u98 Z1826 98),Z2781,Z3937⟩⟩,⟨⟨⟨Z177,Z4123,Z177,Z177⟩,Z1182,Z2096,(R u61 Z3185 61)⟩,⟨Z513,(R (R Z1389 u95 95) u123 123),Z2267,Z3543⟩,⟨Z716,Z1535,Z2594,Z3830⟩,⟨(R u18 Z982 18),Z1886,(R u128 Z2900 128),Z3965⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4155,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1235,(R u34 Z2137 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z543,Z1413,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3620⟩,⟨Z777,(R u128 Z1652 128),Z2653,Z3875⟩,⟨Z1026,(R u34 Z1922 34),Z2958,Z4035⟩⟩,⟨⟨Z344,(R Z1286 u81 81),(R (R Z2196 u47 47) u59 59),Z3335⟩,⟨Z562,Z1443,Z2357,Z3704⟩,⟨Z815,Z1779,(R u61 Z2705 61),(R (R Z3915 u8 8) u72 72)⟩,⟨(R Z1074 u81 81),Z1997,(R Z3012 u114 114),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4109,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2061 u72 72),(R u63 (R u61 Z3127 61) 63)⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2241,Z3496⟩,⟨Z621,Z1504,(R (R Z2460 u47 47) u64 64),Z3789⟩,⟨Z952,(R u98 Z1836 98),Z2788,Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,Z2106,(R u128 Z3216 128)⟩,⟨Z520,(R (R Z1393 u95 95) u123 123),Z2274,Z3572⟩,⟨(R Z721 u77 77),Z1542,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R u82 Z998 82),Z1894,(R Z2908 u119 119),Z3971⟩⟩,⟨⟨⟨Z300,Z4159,Z300,Z300⟩,(R Z1260 u17 17),(R u98 Z2152 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z547,Z1425,Z2330,Z3639⟩,⟨Z784,(R u98 Z1735 98),(R Z2670 u50 50),(R (R Z3897 u8 8) u72 72)⟩,⟨(R Z1048 u17 17),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z4041⟩⟩,⟨⟨(R Z348 u72 72),(R u18 Z1297 18),Z2211,Z3434⟩,⟨Z588,(R u61 Z1454 61),Z2362,Z3721⟩,⟨(R u18 Z890 18),Z1790,Z2736,Z3919⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),Z3071,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
