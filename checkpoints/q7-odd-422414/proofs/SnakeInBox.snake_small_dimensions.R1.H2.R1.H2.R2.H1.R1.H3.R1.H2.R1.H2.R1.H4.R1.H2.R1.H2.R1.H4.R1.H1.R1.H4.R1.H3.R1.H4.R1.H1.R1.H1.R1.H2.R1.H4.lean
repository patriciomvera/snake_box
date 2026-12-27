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
private def s2573367 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360112928808026126) (lf 6241853525) (lf 3490073)) (node (lf 12013707411) (lf 101717107957911) (lf 68725987057755) (lf 3244381)) (node (lf 14698127507) (lf 106115557138589) (lf 128108608430249) (lf 100065759117336)) (node (lf 100616656707719) (lf 129207314768011) (lf 2039929) (lf 136351925076026))) (node (node (lf 10134610055) (lf 106114751783085) (lf 1540279456911376406) (lf 3211559)) (node (lf 17044108140563) (lf 66524279136281) (lf 121510733389981) (lf 3211625)) (node (lf 10478164998020239958028) (lf 696397) (lf 1941613) (lf 105563585773596)) (node (lf 11879653543) (lf 15906513101) (lf 1024107) (lf 128656685744206))) (node (node (lf 11476787339) (lf 133602945179827) (lf 66526426882121) (lf 3473719)) (node (lf 87421443301511) (lf 9150449853405433594024) (lf 1013430876934635680) (lf 3375481)) (node (lf 53328528793625) (lf 127008023109831) (lf 132507057856721) (lf 119857371365406)) (node (lf 129204361732267) (lf 53331750412365) (lf 16980549853) (lf 133055537627226))) (node (node (lf 113810124955787) (lf 7852171285) (lf 123709622493337) (lf 3162439)) (node (lf 7896026205551422750854) (lf 68723839311931) (lf 127558852821158) (lf 1490998)) (node (lf 1417385) (lf 14564335817) (lf 133605898215603) (lf 119858981978166)) (node (lf 7315365933) (lf 12470512453668838203410) (lf 1974465) (lf 138554169589866)))) (node (node (node (lf 1138823) (lf 96768768688294) (lf 7852433429) (lf 3408159)) (node (lf 14161207443) (lf 101167352135846) (lf 53332555767837) (lf 3473761)) (node (lf 12550660243) (lf 1581121) (lf 1117024664621220008) (lf 117657945423896)) (node (lf 127005875364007) (lf 1679437) (lf 1693419988130136120) (lf 119859653066816))) (node (node (lf 13355901063) (lf 132504104607919) (lf 118211661586583) (lf 3326251)) (node (lf 30238247673863) (lf 66524816023577) (lf 139103053652125) (lf 3285391)) (node (lf 1302559) (lf 1745101) (lf 132507057873069) (lf 123155772080156)) (node (lf 12416589993) (lf 1504246261309063238) (lf 942171) (lf 138552290541646))) (node (node (lf 13624500363) (lf 133603213631667) (lf 66526963769417) (lf 3350935)) (node (lf 118207768879239) (lf 1531963) (lf 15705358563) (lf 3506553)) (node (lf 53330676293661) (lf 963883583378350214) (lf 16175145169) (lf 131951999451166)) (node (lf 129205167055019) (lf 62128917192781) (lf 16980353213) (lf 128657893703776))) (node (node (lf 113811198697607) (lf 12685090997) (lf 9150593986187843141784) (lf 3359055)) (node (lf 119309428072601) (lf 35738221912093) (lf 66528037642343) (lf 1753174)) (node (lf 1368103) (lf 14564270217) (lf 133605831098546) (lf 131953610063926)) (node (lf 15906218155) (lf 133604958691475) (lf 3187075) (lf 136355683172466)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 14832836821) (lf 3522847)) (node (lf 29139004497941) (lf 100617260679318) (lf 105181121517887267174711324) (lf 3162467)) (node (lf 14698373279) (lf 1441187618644951072) (lf 130307900334283) (lf 128653061865496)) (node (lf 1035923583082487942) (lf 7315529805) (lf 16712114393) (lf 131954281152576))) (node (node (lf 110512261111943) (lf 1080969475564863656) (lf 118761685827734) (lf 3506479)) (node (lf 47832446984211) (lf 106115288719529) (lf 1843297) (lf 3482023)) (node (lf 157232243326990) (lf 56630687948871) (lf 1080994218401956012) (lf 133051376877596)) (node (lf 15637881001) (lf 114912858300559) (lf 745531) (lf 131955757547606))) (node (node (lf 25840603750411) (lf 1089971177462849682) (lf 136903762043093) (lf 3506497)) (node (lf 118209782145171) (lf 12685107379) (lf 57731273252903) (lf 3277179)) (node (lf 106113677910169) (lf 5973352521) (lf 7852679267) (lf 117659421818926)) (node (lf 1053937981860438154) (lf 123709085573321) (lf 2072825) (lf 128658296356966))) (node (node (lf 927837190347636870) (lf 16443220149) (lf 6241869899) (lf 3539279)) (node (lf 7969822186296669536392) (lf 106115557187765) (lf 66528037642313) (lf 1917034)) (node (lf 56628540203047) (lf 12175328519691929477130) (lf 13724936101522781667380) (lf 113262180548666)) (node (lf 15906349229) (lf 133605361344659) (lf 3326211) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 62125695688745) (lf 16443416725) (lf 3260709)) (node (lf 117108525703317) (lf 35737953558569) (lf 123709890977949) (lf 3424615)) (node (lf 981871590655541386) (lf 12953526449) (lf 129758144512202) (lf 138548666662936)) (node (lf 3825606697) (lf 14832738507) (lf 16712016057) (lf 117661569302606))) (node (node (lf 5033287691) (lf 32439284424723) (lf 66526426882133) (lf 3309875)) (node (lf 47832446984199) (lf 136901614297257) (lf 1585320401054597152) (lf 3277173)) (node (lf 18144022470681) (lf 127007486189767) (lf 1657386792527921232) (lf 102265185058846)) (node (lf 32438747504683) (lf 114363102478478) (lf 8389566525) (lf 123159932829786))) (node (node (lf 43432789794823) (lf 3825639445) (lf 123709622509721) (lf 3227973)) (node (lf 118209782145159) (lf 1548349) (lf 1612345298024710182) (lf 1245208)) (node (lf 123705863938201) (lf 14027399367) (lf 63228563054643) (lf 102266795671606)) (node (lf 7315234859) (lf 1728595) (lf 2040049) (lf 138553901154406))) (node (node (lf 5570224147) (lf 1396146674501828630) (lf 120960977617098) (lf 3424599)) (node (lf 10671595659) (lf 139100906021045) (lf 132506789404873) (lf 2064508)) (node (lf 10847144912192706764806) (lf 120410282221707) (lf 139104664576181) (lf 126456320278586)) (node (lf 26941189316623) (lf 1089990970954113170) (lf 3514795) (lf 26941189316623))))) (node (node (node (node (lf 155655) (lf 97318524510375) (lf 7852466261) (lf 3522841)) (node (lf 14161191059) (lf 101717107859607) (lf 53332555816989) (lf 3318163)) (node (lf 12550643851) (lf 106115557073053) (lf 1117024664621465800) (lf 102264782405656)) (node (lf 127005875314855) (lf 981897982156300426) (lf 66527500640313) (lf 138550948364346))) (node (node (lf 11208351879) (lf 132503030849709) (lf 1540278906820018198) (lf 3162411)) (node (lf 30238247673875) (lf 35737953542169) (lf 139103053766813) (lf 3309929)) (node (lf 14832378013) (lf 178126521466952) (lf 13429788191944845393964) (lf 113260167282716)) (node (lf 12416524455) (lf 15906611405) (lf 1024091) (lf 131955220676686))) (node (node (lf 13624270987) (lf 133603213615283) (lf 66526426882073) (lf 3506487)) (node (lf 100615985504407) (lf 9150449853405433594008) (lf 1859683) (lf 3424633)) (node (lf 53330676293663) (lf 118211393151111) (lf 132507057856689) (lf 123155906297886)) (node (lf 102815948431499) (lf 62127843434573) (lf 16980549821) (lf 136354072559706))) (node (node (lf 113811198697611) (lf 12416622771) (lf 123709622395033) (lf 3293511)) (node (lf 1253401) (lf 68723570860061) (lf 127558852591782) (lf 1523770)) (node (lf 1482921) (lf 15638077641) (lf 134156727894226) (lf 123157516910646)) (node (lf 11879686315) (lf 120410953392339) (lf 1843393) (lf 133057014022256)))) (node (node (node (lf 1204359) (lf 96768768688270) (lf 14564368595) (lf 3440927)) (node (lf 1466515) (lf 101167352135830) (lf 68725987057741) (lf 3490145)) (node (lf 14698143891) (lf 1441187618913452080) (lf 1925227) (lf 119856968712216)) (node (lf 127005338427527) (lf 6241755211) (lf 1693419987324829752) (lf 123158187999296))) (node (node (lf 13356032135) (lf 1080961229026328744) (lf 118761685926086) (lf 3359023)) (node (lf 47832447000599) (lf 106115288719541) (lf 9298167940976811344076) (lf 3375473)) (node (lf 157232310509590) (lf 14228750536) (lf 139104127639757) (lf 126454307012636)) (node (lf 11879653513) (lf 1504246261309063182) (lf 942139) (lf 119861129461846))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 53332287234073) (lf 3375425)) (node (lf 118209782161559) (lf 4094124083) (lf 16242229475) (lf 3539321)) (node (lf 53330676293657) (lf 1035941177416278150) (lf 16175145137) (lf 133051511095326)) (node (lf 129204361715851) (lf 62128917192777) (lf 139104664527069) (lf 131956428636256))) (node (node (lf 113811198828687) (lf 12416622741) (lf 9150593986187708924056) (lf 3440975)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 62129454243913) (lf 1785946)) (node (lf 30239724216359) (lf 15638012041) (lf 2007157) (lf 136351656640566)) (node (lf 12685025453) (lf 133605361377491) (lf 3195139) (lf 138554706460786)))) (node (node (node (lf 1543626759) (lf 35737416622125) (lf 16443449557) (lf 3178789)) (node (lf 46731190542357) (lf 1515577) (lf 123709890978005) (lf 3309923)) (node (lf 14698373267) (lf 12953559225) (lf 130307900334251) (lf 131951596797976)) (node (lf 1035927981128999046) (lf 5436448781) (lf 16712114361) (lf 133053792796736))) (node (node (lf 109962438189190) (lf 1466419) (lf 118211594469526) (lf 3522863)) (node (lf 30238650327047) (lf 106115288719513) (lf 1585320401323098192) (lf 3506545)) (node (lf 10671546511) (lf 12027736546106405347334) (lf 1135039063399170220) (lf 136349911810076)) (node (lf 15637749897) (lf 113813078204559) (lf 13946297028757492023354) (lf 133055269191766))) (node (node (lf 43432789794827) (lf 1089973376486105234) (lf 119311441764505) (lf 3522881)) (node (lf 100615985488007) (lf 12685107371) (lf 1612345848116297798) (lf 3342715)) (node (lf 123705863954585) (lf 7047094345) (lf 7852679251) (lf 126455514972206)) (node (lf 1053944578930204810) (lf 132505178595529) (lf 2072817) (lf 131956831289446))) (node (node (lf 1204243) (lf 16443154581) (lf 1558296054712647754) (lf 3162451)) (node (lf 7969822190145161576584) (lf 106115557187757) (lf 13282160193960348811304) (lf 1966192)) (node (lf 56628003266567) (lf 120410416455883) (lf 139104933028083) (lf 117660227125306)) (node (lf 15906218125) (lf 981902380739747986) (lf 3350935) (lf 15906218125)))) (node (node (node (lf 10134560903) (lf 62126769446959) (lf 1761367) (lf 3309861)) (node (lf 117110136316053) (lf 35737953558553) (lf 139103053766869) (lf 3457383)) (node (lf 981886983952547978) (lf 12953526433) (lf 129758144512170) (lf 86871887822876)) (node (lf 3288670217) (lf 15906480331) (lf 16711884985) (lf 119860592590926))) (node (node (lf 1155211) (lf 63225610002451) (lf 53332287348809) (lf 3326259)) (node (lf 87421443301523) (lf 136901614297241) (lf 15101272273) (lf 3309941)) (node (lf 35736342749213) (lf 113812943986823) (lf 1657386792527921200) (lf 105563719991326)) (node (lf 25841543503883) (lf 114363102445710) (lf 8389369917) (lf 126458467762266))) (node (node (lf 43433863536647) (lf 7852204085) (lf 136903762043081) (lf 3260741)) (node (lf 6715326495144419672198) (lf 35738222026805) (lf 128108608413863) (lf 1277980)) (node (lf 1008911880453079196) (lf 14564270279) (lf 134706483716307) (lf 105565330604086)) (node (lf 4094042157) (lf 63227757764691) (lf 2040033) (lf 131957099724906))) (node (node (lf 5570453523) (lf 1396146674501730326) (lf 1810525) (lf 3490135)) (node (lf 12550660253) (lf 103916399599773) (lf 132506789404841) (lf 85772107743256)) (node (lf 100617059377319) (lf 129207314800843) (lf 134706483601589) (lf 128655343566906)) (node (lf 1360113478899417126) (lf 6241820755) (lf 3547567) (lf 1360113478899417126))))) (node (node (node (node (lf 155659) (lf 96218744414351) (lf 5973385237) (lf 3391773)) (node (lf 1237139) (lf 100617327796375) (lf 68725718605853) (lf 3375457)) (node (lf 14698127499) (lf 139101174472861) (lf 1080992019110232232) (lf 105563317338136)) (node (lf 127004935774343) (lf 1053955576194228362) (lf 1693419988130267224) (lf 113262583201856))) (node (node (lf 13355835527) (lf 106114751783081) (lf 119311441748119) (lf 3244331)) (node (lf 30238650343447) (lf 66524816023605) (lf 139103322218653) (lf 3342697)) (node (lf 14832345237) (lf 1679561) (lf 139104396091627) (lf 117658213859356)) (node (lf 11342766217) (lf 15906480269) (lf 1024059) (lf 133054732320846))) (node (node (lf 1400971) (lf 133602810945683) (lf 66526963769429) (lf 3522871)) (node (lf 118208171548823) (lf 9150449853405433495704) (lf 194621209395299) (lf 3449251)) (node (lf 35736342732825) (lf 127007486173319) (lf 16175177937) (lf 126454441230366)) (node (lf 129205167038635) (lf 53331750412361) (lf 16980484317) (lf 138553095848026))) (node (node (lf 96217938911367) (lf 12148170901) (lf 9150593986187843240136) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 35738221977629) (lf 127008761233574) (lf 1572928)) (node (lf 1482925) (lf 14027399305) (lf 134156727894194) (lf 126456051843126)) (node (lf 12684992683) (lf 133605092925651) (lf 1135043461647171776) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 96768768655502) (lf 14832804051) (lf 3473695)) (node (lf 1728659) (lf 828762948696850582) (lf 53332555702301) (lf 3514795)) (node (lf 12550660235) (lf 1441187618913452064) (lf 7315742819) (lf 123155503644696)) (node (lf 127005875298439) (lf 7315497035) (lf 13872496542763149099064) (lf 126456722931776))) (node (node (lf 92919001325703) (lf 1080969475564880044) (lf 972895731106496662) (lf 3440943)) (node (lf 30238650327059) (lf 101717107974297) (lf 8265136760400524181660) (lf 3441009)) (node (lf 157232310509582) (lf 1630279) (lf 139104127639725) (lf 128653330300956)) (node (lf 15637815465) (lf 1504246261309030414) (lf 876635) (lf 123159664394326))) (node (node (lf 112161729912970) (lf 133603213598867) (lf 66526963769369) (lf 3440961)) (node (lf 100615985488019) (lf 4094124075) (lf 16242262243) (lf 3187075)) (node (lf 88521357631641) (lf 1035945575462789254) (lf 1085497268139327664) (lf 136350046027806)) (node (lf 129205167022219) (lf 123709085573325) (lf 139104664395965) (lf 136354475212896))) (node (node (lf 783713206178758790) (lf 16443187381) (lf 1794139) (lf 3457359)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 62129454243881) (lf 1835104)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 66528306159701) (lf 138550679928886)) (node (lf 15906250925) (lf 120410953375891) (lf 3285391) (lf 138555109113976)))) (node (node (node (lf 2617368583) (lf 62125695688749) (lf 16443482325) (lf 3195173)) (node (lf 86321931657363) (lf 35737953558581) (lf 123709890977997) (lf 3342691)) (node (lf 14698373259) (lf 12953559217) (lf 130307900137643) (lf 133051108442136)) (node (lf 3288670247) (lf 7315628109) (lf 136905641107641) (lf 136352327729216))) (node (node (lf 1138699) (lf 32439284441139) (lf 1777753) (lf 3162419)) (node (lf 47830836371463) (lf 136902151184567) (lf 1585320401323098144) (lf 3539313)) (node (lf 87971601760398) (lf 12027736550504451858438) (lf 1974385) (lf 138548935098396)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 2072701) (lf 136353804124246))) (node (node (lf 43433863536651) (lf 7852171315) (lf 123709622509769) (lf 3547567)) (node (lf 118208171532423) (lf 12550824107) (lf 1612345848116297766) (lf 3416479)) (node (lf 123708011454623) (lf 7047159881) (lf 7852679219) (lf 131953073193006)) (node (lf 3288703019) (lf 132506252353743) (lf 2072801) (lf 133056342933606))) (node (node (lf 3422724115) (lf 1499191) (lf 14832853203) (lf 3342675)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 13282196222757367775272) (lf 1982578)) (node (lf 10846928735012546469894) (lf 129206509478091) (lf 136905641320629) (lf 119859250413626)) (node (lf 8707709976289488486540) (lf 1089988771796639890) (lf 3449251) (lf 8707709976289488486540)))) (node (node (node (lf 11208302727) (lf 62126769446957) (lf 1540279456911474758) (lf 3326245)) (node (lf 954862087519248530) (lf 66524816023607) (lf 121510733455517) (lf 3506535)) (node (lf 1286173) (lf 12953460897) (lf 129758144315562) (lf 100066027552796)) (node (lf 7046832169) (lf 13758980237) (lf 136904835801273) (lf 123159127523406))) (node (node (lf 13624254603) (lf 11289920815357093109778) (lf 66526963769431) (lf 3359031)) (node (lf 100615582834835) (lf 106115288703129) (lf 15101272225) (lf 3342709)) (node (lf 53328528793629) (lf 127008023060679) (lf 1657386792527724592) (lf 113260301500446)) (node (lf 10994736881380184383498) (lf 113813011087502) (lf 68727329366077) (lf 128657491050586))) (node (node (lf 43433863667727) (lf 4094074901) (lf 119311441666201) (lf 3293509)) (node (lf 7895918115861830975622) (lf 35738222026797) (lf 127008828350631) (lf 1294366)) (node (lf 1008911880453062808) (lf 15638012103) (lf 134706483716275) (lf 113261912113206)) (node (lf 3288702989) (lf 47834460741651) (lf 2040001) (lf 133056611369066))) (node (node (lf 10134659219) (lf 1396146124410372118) (lf 53332555817045) (lf 3539287)) (node (lf 14698143901) (lf 139100906021037) (lf 136904835915977) (lf 86871619387416)) (node (lf 96218610196615) (lf 120410416439435) (lf 1117027414004367540) (lf 131953878499386)) (node (lf 1360113478899417102) (lf 7852433491) (lf 3383707) (lf 1360113478899417102))))) (node (node (node (node (lf 141838208024582) (lf 792729753094504590) (lf 7852499029) (lf 3359007)) (node (lf 12013723795) (lf 828762948696850582) (lf 68725987057749) (lf 3440993)) (node (lf 14698373277) (lf 9298023808193998979228) (lf 1117020816129196200) (lf 113259898847256)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 1693419988130267192) (lf 117660629778496))) (node (node (lf 11208417415) (lf 132503030849705) (lf 119311441649815) (lf 3309867)) (node (lf 47830836387863) (lf 66524816023593) (lf 139103053717661) (lf 3244397)) (node (lf 8117414157133615890572) (lf 1745097) (lf 132507057873101) (lf 119857237147676)) (node (lf 15637749927) (lf 1695823) (lf 942187) (lf 136353267253326))) (node (node (lf 1663115) (lf 102816619585683) (lf 53332287332377) (lf 3277117)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 133606435250403) (lf 3473785)) (node (lf 53328528777241) (lf 127008023044231) (lf 16175177905) (lf 128653464518686)) (node (lf 102816082649227) (lf 62128917192783) (lf 16980484285) (lf 126458870415456))) (node (node (lf 113810124955783) (lf 16443154611) (lf 9150593986187843240088) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 68723839311925) (lf 1908841) (lf 1687630)) (node (lf 12081004712) (lf 15638143177) (lf 134156727763122) (lf 128655075131446)) (node (lf 11611234445) (lf 133605361361107) (lf 3162371) (lf 138554572243056)))) (node (node (node (lf 9799024774) (lf 96218677297294) (lf 16443416787) (lf 3490079)) (node (lf 14161436819) (lf 101167352037526) (lf 68725987057693) (lf 3539297)) (node (lf 14698143883) (lf 1441187618913386528) (lf 7315742795) (lf 126454038577176)) (node (lf 819750800968704134) (lf 6241787981) (lf 16712114409) (lf 128655746220096))) (node (node (lf 110511187370119) (lf 1080969475564880040) (lf 118761685926038) (lf 3457327)) (node (lf 47830836371475) (lf 136901614297269) (lf 9298167940976408625308) (lf 3457393)) (node (lf 1288047087694561294) (lf 47834058006599) (lf 130307900154029) (lf 131951865233436)) (node (lf 12416524425) (lf 1504245711217672206) (lf 876603) (lf 126458199326806))) (node (node (lf 1171471) (lf 837769598330101906) (lf 123709622509781) (lf 3473729)) (node (lf 118208171532435) (lf 3959840811) (lf 1892455) (lf 3219847)) (node (lf 123705863954589) (lf 1646665) (lf 1990771) (lf 138549069316126)) (node (lf 837765199746654346) (lf 132505178595533) (lf 1139544861982818492) (lf 138553498501216))) (node (node (lf 927828394254614662) (lf 12685058197) (lf 6241869907) (lf 3490127)) (node (lf 7969822190145161576596) (lf 95509714816837451367415836) (lf 66527500755017) (lf 1884262)) (node (lf 30239724199943) (lf 1663051) (lf 66528306159669) (lf 105565599039546)) (node (lf 12684992653) (lf 133605092909203) (lf 3293443) (lf 12684992653)))) (node (node (node (lf 4764852231) (lf 35737416622121) (lf 14832803989) (lf 3227941)) (node (lf 99516339658901) (lf 31339772813337) (lf 139103322218715) (lf 3359079)) (node (lf 837756402579685514) (lf 12953559201) (lf 129207851638955) (lf 136349643374616)) (node (lf 3825541159) (lf 14027432139) (lf 16712016089) (lf 138551351017536))) (node (node (lf 2885804043) (lf 63225610018867) (lf 53332287348821) (lf 3277107)) (node (lf 47832447049751) (lf 101717107875993) (lf 1585320401323032608) (lf 3178869)) (node (lf 1318945) (lf 118211393167559) (lf 62129454063665) (lf 100066161770526)) (node (lf 1400875) (lf 936862535504150670) (lf 8389566557) (lf 138552827412566))) (node (node (lf 25840603750407) (lf 4094107701) (lf 136904298930391) (lf 3178821)) (node (lf 118209782210711) (lf 103366643826858) (lf 1612345848116068390) (lf 3383707)) (node (lf 106113677893785) (lf 7047028745) (lf 7718330419) (lf 136351119769646)) (node (lf 4094009387) (lf 1080987069898653896) (lf 2072769) (lf 136354877866086))) (node (node (lf 3422740499) (lf 1396146674501828646) (lf 14698569931) (lf 3359063)) (node (lf 10671595667) (lf 139101174472891) (lf 13282196226605859799080) (lf 2031736)) (node (lf 10847144907794660253702) (lf 129207314784459) (lf 139104664576213) (lf 123157785346106)) (node (lf 1433647) (lf 1089990970819895442) (lf 3482023) (lf 1433647)))) (node (node (node (lf 13355786375) (lf 62126769446953) (lf 1540279456911474710) (lf 3162407)) (node (lf 1237015) (lf 31339772715033) (lf 139103053766861) (lf 3539303)) (node (lf 10478164998020239958036) (lf 869298094524989600) (lf 129207784521898) (lf 102265050841116)) (node (lf 7046897705) (lf 14832771277) (lf 1024115) (lf 126457662455886))) (node (node (lf 1171595) (lf 102816619602099) (lf 53332287348761) (lf 3424567)) (node (lf 118207768879251) (lf 106115288604825) (lf 15101206689) (lf 3252619)) (node (lf 35736342749209) (lf 118210990497927) (lf 1657386792259289136) (lf 117658348077086)) (node (lf 102816082665643) (lf 1712209) (lf 16980549869) (lf 131956025983066))) (node (node (lf 96217938911371) (lf 7852236853) (lf 136903762043033) (lf 3342661)) (node (lf 7896026202252887867526) (lf 35738222026781) (lf 127558852821190) (lf 1425454)) (node (lf 160532187676712) (lf 13490512009) (lf 134706483585203) (lf 117659958689846)) (node (lf 7315267629) (lf 63227757748243) (lf 1974497) (lf 136355146301546))) (node (node (lf 1220755) (lf 101717107957927) (lf 53332555817037) (lf 3359067)) (node (lf 12550643859) (lf 139100906021021) (lf 136904835915945) (lf 95667712540696)) (node (lf 127005338443943) (lf 129206509461643) (lf 1135043461982617780) (lf 133053390143546)) (node (lf 1360113478899384334) (lf 5704933397) (lf 3424537) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7c3f7c21b0dc9 0x1fce1e383a88fe3 0xdd43fac3610655 0xee23fbc3bd0776) (w 0x3a3fcc3bd06b2 0x10ac21883ef0192 0xdfc1ba832b066e 0x1ff636b86968ff7)) (q (w 0x1b5c30347ff8c96 0x4ac401c64b1003 0x1a64362862c900b 0x5c426c81fb100f) (w 0x20263eb876b0eae 0x114405c085001d 0x1f1c27487cc901b 0x2046226870e901f))) (q (q (w 0x1b5c325481389d2 0x1f2c2268712902b 0x11400748178fca 0xdd4406851c9033) (w 0x1d340a1812a901b 0x20760e6800e9037 0x1b1a40cc0cf1031 0x207e34d85870bee)) (q (w 0x1f343b184d3053a 0x17ec32948218f8e 0x1b62411c3110ca7 0x1b143054825889a) (w 0x20443e348278d32 0x17e432848118fae 0x10ba414c60f0622 0xdd428c855b101a)))) (q (q (q (w 0x16fc19b83430656 0x1b0a406c4350aee 0x20b6326882b8d8a 0x209437b482f8b0e) (w 0x156c28c87fb0dda 0x174421a880d0856 0x20362bb85bf0baa 0x10ac418c36108d5)) (q (w 0x174428c83b50ab6 0x20ce2bb85bf0baa 0x3a41ac4c709bd 0x10c4010883787de) (w 0xd8c1b383bb0856 0x20ee2ea86ec9073 0x3c1ba80410a39 0x1fdc05f80c90656))) (q (q (w 0x20f6215843308ba 0x1fec41fc45d0655 0x20f42ad851906ea 0x18aa3fdc5770b7e) (w 0x7f4360883d8dae 0x1c3c37f84e90b0a 0x163427487528dff 0x17d431586c303fa)) (q (w 0xc44325864d0bfa 0x1bfe37f814b0552 0x1b02420c7f10dee 0x162409788439002) (w 0xa740528143108b 0x1f943b487490e26 0x19c01182911082 0x1fdc212804f00d2))))) (q (q (q (q (w 0x1b1434348418ad6 0x212625c88478d86 0xa740a1884b8b12 0x21363f287690e92) (w 0x1b74427c1430971 0xaa42c648518d0e 0x16363a286fd09d2 0x4aa429c4e90b09)) (q (w 0x215634285fd0c0e 0x16340a18857909e 0x1bdc42885f50d86 0x3541b683bf109a) (w 0x10c404f801b01b2 0xfbc2af800f1082 0x175c2e985d10ad6 0x20e426f883b101a))) (q (q (w 0xdfc2bb83750656 0x146c0db87fb1066 0x84007436d8b7e 0x15a43fb80870b1b) (w 0x15dc1b6842b0866 0xdb63fd883306fe 0x4bc41cc8010d09 0x1b0c2fa88509083)) (q (w 0x16c43c0485190a6 0x216e42988598f86 0x1f943b4829d0b11 0x181c2fe86c110b6) (w 0x1ce242dc143025e 0x216c42ec7410b62 0x217e36b86c090b7 0x1d140a582a91089)))) (q (q (q (w 0x34442d87d70e1e 0x13c010800f019e 0x10cc16b87f7013e 0x156c2ae85170856) (w 0xdfc1bd836d098e 0x15ac3fd88331076 0x15dc2e185d30ba2 0x20e4427436d901a)) (q (w 0x1b023fbc74d1036 0x214c26987fb8ffa 0x16c43be481b89d2 0x206c42c48338f7e) (w 0x213e2d88778908b 0x20cc422885b8f76 0xd0419685d30ba2 0x16fc28c84c30ad6))) (q (q (w 0xcac1ba85c108f2 0x20b41884845866e 0x86c0a188618b12 0x1d943a98745053a) (w 0x1a6a431c7d30fae 0x5c436384d90bee 0x206c14e87550b12 0x1d5c10d88088d8f)) (q (w 0x1b1c3b447558fca 0x218c3aa86c79036 0x7240e6800f0212 0x174c2e8856b108a) (w 0x6dc1a18341065a 0xdd428c84c30a3a 0x1d562df83370656 0x68c0b381c10321)))))) (q (q (q (q (q (w 0x215a404c2910516 0x211638987490296 0x1fdc422881b0ddd 0x3c02083b9077e) (w 0x27c065881901a2 0x17442b587551012 0xd0c1a0832d0ba6 0x16fc28c84c30a3a)) (q (w 0x1d5619b832b06ea 0x1f2c3e6881b0f8d 0x130c2ad855d0eaa 0xcdc19583750a32) (w 0x20341b6832d0682 0x17542e985d10ad6 0xdb62bc85770b7e 0x9343aac5b10ee5))) (q (q (w 0x5c40e487508fef 0x1d52406c75f049e 0x92c00748198492 0xeec0e08023031e) (w 0x137c0d3836302ce 0x18aa422c33909ca 0x2341f9462b902a 0xdb428c837b0aee)) (q (w 0x217c31e48158b7e 0xa7413b858710af 0x2064119875f101a 0x21143d784e90fee) (w 0x1eac19588150ad2 0x146c1bf837b06ea 0x15e42bb856b0a32 0xdb43d885d10f6a)))) (q (q (q (w 0x4aa3fbc5d30b7e 0x50c2fa880d8c16 0x30c26a873f0d32 0xa241458169013e) (w 0x161c22682930e12 0x163240ac4e910a6 0x206628b83bd0082 0xa4440c82d70ea9)) (q (w 0x134c26a832d02d2 0x205436085fd0d2e 0x11e23aac4e90986 0x72416b481586f6) (w 0x5c42d887510ee6 0x1b042fe869709aa 0x4aa3a8c29d0b0e 0x217e2c388199086))) (q (q (w 0xa4c40fc81f09a9 0x214148828b02d2 0x1eac3a8875f0eaa 0x15743d784e9102a) (w 0x1fdc26184c70ab6 0xdb43da87ad0f62 0x17542e985d10ad6 0x14221b6c5c30b82)) (q (w 0x69c284475186c6 0x1bc23fbc3630eab 0x841dd436d86da 0x21961cb87f490c7) (w 0x1b5c35548678776 0x2f4125828a90d3 0x21b6192850890d7 0x21be1de87f90699))))) (q (q (q (q (w 0x147428c8041098e 0x1bca438c00906fe 0x21ce21e86ef1036 0x20863e5880f1041) (w 0xa4441088730ded 0xdd428c84c30aba 0xcec01580290656 0x17442b5832d068a)) (q (w 0x3c2bb85d50ba6 0x20862df841b10e2 0x4b4308c5fb0c21 0x196435f86a690e7) (w 0x83a291c3230a46 0x5c40fd46a78392 0x21de2e886f690eb 0x146243cc2490515))) (q (q (w 0xdec43dc4790ab6 0x1aaa43ec5c10b7e 0x50c096487f907a 0xeec02780670dba) (w 0x22063f8853f077e 0x72428d855d05ad 0x175c2d886e31102 0x175437685c30b7e)) (q (w 0x21f437585d30de6 0x17f42fa86070d5a 0x13a42c286c10d86 0x1bb437986ef087a) (w 0x17542e9856b10ee 0x106c438800f1042 0x17f637885bf06da 0x15a40d388450a11)))) (q (q (q (w 0x131c26f84e50a36 0x174441083f30bfa 0x21f42bc85770ba6 0xdb420d86f110e2) (w 0x86c18845fd8b7e 0x1efc241872e8c0f 0x208604685688d5b 0x14641ba832b108a)) (q (w 0x21c42bc8577098e 0x21ba422c5bf0836 0x15a437f8517009e 0x92c4048089017a) (w 0x1bfe0db800b0ad6 0x5243bc80ff0e55 0x17d432683110b62 0x1d9414e85890d86))) (q (q (w 0x15ac3a9821b0dfe 0x1f5c2e987d30af2 0x1eec2ea87c70ba2 0x72442746c390fa) (w 0x1f1c3dd843d0d86 0x106c2ea85d10fae 0x2022361c84510fa 0x1bfe005824b010a)) (q (w 0x1d4e2e885b10f85 0x213e31786b10c19 0x524438c0b70256 0x5c4399874d03f6) (w 0x1d5c07f81090436 0x6dc3a987810392 0x1dac2e885d30fca 0x213237fc5d10dfe))))))) (q (q (q (q (q (q (w 0x17441da83bf10a2 0xcb436347538ba6 0x202426185170ea6 0x23404281090ad2) (w 0x174c2b5824d0392 0x1baa363c00b0af2 0x1b1c3a9c6e30b62 0x21f42bc86ff087a)) (q (w 0x1dda361c6c3108a 0x1b1e2ea81090b62 0x1d8c14e80b710bd 0x21439488090276) (w 0x16c43bb824d01fe 0x203c3dc86c70e86 0x15ac36187cb0f9a 0x15e42ea85d30ba2))) (q (q (w 0x1b0e422800b10fa 0x82c10781a10325 0x1bfe2d887b88d8f 0x146c2ae82d70ea5) (w 0xdb42e185fd0d86 0x1b94378887d0b7e 0x324218436d8bae 0x16b42d787748bfb)) (q (w 0x1d5e43383bc8d87 0x60c27181b10511 0x21160a186ec9013 0x1c24241814d0e49) (w 0x12dc21e844d0f56 0x14fa0a6c1370972 0x1aac18884b90b06 0x138a392c64b0d0a)))) (q (q (q (w 0x934007484d8316 0x18d6366863490a3 0x158a42fc29d04ed 0x219e1f2842f0826) (w 0x10c243bc26d0afd 0x1a5a43ec35906c2 0x213c096469790d2 0x504052812e9103)) (q (w 0x2216131824e9107 0x4d2443c31b0269 0x102c432415582aa 0x22260c484e090cb) (w 0x1462445c5730acd 0x200c097488d8a4a 0xaf40b3488f861e 0x224e06281349123))) (q (q (w 0x194444ac68d0d15 0x19b244cc4b7112f 0x1a34337466d8d62 0x18fa358c6310cdf) (w 0x20e425b463f8bea 0x2276082800e9137 0x40c007489f8202 0x19fa451c0ff1143)) (q (w 0x168c3c1467f8dae 0x227c3ba48a58eea 0xd041da48a79146 0x224615f88909153) (w 0x10aa41fc453107d 0x17dc31748ab87d6 0x22b632781ff0c5f 0x3a457c3cd0655))))) (q (q (q (q (w 0x22ce08588b1821e 0x162231ec6d70c79 0x18f432548b5905a 0x190a45cc27b116f) (w 0x183c13d88bb8bf2 0x19e63628678917b 0x230621088bf8c16 0x1b0433bc6d70ced)) (q (w 0x231631f860a9187 0x231e29f85fb0d69 0x232630788bb04f9 0xa422fdc5fb0c65) (w 0x127c19548cb8312 0x1d7c21e876a919b 0x19dc34248cf8ec6 0x17e62fc860e91a3))) (q (q (w 0x1d8c3c5829d0f99 0x234e11281668c1f 0x18da46ac22102cd 0x17b630c823d0bda) (w 0x187231bc6570645 0x197c2f9c15f0be6 0x235212cc32304b2 0x11416b461d844a)) (q (w 0x7fc41e868491ab 0x236644b830e91af 0x3a46dc1c7001d 0x237e08688dd8212) (w 0x1472470c1c90411 0x22c00748e38392 0x239e1be800e91cb 0x146a474c5730ac9)))) (q (q (q (w 0x1b5c33448eb898e 0xeb4476c6850daf 0x23c6263856891df 0x1832479c69909ad) (w 0x17d447948f58cda 0x5fc27d84e28beb 0xed4021806c91e7 0x230409748f78776)) (q (w 0x1dec2d887bc91f3 0xdf423c46c38d86 0x23f60c484e291f7 0x1ce247fc189041d) (w 0x167c2d2874b0492 0xb7c39a49018e9e 0xb7c395490385c2 0x71c10749058ef2))) (q (q (w 0x242627484d6920f 0x272485c829025d 0x243603f8417024a 0x4ba132c2650139) (w 0xb5a487c1ff109e 0xa2a488c2f1047e 0x1aba489c0bd048e 0x147426649158bee)) (q (w 0x12143dc4917808e 0x1472242c7290f9e 0x14ca48cc1e503e2 0xca41eb491b8742) (w 0xa4007491d864e 0x24860f18230923f 0xb0a491c3450775 0x942161c2c502c6)))))) (q (q (q (q (q (w 0xe1a128c2d70116 0xeec1de82c5872e 0x249e1f1842c924b 0x24a60b081650581) (w 0x24ae3b081710f75 0x3a496c3430779 0xeea497c0d5019e 0x78c0b34931877e)) (q (w 0x6fc0d481669267 0x179a49ac20d041e 0x1c30989378d9a 0x139c2c3493982be) (w 0x24f622685889277 0xca49fc063001d 0xa743c7494186d2 0x18ac18749438fbe))) (q (q (w 0x179c003494583fa 0x33400745e78bd2 0xa41dd45e981a6 0x9ec42b858a928f) (w 0x8340f181d29293 0xa7438b41d3841e 0xf4c195494b8536 0x2536150858887a7)) (q (w 0x136249ec2a11279 0x19c09a494f82e2 0x19062fb864092a3 0x1144a9c0470a3d) (w 0x255e1bd83bc92ab 0x256602080430a3d 0x146a4adc4e90b15 0x21a4334495d8a4a)))) (q (q (q (w 0x193a434c53f0cd3 0xc442fbc6af0bee 0x257e14e873a8d5f 0x23324b0c065001d) (w 0x258e23c88cd8936 0xc344b2c8b704f1 0x20fc05f842c92cf 0x7940f5820a885b)) (q (w 0x25ae0d0820a92d3 0xfd2320c6410d35 0x2ec007469b881e 0x21fc0fe496d8182) (w 0x195c366867290ff 0x25be03586de8ce7 0x19924b8c56b0b11 0x86c37946658d9a))) (q (q (w 0x25d63f886f292e7 0x15924bbc6770d55 0xa843ca49798afe 0x25f61ad834a92f7) (w 0x3a4bfc433085e 0xcdc2184981811a 0x1b1434c498388aa 0x2616129828a8d33)) (q (w 0xcaa4c3c3410779 0x12541954989866e 0xb8e17187209317 0x2636013802b0865) (w 0x10bc4c7c4110655 0x8c24c8c39f10fa 0x2194218499382ca 0x113c22a832a90cb))))) (q (q (q (q (w 0xa84147875a932b 0xd0c21949978526 0x266e0b082c69333 0x8b24cec4430b11) (w 0x1aaa116c22f02c2 0x190413d422f8c7a 0x72c107464189ae 0xf461e888ae933f)) (q (w 0xef243fc87f0a79 0x231c31948af80d6 0x231e0d181908c67 0x268e14889a18516) (w 0xc8c00389370cad 0x1734138857e8caf 0x24de26185648b9b 0x1c3a4d2c2490521))) (q (q (w 0x236425a49a782e2 0x1ace34686b29353 0x10ba4d5c1a302cd 0x20fc2fe49ad87d6) (w 0x26be20a85628bfb 0x26c601f8023001d 0x10ba4d9c37b0769 0xc424dac43306b6)) (q (w 0x17b40af49b7916e 0x26e612a85550bdb 0x26ee09588bf083d 0x26f606880d9001d) (w 0x25d24dfc4130afd 0x12d24e0c2110416 0x4aa4e1c12b1072 0x9242b449c5814e)))) (q (q (q (w 0x272626e84ca938f 0x272e1b1835909c5 0xe1623c80470709 0x273613c88c5025d) (w 0x15f24e7c2ed0619 0xc322afc2670abe 0x234425c457d916a 0xcaa4e8c421116b)) (q (w 0xb5a230c46308c2 0x12e2231c26704e2 0x275609689d39072 0x13a422688490b15) (w 0x1f3c2e887cc9093 0x29c21f88c093af 0xd0421949d9938a 0x27761b6856693b7))) (q (q (w 0x23da4b5c96b041d 0xee24efc3bb0046 0x14624f0c047007e 0x27961ba89e38a56) (w 0x1592345c6b30d15 0x23b41d446b38492 0x22ec33d49e78972 0x27a646282789177)) (q (w 0x27ae20f88bf025d 0x14e24f6c9d30255 0x230409549ef878e 0x12e24f8c0b71183) (w 0x7a40e749f3878a 0x27de149857c93eb 0x27e60c082b7051d 0xc8a04dc09b01e1)))))))) (q (q (q (q (q (q (q (w 0xac40b3465f8cbe 0x14cc0f4851e93f7 0x19ee346867a93fb 0x73a4ffc1cd10a1) (w 0x3a500c24f001a 0x194c4e74a0386fe 0x19543224a058d1e 0x10ac014842e8c8b)) (q (w 0xee401283b4940f 0xd0c01083bc9413 0xf545044a0b9332 0x1fcc3348538941b) (w 0x5942994a0f878e 0x281c1a5842a9423 0xed4504834c8697 0x28561e3853c9427))) (q (q (w 0xa2414580270321 0x14e44bb841c942f 0x4aa50cc3c70662 0xae40b34a1b816e) (w 0x197434186ba943b 0x134a50fc3230ae2 0x6a414744d389d2 0x288e15882889443)) (q (w 0x1382512c0890515 0x9042b24a278306 0x19641914a298aea 0x138401583488cb3) (w 0x28b61a284e49457 0x1d5626f875509c9 0x284a517c0230775 0x284e19583d106ea)))) (q (q (q (w 0x28c61bb849508f1 0xdc2282c1a70a09 0x23442594a338072 0x19741914a358842) (w 0x28de1bb84788cbb 0x15fa51cc57f0acd 0x28ee2b1856904ce 0x16120efc1df0a45)) (q (w 0x11c41d54a3d908e 0xc8a520c4b7147f 0x23bc25c46738ce6 0x290e208847891df) (w 0x12d2522c0b704f1 0x1241c14a05940a 0xc32523c51b0a32 0x2052524c58b105a))) (q (q (w 0xcc43f94a4b8926 0x293e043800e949b 0xc42528c3410855 0x2041324a538536) (w 0x25d6184897484cb 0x267a2e6c4150b99 0x31c4fc499f80be 0x270618489c093f3)) (q (w 0x1a4cbc2a9132d 0x17c400345ef8bde 0x1e2f580068be3 0x57a2f5c61302bd) (w 0x185c0af46138c2a 0x185e30c815e8c2b 0xc8a0afc61b02bd 0x1b442d943238cb6))))) (q (q (q (q (w 0x16ce36985b28c33 0x17fa302c6d50c09 0x1a3430045ff8d8a 0x180e32a86028c03) (w 0x198230dc6cd0d21 0x1b3430f46558d9a 0x188e36686228c3f 0x184a003c6cf000d)) (q (w 0x1afc30a46138d9e 0x196635f86588c2b 0xc8a30bc6a90c2d 0x1a0c33143238d52) (w 0x17be34185ee8cb7 0x18a232ec6830cb9 0x192431d46298c92 0x17c632485f08c77))) (q (q (w 0x245a2afc40f0abd 0x5044ec4649808a 0x15d62ba81668cc3 0x2212331c02b001d) (w 0x7ac0b346838502 0x1a4616f830c8d1b 0x268a354c04503a1 0x14f235fc00b0112)) (q (w 0x26ba362c30f0bee 0x103c2b446cd881a 0x23d409646cf8aca 0xed402183868da3) (w 0xbac2f946d38776 0x1b56086800e85d7 0xfca442c18d001d 0x6c42844917811e)))) (q (q (q (w 0x27662f88694935f 0xc44416c82d0b15 0x24de119893694ab 0x295e12580cd0515) (w 0x10cc52cc347001d 0xd1c2194a5b8216 0x297e220865694bb 0x14ca530c6530619)) (q (w 0x27f428c4a6383d2 0x299e055841e94cb 0x13ca534c65d0d45 0x3a535c6130d42) (w 0x28240074a6d818e 0x11e2537c47713c2 0x2992538c3d906de 0x17dc29f4a6586f6))) (q (q (w 0x23c35f45f78622 0x29ce01284328d7f 0xcd253ac1491351 0x67c2794017802e) (w 0x29de062842e89e7 0x29e625384a90655 0xfda53dc14b0619 0x29f6218842b0112)) (q (w 0x29fe19e84f909bd 0x29fa540c2b702cd 0x5c1d44a7f898e 0x131c51d40178756) (w 0x2a1626385189507 0x96e2c5825b0ae1 0x2a1e2bb83e50ac5 0x10c212dc25b0b09)))))) (q (q (q (q (q (w 0x15e42b24a898196 0xe400985f09517 0x19d4009c3ad0752 0x1074210807907c2) (w 0x1614279858880f3 0x19d6044800e89e7 0x1242546c101001d 0x1462248c6590d02)) (q (w 0xea232cc52706ee 0x2972340c3ad1466 0xe540ef4a3381b2 0x77e27485390a7e) (w 0x12d2352c5f30d49 0x2a3e1868a5d912e 0x1382548c26702cd 0x29d2549c4e506ba))) (q (q (w 0xe645234a7585be 0x10c254ac4c7150a 0x226c0954a97868e 0x2a6e2aa82789533) (w 0x32454ec0bf001d 0x2a8604683f4953f 0x1072551c08b0515 0xf6420e4aa58662)) (q (w 0x14640e28532954f 0xcf453e4aa98a3e 0x9241444aab864e 0x3d403e809c955b) (w 0xbf40b3407d81e6 0x19d2558c2f9155f 0x12741954ab38042 0xe8c5314ab58942)))) (q (q (q (w 0x18da531c5190a3e 0x63a55bc6810cca 0x2ae627084df0056 0xa44147826304a5) (w 0x2af6069818d1577 0xcaa55fc5270a31 0x2a5a22dc45b08a2 0xe7c3fa4ac181b2)) (q (w 0x2a8423c47f58822 0xb86170830e9543 0x3a4f1c37713c5 0x18840bb4ac38226) (w 0x2b1e2f88666958b 0x3a564c2470521 0x91c0074acb807e 0x2b3e11f8166959b))) (q (q (w 0xfc42b44ad18306 0x2b5616c8a6095a7 0x2b5e1d1839b08f1 0x245e2b189170ac9) (w 0x17aa56cc249142d 0xca4550461b8c36 0x3a56dca6514c6 0xd0426f4add811e)) (q (w 0x2b86205881495bf 0x10c2571c3750655 0x2052431c34310c6 0x299a207c415081e) (w 0xdec56d4a67887e 0x147c02083b895b7 0x10445704ae586fe 0x2afe1ba8abe95c3))))) (q (q (q (q (w 0x29be40a808d14dd 0x12b2423c8470969 0x87c2f94ae7864e 0x2dc0974ae9843a) (w 0x2bb608a800e95d7 0xdfc1dc4aef8226 0xfbc068842e95e3 0x2bd61ba83b495e7)) (q (w 0x10ba1e7c3cf07a5 0xca423243d387de 0x11c1de4af7864a 0x2bee2b5856695f3) (w 0x12e257ec65d0d75 0x2c0629c8aff8d16 0x138a581c32d1261 0xfda582c18d068a))) (q (q (w 0x2245284b078816 0x276a584c3410862 0x1d52585c08d010a 0x12e2586c4df06ce) (w 0xe841954a3d947a 0x2c46345853e961f 0x14fa19dc33b0775 0xcdc2154b1389d2)) (q (w 0x273258bc3eb162b 0x191413d4b19814a 0x2c7617881669637 0x2c7e0b181650455) (w 0x1422590c0c30269 0x132591c367035a 0x131c3aa439d873a 0x16fc508857e964b)))) (q (q (q (w 0x284601386748b7f 0x724106818b0991 0x2ca61a18430964f 0x14362a8850d0989) (w 0x82a2a8c5ad0ecd 0x962595c51d0a8e 0x6640ee8393080a 0x10c208fc121023e)) (q (w 0x123c502412188b2 0xbb424789a883bb 0xe4e154876a84b3 0x10cc21a832d11dd) (w 0x22641704405885e 0x131c28f42e18902 0x10c420587569133 0x2cb64cc8343140b))) (q (q (w 0x2a3a597c5a50eb1 0x7f2547c44d0552 0x85c2f54b318c56 0x26242184b338426) (w 0x2cd628b820e9313 0x2cde109821702bd 0x158a59cc3ef13b5 0x131c59dc4130816)) (q (w 0x2cfe03183bc967b 0x262a5a0c02b041d 0x23423c498b8822 0x23e605388f89687) (w 0xeea5a2c17f09c1 0x90c16b4b4780d6 0x146c1cd83829693 0x13525a6c51f1697))))))) (q (q (q (q (q (q (w 0x23b41d547ff8ffe 0x119c193846891db 0x96e57e825a88cf 0x11a610d84e914a9) (w 0x1fee2c587fb09ad 0x27f654284c713f9 0x2c7252ac17f0411 0x22c16b4b1d85e6)) (q (w 0x8f42d28570969f 0x18e612a86390d76 0xf0c1d4838d0a71 0x1ff4355869d0cde) (w 0xea60428aca871b 0xdf41e1c03f0779 0x1a5e34b84d48d77 0x10c25a8c80b085d))) (q (q (w 0x25225a9c42b1422 0x137c27284e702d2 0x18ce31981fe96ab 0x10c245cc8b90621) (w 0x99c1274b57960e 0xeea5acc5690ac6 0x59a162c8af058a 0x1140e94b5b83d2)) (q (w 0x219643283ba96bb 0x22be1a18999115e 0x15a25afc3eb0ad1 0x99e1f5856304ce) (w 0x15a25b0c1d71271 0x2d8e1f58267049e 0x22ba5b2c189051d 0x22e2457c06b01aa)))) (q (q (q (w 0x18457c48b98536 0x13940d3818e95f3 0x28142194b6789be 0x27664ec84c4940b) (w 0xd0c4cc840b0861 0x147c4fa851896d3 0x2dae1a084e493eb 0x2d9a5b6c33d0655)) (q (w 0xdec28f4b6f8682 0x58c0d1898496e3 0x24e24c2cabb0322 0x14720b9c17302da) (w 0x188c2f54b738a42 0x2dde10d88b896eb 0x294a5bcc5fb03f5 0x21944ed4a538436))) (q (q (w 0x7ea432c341130e 0xd74218462b8c56 0x18f413b4b7b86ce 0x944be4b7d8c96) (w 0x13924bec433085e 0x10c25bfc023004a 0x2dec2814b81867a 0x2e0e21a84308a07)) (q (w 0x1392481c9030dc5 0x3406f4b858052 0xe4457e4b878012 0x34c52743918ae2) (w 0x1f1a57ec28f0512 0x2242b34b8982e2 0x2e3603389229717 0x147a5c7c56b0af9))))) (q (q (q (q (w 0x1b721cdc51b0736 0x2e4e3738b9180ba 0x2e563c485a30f2d 0x1ea45cbc5a30f35) (w 0x2c061e38b009733 0x2e6e3f385a30f7d 0x1f3c5cec5a30f71 0x2e265c48762973f)) (q (w 0x23b61e388ed0971 0x107a5d0c33111f1 0x5c445c4ba3816e 0xbb43944ba58436) (w 0x1eec2d187d8974f 0x2eae2d1876c9753 0x16943e74bad8ec2 0x123c25a4baf8eee))) (q (q (w 0x2ece052890a9763 0x1b925dac5290a35 0x2dc4e64bb7908a 0x1d3c2d187409773) (w 0x2ef61e383aa9777 0x19aa5dfc21b0f09 0xcc452685f58bea 0x1e1402e873a9783)) (q (w 0x2f1603281349787 0x26c41044bc78182 0x17c4b049b18416 0x2f265a789b092c3) (w 0x2f360b38bcb837e 0x2f3e23a840d07ed 0x2f460c380c70521 0x2f4e2b286cf10ed)))) (q (q (q (w 0x29dc5eac0e90269 0x2f5e423858894ef 0x4d44a8806b0321 0x98c13f82c097b3) (w 0x2a4c1a4427f8346 0x2f761af803297b7 0x1e1a5efc4c709c9 0x13825f0c78d0662)) (q (w 0x9a416b4be3898e 0x6a40d1820897cb 0x13525f4c16717cf 0x2d741074beb8ffa) (w 0x2fb617e825096bb 0x3b25f7c40d07e5 0x22c1484bf1805e 0x83c0e081d297e7))) (q (q (w 0x2fde296851a97eb 0x98c5f24bf98382 0x6a40d1820697cb 0x12042418734840f) (w 0x2ff646f877697f7 0x29da0a9c1530269 0xab40b34a778186 0x1b7a600c2b717ff)) (q (w 0x2f545a94c03837e 0x3c148802b0046 0x30c022810905aa 0x301e1558166980b) (w 0x158a5bdcb7b0a0d 0x25fa2cac42f0b2a 0x61c1484c0987de 0x301e1588c069817)))))) (q (q (q (q (q (w 0x2fec393848f0f89 0x303659d8a3a97f7 0x1d72499c1a91265 0xbe416b4c0f8662) (w 0x2d360e48b4c9823 0x1212609c1c90a3d 0x2342b3448597f6 0x305e23a8bee982b)) (q (w 0x30662178a0701b5 0x306e01080270419 0x89c60ec22302cd 0x7c40f68bca983f) (w 0x146c02485189797 0x308e1e384b69843 0x86c612c4e90a75 0x30a60238116984f))) (q (q (w 0x16740d883670a11 0x30ae24087408b3b 0x30b61b3835b1069 0x704617c5091571) (w 0x2c1f94c3182c2 0xe040074c338692 0x1ac635881fe986b 0xe0a61bc599051d)) (q (w 0x13e41954c398652 0xdec1dc4c3b8a4e 0x1ce42d2874e987b 0x1dac2218700987f) (w 0x10f4221870c9883 0x1c5c21f87cc9887 0x11343844c439886 0x113437e47ad8f5a)))) (q (q (q (w 0x2fce0668bf2988b 0x1eb662187ad0f69 0x1ed6383843f0f31 0x59a623c0410411) (w 0xd940194c4982f6 0x311e623820c9897 0x832626c3d51725 0x1fe2627c1ad034e)) (q (w 0x1b72628c325070e 0xf1c3ae4845908a 0x1743ae4c538ed2 0x49c01d804c98ab) (w 0x315e1e384b8809b 0x2f3a22ac4551315 0xf41ce498b811a 0xe7642286e4807b))) (q (q (w 0x302a31cc5550c71 0x2c55e484581b2 0x9660a48258957b 0x2a3a5e7c24d1829) (w 0x1ac1624a8f8296 0x25e63678978858b 0x45a539c02114e5 0x28aa605c0090016)) (q (w 0x135a515c835098e 0xcc43ec4c158662 0x12e43a14c598f52 0x28761578a1c98b7) (w 0x3176066824b0521 0x26c262fc20b0dbd 0x2a4c2844c61808a 0x13a43f64c6389c2))))) (q (q (q (q (w 0x3345514c658fb2 0x2a8e4b08134819b 0x29ba633c4830dd5 0x1240e74c69877e) (w 0x13d2635c51b0a32 0x61c00746a58d4a 0xe6c2994c6d95fa 0x2f6c2724c6f8a36)) (q (w 0x241bf886e97b7 0x211e423858a98e3 0x3a639c0850231 0xfc0374c75988e) (w 0x31de07f800e80df 0x24460b286a91221 0x2f4a63cc0cb0515 0x60c2644c7b8492))) (q (q (w 0x31f61248aad12f2 0x191a63fc2f3180d 0x11c08c46478c2e 0x31043af4c81969e) (w 0x320e27485869883 0x158a642c1c91791 0xfac5034c8787d6 0x322e48a853e9913)) (q (w 0xa3a646c24905ad 0x9c1454c8f8052 0xa2a648c249155a 0x324e0138181159e) (w 0xea264acae90cbd 0xd6c4c743a98042 0xa3a64bc42f0866 0x25a264cc0230042)))) (q (q (q (w 0x146a64dc2d7007e 0xa2a64ecc6f03da 0x6241444c9f81a2 0xa2c568828e9943) (w 0x328e0c18bda95a3 0xa3a652c4e909a9 0x89452a4ca781b2 0x32ae08989b09953)) (q (w 0x1e2656c3310e79 0x2ac4a440798662 0x2fa24a4c2a10886 0x2c240074be997ca) (w 0x32be0df8b4e9613 0x32c63cf81710eb9 0x1352659c80703fd 0x5c43774807900e))) (q (q (w 0x1dfa65bc6e1196b 0x32e637885af0b4e 0x1b8a27bca6909ed 0x169c3bd4a698b5e) (w 0x2943844cbb8b56 0x5c43204709816e 0x32f60a386d88c83 0x1c2438080a70ebd)) (q (w 0x1d7e052870e8e13 0x243a65fc1410dd9 0x5c43eb4cc182e2 0xd844554cc38ed6) (w 0x174420435986b2 0x1741d74cc59846 0x332605b827a998f 0x7fc0fd803716c1))))))))) (q (q (q (q (q (q (q (q (w 0x14742e2847896c3 0xfac665c0450702 0x333e022851c999b 0x1abe10d86af184d) (w 0x24da3ffc7ff0615 0x161c42f84d50ad6 0x24de415863f0d32 0x2fda613c2431515)) (q (w 0x164c3594bf7838a 0x7146464cd198f6 0xc4c15589fb19a7 0x33564018a1a93f7) (w 0xfac539898d0d4d 0x336610d830e99af 0x336e14d813f0619 0x151e28d85471939))) (q (q (w 0xa2c1488023110d 0x324c147488781a6 0x8e611c827c99bb 0x2e2e1258b8b0515) (w 0x1e7266fc3a50a65 0x1744874ce180ba 0x18ee31d86bc99c7 0x25ce4b987f10f21)) (q (w 0x70e17981c31919 0x294a672c2490acd 0x10ba673c29b12ca 0xcc41d64ce9810e) (w 0x266e0b2899a99d7 0x29ea676c4870cb9 0xb9c1754a7b8552 0xbae1268ad285cf)))) (q (q (q (w 0x197a677c0370379 0x147a243c48b090e 0x33bc0ff4cf18702 0x7342314cef83f6) (w 0x21e455689791422 0x31ec3598249138e 0x27ce22489f299e7 0x2a4a676c48b19d9)) (q (w 0xa3a67ac32b02d2 0x28b267bc18d018e 0x306c63a4a2d8316 0x1a9263acb650312) (w 0x540bc46a5833e 0xa2200ac1fb03fa 0x31d663a8b65010e 0x62463181ad0362))) (q (q (w 0x313c63148899112 0x71c64d4cf989c2 0x161c2de853a9937 0x33ee0278c3c8b7b) (w 0x5267eca930655 0x148a00ac5eb0c3e 0x72c1054523872a 0x28224acc95919ff)) (q (w 0x61c1064d01877e 0x340a682c0691a07 0xdf45084d039932 0x341e1bd8a089423) (w 0x2f22684cbb502cd 0x283218bc317063a 0xdd428e4a0d86f6 0x1472686c5271a17))))) (q (q (q (q (w 0x34462938d0f86ee 0x344e2b486cf07e5 0x179a68ac16910bd 0x15ac49d4d178166) (w 0x32561e48c949277 0x345a68cc3c71091 0x1442f74d17815a 0x6e40fd45ef80ae)) (q (w 0x131c2bb8cfc8373 0x346e384873e99fb 0xa2a68ec84f03f9 0x131c5ed4d1f97a6) (w 0x348e022851e9a43 0x1472692c1c10a39 0x31d20f1c1e303da 0x2f40074c758312))) (q (q (w 0x289e0d88a269a4f 0x131c694c2411515 0x34b60fb822c9a57 0x2b4a67ec52b19f9) (w 0xa741864ad38496 0x16842d187bc9a5f 0x34ce2cf87c09a63 0x1baa420c8410971)) (q (w 0x167c37a4d358b46 0x4bc42782009a6f 0x34e62d387e0909f 0x1b7a69dc0690419) (w 0x83436f4d3d8392 0x13c0b481f91a7f 0x2dc3704d418422 0x351624086ea9a87)))) (q (q (q (w 0x286a6a3c2090dbd 0xbba4f4c0b713d2 0x11bc4dd42ef8c8e 0x14be297851c88df) (w 0x34ca323c295166d 0xcc44a74d338b46 0x10ec1e289d09a93 0x714297432f865e)) (q (w 0x352e034820e8a5f 0x1bda6a6ca1b0dc1 0x354625a8d4f887a 0x354436d848f0df1) (w 0x354e69a86f89aa3 0x355637383c70de5 0x1faa6abc61d0dbd 0x34ce69987c50b52))) (q (q (w 0x1bc26acc4ff09c5 0x90c37a4d5b8b42 0x357e2d0876c9abb 0x1b626b0c8db0dbd) (w 0x1cda6b1c6e10536 0xe4c3804c5598aa 0x25ec38243939296 0x2ac37e497b9296)) (q (w 0x2ed26b2c41b0e12 0x1740974d67838a 0x342a6b5c0a71ad3 0x16b43ee4d0b8a56) (w 0x2b8c28c4d6d8b52 0x1d042d4874a9adf 0x2fae5f586848e97 0x1bc26b8c29d0ded)))))) (q (q (q (q (q (w 0x1bd26b9c6f30a4a 0x270a6bac6eb0b52 0x220410049c38906 0x1aa635482d68403) (w 0x35b43e085a70f79 0x1e6c2d687a08f7b 0x1bac2d686f09adb 0x35e614e86e09aef)) (q (w 0x86c50a4d7b8dee 0x28543458c22942b 0xf1c5888c228d17 0x35166a286f89623) (w 0x86c5884d7d896e 0x360620c82649aff 0x1d3a6c1c12d0db9 0xbb43f34c2b9856))) (q (q (w 0x225c3034d858e5e 0x28fa6c4cc231b0f 0x16b43ed4a3f8ce2 0x122432f4d8b8f7e) (w 0x111431b4d8d891a 0x364623d84b69b1f 0x1be26c9c5f11b19 0x168c3e14d958b46)) (q (w 0x1f3a6ccc7ed1b2f 0x169437c4d9b8b3e 0x32cc26b4d9d8dc6 0x5c43588cea89af) (w 0x1ee03d89b88d63 0x26e62d885a50f89 0x1ea2659c2df0db5 0xa4c1474d9f8b4a)))) (q (q (q (w 0xc4445b8cc89b43 0x16dc2be48b78286 0x18440954da38b76 0x215423784b49b4b) (w 0x369e1df8a9888df 0x36a6004800b0231 0x1ece3d585a90f65 0x36ae18686071b09)) (q (w 0x1be25bcc21b16f1 0x2c08d4d379a6e 0xb640fa411b8012 0x1f9c2d2877c83eb) (w 0x36be6cf87709b5b 0xa3a6d8c5a50dc5 0x26e44524db3834a 0x26e602e8d9e914b))) (q (q (w 0x28fa248c4070921 0xd1c2714a3f90e6 0x191e323830c9b6b 0x36de156824118f1) (w 0x1b6a6dccb930dbd 0x2e4c0fe4dbb8292 0x221644284c89b7b 0x36fe36b867700f1)) (q (w 0x1f6a60ac1711829 0x1f823edc7e70b42 0x34c669887c50b5a 0x370614e843d0b15) (w 0x370e3ae829d0f4d 0x59a6d9cdb301e5 0x14ac6b74dc5830a 0xf6c32b4d6f8656))))) (q (q (q (q (w 0x371e09e872087b7 0x1b726e4c4830e41 0x167c69c4dcb95d6 0x1f742d087ea9a73) (w 0x169c37847dd9a72 0x29a653486f08b4f 0x34e63b885af0f41 0x1de43be8c830f01)) (q (w 0x120c44d812c9b9b 0x1e042d787de9137 0x1d1c2d787389b9f 0x374e09e86da9ba3) (w 0x37563ef85ad0f85 0x360a6ebc5ad0f75 0x16943bd4dd98c22 0x376e37c877b8b42))) (q (q (w 0x37762d785a10f05 0x377e3ac85af0ecd 0x34c26e9cdd30db9 0x16843a74de1820e) (w 0x17439c47478e8e 0x32c3744de38ee2 0x16ac2d287ea9bcb 0x1e0c2cf877e8fd7)) (q (w 0x17e46c147eb8fd6 0x21fa6c1c1fd0c62 0x367243fc1b70a42 0x1bfc3bb4de7860a) (w 0x37a62d187ce8dff 0x1dca6f5c8d50231 0x1dfa6f6c7b70b4a 0x1c123bfc5a90b62)))) (q (q (q (w 0x1c0a6f7c1430282 0x1f026f8c70b0b62 0x1dd63bf87750b56 0x1dfe0a1814b0df9) (w 0x11be053843f08dd 0x1bea6f9c1410db1 0x1c6a6fac141027a 0x37d66fa86fd028e)) (q (w 0x37de6b583c713a5 0x1f4a6fcc5af0e05 0x11343d34dfb8662 0x355425c4dfd8e0e) (w 0x380622687809bff 0x1b6a633cc670db5 0x13a43c64cbd997a 0x38164e286d89c07))) (q (q (w 0x381e38c844d0fd9 0x1cca700ce010e05 0x37cc36e4e09891e 0x1f9c247872e9be7) (w 0x1c6421f87b69c17 0x382670487ec9c1b 0x12dc6fe83c7102d 0x1cba707c4b1096a)) (q (w 0x372397c713028e 0x285c144828b031a 0x1a3c30889c49c23 0x1f9a70ac4b91c27) (w 0x5043d48df70bc2 0x377453787e09c2f 0x1f860a08e15077e 0x1f8423d8e130969))))))) (q (q (q (q (q (q (w 0x36c43a781411c2e 0x355442047e19a8a 0x18447024a6f9726 0x37dc3f14d458d1e) (w 0x377621f81410f4a 0x381612481131c21 0x38c6a287e10969 0x1f862eb843f0282)) (q (w 0x334a679c4c719e5 0xaac0b38d4585e6 0x38460fb8cf315b2 0x38443d08df70fb5) (w 0x10fc0a08e170b42 0x27ec7024df78bc2 0x381601089a493f7 0x3c1df818d1246))) (q (q (w 0x59c0e1811313da 0x27ec48889790992 0x29c21f81411bee 0x106c3f085dd0492) (w 0x34c24fdc1f701c6 0x1f842ee89fb1c22 0x37762cf8ddc93f7 0x37725d0c05d1741)) (q (w 0x377621f8e170bc2 0x4544f68d01001d 0x37743ee837b0226 0x1f84053843f0282) (w 0x175c4fd8d3313f6 0x1de42d787d093f7 0x324404280dc9a03 0xac420d80e310f2)))) (q (q (q (w 0x255a43cc7e113f6 0x21c06e83451932 0x132c0c18ad10512 0x17843ee816115b6) (w 0x34cc158841b01c6 0x1f844fd88791bba 0xa145af40dd8bae 0x131c6318a8310ce)) (q (w 0xac4bf47e187d6 0x383a43cc28f0866 0x11e423d812b1072 0x22ac21a8a6e93f7) (w 0xa242b4809f09ba 0x27ea56dc3eb0516 0x28cc0078ddd808e 0x30326fbc24b07d6))) (q (q (w 0xa3c4d6843309ba 0xfac56d8df7013e 0x104c1a54adb8bba 0x1b9a6fbc877064e) (w 0xa045c98d55080a 0x10161f58df70ace 0x21dc19484150709 0x3646ee8a4e9bef)) (q (w 0x285c43c8ddd813e 0x1ba42ee83eb15b6 0x50407181f70bc2 0x1f842024e1181ba) (w 0x290c2354405856a 0x10bc007833d008e 0x92c1408a330866 0x37dc2b185670992))))) (q (q (q (q (w 0x17846f683eb080a 0x38c2588e11056a 0x1ba215ac0dd0282 0x114637440581ba) (w 0x131c511828f149e 0xac40b081831466 0x30d44fd4a2387d6 0x21e404f80d901a2)) (q (w 0xfac15885dd1446 0x21e46ee85689447 0x288c2ee8adb0992 0xac42f0840507d6) (w 0xad60a080e3056a 0x293c04f8da713c1 0x10160c88a17051e 0x2782511c40f10ed))) (q (q (w 0x92c140800f1322 0x11ec2028a230ace 0x205450585dd0fc2 0x10161f585e106f6) (w 0xd0406886bb001d 0x2d7a35dca3313b6 0x1b3464488fb149e 0x132451d8b3b10ce)) (q (w 0x10142ee86bb0fc3 0x103c2bf440587d6 0x246e48d851c90cf 0x2e2c007804513c2) (w 0xfac1bd8a0b10ce 0xac42ee86bb0fc2 0xfac202816302c2 0x7dc15a85e10dd2)))) (q (q (q (w 0xad645280dd0282 0x10ca202c5b10f35 0x1f8614786bb89ba 0x1584519cb0d0861) (w 0x2cb2521c9db0682 0x2e2e4d18adb8046 0xef448e84291471 0x11aa51cc37f15e2)) (q (w 0x28e46aa4c358652 0x45401f84851532 0x285c46a816305ea 0x177464f8cf3001e) (w 0x3244145809f0dd2 0x12c42f08d45180e 0x20dc2194a398492 0x26f44d284dd031a))) (q (q (w 0x25e426481670386 0x28e448886e90bba 0x177463e48378492 0x28e448888370562) (w 0x3740a081f7056a 0x20de2cf86f8856b 0x1e04488c5a50fd9 0x1f9c2cf87e29473)) (q (w 0x23b602e88ec98fb 0x1e963d2859f0f51 0x22a2519c3411465 0x1d445288aab1422) (w 0xd0456f8b0d0eaa 0xad43f5475598c6 0x2aec01589849423 0xf1c42049858d7e)))))) (q (q (q (q (q (w 0x27c537484180ba 0x1f82555c5e10282 0x11c28f89c916ae 0x63400781cd022a) (w 0x1f861458247051e 0x355425c8dd90d1d 0x21cc34749c99726 0x5042f089c89577)) (q (w 0x2b7e01f89869393 0x1d5426689bd06fe 0x3fc1fb47558dd2 0xed44d985171902) (w 0x102c3f088310626 0x28cc4ed8431099a 0x27243aa86e90682 0x37407184b10bba))) (q (q (w 0x1d562f08a11056a 0x1f860e28953001d 0xc943ee84771551 0x10c4205846b07ee) (w 0x21e412381910056 0x38c2588a17051e 0x2aa24a9c1f70996 0x23b41b787dd0a5e)) (q (w 0xaac3d2816718fa 0x2aac37485dd12a6 0x132c50880dd0282 0x14be2f08755056a) (w 0x254e06c87e10fb9 0x254c1478adb0321 0x132c50b8247159e 0x254e06889529393)))) (q (q (q (w 0xfda519cb8b0521 0x2da44cc851f06f6 0x91c3ee87e1038a 0xaac0b389531466) (w 0x132c29786e91392 0xad406e81f70eaa 0x246c454452f9422 0x2dac266837f039a)) (q (w 0x364068800f14de 0x5840c18ad1013e 0x45469947558562 0xa2c66e8247001e) (w 0x1f7440e8c6e8fc3 0x132c0b080d901a2 0x178437487550fc2 0x50429781610562))) (q (q (w 0x37650882b501ba 0x10c2297c59f0f6d 0x167c3f447558682 0xad407185dd1c0e) (w 0x147a06ec0dd089a 0x10143b842b5839a 0x10cc1ad846a880b 0x175c06e47e1885e)) (q (w 0x1fa61a0875681bb 0x1cc63e089c30e61 0x31ea06ec0dd0db9 0x1b623e0ccd30992) (w 0xdec5c940dd81ba 0x254e01581909237 0x33aa4e1c5d71b39 0x6b427049c9878e))))) (q (q (q (q (w 0x22040fe4a118306 0x3c08a8d529103 0xace15989131922 0x28ce17a8157063d) (w 0x270c06e82b31a6d 0x10fc3d840dd8bae 0x63457e42b38e26 0x646254a6f801e)) (q (w 0x7ce0f98cde9553 0x35924b9c1f712e5 0x131c2b14aab84ea 0x7760a481dc95b7) (w 0x34ca44dc13d1135 0x2bf606e8d9d0222 0x2bf452b8c910da9 0x3a5abcd9d01ba))) (q (q (w 0x301c0e18109110e 0x3745ab8afd0492 0x16ac37a40dd9b3a 0x175c06e41c38dc6) (w 0xcb44d940dd8dda 0x2bf66568744910f 0x2d5e3bc83310ee1 0x255a5c5cd5b0df1)) (q (w 0x16a43754c07865a 0x32062d586e29897 0x327e38a85ab0e05 0x1f7a656cdf90e21) (w 0x34c4a84cdf8b42 0x34de2d487b899e7 0x1dda06ec5e301b9 0x31ba6a2c7c90b5e)))) (q (q (q (w 0x89436f4d6583e2 0x23860bd88e09b4f 0x1dda6eec18918c5 0x1c3a3b9c773087a) (w 0x1b7a6f6c7af0886 0x31d436f4ddd9bba 0x37e66e986ec9bef 0x381e3e7843d0f6d)) (q (w 0x184444a812f18b5 0x1f9a62dc6cb0d92 0x167c3f64e118b3e 0x385609c87289c27) (w 0xd2a70bcc93001d 0xfac23c4e1987ca 0x38765c0832a9c37 0x1df270fc5af0f91))) (q (q (w 0x1f2a3f1c7e30b56 0x1ec63f287b1087a 0x388619883c713a1 0x1f22711c7770ee2) (w 0x388c2d787a11c42 0x388e3b987809c43 0x1b7a12dc82b04b5 0x235440540dd81ba)) (q (w 0x340c46d83169c4b 0x2f3218ec31d0636 0xc4c15883190556 0xa2410182d68557) (w 0x8961108225159e 0xc741238e250515 0x896112831f1a06 0x311c1448a4f051d)))))))) (q (q (q (q (q (q (q (w 0xc5458e8d0302f6 0x37606e82ab044a 0x8961f5838113f5 0x1c62155c0dd1385) (w 0x1f82158c70b0b46 0x92c06885670826 0x11a2189c3ef15e6 0x1dfc39d43158552)) (q (w 0xc7646f83199bde 0x1dfe12489a11349 0x236e25882ab0bc9 0x219c14681630321) (w 0x231c5f948679446 0x3444d140cd819a 0x167c38a49fb848e 0x4dc0618aa28e2b))) (q (q (w 0x244c4638ac89547 0x42455140bd817a 0x16e42db89a89227 0x2f361bd8b42963b) (w 0x311e3cb85a50edd 0x1b924d0c9a11591 0x4f436e4d038556 0x3896489831c827b)) (q (w 0x59c0bd82071559 0x323417c82fd007e 0xaa436c4207838e 0x340c36f86ef08d2) (w 0x1c94400812e9c4f 0x38a610d83c700ba 0x1f52715c5210b9d 0x389a716c7bb0b52)))) (q (q (q (w 0x3ec37d4825904a 0x20940a4814b0632 0x3a412cd030556 0x2b943cd40bd817a) (w 0x27b41df87bd0b52 0x132c3a58e290e62 0x12e41e3873c8b53 0x194440088950256)) (q (w 0x13241878c710c96 0x9246468d1305b2 0x86c04f80cb0b52 0x147c3de45a9801a) (w 0x1142658047022a 0xfc02285a90efe 0x1b7c0868103022a 0x209405e88251a06))) (q (q (w 0xadc0ad8db2817b 0x6446d086ae8b53 0x157c2e785a90a42 0x268c21782d11316) (w 0x37943bf8e2d0f66 0xaac0868103022a 0x1eca2d4c6df0962 0x1dfc00789fb0226)) (q (w 0x10d421e85a91a4e 0x209468188db017a 0x434081871a817b 0x237463b871a8b53) (w 0x2f40a481430b52 0xc3a05ec6f31a06 0xaa46c3462b8c56 0x1d2e57f853e8e63))))) (q (q (q (q (w 0x10bc21883eb1309 0x128c48289a88f67 0x23b43cf482588f6 0x3c52b81c291bb) (w 0x26161bd89f491db 0x1ba24c5c4cb1972 0x51c3824a57885e 0x3e409a87210186)) (q (w 0x1cea0a3c03f026e 0x30f43784aff9b8e 0xf1c37186e70b5e 0x86c274874b077e) (w 0x2f4372803f0ea6 0x1e7a693c2ab0dbe 0x2004638812d00ba 0x11e43ea864b07d6))) (q (q (w 0x241441285ab061e 0x349c3bc8d010e8a 0x41408780470436 0x2f4372803f0ea6) (w 0x349e15588db0dbe 0x8941f58b1712c5 0x32c37e8c9f195a 0x113437487b3013e)) (q (w 0x43c6938435087a 0x236c05e80470ea6 0x10d421e8a56844b 0x15ac443881a8f67) (w 0x15a42b384c30992 0x96c326481b9316 0xb7c53a830f0912 0x206c3b887230b56)))) (q (q (q (w 0x13a408b808b011a 0xf241e588ed151a 0x1d2c14983bf078e 0x86c2da84e908d2) (w 0x1d141b788dc822f 0x2340858b43102a 0x45c0078d01104a 0x1eca08bc6df0436)) (q (w 0x1d4c08b880b1302 0x236c05e86e5044a 0x30c37d41178556 0x41438d422581f2) (w 0xfc112813484b7 0x206c12d885c9037 0x336066800e84b7 0x217400781010e35))) (q (q (w 0x50c0a5825b019a 0x1b9408b81370292 0x2f637980bd0556 0x87426a850d1849) (w 0x17ac310869502ea 0x1c2f882a7054a 0x20ac429858b0bce 0x1a2434387fd122a)) (q (w 0x33c2003c4e90d0a 0x27843cf40cd8396 0x159a08bc3bf078e 0x132c28f417587ca) (w 0x11c08a82070f7a 0x28643c24207808a 0x1e1c43783d9087a 0x14742908ccd1996)))))) (q (q (q (q (q (w 0x16ac3c4878f0f26 0x81c3b785b10b5e 0x13a4022803f008e 0x2bc0038dfe8a1b) (w 0x9d46e88e21016a 0x14ea003c1f70962 0x147c29084c30d2e 0x8440b480070a3a)) (q (w 0x1ba44d8820f10de 0x1ff4392400789d2 0x278419683bf1212 0x1a5e01f8047077a) (w 0xfac5af828512fd 0x132a40dc4c91972 0x1a5c40d851f199a 0x26c4107821102d2))) (q (q (w 0x11401f8047001a 0x2f4103850d0ea6 0x1a34bc2ab11b6 0x43c34b86e9087a) (w 0x34155850d0ea6 0x11401f8047006a 0x1e46d80bd040e 0x148448282110d89)) (q (w 0x45c28e81051362 0x1c3c68d0110b6 0x340238045040e 0x1e05e88db0556) (w 0x45e3b785b10f11 0xa1a103cdc90f11 0xbf40b3817b17ce 0x1ef40e48b4f05f2)))) (q (q (q (w 0x7242e18b4e8a1b 0x14344e38ce50992 0x234042808b0226 0xa4c261881e8a1b) (w 0xa2c2b4856b02d2 0x70c34bc5670522 0x15ac4fb47bd89d2 0x1f5448285670516)) (q (w 0x1de442d85ab0202 0x14343d987bd0f1a 0x3c0458085011a 0x2f446d82ab000e) (w 0x5240a1871a800f 0x244c081850d95fe 0x52c37d431d863a 0x2a8c0a380f90292))) (q (q (w 0x250407547bd801a 0x31dc28647d581de 0x216c27486969037 0x23408586978eea) (w 0x1ef4007808b010a 0x50c08b47759c4a 0xc74082825b0f7b 0x1a5a12dc11d026e)) (q (w 0x22c042808d0202 0x38c12d881b001e 0x1c3ba83190a1a 0x1bdc37980bd0556) (w 0x2f612389a0800f 0x38e0e5854712b1 0x96e113817b0411 0x1e1218ec08f1449))))) (q (q (q (q (w 0x169c37a469797c2 0x207e1e783b48eeb 0x209662c85a516ad 0x214e3cb848f0e41) (w 0x132c4aa8ac31a65 0x21ba443c7eb0fba 0x221a437c047007e 0x25e2443c0070ba6)) (q (w 0x3c02284630ba6 0x9244e386b3011a 0x1b0c2648887000e 0x2086045882088c7) (w 0x11e2231caed08c5 0x107425a83d908f6 0x182c40086790d0a 0x174c6ed48db825a))) (q (q (w 0x1324410800708c6 0x2f9456c4463910e 0x235448c830702c6 0x3c02380450206) (w 0x229246ec2490ba6 0x11c022851d0a4a 0x1c15588dd001e 0x2292476c88708c6)) (q (w 0x174c4768085017a 0x11459548ed800e 0xe0a489c047007e 0x82c2a6851d0762) (w 0x141c11185290382 0x5ec193832902ce 0xa442b3826d10ee 0x22c042808d0516)))) (q (q (q (w 0x23b42e98913001e 0xec64438463000e 0x23b661f89b91bc5 0x10f44128c3f11b6) (w 0x30f246dc6e918e2 0xc9c208834b0a8a 0x236c1f58479095e 0x41428e85250a4e)) (q (w 0x11c01f8045021e 0xaac46e86df001e 0x221c23180070962 0xe3c33944af8762) (w 0x12e41a983fb07c2 0x1a142c2841d096a 0x182c400882b0cf2 0x209461f88ed025a))) (q (q (w 0x15ac36f846d10ce 0x174c433897f0dd2 0x44c08585670f66 0x1cc0458085011a) (w 0x118c2a78007095e 0x1532039c3b1110e 0x88c294884b077e 0x5ec19381670a0e)) (q (w 0x15ac149826d10ee 0x159c14582910f66 0x3c0458085011a 0x118c03985d31226) (w 0x1b62039c007110e 0x52c11243b18296 0xfc0a381350292 0x40c40d4147826e))))))) (q (q (q (q (q (q (w 0x1ef442e42258a1a 0x118e6dd86e487c3 0xe740a3800f01ee 0x1ce03984b10556) (w 0xf7c1ed41478dee 0x53e0a7813487b7 0x32421efc269050d 0xac21844af98f6)) (q (w 0xa3456882528963 0x14242ce816302c2 0x2da41fb899884a7 0x15dc0ba428d8016) (w 0x161602183ba82eb 0x1aac36085bd0615 0x16f634f87fd0ca6 0x19ce12583ef0ad1))) (q (q (w 0x22b23d9c37908f1 0x2bc23dec6070436 0x1ecc1c2481b80c2 0x20961b989948f67) (w 0x346a42ec345001d 0x51436d48679556 0xf4e06783d2910f 0x22aa456c0c112a1)) (q (w 0x71c36348db96da 0x23b61c383bc91bb 0x14624a0c34512ad 0x221c36c49818742) (w 0x262e4bd875a910f 0x2f0c3c68cc10eb5 0x8421849a18e76 0x4ec36d49b9804a)))) (q (q (q (w 0x1c3465f874293ef 0x4ec3934a199be6 0x4e439d4a258e82 0x1bea52bc7210e0a) (w 0x88c36f4a75827e 0x2a8e1508b54951b 0x2aae66d80a51009 0x12ae19283270955)) (q (w 0x383a1d8c3b10dd9 0x1e7439e87070282 0x21e043868295a3 0x1a0e0a080a51989) (w 0x17f253ac13b14e9 0x4ec3a1433f867e 0x4ee286878b0e52 0x3b22fec8bd0255))) (q (q (w 0x12b2578c095017e 0x2a5426383a3150e 0x2b9e1928ae695ff 0x2cae39e83c70e91) (w 0xc2a5abc3b10dc9 0x16b43dc430b8436 0x9c5b34b6d8f92 0x131c19e8a930862)) (q (w 0x30fe269874497c3 0xc4262cc8fd0dbd 0x51438d4c7b8726 0x51652b8a750dfa) (w 0x1dfa52bc8870dc9 0x2202258c9a50962 0xa6c3b44a75836e 0x33a460c4c9f8e26))))) (q (q (q (q (w 0x32fe60d8a969973 0x2692660c0c9152d 0x31da665c18d01b2 0x213263bcc8d008a) (w 0x5fc6ac4ccd868e 0xd1c0c584e499b7 0x294e52e8a5299d3 0x25cc1ce8b931b05)) (q (w 0x33c60528d6894bb 0x1b84680c0a50db1 0x349e15f8a329a37 0xc3410882d91791) (w 0x281c2b08b4c9a67 0x724451810305ae 0xe8c1cc88e29ab3 0x24de14e89368747))) (q (q (w 0xd2e20684110695 0x3392208c4c3100d 0x1da2206c40d082a 0x3622403c7d302e2) (w 0x2f826c1c14b0536 0x22f46b44be1985a 0x361e2d6878e917b 0x17fc3264da18f12)) (q (w 0x1dc22286568bff 0x13bc25a805b00aa 0x22540ff885f04f6 0x194441e863d126e) (w 0x5c4188864b0c9a 0x15443b04077853a 0x354c2ea8afe89df 0x195e2ea8d528aa3)))) (q (q (q (w 0x32c430389370c99 0x36ce3cf84e90eba 0x1e8a6e3c0a51179 0x36ce3d38dc31b66) (w 0x1f4c3e5897300ed 0x36cc1c4847b0fca 0x19340b8893680ef 0x362430387c7101e)) (q (w 0x1dc37b8389853a 0x35fa03bcdb308f6 0x1d8c3b2876909d2 0x36cc03b876b1aff) (w 0x34ce699831080ef 0x2c426ddcdbb0dd9 0x11ec03b4b1189d2 0xe8c36f85d31b76))) (q (q (w 0x195c573834b095a 0x1d4c6bb8d530aa2 0x36246c540778dca 0x2124388434b853a) (w 0x212438545518fa2 0xf1c2a885ad0f76 0x25ec6ea8b6d1b16 0xfbc19f88a08aa3)) (q (w 0x27c0528c970e26 0x1f4c3a48171117a 0xe2623d829d0712 0x86c611805d11ad) (w 0x1f943e68cc30e9a 0x22841c48d7e9143 0x32fc490820e8713 0x33341b385011372)))))) (q (q (q (q (q (w 0x35b2280c8a30316 0x1b7c5b68dd50696 0x129423d8a790a02 0x354c2e985c5152a) (w 0xd2e03b87530dc2 0x35b42a8833f1145 0x12941a585d314f2 0x1d4c03b8d530952)) (q (w 0x3ec1c4450189de 0x29e447186df1b66 0xd2c28081030706 0x12943a984a908f6) (w 0x354c2e285d300ee 0xe2607d839c8697 0x1dc25287530696 0x35645f0434b9aa6))) (q (q (w 0x14063c48d87185a 0x40c2e2838311c5 0x130c5f545518952 0x291c61184e91143) (w 0x5c42e985c50f22 0x1e346c385510dbe 0xbfc254847b0a02 0x1e543c287890ea6)) (q (w 0x29e4252878b0eb6 0xe246a980770696 0x354c03b84a50ea6 0xd2e0b88dc680ef) (w 0x1da1c4c2a11179 0x354c2e88d530bae 0x1c1c3988ad080ef 0x12a63c287a70f46)))) (q (q (q (w 0x3a280c0451919 0x339426483ef1996 0x17242e088d50d66 0x1dc6a987530492) (w 0x1cc64018cd88b93 0xa2c0118bd508d5 0x35c4d2877f0962 0xb6444748d78492)) (q (w 0x140410d805d1243 0x3c3c587cb0e86 0x12c404f80d9000e 0x1b7c189846b0952) (w 0xbf4669431391ae 0x36dc5408c788953 0xe8c46b813b0626 0x195c5738aff095a))) (q (q (w 0x12a4206824908f6 0x1d4c2e48d530ba6 0x297436f431380ee 0x154464680fb036e) (w 0x174c18984a505fe 0x354c03b85c90ea6 0x354c2e88d530bae 0xc4e4fb86dc80ef)) (q (w 0xa140078021041d 0x219c39b440d848e 0x8a436f44a58e12 0x12c60158c8e895b) (w 0x108a2a8c575122d 0xcc42114575917e 0x1d745dc873c8b93 0x2c6c33e47098f32))))) (q (q (q (q (w 0x235e011819290cf 0x1a3a4bdc3731151 0x112c32f49f795aa 0x112e1c58447888e) (w 0x37da52ec8970971 0x336418682930422 0x200c0964a81861e 0x12dc1ca853c952b)) (q (w 0xe561e486850d56 0x12da568c0d91651 0x2ef256ac3c108fe 0x34740974ae791ea) (w 0x2c6e0cb81fa95ff 0x17fe30385ff01c9 0x1afe00586bf12fd 0x4aa00acb1b0029))) (q (q (w 0x139c6e040a18142 0x2aa655480ec9637 0x10ca594c00d18c1 0x11ae2358347153e) (w 0x101c13083c9143d 0x12e425a84f1163a 0x20ac44a858b0b12 0x181c2ff864d0ca2)) (q (w 0x23ba130c21b0552 0xb6471543c9878e 0x194c48a830f142a 0x86c25c868f0d12) (w 0x18ec11e48ef878e 0xbb466c463b8ae2 0x182c31f8cc8963b 0xd841ad89b297ab)))) (q (q (q (w 0x59c5678c1097c3 0x30460c386a697d7 0x24fa630c3d919c9 0x1cc3ca493f9a96) (w 0x19a633483aa991f 0x107c630c56b18c1 0x32fe15c828a992f 0xa2a272c18909c9)) (q (w 0x15d40984d1d855a 0x9e445d84209ab3 0x35fe11386de9177 0xe0a636cc6d0dbd) (w 0x26c436f4d878732 0x36ee10786de9b67 0x26ea1c9c3931315 0x1a9c36f498b87b2))) (q (q (w 0x379604e80ec9b93 0x1b7a6ffc96103a5 0x1b441d54e21983e 0x108c53883ae8757) (w 0x182c30686790cda 0x1c321d7caeb016e 0x1b463c587631556 0x2aae65e83b10f15)) (q (w 0x1e12712c21b0bed 0x29c20f4e279b86 0x4fc4e240a78886 0x38ae24084b49c53) (w 0x162c18885370971 0x2004415864b0d0a 0x191c44745378c16 0x191e09788010c96)))))))))) (q (q (q (q (q (q (w 0x379619383611bc9 0x6fc17982211791 0x181c02e8b3085e7 0x235c1044b318436) (w 0x72469948d78416 0x38be0c58d4a9c5b 0x83a4c9c1631325 0x7244ae493f927e)) (q (w 0x29ae0ce8a6a92bb 0x2f3c1218c170acd 0x305e6a586de979f 0x38c621b843b0cbd) (w 0x256e3b5895b0ec9 0xf7434080130ccd 0x19dc6df841d0642 0x1a142d885af0dae))) (q (q (w 0x24e2009c3310972 0x66c00881db04ba 0x39c18880a101ca 0x30a423c4011825e) (w 0x46008830c8337 0x10320edc8050619 0x976142820f007e 0x1dba190ca250f11)) (q (w 0x1e2a1eec781053a 0x86c0fd440d9bde 0x24e61138a548ccf 0x147a512c36107ad) (w 0x3872614c37f0396 0x2a541874dbf87c6 0x2a5602e8881059a 0xdec6914def8436)))) (q (q (q (w 0x4b416687309c3b 0x258a719c21b1102 0x38de41f8e3586ee 0x29ea334c6690a79) (w 0xdec3fc4a5d94ba 0x17455d8c2294f7 0x2ece14d8bb29c73 0x72410581a10d4d)) (q (w 0xa744db885e9c77 0xa6c09f8b18936f 0x3bc1b4898e9c7b 0x29d416b436981d6) (w 0xb64398812c931f 0x1ee2398c21b131e 0x86c69f498f896e 0x15d45754a758422))) (q (q (w 0x35543764e3f816e 0x96c60e82089c83 0x25cc6de4c1d847e 0x1f1c0a0870e9b7b) (w 0x4fc2064e438e8a 0x103618c870d0e86 0x1ebc3e3846f0e1d 0x1c62722c7bb0e8a)) (q (w 0x21043d247158e2a 0x31f44ab8715087e 0x1ba418c89010fba 0x9242ee85d90ba2) (w 0x31c1408c99013e 0x2b34069802901b2 0x17443ee43198dda 0x92418c86df0d4e))))) (q (q (q (q (w 0x2b341408c99050a 0xa062ed82491aea 0x1f2a18cc1151ae9 0x361418742b38566) (w 0x2efc3d147a58f22 0x240661587428fbb 0x23d66b488f5198d 0x1e2a5dfc05d0e89)) (q (w 0x92418c4ba7974e 0x40c24242818502 0x167c3cb4319822a 0x31f60e4851a9857) (w 0x1f263e485a10f9d 0x1a921e4c3310791 0x32fc2a84cc786a6 0x1b3c044831d10ee))) (q (q (w 0x92435989c71a26 0x391e0558420997f 0x21409a4e49887e 0xcec5094e4b80d6) (w 0x24437433b87a2 0x11447f886e9427 0x23fe0c486de90df 0xe5e1de83970775)) (q (w 0x6460c88953145d 0xa3a26dc4db0a09 0x16843d042818502 0x1f023d0c7a90a0b) (w 0x59c0c6872305f6 0xa4c156829103ba 0x28be4fc8c91018e 0xaac3c2824915de)))) (q (q (q (w 0x1e6421e85d30f52 0x17643d385df0f3a 0x1e141248a2e9c9b 0x31da517c7a90556) (w 0x7740b3872305f6 0xaac3c28293056e 0x141626385049c9f 0x39463d4824912f2)) (q (w 0x39440b28505197d 0x1ea47268a2f00e6 0x1e743cc843d0ba6 0x14162ec87a70bbe) (w 0x1e6a517c32d154d 0x41c5cb4cbf820e 0x1c1c15481dd0e46 0x1e743cc843d0a0a))) (q (q (w 0x1ea415587850bbe 0x14162ec87a70ba6 0xa444c683eb172d 0x174c3d4824901b2) (w 0x120465f4b978a0a 0x1c8c63b82d9151e 0x1e1422682a903ba 0x13745c14c778556)) (q (w 0x32c4bc82911c9e 0x31dc3838db718f2 0x1e9c2828b9700e6 0x177c124879d0f52) (w 0x207a282c5d90ba6 0x29441f283cf0b0a 0x326c4d145858682 0x31e406582b702ce)))))) (q (q (q (q (w 0x161403987171b6e 0x32e1248af3001e 0x21ac66884c719bd 0x365a2c2c7ed001e) (w 0x1614435c7ed022a 0x1ba43d6843d028e 0x17642e984350196 0x269404f8a348197)) (q (w 0x1b3c374832d09ba 0xefc1e78987077a 0x278418c8047007e 0x161251ac5d30492) (w 0x15ac13682c717ae 0x143467281830526 0x234148828b17f6 0x21408988a30212))) (q (q (w 0x28d4286c00f0492 0x51c06585d90ba6 0x2972065c6ed0bb2 0x14044f082d9077e) (w 0x1134286844d0296 0x168c08987c28a1b 0x176428686f68b0b 0x1bb406586e50ba6)) (q (w 0x14360468ce48197 0x21ac3f68585001d 0x174c37680cb00e6 0x152449140cb8bb2) (w 0xd144d284e30042 0x22b41ce4585831a 0x1b9409b814b0db2 0xac01489a490d7)))) (q (q (w 0x12e44fb8c8c946b 0xef41df851713ef 0x36401087ad0776 0x28d46488293018e) (w 0x145c21e89f694bb 0x2cb41de83bf0dd2 0x6040c380230322 0x21ac3728a5d0522)) (w 0x324414982490dee 0x176425785850992 0x1bb40658a350ba6 0x32e15585df0a0a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,9150666050926625734753),(8,435608955238943130092068502454892681674762),(9,18943588268311194510422012578471608343),(10,6125540257300004097690147737665578),(11,827042477460455760500823244872),(30,13624508557),(38,66498447197157976790245524),(55,113260302033030),(57,9150620989088540336225),(59,1094496220117393614),(60,56831271426894235342291427456484769871),(61,4316911943906366947368),(62,534854176828936409132123234440),(67,102266997989527),(77,65289853400927223210492040),(80,1288047087694585875),(83,12618117929806504124441),(94,69520134534379144305860742),(101,1094507213153034318),(102,1058470171944280203),(110,12953542839),(113,1135036313881665675),(139,119859653853248),(141,119859250970759),(143,47189460052425859839010432891090108445),(144,1013428126947156118),(157,1008911880251736097),(158,86867928424477),(162,864778000343957537),(163,1117019163707097185),(166,871575682010008341325995057232),(167,1013397337870090382),(169,1013397337601654926),(170,1013416029701980302),(175,222104838832168),(185,31131758528153741401669642),(186,1139544310817661106),(200,8486439136440018600103),(205,66499000698567076326113426),(220,11142099159290017587238),(225,1982650),(233,8633913992245169733770),(237,2398346976348357255190),(238,4612122915974116999197),(239,61147003124512628533347499552801423432),(241,129206173704365),(249,138554573168781),(250,8707655931444491026493),(256,1734183115005916078094),(259,8043645193034236928064),(274,7084391984305198080033),(278,131954281685166),(279,3023159),(284,11437247068317056942099),(296,8929070911221921120426),(297,337600322000798704219003710184697560744082),(300,4612122915974116933661),(301,1085468127255675049),(302,6899906540717217235095),(304,20106885910745437444639725447406624790),(306,116560246309013),(307,1094498968963571893),(319,1116998273120755879),(320,9187320823005027131558),(326,8929206034605582499975),(341,1581239),(344,138553096077336),(345,8855446079355061403737),(346,1058470170803527819),(353,1116998273120780440),(354,70730204160225930347012234),(368,309514329630138468605683433504),(369,7084252354570109820987),(371,1842040971433844776),(373,1094498968963342483),(375,37478951172067865624117276),(377,106115422871725),(389,11806425149670160793647),(393,86871888109601),(394,299615645461891771488432029721),(395,869297544165146785),(396,1135030263950172253),(398,116010826260627),(400,8043645194137707954209),(401,220457719136328),(407,3579060206902842753046),(413,581901340000755290431814746247),(415,968386083560824967),(421,255039526444008785631066185753),(428,1094495120404390089),(436,66800678634040638034854036),(438,1139545412208287850),(450,8634067138824709456076),(452,2454367173192523396179511424000022),(454,13245271208861257801798),(456,307044495029346623428428890164),(457,1116998272919207993),(458,15200626076826045120544),(459,113813212414094),(461,129207784546474),(462,123158188507169),(465,1058467422225785007),(468,1237135),(469,2951834876848168493070),(471,4462672356837625967292844391784462),(472,123155503390753),(481,113813011087499),(484,279805582297415733729370046478),(487,132505379938511),(488,123709286916303),(489,1094493471136538771),(493,34759827421229969580310534),(494,9150449853946866901047),(495,6973693518111768363158),(496,8043645209531005018145),(514,119860593377358),(518,1008911880251703329),(519,1103511116020621519),(520,1364715488643178534),(534,7933045819780329840787),(547,1837521980254421017),(549,15052980064444113051673),(554,1013431426891849943),(557,136903762043084),(560,123709622419609),(561,105563586043937),(563,1117015867454570648),(564,299615645461891771489036132384),(565,41210753660613565354505237749526773895),(567,3579078225696647274521),(578,1135030266030686301),(579,1837537373954220104),(584,37481017365051000920539164),(594,963870386419859479),(596,9335147005211651268781),(597,1135030266232520905),(598,132504104607790),(600,109413756493959),(617,13208413754460270772294),(619,31435871654537908059422734),(621,1080992017096958119),(626,1040455772025577647),(631,128657491673142),(633,931039717331005828323848421448),(635,36271907132035531643879464),(640,1094478076094898315),(641,9150666052579047956630),(646,1099011912292032659),(657,37480722275694266527842348),(663,138552827338838),(667,710614156725252678529719926816),(675,1135036313881682090),(680,616567590146571189319584022696),(687,136355885244595),(698,1292580927314640918),(702,36574286084320138514333728),(710,83022926962826),(714,75264598406562216347639958),(718,131957033476281),(723,1917043),(724,102813665574940),(729,15053101673180065120314),(734,888878731603387024313852297264),(735,9150688574425945243852),(740,12618036865013211848726),(742,136355885326525),(755,213856219643910),(756,100615985488010),(757,213308745809960),(758,34456525915544702910005266),(759,1823983689688825871),(760,224851335921670),(761,224853617901608),(762,1508763056686546982),(763,34155991687204313848217632),(764,3514655),(765,3547439),(766,2066283055127843823638),(767,2292130182306663800595177550299156),(768,3514649),(769,3547417),(770,3416349),(771,11806425149669892284448),(775,9150593972441799458873),(776,3547423),(777,216057524879400),(778,218256548134952),(779,220455571390504),(780,14757953768000712294458),(781,195166803951656),(782,106114953126063),(783,3186983),(785,3186987),(788,3350827),(789,19647258394225192691089440),(791,3481903),(793,34155991687194967395319822),(794,3186995),(795,213310893555784),(796,1819518576525467666),(797,307044495029234019142147137554),(798,3383607),(799,3449143),(800,31435871654542306642878486),(802,3547447),(803,8194254430216298598464748829982734),(804,133056746512523),(809,3547457),(810,3187015),(811,1843418),(812,1085496717980950733),(813,3318087),(814,222656742391880),(815,224306009833544),(816,436896997308620825),(817,109412615340170),(818,3187019),(819,11142342363015744405542),(820,34156139261164601313984526),(822,3481935),(823,3514703),(825,1094498968694874259),(826,116008611299462),(827,3383639),(828,3449175),(829,3514711),(831,3383643),(832,827043686533867342118183862342),(833,279803768724178321057532600345),(837,279807093454708262015361998880),(838,103915929870504),(840,11806208973589243494429),(843,8486466157489234174016),(844,3449191),(845,1103514963975757970),(850,36271648864101102483046444),(851,1058448728514674830),(852,8633923006042299809964),(854,8855419025868775497821),(855,299615645646426766220542205984),(856,255041945181199821217651351566),(857,1099011914909311159),(861,8523418197380820164758),(863,69521167655635012883234963),(865,15705260218),(866,34156139261156903793066016),(867,8486322025257252274310),(870,133605831188693),(871,133605831123122),(872,554655172754491308109415579679),(873,8634058125577939419334),(874,102815008702598),(875,3383631),(895,123159933567072),(900,4340945741489597362302450498011150),(906,138554706690072),(914,1020099166546597742856454406176),(919,8855139800492855271457),(920,463043376060961994285355622414),(931,138554169868318),(933,34155991763778153507848224),(936,1117024664621293736),(937,1786042),(938,1040450275608486038),(939,977397681265098894),(943,8486186877128538316823),(953,8265105217604838694970),(954,1982698),(957,15704998013),(959,73450729886136376067539078),(976,138554170261582),(978,792357796324581029851909455904),(982,1117015867252736089),(984,9150666047630171045977),(985,8634067138824709456011),(986,7896134288640320413774),(990,34154552733070276633559054),(992,5111781311830436386093232746324141),(996,138554170409056),(1002,55616786528941771532173446),(1005,138554573144176),(1006,8855365002462174257199),(1008,74961665925842512922214550),(1009,133057014612080),(1012,8523373161384681005198),(1013,16913416378),(1015,105560699969583),(1016,105564794134577),(1017,12322934001327489499206),(1018,14832836817),(1019,1117024664621293735),(1020,113813011112078),(1021,36573843430029008950460454),(1022,3383655),(1023,257522661627068779292225044518),(1024,3383583),(1025,2629919),(1026,176473763995670),(1027,8855473083357954695207),(1028,1040440377856114857),(1029,10134569094),(1030,230899589570582),(1031,9150621011627119288416),(1032,9150621011629736509529),(1033,69518842983037269615321177),(1034,1058466873409683663),(1035,9150666047626010296409),(1036,207260089573398),(1037,1058460275534192779),(1038,1058448728246075526),(1039,1085484072322023622),(1040,16309305491),(1041,1950094376537817120),(1042,8302021240799134081227),(1043,2941215),(1044,1292568830941724704),(1045,3449209),(1046,1445722007819452472),(1047,1445722008624889912),(1048,9150593986187708997784),(1049,131956026589296),(1050,1094503917638443206),(1051,2064499),(1052,2892063),(1053,2072672),(1054,3383599),(1055,119311441690777),(1056,279803768576604364068803043350),(1057,3088671),(1058,968374537145409671),(1059,36573843403009611417452576),(1060,299615645461932312132019552281),(1061,36574286124865180886564896),(1062,1044962120431952007),(1063,14206428078128464511811598),(1064,1094477525801844870),(1065,9298023790046486437952),(1066,194065950040086),(1067,3088695),(1068,136354073100408),(1069,126458468450406),(1070,1040445326731919498),(1071,11437526296992653131814),(1072,36574286084320138245832736),(1073,972895730972352647),(1074,1040449725315334286),(1075,1544765462204956694),(1076,1508768004556062768),(1078,1117024664621260968),(1079,64685169125684125207978118),(1080,1364638519540318239),(1081,238046415151118),(1082,11142297321521979711530),(1083,1135043461982617785),(1084,69521167673662056447795350),(1085,74055672631994579234283722),(1086,118211527385238),(1087,71635164107590728847581198),(1088,1771099123350495289358),(1089,10551974489564368805902),(1090,8634098644228005576842),(1091,85772108046369),(1092,9150666051479267631279),(1093,1139547611231568050),(1094,1139543212648317130),(1095,19647258394216945615552526),(1096,106115288629401),(1097,968361891486441614),(1098,3514721),(1099,2892097),(1100,1094503917571096746),(1101,3579078221848289452046),(1102,120407060529286),(1103,14698127494),(1104,1589895470011703334),(1105,12550643846),(1106,16913219770),(1107,86320656105530),(1108,1040449725382910154),(1109,1094495120471548102),(1110,932333094467477639),(1111,968387731083485319),(1112,120407194747014),(1113,14698143878),(1114,1544788004408262688),(1115,240186664156269352916145717279),(1116,19647073926779507122053142),(1117,26599578080273431238426646),(1118,195611453197918226425913270294),(1119,2810143),(1120,3247018808625517027350),(1121,3088727),(1122,2547999),(1123,1035929630799093894),(1124,1292563332980850710),(1125,1040432131183337622),(1126,139103053766856),(1127,9150593984536427307062),(1128,2892119),(1129,869293696008708268),(1130,103366643826827),(1131,8486322025807343861928),(1132,1589806406616612896),(1133,73450766923757856256327884),(1134,69520134529876093897367686),(1135,12550660230),(1136,8670811988390934077609),(1137,1062978718233223343),(1138,12013617286),(1139,986402131471908998),(1140,1139547611231699122),(1141,1094504467595583658),(1142,70730204160229230425260170),(1143,42041784819369028507202486142413168672),(1144,1094503917571162290),(1145,1085494517078286505),(1146,23879015370789649801011222),(1147,7674777888649368551558),(1148,26599578080260235488075790),(1149,990912328639307915),(1150,1044962120432017583),(1151,127005875298350),(1152,9298167939323516395550),(1153,1135009371148263485),(1154,8486340029205837258813),(1155,842269348726947979),(1156,13208413754460270542886),(1157,19647110820264355939139598),(1158,14832533653),(1159,14508844000472858901004302),(1160,138555109081147),(1161,132506923163787),(1162,3481969),(1163,9003105606939157643476),(1164,129206173802669),(1165,8670956114572917202959),(1166,131956429463761),(1167,109411541598346),(1168,57124143269711187126960142),(1169,1040445877024571527),(1170,8634058125027579117706),(1171,8080646800016091431062),(1172,1116998273120780461),(1173,8486484158686758821927),(1174,968387732895285383),(1175,118208171532426),(1176,113812742193233),(1177,101716906614955),(1178,6899915548466227757198),(1179,1042418959786412277015595376678),(1180,1085494515534741673),(1181,1693488165703065656),(1182,13872496542762679066649),(1183,932341341542989970),(1184,8671010166567827783815),(1185,9150639008432972570679),(1186,19647258394225192691040270),(1187,936862532081139847),(1188,4464580488031405129753),(1189,1116976274834137143),(1190,13872496542762075086873),(1191,13208332681418425950255),(1192,932333094467453063),(1193,1035937327380496551),(1194,15772434571),(1195,1058466322848465038),(1196,1058470169058599051),(1197,931005871429744064899861381174),(1198,9335137998015013806255),(1199,7084261359569871495198),(1200,96217938935951),(1201,1139531116342493384),(1202,1445686270402904086),(1203,19647258430258388293386262),(1204,103915594293390),(1205,96218677321870),(1206,87421443301514),(1207,113810124955694),(1208,1693488158186602552),(1209,131954280636463),(1210,131953072807985),(1211,3023191),(1212,9298276039463032750258),(1213,8523382168583667310797),(1214,8486470663288824971407),(1215,8486470663288824971398),(1216,1058470171273437386),(1217,1013428127551529110),(1218,71032730817082911062605962),(1219,1040449725315760270),(1220,7969961830324536705174),(1221,7784922363703542931478),(1222,118211594215559),(1223,106393737249267691595366432),(1224,995413729243439254),(1225,131954281717937),(1226,123709622509772),(1227,7084297404314104045593),(1228,968389382498336903),(1229,1116998273120706712),(1230,13872496542762007986201),(1231,1058442130840871051),(1232,38219483530618670629929661365341126678),(1233,8486326530506415587462),(1234,1094477526070509718),(1235,8486186851289478258712),(1236,29319845722916825407553568),(1237,101716906573991),(1238,1094495120471548054),(1239,1117024664621220025),(1240,96768768688274),(1241,1058466322915647686),(1242,118211594494102),(1243,36572404367797585294180384),(1244,118761685377159),(1245,3247018815222586794006),(1246,118209782145162),(1247,1135043461982658740),(1248,1080957378587271217),(1249,1581242),(1250,1288077324331507737),(1251,1094498968359362743),(1252,100949475365906288218857486),(1253,127007620407462),(1254,16926990841650492131688462),(1255,11806479192865420607517),(1256,29319698144468883111936022),(1257,1292586425275514912),(1258,3579064711049474465806),(1259,123153624793184),(1260,4206335084793312657414),(1261,1040449725517127830),(1262,9335146991469098057834),(1263,7674777888649368625310),(1264,13960339595),(1265,1139539913509396685),(1266,1139539913509298381),(1267,29319698112943136233275424),(1268,3209985700644520198175),(1269,26599578134303431016497166),(1270,3579064711049474465814),(1271,13577312604388730871887),(1272,3247018808627060539423),(1273,12987052816778052313120),(1274,8670987639222433071242),(1276,100616656593031),(1277,69521167570066619963170950),(1278,76171292834334579537576138),(1279,8966176068551625236614),(1280,56221766037669437796352171),(1281,1058459725509836934),(1282,968387732626915470),(1283,118761685926023),(1284,114363102478471),(1285,968389382498762887),(1286,8892389113150192607367),(1287,34156139369260888311283782),(1288,1040455771018895529),(1289,126458200187019),(1290,111225344855148633803726895),(1291,8486331036855090659496),(1292,123155906756641),(1293,1288077325875019807),(1294,136901614297260),(1295,37481017459623294560436276),(1296,824256049930616982),(1297,76171477324293313964662969),(1298,1080987070435565772),(1299,1040455771153162409),(1300,1121529913046130869),(1301,73450914556265487358607560),(1302,1040455772629491847),(1303,1540347084392824919),(1304,1058469622188753101),(1305,7121285486749087408281),(1306,1094484123408851079),(1307,1058466873409683661),(1308,138555109621880),(1309,9298276039463033012434),(1310,36574286156395326617550880),(1311,28110882973792946496987150),(1312,871610736541923756916582121486),(1313,614091710584567810178229362838),(1314,11437373169657520209951),(1315,8707921672962785788108),(1316,36573843362462369485094944),(1317,8670983144970466771151),(1318,100949475365906288218857546),(1319,98416425255046),(1320,1040450275608510671),(1321,2292152473388800892537029227970585),(1322,1040428282691272873),(1323,105563586494497),(1324,1040449724778430602),(1325,69823546725038498900000906),(1327,299608391316660265001536274438),(1328,1950094376806318112),(1329,9298240006267967611082),(1330,76171182131347190535807180),(1331,12618009843415447429145),(1332,1917114),(1333,33853797224871843798065196),(1334,824242854582960266),(1335,8523224525001234464906),(1336,120960976576587),(1337,118211594018951),(1338,747675611052908593),(1339,64987511270063823201181838),(1340,139103053611165),(1341,1058466322848489614),(1342,8929206035155875692742),(1343,8966203116541158547657),(1344,96722588789153246367678496),(1345,76171477315286115515269330),(1346,1094504467595583690),(1347,1139544311555875029),(1348,972895730301067417),(1349,1139544311555596466),(1350,132503030833198),(1351,4464548965583463874585),(1352,134702188298408),(1353,127008761258150),(1354,23878683279857277890461727),(1355,1040450275608019079),(1356,3579082725447983947798),(1357,11437508310082001494038),(1358,968358042658750598),(1359,118207768879242),(1360,8929215044004330766538),(1361,571996609764109550677863374870),(1362,12618036865563303231567),(1363,1540347076943732806),(1364,534853269544185811960295751823),(1365,1008911880117485601),(1366,1094477526137757862),(1367,1139514622124392616),(1368,139100906021032),(1369,116008611340426),(1370,121510733349021),(1371,6774587278111916776881606179225670),(1372,8560329705972183711912),(1373,194065950040078),(1374,8929264565456209174663),(1375,1085496717980852429),(1376,1040450275608289415),(1377,120409073729670),(1378,14462706746241732370438),(1379,181970382438406),(1380,842273746773524627),(1381,9799065734),(1382,842273747645841542),(1383,842273747646120104),(1384,972895730905047175),(1385,1094498968963309715),(1386,12986944727088460570656),(1387,130306826453197),(1388,73450729886136926427529384),(1389,1099011915513651410),(1390,116010490347654),(1391,1040449725315760267),(1392,1058466323519676623),(1393,1058462474557808840),(1394,1058470171206344843),(1395,10588940058398791647246),(1396,1842034374364004401),(1397,10551929453568162258958),(1398,120409073795206),(1399,14698373254),(1400,65289927079803932852248712),(1402,1058460275534569670),(1403,1117015867454570701),(1404,113812742332555),(1405,133604757094517),(1406,8486430102296889712670),(1407,14508844018487257410486286),(1408,34156139369260888915304480),(1409,113808983597127),(1410,1044962121035997319),(1411,1089990971155439762),(1412,8523368657784717525126),(1413,127008023109779),(1414,9150666051479267909830),(1415,130306356682952),(1416,299615645461932318730632953888),(1417,13577348635934461657136),(1418,972895731106570441),(1419,8966104026902922125513),(1420,16926990841650492131713038),(1421,113647623771502378138214455),(1422,96718677764131256539545629),(1423,131953543487662),(1424,824246703410585742),(1425,1117024664621359281),(1426,74962367014719950362837190),(1427,68613440138143526198296711),(1428,11812593803),(1429,8855364983771751915550),(1430,968387729405624455),(1431,102266796220470),(1432,279798327561762288056119066655),(1433,1747432393037717551),(1434,8670992143371077992590),(1435,1819489987075645487),(1436,8966158069548157419667),(1437,133605831155925),(1438,1094503917571219669),(1439,932356186829086859),(1440,896312544523829383),(1441,120960977551507),(1442,1044962122311000233),(1443,936862535235526815),(1444,1094478076094881962),(1445,71032730812578762820239498),(1446,71032730812578761746538634),(1447,103366643761299),(1448,972895731106005126),(1449,972895730300936330),(1450,571996609764109550677930729494),(1451,123158188458017),(1452,8966135548799832473746),(1453,130304208887976),(1454,1053944579131490446),(1455,1094498968963571890),(1456,6125438744705404038538038238920710),(1457,73450582456316567458594962),(1458,1040432681274695830),(1459,8523413684433464967302),(1460,968391031765778567),(1461,1040455773166624934),(1462,128657894621280),(1463,69823804979453883109982342),(1464,1058470171944542378),(1465,129206173646957),(1466,164380478373928),(1467,279794095952418218034696757270),(1468,15975389310327646928934),(1469,9150634525731381903510),(1470,1445686270402904102),(1471,127008760782983),(1472,1040450275608436886),(1474,1040455769877831815),(1475,963870386017198219),(1476,8486511180284925698087),(1477,2064618),(1478,1040445877024710791),(1479,74051170959814380025741344),(1480,86866720579599),(1481,113260301246479),(1482,138553096405056),(1484,138553096519758),(1485,138554573013104),(1486,123159933067360),(1487,138553499271264),(1488,255042247670909137507758366745),(1489,12617969311018801094687),(1490,279805581116675472230868787222),(1491,8265006121920630620221),(1492,138553901924454),(1493,138550679658550),(1494,138553096323126),(1495,138553499009120),(1496,12987070831177165439005),(1497,19647073926776208520060942),(1498,1085496717980573866),(1499,123158187483167),(1500,26296202859679909463449614),(1501,138553096126494),(1502,12322934001327489499150),(1503,8486213898727913283599),(1504,279805884750272098667825020966),(1505,7600923336362504347663),(1506,788217906391597191),(1507,788217906391621767),(1508,846779546095444138),(1509,130304678682797),(1510,1058466873409659027),(1511,9003105604190109917365),(1512,824256600088977543),(1513,9298276039463032791218),(1514,10588822942266880737311),(1515,36574286124867380446691360),(1516,69520872336584250657857686),(1517,8523413693231168536710),(1518,109412682375302),(1519,1094503917571063974),(1520,1058466323519627465),(1521,1094503917638443174),(1522,102816753819818),(1523,101716571013289),(1524,842274846889312426),(1525,9334894775044209459368),(1526,76473487157030168680571050),(1527,995415378779332754),(1528,65289410570967669760229511),(1529,100616455315603),(1530,6862977020473640075402),(1531,1139539913509134509),(1532,1139539913509036205),(1533,1135026963334570077),(1534,1008893736698773562),(1535,833266547921584281),(1536,101717107900569),(1537,102815948431406),(1538,64986662719836433367163033),(1539,1058466322848006215),(1540,73450730012249808406995078),(1541,102265185861767),(1542,9298276039463033053394),(1543,7600878270131204579382),(1544,8670811988390866698375),(1545,1058470170803527855),(1546,108202698242195238399959087),(1547,932338592495231022),(1548,65289927304997658451706002),(1549,96768768532615),(1550,72844680538322124993282214),(1551,132503232192687),(1552,129758144512139),(1553,12987016787981905813536),(1554,13577348635934797389872),(1555,1139544311555645621),(1556,1058470171138973835),(1557,138551350943808),(1558,1094503917571219657),(1559,614090803558139179633424580776),(1560,5030631863957386563715866889134251),(1561,65894353330339971014918343),(1562,9150593986187239162008),(1563,1121524412602171542),(1564,981901830581215370),(1565,8892398125847945208020),(1566,1058466322915647630),(1567,886434587192676242981432901662),(1568,9150548930945954291766),(1569,1117015863091470423),(1570,5829855740962542395422),(1571,138551351525440),(1572,824257699600760999),(1573,1785971),(1574,8892344068353730928655),(1575,128104850071694),(1576,8634058125027780444298),(1577,8855364996965891448886),(1578,7600878300365559554063),(1579,12987016787981637378080),(1580,1044962120432017454),(1581,933474495296642634549762899982),(1582,1094475325906346131),(1583,96768432914478),(1584,1094477526070108243),(1585,9150666051479267508390),(1586,9298276032309361516649),(1587,119857237205085),(1588,1058466873409658961),(1589,8707921672960638042284),(1590,6789226065277897228334),(1591,9298240006267967209642),(1592,8671005660219421343883),(1593,981871590655582346),(1594,1040432681274704047),(1596,968375087236792473),(1597,96723215973969593341706272),(1598,1062978719843836079),(1599,869298644482203831),(1600,1523827),(1601,13872496542763753201720),(1602,1058449279075877039),(1603,1099011914909573335),(1604,1094495120471548039),(1605,1914091971019407408),(1606,1094478076094898346),(1607,74961887183172657987985472),(1608,1094477526137757831),(1609,6899911046515666509959),(1610,279803768429039432424491483185),(1611,846824436014648203379881992214),(1612,101167351849095),(1613,842270998598623371),(1614,9298240006267967250602),(1615,8855256894083166642233),(1616,1040432681274720431),(1617,69823804974949733793865862),(1618,13208413754460270772262),(1619,968375087236694151),(1620,1040437628540108969),(1621,986391134543929514),(1622,128655343943704),(1623,846779546028318867),(1624,8486430115490425069607),(1625,85766269542459),(1626,126447528566823),(1627,126456051392551),(1628,65289927304997659861041304),(1629,15704998003),(1630,85772108308513),(1632,1040450275608043655),(1633,9150620988537844391975),(1634,279803768724178316658479456278),(1635,36271648864106050285371436),(1636,11437373169657520111647),(1637,8966158069546815512711),(1638,1044962121572802695),(1639,129758144315531),(1640,9298253512116429856951),(1641,8966176069101918019757),(1642,1445703312832987167),(1643,73450914497709894297575559),(1644,11806425149670160719904),(1645,1121523314097250473),(1646,6899911046515666370695),(1648,8265069139324829949967),(1649,23878056036510077672480790),(1650,1099011913835569335),(1651,279794095952431733781381193750),(1652,1040455773166362759),(1653,12322888959833724805134),(1654,1824026575072108616),(1655,747805852612901954708832616486),(1656,86441110935733452277014553),(1657,932345738918355079),(1658,1040455772965273639),(1659,1040432681274515591),(1660,74962256293718159898493070),(1661,1058466322915647503),(1662,76473598089726430331855014),(1663,1058442681200525451),(1664,83566574952471),(1665,1499200),(1666,932345739992227975),(1667,1058466322915647623),(1668,8892389113697330872488),(1669,1139539912234213546),(1670,1085496716705767594),(1671,1062978719374221482),(1672,1085496717511073962),(1673,8966135553199758000274),(1674,11437733493362508881970),(1675,1751930493697449994),(1676,299615645461932311582263738393),(1677,100065758928919),(1678,824258249557745814),(1679,76171477315281164491440278),(1680,73450914551752541345202310),(1681,129207784521867),(1682,1062978718233125037),(1683,7121285482350571135129),(1684,1139544311555612853),(1685,9335147005214604058805),(1686,131954281685039),(1687,11806461178467179749408),(1688,16913350874),(1689,96720965439677298989531168),(1690,1785981),(1691,123159932985440),(1692,128656686399566),(1693,932341891634348167),(1694,129205167022126),(1695,96768164479022),(1696,3288653839),(1697,100061396852759),(1698,128657894359136),(1699,96768433111086),(1700,108202661326189092844003375),(1701,932341341542989959),(1702,1288129554824822815),(1703,136345952133207),(1704,106394770402078992993280032),(1705,2064602),(1706,131955220553809),(1707,106114953125934),(1708,3210102802479893889038),(1709,1917053),(1710,102816485367922),(1711,138550679789622),(1712,842267148361449518),(1713,100065759207481),(1714,76171182140359338062487722),(1715,1085496717980688557),(1716,10551893420373096783894),(1717,86441406191725022686732313),(1718,128657491869774),(1719,9335110971468507898056),(1720,136343804387383),(1721,139104126632042),(1722,1982682),(1723,1917146),(1724,100063678832697),(1725,136351656190009),(1726,12987642854850899345440),(1727,132503030800430),(1728,134702188167317),(1729,279803768724178326555627741209),(1730,9298239962829606625341),(1731,995415378242396298),(1732,279803768724178326555694850080),(1733,131957100593264),(1734,1837521980522823709),(1735,14315218390085811142728),(1736,1585388571379499040),(1737,29319882544327584760545286),(1738,2064475),(1740,138555109884024),(1741,138553498427488),(1742,2064570),(1743,138552290164795),(1744,128657491755072),(1745,37783396393906147640672288),(1746,238046415151126),(1747,106114751733806),(1748,119857371906183),(1749,792357796324418850233786949664),(1750,138554572750960),(1751,138552291049550),(1752,1523837),(1753,96768432947246),(1754,1044962121572728967),(1755,1094492919233421465),(1756,113261375897615),(1757,93469629595694),(1758,91282754745906970233266218),(1759,69823546729544850796544150),(1760,113643491624268673533354039),(1761,9150512902143969075257),(1762,1040430481513177223),(1763,195611453197918226425913270297),(1764,1058448727910498350),(1765,10552249226735435120654),(1766,931005871798895159290219675704),(1767,136355146842232),(1768,128655343992862),(1769,86871888371745),(1770,136355147104376),(1771,126458467803238),(1772,238054870876174),(1773,16913350842),(1774,74962256293718160435380270),(1775,128655344189494),(1776,138554170106013),(1777,7600896314764337471503),(1778,4239521313466557384883049461858440),(1779,106115557179549),(1780,138553498271835),(1781,65893393987040002270527634),(1782,8486466127797655748697),(1783,34155069282443334821085215),(1784,119859250921496),(1785,86871619936289),(1786,711654513232846881),(1787,1040432681274703918),(1788,123155906789409),(1789,8855473044873370263623),(1790,9150512885652569923662),(1791,70729023424472431599960202),(1792,9150422813660022513722),(1793,8486367031562886520896),(1794,8965959893569615552647),(1795,9298167937122211668057),(1796,9298275991627162722397),(1797,9298239962829606887517),(1798,9298122867041077305433),(1799,871584749913088801011032358944),(1800,138554572169328),(1801,138555109081203),(1802,8264843959342521901081),(1803,56524071293056340049674378),(1804,73450730016758360065032392),(1805,1094495670428688586),(1806,1058470171944542347),(1807,128657893621819),(1808,132503232192558),(1809,9150593984536695742522),(1810,34155991687204313848209440),(1811,9150512907648506642489),(1812,1288077326546100249),(1813,12987070831177367224352),(1814,96722736381154319414001696),(1815,1040445325121503367),(1816,1837521980254511180),(1817,34154552746581075113009166),(1818,9335110967620082966728),(1819,626468692350956082178488336537),(1820,34155733486838173420224543),(1821,1058448728514699406),(1822,2398324455051618361358),(1823,26297162157928485549760526),(1824,131956429406289),(1825,8486511167094544711713),(1826,569520125960917619016622456864),(1827,12617969311017995788313),(1828,12618009843414642122777),(1829,932341340871843987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573367,get4 s2573367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c4e585990a11 0x11dc4e344af9012 0x141600483870992 0xbfc17d8a1d0bc9) (w 0x344c28b8c8d18e6 0xef4257850512ae 0x34c01083bb072e 0x24124802701b2)) (q (w 0x161651a8c910016 0x19fc44a8473131d 0x36ac1ec864b0ca2 0x25443728ce5026e) (w 0x17946d484850b26 0x2f940b384a905f6 0x32441498517191a 0xdbc0c386df0302))) (q (q (w 0x924148802312ae 0xdb46684473946a 0xefc28584730aca 0x6441cb83bd0a0a) (w 0x6040c38023031a 0x324412485850522 0x255c6a94191946a 0x6342574473946a)) (q (w 0xe5c1de84730a0a 0x175451a82490776 0x38120c8cc910322 0x24d435444738046) (w 0x164c2bc85c31336 0x12be124856519a2 0x110c136898b19c9 0x138c2cc87a7058e)))) (q (q (q (w 0x92425784c91012 0x4fc3cc89a5013e 0x12be38382ab0f0a 0x181c32588011c51) (w 0x4fc25786a70dbe 0x34c38387990e7a 0x28d44d280c701b2 0x1e8c2398c910526)) (q (w 0x199a257c2ab0f0a 0x9b40db86b30822 0x130c3ff441197ca 0x12a43e08cd105b2) (w 0x1e9c274841102ce 0x1e1410d879f0526 0xbec39144118556 0x1ea43da81dd19a6))) (q (q (w 0x17443ce816716a6 0x176c157859b0576 0xa4c51a80090822 0x5a43c287a31922) (w 0x6340c386df0302 0xaac2398191095e 0x2de436542fb8196 0x32342748587036e)) (q (w 0x15ac2c985c30f4e 0xbec264856519a2 0x61c0c686df0f3e 0x1e8c3c284af02d2) (w 0x324414984730322 0x64606582490556 0x1e5c17dc5a10f1d 0x1144e0830e8823))))) (q (q (q (q (w 0x12da257c64b007e 0x1d3c2ea87430906 0x141632885a3112a 0x8442c2cb290dbd) (w 0x1d04282830f19b2 0x200409587490b52 0x140416c8313095e 0x4540868103077e)) (q (w 0x12be04f89e10dca 0x9242b285c319a1 0x59c64d88c68a0b 0xfc1de850509ba) (w 0xa2c0d18269008e 0x92428084af0522 0x23c426e88ec895f 0x59c2ad89690efe))) (q (q (w 0xa4408981a304da 0x164c2e188770652 0x924145800f0a1a 0x156e465806c8a0b) (w 0x192c400812d1775 0x16a41868b948b53 0x4dc55484c08b53 0x104c282804f0b52)) (q (w 0x42403f85e510ee 0xb642e185cd0226 0x9b42c982c70526 0x68c257800f0a1a) (w 0x130612482910516 0x1dfc26e855b1249 0x32bc0848cd30226 0x143413681670982)))) (q (q (q (w 0xa2c0d184af001e 0x3a260c2490522 0x130625784c11042 0xc343ca899d0e09) (w 0x182c400882b0c96 0x12bc40584c08a0b 0x32c15581910dce 0x29e63080a68197)) (q (w 0x32aa0c8c82f0c0d 0x5945f644af85a6 0x3641f189988983 0x156e02e87308a1b) (w 0x12d22d4cb7d0c0d 0x10f425c45c3887a 0x19fe02e88728b9b 0x2a9a140c2810511))) (q (q (w 0xcc41d746a98662 0x1c8e0ef8c22875f 0x1ed60c082b90501 0x202a3e0c1870dbd) (w 0x1ffe16985018a02 0xa2c40581150dd5 0x1bc42d687751922 0x1e2419081da9013)) (q (w 0x34c417b83218e82 0x237c4538aed05b2 0x29c3ca482f8592 0x1c143c382b90a0a) (w 0x19e4325830d02ce 0xa4c095860b1002 0x20ac64b8588814f 0x192c32684430cee)))))) (q (q (q (q (q (w 0x1cec15c830d0e9a 0x29c37e81670e7e 0xa4c17b82fd028a 0x31fc3cb40a785b2) (w 0x2714400864b061a 0x1cd43db87190272 0x16843ba80a70e8e 0xb6440482930de2)) (q (w 0x29c17f8de0814f 0x20bc06c80c701a6 0x1dd46468be5010a 0x202414986f10b5a) (w 0x21b429840a7813e 0x2c9c47e85cf0a86 0xabc0e884c9179e 0x58c0b285791516))) (q (q (w 0x11cc51a80091012 0x24d40e841398eea 0x11cc00488090506 0xb4c5c581390eea) (w 0x266a09cc0a701b2 0x31c40481390556 0x29c3ff8b8b0ba2 0x132466840a78eea)) (q (w 0x454089800f031a 0x29c4d288091a62 0x23a416341398eea 0x1741004145984e) (w 0x1d24274819083a3 0x8060e8874d0e8a 0x1e4421e83c71095 0xe7410087950f16)))) (q (q (q (w 0x6dc2e985d50dd2 0x59c36f82fd191a 0x3c0658187031a 0x309c5af88e90ad6) (w 0x44c15588850aca 0x68c0b48293022a 0x20243ba80a7134a 0x2f9455742018272)) (q (w 0x7440654283991a 0x6dc3a081690dbe 0x26940d181390506 0x16b43ba80a71012) (w 0x2a2a0e8c2010de2 0x6fc0c481670992 0x1dd405389a50346 0x1ee215cc1391012))) (q (q (w 0x1e240e881430baa 0x80414182b90e82 0x29c4d281a30272 0x1dd437885ad1012) (w 0x3740a241d18556 0xa0c4428d13180a 0x744088810d0212 0x29c4d281a30272)) (q (w 0x1e3a053c7751012 0x388a06ec76f0b5e 0x1604374843d1c3e 0xfac35d84c88273) (w 0x29c534414596be 0x68e12f8a6a814f 0x74638f85af0e59 0x175c08381110275))))) (q (q (q (q (w 0xa0e18986e48403 0x35dc53485d50401 0x2c4fd42019716 0x2f600580bc8573) (w 0xcfa17bc8fb0f65 0x4fc5d942fd864a 0x14165e58c7c867f 0x9721b2c3651bc9)) (q (w 0xfc437425d85aa 0x150e00488f68a63 0x38e2237c14108dd 0x390c72246bb8286) (w 0x98622682608f1f 0x1ca3d9c1c90415 0x2429840738b02 0x34606886be8a63))) (q (q (w 0x3222129c36704a5 0xd1c26446bf88b2 0x27c1f58b5f0866 0x1dd450d812b0dd2) (w 0x10d44b847ff8402 0x20261f58c890ace 0x1ee20f807b0b11 0x1fb2417cd5f0ecd)) (q (w 0x18ea3efc7df0b42 0x9e412a840900ea 0x2ac150894d01ca 0x19f432286030886) (w 0x35da204c6770d82 0x212e534863b8222 0x21ae0b884e91291 0x2f5a436c5d71715)))) (q (q (q (w 0x17445c5486f887a 0x26ea453c6f7110b 0x8c3ab48c7816e 0xbdc0898385001e) (w 0x1324271835b064a 0xd6c1b387750ad2 0x15dc4458dd50b82 0x4ba011c7751716)) (q (w 0x29c370435b95ce 0x174c3c84367853a 0x15de4af8736870b 0x29aa476c5d31655) (w 0x2dc2e448f78426 0x23ce47986de8b93 0x229c5c5843d1075 0x23f643686e491f7))) (q (q (w 0x286a199c4d10665 0x159c2b585891086 0x8043ba88c707b2 0x29c37088fb114e) (w 0x23f445380a71af2 0x210e3088a1a89a3 0x134642584d10db9 0x2db2453cd411991)) (q (w 0x15c420384b50baa 0x17cc2b386bd07d6 0x162c2c4819d0ad6 0x16d42a786850d82) (w 0x1dd426886e91716 0x37aa35ec2010622 0x2d7c2b486c307de 0x7e40bb84cf0992))))))) (q (q (q (q (q (q (w 0x184c2f6862104ee 0x1dd426886e90a9e 0x1f445af8dd683f3 0x134437487750992) (w 0x231e2e98d8a8fa3 0x51410648fb9716 0x87c10b86df11f6 0x2b4059804f03f2)) (q (w 0x18f4095812d013e 0xba410886bd1002 0xc3418882d905ca 0x1dd426886e90402) (w 0x364a0a2c129023a 0x17545b684b513e6 0x13244328d6d00a6 0x15ac2b3856507d6))) (q (q (w 0x27c05680b3009e 0x2254095812d0b12 0x193432888011056 0x2e2c10081450c96) (w 0x5163ba84d10dd2 0x2bea0fcc7ff15dd 0xb7c361857d07d6 0x134437482010592)) (q (w 0x44c52c46bd8eea 0x4ac04f8433022a 0x15ac2c486cb0c22 0xfac5af85670992) (w 0x1af40a2875909de 0x29c26886e90402 0xde440541458eea 0x132419e88db12c6)))) (q (q (q (w 0x2d7c64488ab085e 0x1ba45c5817507d6 0x5da1bcc77509a2 0x17b431086070006) (w 0xb94174861314d6 0xc341888355033a 0x18fc325858704f2 0x17f430588011056)) (q (w 0x56c07940038256 0xc04f842e82ef 0x15a42b584c9099e 0x1ba4100854f0ace) (w 0x29c277877509a2 0x10d41bc86c30592 0x13744834621828a 0xfbc54b8431001e))) (q (q (w 0x59c6278b449157 0x2a2c0078c9b11f7 0x17436f88ab19d2 0x27c02788651ada) (w 0x2e2c100812b025a 0x1dd41f783790d86 0x9da455c4d10dd2 0x17b43098607158a)) (q (w 0x2cc1aa819d14d6 0xc440018587015a 0xe18682e905ca 0x17f442f80ad0479) (w 0x1ae431a8617032a 0xc20185710d6e 0xc3418882e505d2 0x2004415863f0c96))))) (q (q (q (q (w 0x153c26788ab0c16 0x2e2c2da82010eea 0x1b0c16480a709de 0x18840a2843506f2) (w 0x47416c8dea8007 0x231a08ec6c30252 0x1934415858709d2 0x1f44100811d061a)) (q (w 0x13242b2856b1716 0x51421a83790eea 0x1ba4001862107de 0x1b72001c77509a2) (w 0x43c52d411d8222 0x1d42f6414587d6 0x9e4656819501ca 0x51404f80c504f6))) (q (q (w 0xc4408e8ddf1ba2 0xba432986030c8a 0x16242be86cb05ca 0x132421a856b0d7a) (w 0xfac5af83790ace 0x134437482010a9e 0xd9c0018775014e 0x16b439340039aee)) (q (w 0x47636180fb0e5a 0x51406a80cf1161 0x1ba408e8b5f0992 0x3a08ec77509a2) (w 0x1ffc251810105ee 0x2e2c6ef8dd103a2 0x29c26886e907d6 0x7e438e41458eea)))) (q (q (q (w 0x18440a281070e36 0x10d42b585890d96 0x1ba41f583790ace 0xd9c3ba80a709a2) (w 0xe6bb8003023a 0x20ac54f83931011 0x1ffc1a3860b0866 0x1cec08a8113001e)) (q (w 0x2d7c26483eb0222 0x1d6c3ba84d10dd2 0x29c2c08d7710da 0x11aa001ca690006) (w 0xbdc089800f0baa 0xde40ba8023119a 0x373c5af84c90ace 0x134437483eb1116))) (q (q (w 0xc6bb87751716 0x243f48b528007 0x2dbc5b58b7f0682 0x1fe458783b88047) (w 0x29c12486c2823b 0x5160bd86de814f 0x33aa0cac35d09b5 0x1c2a0cec3310bea)) (q (w 0x12dc21f8e0d0902 0x1c320fcc41b0972 0x82a100cdf51c2a 0x2943b0423d993a) (w 0xaa43c0435d8e16 0x6b452a43678e06 0xb843754379968a 0x355437186e50df2)))))) (q (q (q (q (q (w 0x7060e088d685c3 0x15a2201c7b502cd 0x2882235c3ef049a 0xb8437644818342) (w 0x136e2bb874c85c3 0x1f921eec3dd0eb1 0x15c63b48791053a 0x15f63a28c830e99)) (q (w 0x1e422d6c2a91091 0x1e343ca87051a32 0x22022fac78b0f0a 0x185e5c985fd92e6) (w 0x2ab2310c83f15e1 0x5ee0bd88e10352 0x1d0a0d4c5a30e15 0x37f418a463599c2))) (q (q (w 0x1e7c3d187070f4e 0x1d2402e87a28d6f 0x1af61508d188d73 0x2ea40b88bab1255) (w 0x14645ad851e8e37 0x1a9c08486628e4f 0x1cb66fd87a28cc7 0x1ed63b280b70e89)) (q (w 0x16ae3b785ab0f25 0x1bb23c9cb2f0ed9 0x17446ce446388c6 0x1e441e387848fa3) (w 0x281c1c08b508fff 0x1cd21c0ce1b07d6 0x2ada38fc71f0b4a 0x303c3da438b8716)))) (q (q (q (w 0x2bf420f841d1746 0x30943d3441d883a 0x1cd629e83c70f3e 0x202662b88d11549) (w 0x29ea42cc7d110b1 0xf14243486d80d2 0x1d32243c4b50972 0x35c445c6fd0552)) (q (w 0x22ae149828b18f2 0x1dfa08fc351023d 0x322437443519922 0x307a458c435087a) (w 0x231e63a8ca10482 0x21a6274886919d5 0x2492468cc4112b5 0x2c4c3ca48d78012))) (q (q (w 0x3b2470c7910f1a 0xa135c0f304d6 0xaac37048fd8466 0x24d664286de920f) (w 0x30fa4a8ce3b0dbd 0x257e3a4874d15fa 0x2c224b8c21b0a79 0x218c45483bb0086)) (q (w 0x262e19b8ae28087 0x33da09fc13f0db1 0x79c646498f8576 0x47c25a41e783de) (w 0x1a14187830d096e 0x182440086050c96 0x2c60441ef85be 0x266e67286f485bf))))) (q (q (q (q (w 0xa6459981b90bd5 0x2c411c41b9852a 0x1dd412180028473 0x67c0cb84d48487) (w 0x92c04288ca933b 0x271626388209383 0x10ba4fbca2718c5 0x1d0a4fdc3e508a6)) (q (w 0x235a50ec76313d2 0x1ac10786c70056 0x2f844f1832a91af 0x2b845f0832a9443) (w 0x295603486de944f 0x2d2252cc3eb14e5 0x21fc28f42f185e2 0xdfc59f487f8a32))) (q (q (w 0x137c2cb8b0c94b7 0x2cf4616832a89bf 0x213642686de94bb 0x3042535c36d0b9d) (w 0xe9c065877500d2 0xe9c065877494e7 0x4ac05781729553 0xba42fd86110cce)) (q (w 0x1b1435a805105ca 0x35cc3f8853d0e62 0x1b6c377859f0df2 0x148436f86e90dea) (w 0x146428f81b705aa 0x26ba0b9c50b0996 0x15240108c99186e 0xd1458289cb12ae)))) (q (q (q (w 0xba61bd8a09031a 0xc4c50483bf02e5 0xba436e837b020e 0x340c1558a731552) (w 0x5ce08883a70196 0x35d22ccc5990501 0x5ce0b983a70196 0xaac09b8cf30739)) (q (w 0x1f5c2e687c68fe3 0x29c6ba47af8f5e 0xa440d88ace814f 0xc5438649af851e) (w 0xf40f98518862b 0xe661cc8a0883e7 0xe6228cc37513e9 0x5cc3e84399873e))) (q (q (w 0x2aa614985f694e7 0x1dd24a3c021128d 0x32c64c828d12ae 0xd0c06c83a70fa2) (w 0x29cc568859b14e6 0xc3410881f4851b 0x36459641f58622 0x29ce55d84b48b37)) (q (w 0x29ae285852d14d5 0x1f2c3a18e330eed 0x388c71987b0955f 0x13c55786dd14e6) (w 0x22043a64aaf8dbe 0x7f431888950b86 0x29cc1668738958b 0x2b1437b843d1352)))))))) (q (q (q (q (q (q (q (w 0x29ce52c8b2c8e73 0xe9c3ba80cb14d1 0xc3414984b0958b 0x1a3c033865312ae) (w 0x127425b8c0b1206 0x1fac1f3881508f6 0x14340b98d03175e 0xefc3f885d3079e)) (q (w 0x1276506837b1412 0x32c258c5d31149 0x12761d3849d1aea 0x2b12286c24914d1) (w 0x1434001449d893a 0x17543f8450d8eea 0x1d2e10d874a941b 0x11965708a7308c9))) (q (q (w 0x1d2c1088d050dbd 0x12e434489150a7e 0x102c06c899894e7 0x119e146883108ce) (w 0x139c2748b0510b5 0x216437f8a73158b 0x283468184651066 0xd842ea8467018e)) (q (w 0x143424e828d086a 0x2b144194361877e 0x29ca232c859093a 0x216437f8465087a) (w 0x1ba4681849d1066 0x22c437b44658fe2 0xd845688465051a 0x2dcc4b84467877e)))) (q (q (q (w 0x258a506c6df039e 0x1a443683bd145e 0x1a2433b8915141a 0x340c23384b90d0a) (w 0xdec3f886e90012 0xefc1b08ad108ca 0x127437686f30a1a 0x21b643d85ce88cf)) (q (w 0x13c03389750e71 0x21b423d88cd14f6 0x24642968d050dbe 0xdec376846703c6) (w 0x127414687f108ca 0x1ba468183bf0a1a 0x70c2ea836115a2 0xd84683875286c3))) (q (q (w 0x20b430343618a1a 0x2882232c2a90886 0x32c1fb82e90996 0x2b4406c899916d2) (w 0x2c1d3836102e6 0xf444d942e98a1a 0x2da406583f70bca 0x5cc06c83431332)) (q (w 0xa3400582ab074e 0x1434174849d1b3a 0x271c0468d12851b 0xe9c06542e98492) (w 0x119e146800e86c3 0xa341b08aef1ae9 0x27720e1c1c306c3 0x92c1f880030a16))))) (q (q (q (q (w 0x288c145449d8386 0xfc42b3849d0fe3 0x92c00183610fa2 0x1cc37f449d8386) (w 0x92c14688cb0baa 0x20b61b088a510b2 0x131c2b285c114d5 0x794001828d1346)) (q (w 0x1274452882d039e 0x3c0e183610496 0x172c3f841e5851a 0xdec40a85670a3a) (w 0x92c00187d107e2 0xa341b081e5001e 0x17061b08752893b 0x17145a1449d893a))) (q (q (w 0x1fac6ba837b0a3a 0x794007849d0eea 0x31c20f2c361051a 0x11401f8a691132) (w 0x12761be83611c36 0x1b7c4ba87390dd1 0x2cfc02780611486 0x1cc19c87f9103e)) (q (w 0x125c0e88d450292 0x373c24d88cd0946 0xaac00180dd1bb6 0xdf41b087d1051a) (w 0x7940e1849d08f6 0x14941898aae81bb 0x11ec3e884a3092e 0x10428e806300c2)))) (q (q (q (w 0x11d44c8404186fa 0x131c01f83b918e2 0xdf424e80dd1c3a 0xd843a981c303ca) (w 0x5264bb842281bb 0x70e06e808508cd 0x2f843728b170081 0x12746ce88cd14f6)) (q (w 0x70c2e083610556 0x7461bd8ade8083 0x1f8c1ec814912e1 0x148436f832d12c6) (w 0x255c53d83bf0ba6 0xfc4f086490a62 0x16ac26581d10dd2 0x70c70e80410fd6))) (q (q (w 0x27c1b082ab06f6 0xed2020c5c101ba 0x351403983391396 0x376c24e88cd092e) (w 0xa141b087d11b9e 0x170414680dd11ce 0x1043ba80030496 0x1dd4001824b001e)) (q (w 0x2372020c28d0082 0x10c206ec00900c6 0x88c104414992a6 0x1b7a0e1c187037e) (w 0x86c62f41d19836 0x11c44c41e58422 0xa3650386e88447 0x2dfc106854b09c1)))))) (q (q (q (q (q (w 0x303450343138316 0xed60138b8486c3 0x119e5bf818b19f1 0x11d60c689f7051d) (w 0x6c627081b118c5 0xdae1b581b30a11 0x191418888a715d5 0x265224ec6530c22)) (q (w 0x10f414645259462 0xb54107428d886a 0x14c603281870522 0x16ae303889718ad) (w 0x31ba2e0cd650a35 0x2dfc00745058a0a 0x2d9c2148b588b8b 0x24bc59c800e8b97))) (q (q (w 0xcaa030c06700c2 0x114470c4649872e 0x1843f44739864e 0x19261a0864880c3) (w 0x132a3f1c2411a25 0x8a430e823d05e2 0x1f32114c1c90f66 0x8f63b1870d1292)) (q (w 0x2c6230ec2ff1919 0x14123f4c2a10466 0x10f45d845058392 0x207e1df8d068fe3) (w 0x1082416ce1d1309 0x11e2436c331087a 0x20041b786851b22 0x13da23cc12d0756)))) (q (q (q (w 0x13de0cf83550b06 0x160e01380210d4d 0x391a43dc2a104f5 0xaec14548978886) (w 0x232e13188ca914f 0x1ca46ec1891591 0xdc248cc1870312 0x199419a80170002)) (q (w 0x77c31b8ab70caa 0x12dc4f98445091a 0x1b5c48a88950972 0xf1c325864f0ca2) (w 0x108458184b8802f 0x182c40086790d0a 0x6b40d084e283bf 0x26541e68af48343))) (q (q (w 0xb5c0f58be8835b 0xcd60c482091942 0x1bd21b8c5830dbd 0x11fc31b43cd97be) (w 0x2d7c37a463788fa 0x199652e83808cab 0x1f1c3e584e90479 0x1cb211ec7cd1712)) (q (w 0x319c25a492f9082 0x33240cc81fe92a7 0x18bc305863f02d6 0xf541dc416b8c1a) (w 0xf562b486f48333 0x15661ec84c30ab2 0x1dd22b4c8d30dbd 0x34005800310a2))))) (q (q (q (q (w 0xb7e16f86f48eeb 0x1c4638885a10e31 0x1b72469c3b10e09 0x15ec56d413f827e) (w 0x23ac37a457b9506 0x25c6622874c91d7 0x1bd21f5c3eb0de9 0x91437a42418482)) (q (w 0x15e62bc86f4848b 0x1bd22b2c5650de9 0x159c37a45638ac6 0x131e26386f48acf) (w 0x1332428c8510de9 0x157437a44cd8a9e 0x15862b086f48abb 0x1bd21fbc54f07ed))) (q (q (w 0xdb437a45738ae6 0xf961f286f486db 0x1bd21f3c3e70de9 0x153c1fa43e987d2) (w 0xfe62a783f887eb 0x1bd21f8c3f10de9 0x92437a43ef87de 0x93612686f48493)) (q (w 0x1a6a125c24b0de9 0x153c265469b8a9e 0x25de51d86f48997 0x1bd24c2c9ff0de9) (w 0x277437a49a3934a 0x26ce54186f4934b 0x1bd24e3c54f14f9 0x29fc37a49cb950e)))) (q (q (q (w 0x20d641a86f493bb 0x1bd2366c6cd0de9 0x2a1437a46cf8d9e 0x27fe2a78abc93ef) (w 0x1bd2506c54f1541 0x2b6437a4917922e 0x288e59286f49443 0x1bd2517cb3b0de9)) (q (w 0x2d8c37a4a31962e 0x99e13386f49477 0x1bd24fec9fd0de9 0x2f4c37a45958b2a) (w 0x23a647486f49487 0x1bd24bcc9790de9 0x322437a4a2b9456 0x29ce64386f494d7))) (q (q (w 0x1bd253ecc910de9 0x323437a46b38d66 0x2a0e55686f494ff 0x1bd2542ca8b0de9) (w 0x335c37a4a8796b2 0xd661ac86f49517 0x1bd2550cc270de9 0xbac37a4aad99a2)) (q (w 0x2abe69586f485d7 0x1bd255bcd290de9 0x226437a4abd9a26 0x2b1668f86f49133) (w 0x1bd2564ccfd0de9 0x2b6c37a4ad19b6e 0x1fae2a787ea95b3 0x1bd23bfc77f0de9))))))) (q (q (q (q (q (q (w 0x2b4c37a46738ce6 0x5d60ba86f495a7 0x1bd2129c54f04a5 0x1dc37a48219042) (w 0x2b6e66586f480ef 0x1bd256fce1b0de9 0x236c37a44a98952 0x24de49b86f491b7)) (q (w 0x9421e9c3d30de9 0x154437a42518a9e 0x23c647886f48aa3 0x1bd2570cbe30de9) (w 0x140437a40cb8196 0x2b9e2a78b068a03 0x1bd238ac54f0e29 0x28a437a447388e6))) (q (q (w 0x28d651a86f49453 0x1bd2260c54f0981 0x22c437a43818702 0x11ae23586f48a9f) (w 0x1bd21a8c3510de9 0x5ec37a41e783ce 0x88e11186f482f7 0x1bd230ec61d0de9)) (q (w 0x1f8c37a42f185e2 0x22c64e286f48fc7 0x1bd24e2ca5d0de9 0x172c37a406180c2) (w 0x1afe35f86f48b97 0x1bd24d6c9ad0de9 0x270437a49fb93f6 0xd861b086f49383)))) (q (q (q (w 0x1bd239cc7390de9 0x317437a42e985d2 0x296652c86f494bb 0x1bd2463c8c70de9) (w 0x199437a4aed9a42 0x15ee2bd86f48ccb 0x21d237acd7b0dc9 0x3dc2314af383b2)) (q (w 0x14c606a853095eb 0x19457dc6a71aed 0x158416b4b038222 0x2d4c22f815c960b) (w 0x242ed8b030056 0x19406a813501f6 0x6fc550816682bb 0x6fe3d989b10992))) (q (q (w 0x34ca3d9cab105ad 0x1a3c32981c91ae2 0x1bb46bb86e5096a 0x14c4370815d026e) (w 0x35409a84bd086a 0xac5a9811100ca 0x7b42e745318012 0xb446ae855f02ce)) (q (w 0x12140df82030f66 0x12f4573853108f6 0xac0be8b53131a 0x3ec00580090316) (w 0x19406a81350222 0x1940888afb02ba 0x18ec0e4831682bb 0x19406a813502ba))))) (q (q (q (q (w 0x1b1a0aec1090daa 0x6fe004805f0396 0x14ea098c8c90261 0x3252101c53d198e) (w 0xf1c4f343178796 0x14c61928c34897b 0xca41bb849f1419 0x18ee03286de8abf)) (q (w 0x1b566b5843f13a5 0x105e194841706d1 0xb024d8c08b0acd 0xf941e849d384d2) (w 0x2b7a021c42b0086 0x141455c49e786ee 0x2b9e2638504941b 0x864276816d0c65))) (q (q (w 0x86665e86ec82db 0x58c0c7896119fd 0x144c2b24633801e 0x20c1ea4afb85aa) (w 0x10641398d81013a 0x2764108a3a8107 0x312a139c6a309e5 0xbba20cc5a7144e)) (q (w 0x1d2c0f0819f04ae 0xf1c50a860719b2 0x1a2448a868f0ca6 0xb4075419f98ae) (w 0x1940c5820e805b 0x33e40358bda85df 0x240c171879680d7 0x1a8e0ec81bc85c7)))) (q (q (q (w 0x1b9250ac8c30b15 0x108c374413f827e 0x2c0e70387ec9477 0xb8e17189030edd) (w 0x8401484770779 0x240e020808901c2 0xf5c4a34b078cae 0xc9c02080e1160e)) (q (w 0x22448183f30652 0x2c1e6be86ec81c3 0x384584c5d31aa5 0x175c1ce40e19206) (w 0x3240448aca9207 0x280c1de4b0f81c2 0x10a404480c9161e 0x2fdc0b34a0381c2))) (q (q (w 0x2a8411682c3036a 0x2c3e2e887530bae 0x8b416181b50f65 0x1d4c28b85610bae) (w 0x6c6a985d1161e 0xd8c1e783bd004e 0x10a401083970656 0x280c06d886307ca)) (q (w 0x38421280890082 0x8b628b8d4a8037 0x264c127836d0ac9 0x8b469d85d70a16) (w 0x22941f28863079e 0x10a401083bd004e 0x6c2c180e1084a 0x2240208a0301b6)))))) (q (q (q (q (q (w 0x8b6584891c8037 0x22402080db10c6 0x1094214801b138e 0xdfc1e1401b81c2) (w 0x22400d80c9001e 0x255a00dc0e10852 0x255c010800f007e 0x38421480890036)) (q (w 0x3842d383ea8037 0x6e00d8d770036 0xeec1e885a707c9 0x10a4044858d0787) (w 0xf92212c01b01c2 0xeec1e885839896 0x10a42128ab312ae 0x160a212c01b01c2))) (q (q (w 0x10a42a183d107c6 0x160e070801b084a 0x160c52d80630785 0x384214801b084a) (w 0x18e2ea88a48037 0x3861e883e70cad 0x22406a811107f1 0x6c044810d001e)) (q (w 0x10a457c43c381c2 0x160e2ea87ea884b 0x19d2070c0e10786 0x386070894713c2) (w 0xefc45a43c38dda 0x37c3d68947083e 0x2241ec809f0dd2 0x1b822c6c04101c2)))) (q (q (q (w 0x35433a47b38082 0x1b1c36f47eb8036 0xdf41bf8d7690c7 0x11dc1c347eb8fd6) (w 0x22d602087eb170e 0x271e194837307e5 0x107c53381a91c19 0x7e437086850cee)) (q (w 0xeec1df858d0ba2 0xa44e388b506f6 0x1fac37480df00ce 0x2241ec809f0786) (w 0x239a06fc0410036 0xdfc4b641a98112 0xe1a0fcc01b01be 0x37c06289c7008e))) (q (q (w 0x6a40fc80890036 0x37e00d80df0182 0x27c19684291475 0x37c1de41a987b2) (w 0x247c099c01b0266 0x7e600d8089021e 0x9e46ea829d1b41 0x34c411985d10bae)) (q (w 0x7e404f800309de 0x1040d4867d0c8a 0x318c2e889fc870f 0x58c0c78ab90a82) (w 0x1b3c57282b5049e 0x131c4fb800f0396 0xd341c383291132 0xa41fc83f3064e))))) (q (q (q (q (w 0x37c02080890852 0x6a206fc13303f2 0x8b41f941338cf6 0x22400d80d501c2) (w 0xa44a383bd08ee 0x6a600d867500ce 0x6a40208425170d 0x3e423141cb8036)) (q (w 0x2241f9891d0bc2 0x72c06281a901c2 0x6a044c0df0036 0x2244f0401b821e) (w 0x1d5a00dc1a90036 0x2c52044c42708a6 0x6c21540df8036 0xbd418288a481c3))) (q (q (w 0x72e1fb80768353 0x22920fccc4b00ed 0x8b608281030bae 0xa0215ac0ab10f5) (w 0xc160b282af1926 0xe1e528801b0ea9 0x105433243c388b6 0x277432c8a730656)) (q (w 0x27c54c43f7898e 0x6141e643f99322 0x1096263882c882b 0x8a213c457070d) (w 0x8e2638387145e 0xdec4b18be11461 0xd0c3ab442b87d6 0xde40b3445380d2)))) (q (q (q (w 0x2b9c0e48aa117ee 0x131c04e8379898e 0x11ec1df83f889df 0x15062948d2487f3) (w 0x15062a0825b02cd 0x2b0a113c2270419 0x28f2066c187019a 0xf1c27488090aa6)) (q (w 0x1f3c2eb878a8aa7 0xc1618284028b1b 0x26ca201c5d50df1 0x288c5a9832707e6) (w 0x131c2ef85db09be 0x17540058009079a 0x137c0718b528ccb 0x2d9c1e685df0baa))) (q (q (w 0xeea26fc665098e 0xe0c2df851b040a 0xc9419389fd122e 0x175407185090ea2) (w 0x20d40d385df0bb6 0x19942638b67079a 0xc9c4d944df89be 0x2ed429685db1446)) (q (w 0x131c2b183d51522 0x23ac1e68835034e 0x176c5da8a228a37 0xc9c1f287e302ce) (w 0xf3441a81a7098e 0x159233ac4df0a36 0x10c427e82850b7e 0x19d41f9832b1876))))))))) (q (q (q (q (q (q (q (q (w 0x23ac1cd89c50a36 0x137c41a83cd098e 0xc944fe44fd801a 0x2adc3678c3b0a12) (w 0x27dc39382411452 0x69c26384fd0092 0x69e26f83cd106a 0x92c0b285d512f1)) (q (w 0x2d4c174800f039e 0x62433284c7161a 0x177c0d383cd09be 0x92c00741cf8bb6) (w 0x16fc48b44fd8d9e 0xe0c4e28c3b0086 0x73c47588990736 0x137c0d384fd0bb6))) (q (q (w 0x10e26388350cca 0xfcc2ea85db1365 0xce419e8383001a 0x131c1cd88990656) (w 0xdfc51541a78086 0x318c284802b001e 0x73e263853302c2 0x23ac1f483e50bbe)) (q (w 0xc9c021839b1132 0xfa62ed84c7034e 0x14241428a0d150d 0x73c0b0842f18c6) (w 0x226447585df0a66 0xc9c021839b138a 0x176c26381a70d9e 0x584617428587d2)))) (q (q (q (w 0x177c2998c9d0416 0x3412583830766 0xe6c44c88eb050a 0x69c36783270086) (w 0x362ea85db098e 0x93a0d3c33915c5 0xfbc007420b851e 0x26cc6198347050b)) (q (w 0x69c52383250bb6 0x1242ea8043098e 0x28020d3c00d13ee 0x92c1228c3111f6) (w 0xd144c2800f0bb6 0x1b3c52385df0766 0x1240d383270652 0x3402184c713ee))) (q (q (w 0xece2ef89fc834f 0x69c28a85d50652 0x90455c43e9801a 0x93a1f9c4c702c6) (w 0x2b841f987270306 0x58c10543f3898e 0xfcc0ca85090362 0x58c6174195898e)) (q (w 0x7340ca8979158a 0xd1c1f7800f01c6 0x176c4d98c330852 0x10c263832b0a4e) (w 0x340d385150baa 0xc941d9419587d2 0x340d385150baa 0x58c2ed857e8417))))) (q (q (q (q (w 0x81428c82e9031e 0xe8457283450baa 0x131c1a089170656 0x10c1058195023a) (w 0xfa400681a70a2a 0x58c27f857e831f 0x8142a88c62840b 0xd040c7891709c2)) (q (w 0x82c1958195157e 0x17540d381e907d2 0x362638043001a 0x89a021c0530259) (w 0x20e4715405382fe 0x104c25385ce831f 0x1eb406c8430832b 0x3c0e28a35060a))) (q (q (w 0x23b45dd41a7886a 0x159a0f4c8c113a2 0x1a74136867b0d52 0x5a40c084d902ce) (w 0xcc40f4809f0522 0x131c3c786ed0dd2 0x29f412482e90986 0xaac20680a7038a)) (q (w 0x7a662580410196 0x153402e82111101 0x2bec2e785e51776 0x59c5bd883104da) (w 0x10c421981810816 0x1dc06c8adb0522 0x103406581a703d2 0xb4c0db82490082)))) (q (q (q (w 0x3c1828a3514fa 0x72436f81c51896 0x185a03bc2ab014e 0x177c2ea8bbb027e) (w 0x72436f81b70082 0x1de03b82ab014e 0x1dc0d3c9f917fd 0x29c00781c514fa)) (q (w 0x18746a940779896 0x41c07f8c4b00ee 0x1e6203bc0fb0206 0x4b20f4c7071c52) (w 0x97414742059052 0x84410282930512 0x7243538209009e 0xb5a105c1891a06))) (q (q (w 0x161a113c16707be 0xa26415863f1536 0x29941bd89811a0d 0xe861e084b685a7) (w 0xece0e681c51c2d 0xf7e62581111901 0x1b7c3538e3b0325 0xfa65df8cb08327)) (q (w 0xf7c2d3891b1895 0x1a9c23b898c87e7 0x44c00783f30dbe 0x320402785a71896) (w 0x304c0c584ca87e7 0x2e4a205c6a7001e 0x102c36f83df125a 0x32041f98c4b0226)))))) (q (q (q (q (q (w 0x44c00785a7009e 0x343a1f9cc4b1902 0x102e2d38c4b0a56 0x312c1f981151901) (w 0x7060b081c087e7 0x104e3e788a3174d 0x11f623f847d143d 0xe0223fc4c712f1)) (q (w 0x1592253c3eb0a4a 0xc2638ae11276 0x9e413d823302d2 0x376a26fc63f1056) (w 0x3c08a804712c6 0x26d4219808b068e 0x13f66bb800307d6 0x131c4d689e31389))) (q (q (w 0xcac4e28b8089ff 0x10bc54b82848a2b 0x6cc2ce80ea850b 0x31ac0b38137168a) (w 0x174c4198c31097a 0x10141228081065a 0x19cc1ea84330dfe 0xdbc19283ef08d6)) (q (w 0x1241428531086a 0x27dc1ba85d10736 0x145427f800d0a56 0x20627e84c71396) (w 0x3c1a385d31445 0x27dc02485d10102 0x1454192852b0736 0x12627e84c71396)))) (q (q (q (w 0xd1c21983eb1aa6 0x14541f2842e8103 0x239432a41b3938a 0x11ac40e4245808a) (w 0xe6c1228049114a 0x12626380810366 0x6ce02d80550bcd 0x1b7a122cca10dbd)) (q (w 0x15e456c415d82ba 0x10fc25c42858af6 0x145668b863689ff 0x146613c88c50255) (w 0x20401383470799 0xd1e10981a28103 0x56457881af01dd 0x88a077c09508b2))) (q (q (w 0xe7c61e41af839a 0xb7c2648a27102a 0x22c0428655135a 0x215c2c44223811a) (w 0x13de21b84f68a37 0x122292c18914b9 0x1cbc25a40cf819e 0xace3e582b30d5a)) (q (w 0x2baa293c1710569 0x11f2295cd2f1006 0x12d4715825506a6 0x20ac34285890b16) (w 0x27b428c860b1002 0x2fc21743538256 0x154655885e488fb 0x8022bcc5e10dc9))))) (q (q (q (q (w 0x237c11242018252 0x72e0e58bee844b 0x1b422bdc1410da9 0x4a430b42018402) (w 0x2dc2ba8a1a8b3b 0x1b741fc86ec8aeb 0x2b7c1f58a4b1bf2 0x30f463884cb023a)) (q (w 0x1141be8e1d0a3a 0xfe6087803f020a 0x10465d809d1425 0xfe61fc84c9022a) (w 0x37e211dc23b04f9 0xa0c2f1810f020a 0x1b72082c10f020a 0x10f46a245bf821e))) (q (q (w 0x1f446e785d513e2 0x11444c8ddb1bbe 0x1044c386e9022a 0xdf41fc83bd065a) (w 0x32ec2df8105007e 0x2a645d745e7822a 0x258c40a8a4b08f6 0x45405b857507b2)) (q (w 0xefc1de832d0ff2 0x1ba42df81050772 0x11428e811d130e 0xfe401f837d0bce) (w 0x3a022c0410dc2 0x272082c045179a 0x1a4596411d88d6 0x29f4280828a86fb)))) (q (q (q (w 0x9040b343f98492 0x142419283828b7f 0x12044d785db03c6 0x82426584e30bbe) (w 0x245a681c908e6 0x1a40108025030e 0x17546ce406380c6 0x96c60e82268413)) (q (w 0x1b720e1c1870386 0xa0c28284cb0416 0x11cc03281070baa 0xaac01080630386) (w 0x3672031c2090392 0x61c2ea80630d4e 0x70e2638a8680c7 0x23e20e4c3c708f1))) (q (q (w 0x289a105c331087e 0x2c8a113c3870a62 0xd5435244818b2e 0xc3c1888c5704ae) (w 0x14622f3c64b0d0a 0x18761508617814a 0x145231bc8cb16c9 0x17e444a804313e6)) (q (w 0x199604f89208a2b 0x87427a852313dd 0x2cdc6fb44f5843e 0x3f465e46738422) (w 0x19d62eb8df31aa6 0x159a33dc5d71aa5 0x1bb2131c26d04c6 0x379a33ac5e30cea))))))) (q (q (q (q (q (q (w 0xbd464246a785ea 0x1aa6116800e85eb 0x2264328089070d 0x8aa354c0bf0d51) (w 0xc7c0b281630bc2 0x178c6fc82bd0602 0x1f52115c1370cea 0x10ca356c163153a)) (q (w 0x105c55a81cb003e 0x32417e837d01d6 0x8b435641cb8016 0x356a116c097057a) (w 0xf42eb86f911c6 0x72c0268127074a 0x25c15e822b045a 0xc0409b81650cea))) (q (q (w 0x7ca026c5e31bf2 0x46c0e98adf0996 0x64666803d009a 0x3ac2848127003a) (w 0x2406482fd0396 0x17842ee85d7045a 0xaf404b83010456 0x19d409b816302ca)) (q (w 0x59a01ec5e31bf2 0xb60648891005a 0x178c6fc86a90ce9 0x3b400f8430809b) (w 0x324016804b107e 0x3ac0d5831e812f 0x2f74216411b857e 0x46c0b3804b0c42)))) (q (q (q (w 0x25c026800f011a 0x19d409b81270076 0x6a401e85e31bf2 0x37e201dc5e31bf2) (w 0xc0c0168097913e 0x178c6fc8675026e 0xcaa08dc03b007a 0x3b4017801f124e)) (q (w 0x324016804b107e 0xec08d8127012e 0x178c6fc8675026e 0x3245f8401f807a) (w 0xd7c218402d88ba 0x1174016804d01da 0x37e433a8137156a 0x12aa016c01f0bc6))) (q (q (w 0x28cc452402f8bae 0xcc53c82bf0356 0x178c6fc8675005e 0x2292017c02d003e) (w 0x117453c802d1146 0xbc6fc801f01da 0x4dc33a85e3009a 0xe6441f8430805f)) (q (w 0xbc0fc80c90686 0x7e33a801f005a 0x279a016c1031b39 0x16846a986f1156a) (w 0xbf419585b5106e 0x7c2f18df90132 0xb4007402f8cea 0x7c04a85b5005e))))) (q (q (q (q (w 0x7e2f18df90cea 0x7e00f85d70df1 0x20fa016c83f1359 0xbe4d683eb15ae) (w 0x354a019c3ef1361 0x159a01dc89314b2 0x22c1e9845f137e 0xfc01d800f07de)) (q (w 0x7c2eb81371126 0x1fc356403b8cea 0xf615e803f001e 0x2c7c075826f063d) (w 0x178401e80650032 0x4dc449803b057a 0x7e33a801f018a 0x7a01dc9610dbd))) (q (q (w 0x1d4a00fc5d7106e 0x118c01ec0fd01f6 0x35400f81210097 0x4dc06a8135004a) (w 0x19602484fc809b 0x13400f80fb14ad 0x20dc2ea8b5680ff 0x35400f80650117)) (q (w 0x7c0454095809a 0x1fc3a9408b809a 0x113c264897680ff 0xfac22a84a708ae) (w 0x2d5c2ea807f135a 0x35402680950116 0x7c1ce404d803e 0x22e00f813e80ff)))) (q (q (q (w 0x24cc1074095809a 0x29ac69a4097841a 0x11642ea86f9106e 0xf8437f4095812a) (w 0x13404a839c8133 0x40409d404d803e 0x1344594095803e 0x3b64da832a81d7)) (q (w 0xb7a06fc0df1305 0x3ac3a940fb817e 0xe02045c08b01d7 0x17544528ddb0932) (w 0x1164075801f0506 0x25444e408b8116 0x3204141808b0132 0x22e026801f01d6))) (q (q (w 0x2bc40778bdd0241 0x1164141800f017e 0x1fc026801f026e 0x22a03fc01f027e) (w 0x7c141807f0206 0x3c045810d003f 0x22c00f8109009a 0x1360648998803f)) (q (w 0x287a03fc09f00c9 0x24c0488357071e 0x12d45d8894d0b16 0x1b0407280e70972) (w 0x190c31e8601112a 0xc2d3823304f2 0x1b7a045c44d0542 0x336c36f409185e6)))))) (q (q (q (q (q (w 0x9f411985588127 0xc3a04ac1711a92 0x4c4e840bf85ba 0x39623386de8027) (w 0x368c54785b910dd 0x137c34340e78552 0x3be69986de81d7 0x40636f8cd51c59)) (q (w 0x1b7a081c475001d 0x38b436f411b86f2 0xaac11081c08243 0x59660986de824f) (w 0xf1c21b843b0715 0x6a652683311846 0x170a0d5c09716c9 0xa741a941c18d0e))) (q (q (w 0xda20e5c76d016e 0x286a091c1250246 0x74e05b81259192 0x7ce61185c30f4d) (w 0x6aa0fccbd515d5 0x290a0d5c1890c6e 0x21e2638049010e 0x2a4c04383130691)) (q (w 0x131c0c488c709ca 0x62600686c2810f 0x27c05b80490dd1 0x83e27c8834841b) (w 0x1fb458181cb0f9d 0x88625886f28397 0x8ae21a83871c45 0x6b2116c04f13a9)))) (q (q (q (w 0x8b20d6c3870682 0x2261c38089086a 0x8b61e385e70a7d 0x22220d5c1ab0dbd) (w 0x28fc35d426f898e 0x9bc36f8de3057b 0x4a43bb83c70d86 0x9bc36f42f38b62)) (q (w 0x1bac17984048603 0x83426f880c85e7 0x1d641ee83038d86 0xbcc2d88c4b0f02) (w 0xc7e2588c4b0442 0x1f0c3b0829d0605 0x312c25882f3063e 0x62662581890442))) (q (q (w 0x8341a942218082 0x1d641ee87770456 0x3411081890f02 0x62636185b11896) (w 0x1baa110c5370255 0x2620c4c6e50312 0x6246258129001a 0x14b447540998d86)) (q (w 0x60c3338167036e 0x12da0c4caaf02d2 0x121a115c3c10916 0xa8c2f982f3888e) (w 0x22542e642a38456 0x5e1e38651002e 0x9ca116c6ab0459 0x27cc2e185b719da))))) (q (q (q (q (w 0x1b7c33f868f0d96 0x14d43c084cf010e 0x137c0e042738f06 0x1d641ee8d431b46) (w 0x1ba4711878304e6 0x320404c83f70ba6 0x2ef20e0c7770f02 0x21fc439836f0ce2)) (q (w 0xf1c0948de30436 0x83407585cc84e7 0x13bc3ac83dd0dd2 0xf1c13986df04de) (w 0x1e043bb81c10efa 0x3ae64084c70132 0x197427984070b85 0xf141e0882b0d0a))) (q (q (w 0x4b44ea860b1002 0xa9433986130d42 0x10f402e84cf0526 0xc320e0c213042e) (w 0x192c2c4858b0346 0x182c40083c51056 0x84c0e0812d13aa 0x1b7c02e843d152a)) (q (w 0x3ac26786f7010e 0x174c1fb86e90a6a 0x286a043cc810132 0xa7426f81a38c16) (w 0x350c48887930383 0x174c1fb86e9010e 0x21e0758c810132 0x9bc36f89751529)))) (q (q (q (w 0x9ce04380eb1902 0x2fe32580bf0459 0xb6c11a829512cd 0x87410f86a10c26) (w 0x10dc48a80bf09ea 0x27b454c860d1002 0x24441e385b51436 0x142c267876b0fca)) (q (w 0xf1c4f6421d865e 0x1ba410e843d0de6 0x350c04c84c7013a 0x21c139809d0dd2) (w 0x3ac64084c70132 0x21c2e98bae810f 0x9bc6f786de843b 0x68c37442358f96))) (q (q (w 0x183c04e820d09be 0x1f3410e82350ec6 0x131c04c80eb010e 0x174c6d740879902) (w 0x19544aa8a4e81d7 0x68e26380490102 0x9bc36f82cd0b39 0x225472085cc843b)) (q (w 0x1e9c10e8a810ca2 0x3ac0d186e90f46 0x21c04c87710f3a 0x10f4110421d9902) (w 0x389c04e820d0dd2 0x3ac3d1821d0eba 0x131c04387a70f3a 0x33ea043c0991902)))))))) (q (q (q (q (q (q (q (w 0x22c400740eb877e 0x131c4168a2d041b 0x26404380451902 0xefc04440878dca) (w 0x21a044c37b1152 0x584635421d8bbe 0xf345498c63039e 0x27d40078377031a)) (q (w 0x9bc2638ad30346 0x21c10e85d512aa 0x73e64084c70132 0x8761f388b10385) (w 0x1b8211ac4df0c99 0x175437189110382 0x131c04e86e91a86 0x21c04c8c81039e))) (q (q (w 0x21e1048bb70dca 0x1f9204cc4e50dbd 0x121a0e0c5c303e6 0x8ac4f9865f088a) (w 0x2ce059812e839f 0x27b400783bf128d 0x27c1c384351616 0x125422a88da84df)) (q (w 0x21c53442738926 0xc0e4128ade85b7 0xe82139c38704e6 0x57c2f9865d1b1a) (w 0x2464147415f85ca 0xc7e06c807285cb 0x1c1a1a4c5d30df1 0xa4c15482e5018e)))) (q (q (q (w 0x245444a872286a7 0x193c32884450892 0xf1c2748d2f1492 0xa3c120809686af) (w 0xd7e06c8187108a 0x2f444fc8bf50b7d 0x25a0c3c009030e 0xa42172c2e51232)) (q (w 0xb9648c82e50482 0x1b7a1b4c2411a39 0xb2c28c437986fa 0x125c25341db83b6) (w 0x14440ca80ec86fb 0x258c16c819b06ee 0x88c69784c9119a 0x1b8404e89ad136a))) (q (q (w 0x143c25e419587d6 0x29641af419b9602 0x3b2111c83b000e 0xc7c4fd82fd1c6a) (w 0x18d43d386b7000e 0x88c36f8def1c66 0x4a41f586f306fa 0xf1c41d42238082)) (q (w 0x19b43eb87e519d6 0x17321afc12d0c1a 0x1a14020883b1aaa 0x1ba41af838b9002) (w 0x14da1afc12d0446 0x20ec003854f06a6 0x1e9c3d18e330dbe 0xd7e020812d06be))))) (q (q (q (q (w 0x61c19886610e2d 0x27c09541878fae 0x1c0c3838b05ca 0x13c02e86df1076) (w 0x27c1a98220830f 0x20ec17280070a9e 0x36e402087a30f4e 0x1ba41af804f030e)) (q (w 0x1b8c09480410446 0x1b8c2d785d30de2 0x36743a98c8105b6 0x7be0f78732830f) (w 0x8863f281c90f99 0x6561f5897d0329 0x76c3bb81c90ef9 0x88414e8195013e))) (q (q (w 0x4a409688010c96 0x88637083eb074e 0x308c21a847b0701 0x38dc38b422398ae) (w 0x27c05289ad136a 0x88c34786110256 0xdf41f587e50f9a 0x1ddc111877c85cb)) (q (w 0x1a140ca809f03b6 0x4a41be83a70c96 0x2cd20cac6e1053a 0x10cc4bf89630056) (w 0x2004095809f136a 0x17436f82e5032a 0x2741be8221009e 0x6561d383eb0dc2)))) (q (q (q (w 0x1e043b58d7b03b5 0x315c3e94221830e 0x76a172c43d10da 0x17543bb87630c1e) (w 0x19e4342822105ca 0x350c095860b1002 0x61c16d81950dd2 0x6562e98c810ea6)) (q (w 0x7be23d84a303dd 0x1b7c0348c071ab1 0x20541ec81051c66 0x108c0278c0680d3) (w 0x1a640a83d900d2 0x1a424b81ef0f99 0x2dc50d860b0cf2 0x1dac3d3842b0dd2))) (q (q (w 0x1c1a0f7c7810fca 0x2944d689b51c6e 0xa743b881db013e 0x8861f586e10856) (w 0x1dc47138d4303b5 0x97c57443538eba 0x16cc6e68d2f0622 0x20ac3ac83dd0efa)) (q (w 0x97e400864b0c16 0x11ec24b85c30ec5 0x182c33c876900d2 0x1a609588010d0a) (w 0x97c034829d03b5 0x11b464082db0256 0x11ec63440698a16 0x1a212fc5c30b9a)))))) (q (q (q (q (q (w 0x88437483531a86 0x1d4c0c3819503de 0x1ba2034c5d31902 0x274119829d13d2) (w 0x13246e780031bbe 0x7be3298690832b 0x128425a871f0d1e 0x1f3c1bb8adf08f6)) (q (w 0x26b421a8459107e 0x2dc05286e90e32 0x1db414e81db013e 0x65403487830fda) (w 0x320416d8753030e 0x262c1dd40699b62 0x72c37441878772 0x72e41f8988832b))) (q (q (w 0xa2c14782411891 0x2edc03486e483b7 0x8863e880698412 0x87e14c821f0621) (w 0x36d202cc0590165 0x36fc21740b3831a 0x2dc03286e885b7 0x123c54c4353813e)) (q (w 0xe1c228864886bf 0x276c022826e86ef 0x215412f426f87d6 0x9cc13786ec86fb) (w 0xb6e41f82da8703 0x138a1c5caf71389 0x19641954399865a 0x1b1a1d0c4c7043a)))) (q (q (q (w 0x72a1d2c3bd1682 0xcac19b883f01c2 0x72e4f289cb01c3 0x1efa016cd110059) (w 0xee63dd87c3194a 0xef672581bf001d 0x25ec1b9839f15bd 0xf161df84fe873f)) (q (w 0x2721e9c3ed08f9 0x149a04ec2231142 0x20421f0c67d0c8a 0x17ca1fbc435070e) (w 0x341c0074407852e 0x4e1988012882f 0x4d2216c24f0ac9 0x62c36f442f8052))) (q (q (w 0x5f60be86de8317 0x1b2038c1f700e1 0x71c36f406d83ee 0x17e02f86de838f) (w 0x1b7a0bfc17f0dbd 0x267c36f444592d2 0x11264b586de888f 0x2ae2228c1f713bd)) (q (w 0x7dc510445583ee 0x117647186de88af 0x1b7a233c1f713e9 0xb1436f447d915e) (w 0x121e0fb8b66858b 0x1b7a245cbc70dbd 0x2f9c36f44939792 0x12665a686de892b))))) (q (q (q (q (w 0x1b7a250cbd10dbd 0x2a2c36f44a7968e 0x12c60fb8a168957 0x1b7a272ccaf0dbd) (w 0x32ac36f44f397d2 0x13f64ac86de89eb 0x1dfa27fc1f718d5 0x7dc15c450f83ee)) (q (w 0x14460fb882c8573 0x1b7a293cb3f0dbd 0x7dc05e425b84b6 0x14de48986de817b) (w 0x1b7a071c0e30dbd 0x7dc06843a38746 0x153e63e86de81a3 0x1b7a2accbf90dbd))) (q (q (w 0x30a436f459d92ba 0x97612e86de8b5f 0x1b7a2d9c9390dbd 0x12bc36f45bf9c5e) (w 0x179e60e86de895f 0x1b7a2a1c1f70a85 0x7dc1a84601927e 0x184e33186de86a3)) (q (w 0x172a0bdc17b0dbd 0x235c36f45cb83ee 0x18de6ff86de8c43 0x1b7a0a4c1f70291) (w 0x270436f40dd81ba 0x141628286de8c93 0x1b7a114c2290dbd 0x237436f43138626)))) (q (q (q (w 0xcd619a86de8cc3 0x1b7a035c06b0dbd 0xbbc36f41bf837e 0x198e5ae86de85df) (w 0x1b7a011c1f70045 0x150436f44ef89de 0x33606686de8a83 0x1b7a029c0530dbd)) (q (w 0x149436f445388a6 0x25e04b86de8a4b 0x1b7a339cca90dbd 0x18c36f4675978a) (w 0x49e09386de80c7 0x109217ac2f50dbd 0x76c36f41f783ee 0xef61de86de83b7))) (q (q (w 0x1ba21d2c3a50dbd 0x122c0074425803e 0x1b72350c137197a 0x2a92034c9c300d2) (w 0x12cc212807907f6 0x1b5c33b889518ae 0x13a42c586c10d92 0xfee4e186e480f3)) (q (w 0x12ce0b482111a7d 0x181c354c9370c99 0x270c13a83dd0ede 0x1ab60b8878109d2) (w 0x3a35dc0fd08c5 0x142c23e836d0066 0xcb433b8aa68067 0x29ec4ab868512c6))))))) (q (q (q (q (w 0x1d4c21e837b04be 0x6fc64080330dd2 0x1bb4034896f04ea 0xef424583b08067) (w 0x1a413a8033026e 0x13a449b403387f6 0x9d4215892b10b6 0x10f4234885a88fb)) (q (w 0x225423e86e904be 0xa74303864d0ca2 0x1b8c64085b10de6 0x1bfa12fc03307f6) (w 0x86c3de85f701d6 0x97c3e58b89101e 0xcc1fd829d04ea 0x270c35d87528067))) (q (q (w 0x1bdc034803301d7 0x292407e8cb28067 0x42c1f5800f051a 0x217c259831084bf) (w 0x1b2c16586530c8a 0x1ba421e8dc11492 0xea12fc29d04be 0x97e274825f0216)) (q (w 0x26343478a751045 0x42c1f58223001e 0x1a3c0f7872a851b 0x320414687af01fa) (w 0xf1c0348275037e 0x3a0f7c0330f3e 0x97c0f7863b0216 0x32041fd829d0dc6)))) (q (q (q (w 0x1d4c0348275037e 0x1d4a0f7c6f30dda 0xec4245800f0216 0x6fc0f783fb026e) (w 0x7be37b806904ea 0x1e1c12fc43d0025 0x13a40b88117013a 0x1e2c3c887ff0f0a)) (q (w 0x9d44e1876f0f1a 0x21d416785a8813b 0x20f410d81710d5a 0x1eba08bc6070c96) (w 0x1e7c42d83c70446 0x181c3288895022e 0x1bcc0f780331902 0xcc640809d053a))) (q (q (w 0x45c3e5428d83de 0x27414e828d0f8e 0x2760f780331902 0x19bc3408239158d) (w 0x1a7c34e838d0c8a 0x24242d8803900b6 0x13a40b88bc1033a 0x1e443ff87850d2e)) (q (w 0x270c3b7878d0f16 0xc2c165885e8073 0xcc432986450ee2 0x5c46e087fb0d96) (w 0x1bcc21e829d09d2 0x7c21280390dde 0x142c01981ef013a 0xb7))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1917106),(3,9150666050926625734753),(6,1058472921126355058),(8,435608955238943130092068502454892681674762),(9,2312449739784081361135499582332960),(10,6125540257300004097690147737665578),(11,53337788649276247780010609826286796829),(13,14161666199),(15,1761313),(17,71032915266509249379713071),(22,596758131408097923638817374322),(23,8744743097464490475634),(25,5132063720527578348418472003190839),(28,2676402520823966868091014096912211753424052271),(29,87420973473838),(30,1302685),(32,1695927),(33,1288072926284996619),(34,14698537099),(36,1058472920454709362),(37,123158188515361),(38,968389382498361479),(41,1085494515131858990),(44,10551893424771143294983),(45,42041865998561921830244111100905529399),(47,87420772114478),(48,69823472938063306794721394),(49,1058469619772219438),(50,127008022642802),(52,16644522142),(53,5030631862748276222598611848970286),(54,711647365468045359),(55,113260302033030),(56,927820147581829167),(57,1035928528602734689),(59,12550856861),(60,20106885910747251165523153251834912824),(61,511841506800300719987525046715560516452374),(62,534854176828936409132123234440),(63,127008022347799),(64,1058472920454586482),(65,1103506163989913714),(67,9150643533478849101855),(68,4766938251352914051496491885002783),(69,579392511970517377058615795734),(72,106115422855214),(73,1121523314097201198),(74,7261870192064704909931283600498710),(75,833264898251276334),(76,1040455772025577518),(77,65289853400927223210492040),(78,42041865998561921830244111100905185312),(80,1288047087694585875),(83,15705260215),(89,1044962121572868231),(94,8486344547652093501487),(95,68457675951880885720917222854052151328),(101,102816619053134),(102,71032730817071915744944174),(103,8671010164365583343730),(104,8486470661088258187311),(110,8486434621845811585070),(111,1013428677844263113),(112,968390482010407065),(113,1135036313881370670),(114,9150666051479267237934),(115,309521583406453126157295681561),(117,123157785862177),(118,968390482211733654),(119,96720965417101575888158752),(125,8486470661086244921458),(128,4766829272729370187430001906024479),(129,614090803558139170285428031626),(130,1058466873409659014),(141,8855495628299160141870),(142,8338914727844826472562),(143,5760432135305891039584357900877853),(144,96722736381093845670412320),(145,8154379716069212496022),(146,26296165943667166837727254),(147,1058472369222688814),(152,2029367048982220685326),(153,235859405758615),(156,8634085150472828559449),(157,1008911880251736097),(158,86867928424477),(159,105563720712225),(162,100616656707630),(163,1117019163707097185),(164,69521204589647310141702191),(166,871575682010008341325995057232),(167,1013397337870090382),(169,1013397337601654926),(170,1013416029701980302),(174,118210050646062),(175,479133691218048271657400916156215307010077),(178,1058470170803527726),(181,86743637538542289527496718),(182,4169428075403597389838),(185,963884132261617799),(186,1139528917520367730),(187,4543794599350173914218779511013512),(189,8670811988390463815726),(190,92919940833326),(191,127004935774254),(195,8670938105125566800014),(196,50183488872411938757207944012799418415),(197,127004801294382),(199,10588994101595125514272),(200,299616552525263421529146122272),(201,71032878246906565814698030),(202,343045836467964948128630038488229240635423),(204,1085491219147604110),(205,279806791481530298336880934944),(207,20605326087138375573040540156894117916),(208,127006882013353),(209,1058472920723677298),(211,833266547921461383),(212,479173070185680136428511368532915827367968),(213,1040432129304018990),(214,1058472921126330575),(215,1058472918575571058),(216,9150666051479267647654),(217,1751943688910684175),(220,960732746783178471124440047654),(223,8671005642624014049326),(224,871584749913088770774127009824),(225,71032915243979706371031154),(227,102815813951534),(228,542281209981927381692559122446),(229,76473229078271665967931506),(231,123323420671536547729367072),(232,96767157788718),(233,3209981194295308451871),(237,6789226072424991047726),(238,4612122915974116999197),(239,710640149700285549333606301718),(241,129206173704365),(242,765690009562390577),(243,842273747243212914),(244,86446092236734625036640287),(247,5132063720527578348418470592831534),(249,871584748658291338996532043808),(250,792352958149339777467081490464),(251,71032915284523648157630511),(252,26296202859673312393682958),(256,554655172754509353296666787871),(257,7464223873909382567510261274902572),(258,2398328957551801262094),(259,8043645193034236928064),(260,1843386),(261,255044967754003262176997089294),(262,1058472915287195762),(263,8892389116447519457394),(268,123155772538913),(270,71032915284526946693070962),(271,11806425149669825126432),(272,12886425631),(273,7139990078500473355283763900833824),(274,864793941785714721),(275,614089292400855664595276783768),(276,76170997641370311213563950),(277,12987070831176561827872),(278,68457675951880885720917222853313921056),(279,3023159),(282,97024819964834275916177430),(284,11437373171306787553299),(285,11437499269896189689875),(286,5030631862445970836595770831593519),(288,100617462112370),(289,15705006261),(290,1040432681274720302),(292,102816619585650),(293,100617327632498),(294,102816350888050),(296,6936818044912748806259),(297,41210936224587150240700897138117329011),(300,4612122915974116933661),(301,1085468126920122414),(302,842273747645947950),(303,2454453843504228103284448656056352),(304,2454453846526542553223684694417430),(305,115461137539186),(306,116560246309013),(307,1017933926738862194),(309,7969808679346279465096),(311,571994494771501847447356047391),(313,8523409192380924551282),(319,1116998273120755879),(320,1121499123901980838),(321,105563720744993),(322,9150643533480057020530),(324,127243907144476693860114454),(337,58488567355921001171205125268318715929),(341,1581239),(344,138553096077336),(345,871582331471207838678326116464),(346,11437526309087280939033),(348,8486470650642897723439),(350,18777313059522759498007223687528570894),(353,1116998273120780440),(354,70730204160225929273098286),(361,76171182131347190535807111),(365,8523382168583398432918),(367,8486470661086043594866),(368,5111761499046967536049118888984608),(369,1135012671697158205),(370,58492968992901483835211836577024311318),(371,1842040971433844776),(372,8338910223695779127410),(373,1017933924859535474),(375,1040424983082360878),(376,869297544567799922),(377,1010265462141119302712112185369),(378,8670839012187721408558),(379,1053963273782313099),(381,128655746375744),(382,118210990121095),(384,74962256311735307723489326),(385,68010194907122953115787378),(386,1121499123834781831),(393,1085494518957006894),(394,37221467107853044957138850601087918112),(395,34155733450810477121011761),(396,1135030263950172253),(398,116010826260627),(399,8486470648441726771297),(400,539799891397641040372542406678),(401,220457719136328),(407,3579060206902842753046),(409,98531328466168114862940166),(410,8523238035801391841326),(413,581901340000755290431814746247),(415,2398324453952106733582),(419,2373319253934111589753369781477423),(420,1974396),(421,255039526444008785631066185753),(424,69520134538887691735285807),(425,1040394189776609303),(427,1382810917751983999916422046837730521983148064),(428,986406529921523826),(429,279803768244540444497489870862),(430,8043600154838469697559),(431,37782510891613025818877974),(432,76171477238713925323776114),(434,517519691585273118271856623762),(435,9150422813657874776121),(436,824258247879999602),(437,136355549880457),(438,1139545409791606890),(440,1058448726903808046),(443,9187518998432672448654),(444,968387729405567022),(446,4766908537161725260207902129643542),(448,69823546725036846611693599),(450,139101106733120),(451,127008090284239),(452,2454367173192523396179511424000022),(453,74962071826276326110314610),(454,13245271208861257801798),(456,307044495029346623428428890164),(457,1116998272919207993),(458,15200626076826045120544),(459,113813212414094),(460,127558852329543),(461,129207784546474),(462,123158188507169),(463,8523382168583600185458),(464,596758131850837812301245366386),(465,1058467422225784878),(466,69520872489714884996612142),(468,1237135),(469,2951834876848168493070),(471,4462672361673624434188937089769486),(473,71031291813405979613388946),(474,127008760848519),(476,886440030384621486984829550630),(478,581901339336528359999671418926),(481,1121523315238363340),(482,12987449133545797451801),(484,279805582297415733729370046478),(486,1058472919313989746),(487,132505379938511),(488,123709286916303),(489,986407080079597715),(490,124258908258418),(493,34759827421229969580310534),(494,9150449853955188408377),(495,1302643),(496,103669853607938883508887577),(498,118211795902578),(499,120410819158130),(500,569514684466311547505743290383),(501,120410953375858),(503,118211661160562),(504,120410684416114),(505,14429347855),(506,963886882650996851),(507,74961665925839760250421337),(508,846779546632380530),(509,1523776),(513,1843324),(514,119860593377358),(515,15089693387712696221721),(516,6957173539756478022558477596229657),(517,139101979623539),(518,1008911880251703329),(519,1103511116020621519),(520,138554170146880),(521,76170591641860601671319613),(522,8671010155020405497970),(523,8670956117324985417866),(524,119310904819827),(526,846820507706706249576388157522),(530,704545),(531,1121523315909517519),(533,9335110967620418527346),(534,73752813762583294704238706),(535,896304297448423559),(546,103915459821614),(547,1058437182568620078),(548,93469830922286),(549,15052980064444113051673),(552,7674777888648898789423),(553,8006855318471955243054),(554,8560329705972183662639),(555,69520134538887692943245359),(557,136903762043084),(558,1062978718233223214),(560,123709622419609),(561,123158188490785),(562,299615645498780756036223762457),(563,8670987639222432776239),(564,299615645461891771489036132384),(565,1017931725836279922),(567,436899197472727065),(569,842273745229897842),(570,74962256293718160435232903),(572,542281209391555010140188172302),(575,76171477279255116050219122),(576,131957033476273),(578,1135030266030686301),(579,8523413684433464639535),(581,720663361822449710),(584,37481017365051000920539164),(585,846779546095403054),(586,101716235460654),(588,71032730812578761746235438),(590,130869429999517199419834399),(592,824256598612434990),(594,963870386419859479),(595,936862535235395630),(596,9335110950026084720754),(597,71032472544640482080079918),(598,132504104607790),(599,986392234793762862),(600,8486331036855090610223),(606,34155733468823776722993184),(608,9334894774494520754291),(611,129208120270962),(613,15436898419),(614,15705333875),(616,15704932439),(617,13208413754460270772294),(619,31435871654537908059422734),(621,9150449851754554531870),(623,127247965455200005283831830),(626,846779545893888046),(631,594282251772267059997515333678),(633,842274846687969326),(634,986391134543888430),(635,33853797202363193859080249),(638,1058470169058304046),(639,8707921672960638025775),(640,6936818045460558168178),(641,9150666052579047956630),(642,9298240006267967332398),(646,1917111),(647,69520134534365949092315183),(648,8670987648569691291695),(650,71282305685716634040921000708099268631),(652,2066283061724913590294),(653,1400686012351053880),(657,37480722275694266527842348),(658,8523220008206661992494),(659,932356186828791854),(661,299607786041985620508739362830),(663,138552827338838),(664,1117015867454496920),(667,132506922868782),(672,72846451511323793389076526),(673,7674777888648294653999),(675,1135036313881682090),(679,1062978719843835950),(680,74962256262174271748923560),(681,2454456322406842629050850762940448),(684,1139539913509019694),(685,463043376061025054576750100511),(686,134705409581170),(687,9335110967620351402099),(688,124808731189362),(689,134155586912370),(690,134155586650226),(691,134154512908402),(692,869293696008683566),(696,9150666030035837517881),(697,139104933027954),(698,3210102802481504583711),(699,7084369466306188484638),(700,1974336),(701,29319661219454987001913369),(702,931005871429635980159749652510),(705,15101018227),(706,11812298798),(710,123153624596544),(714,75263971167721363864731762),(716,1121524412870746278),(717,968387731620216967),(718,9335137998015013806126),(723,1917043),(724,279794095989347741577211330592),(725,279803768576604373966018437152),(726,299615645461932312132623532057),(727,1058470171138678830),(729,1085494515199189038),(734,888878731603387024313852297264),(735,1040445324785672238),(736,9298240006267967348906),(737,12987052816778924843040),(738,1040455768535589002),(740,103366957998188231465033759),(741,38386042735230309766233806054984925231),(742,12987052816778589241376),(755,72844680538322124657705006),(756,100615985488010),(757,213308745809960),(758,34456525915544702910005266),(759,1823983689688825871),(760,224851335921670),(761,224853617901608),(762,41210936217157393979016444960349552672),(763,34155991687204313848217632),(764,3514655),(765,3547439),(766,72542632938294329328525326),(767,2292130182306663800595177550299156),(768,932338592495321134),(769,3547417),(770,3416349),(771,11806425149669892284448),(775,9150593972441799458873),(776,3547423),(777,71031734548761351438811182),(778,218256548134952),(779,2066283061724913590297),(780,14757953768000712294458),(781,195166803951656),(782,4464359791307155300377),(783,3186983),(784,579425459663898571157533876270),(785,3186987),(788,3350827),(789,19647258394225192691089440),(791,3481903),(793,581886831267435274867204833414),(794,8265069173412978876431),(795,70729023383936185790447662),(796,1819518576525467666),(797,87420772081710),(798,3383607),(799,3449143),(800,31435871654542306642878486),(802,3547447),(803,8194254430216298598464748829982734),(804,1040432129102463022),(809,3547457),(810,1017933926738837618),(811,1843418),(812,1085496717980950733),(813,3318087),(814,222656742391880),(815,224306009833544),(816,8523238035799512604718),(817,1053944578527313966),(818,57127316186261854995341326),(819,11142342363015744405542),(820,34156139261164601313984526),(822,3481935),(823,3514703),(825,1040437628204556334),(826,720663361621123118),(827,3383639),(828,3449175),(829,1786049),(831,1950102072515100703),(833,279803768724178321057532600345),(837,279807093454708262015361998880),(838,103915929870504),(840,11806208973589243494429),(843,8486466157489234174016),(844,3449191),(845,1103499570611110003),(848,48060557371433925483020321),(849,10994750418568285085706),(850,36271648864101102483046444),(851,12953559197),(852,794794079433583558814008270886),(855,299615645646426766220542205984),(856,255041945181199821217651351566),(857,1099002566443196530),(859,41210936217151951820151936521968410656),(860,8855364983772758269967),(862,299615645461932311582196629529),(863,8302021239695461113970),(865,15705260218),(866,34156139261156903793066016),(870,124259646742642),(871,124259109585010),(873,8634058125577939419334),(875,3383631),(890,136352328237113),(895,123159933567072),(900,4340945741489597362302450498011150),(904,138554169819160),(906,138548666589208),(909,9298194960922890854439),(914,1020099166546597742856454406176),(915,1058470170803470504),(918,8855473096552094556231),(920,463043376060961994285355622414),(922,911198830801286066893874798640),(924,9187514494833447780466),(931,138554169868318),(933,279805884528870633537433624608),(943,8486186877128538316823),(953,8265105217604838694970),(954,15705006227),(957,15704998013),(976,138554170261582),(978,792357796324581029851909455904),(982,1117015867252736089),(983,871584749544235018415329902624),(984,9150666047630171045977),(985,1695798),(986,8486322015906839584791),(990,34154552733070276633559054),(992,100616522227758),(996,138554170409056),(1000,2039994),(1005,138554573144176),(1006,8855365002462174257199),(1007,138555110015096),(1008,74961665925842512922214550),(1012,54103894787536067051593742),(1015,105560699969583),(1016,106390084357094681826557981),(1017,12322934001327489499206),(1018,14832836817),(1019,1117024664621293735),(1021,36573843430029008950460454),(1022,3383655),(1023,8855365002463449587776),(1024,3383583),(1026,176473763995670),(1027,8855473083357954695207),(1029,10134569094),(1031,9150621011627119288416),(1032,9150621011629736509529),(1033,69518842983037269615321177),(1035,9150666047626010296409),(1036,207260089573398),(1037,1058460275534192779),(1039,1058466322847948881),(1040,15167807602),(1043,2941215),(1045,3449209),(1047,138554170064950),(1049,131956026589296),(1050,1058473471284658290),(1051,2064499),(1053,2072672),(1054,3383599),(1055,119311441690777),(1056,279803768576604364068803043350),(1057,1950106471098482719),(1059,36573843403009611417452576),(1060,299615645461932312132019552281),(1061,1917087),(1062,1044962120431624238),(1063,14206428078128464511811598),(1064,842271545871089778),(1065,9298023790046486437952),(1068,14631256184),(1069,126458468450406),(1070,1040445326731919498),(1071,11437526296992653131814),(1072,36574286084320138245832736),(1073,8486322022506594091054),(1075,1544765462204956694),(1076,299615645461887276137289482254),(1077,36574175471421784959868953),(1078,103367622153040725921095702),(1079,36574286124867380379582496),(1080,1364638519540318239),(1081,238046415151118),(1082,11142297321521979711530),(1083,1135043461982617785),(1084,69521167673662056447795350),(1086,118211527385238),(1088,1771099123350495289358),(1089,10551974489564368805902),(1090,2040042),(1091,85772108046369),(1093,9150296712868308394014),(1094,1139543212648317130),(1095,19647258394216945615552526),(1098,3514721),(1099,12618117929805699014681),(1100,1058472919582457970),(1101,3579078221848289452046),(1105,12550643846),(1106,16913219770),(1107,1121496924475826326),(1109,74961333740315296645193758),(1110,932333094467477639),(1112,129208119615602),(1115,240186664156269352916145717279),(1116,19647073926779507122053142),(1117,26599578080273431238426646),(1118,195611453197918226425913270294),(1119,2810143),(1120,3247018808625517027350),(1121,3088727),(1126,139103053766856),(1127,9150593984536427307062),(1128,7626800098753644282063944331755574),(1129,1008911879848075288),(1130,103366643826827),(1132,1589806406616612896),(1135,12550660230),(1136,911198831170329078187952701488),(1140,1139547610090455154),(1141,1062978720179241074),(1143,42041784819369028507202486142413168672),(1144,1058472920119394418),(1145,1085494517078237230),(1146,23879015370789649801011222),(1147,277330306866150151540777033775),(1148,26599578080260235488075790),(1150,1916979),(1151,127005875298350),(1152,9298167939323516395550),(1153,139103254593569),(1154,8486340029205837258813),(1155,1581110),(1157,19647110820264355939139598),(1158,14832533653),(1159,14508844000472858901004302),(1162,3481969),(1163,9003029041347177382002),(1166,131956429463761),(1169,1040445877024571527),(1170,8634058125027579117706),(1172,1116998273120780461),(1174,968387732895285383),(1175,2676402517830830543467554402369686920184979478),(1176,113812742193233),(1178,1058449279075876910),(1179,1042382087290659613793833115686),(1182,13872496542762679066649),(1184,8671010166567827783815),(1185,9150639008432972570679),(1186,19647258394225192691040270),(1188,4464580488031405129753),(1189,1116976274834137143),(1191,13208332681418425950255),(1192,1058448728111824942),(1193,12987489698378708353056),(1194,15772434571),(1195,1058466322848465038),(1197,931005871429744064899861381174),(1199,7261716728910819167369514036420638),(1201,1139531116342493384),(1202,1445686270402904086),(1207,113810124955694),(1208,9150296712870456139806),(1209,131954280636463),(1211,9298276030116244635762),(1222,118211594215559),(1223,1121523313090437255),(1225,131954281717937),(1226,123709622509772),(1227,7084297404314104045593),(1228,968389382498336903),(1229,1098993770350174322),(1230,1612345298024603689),(1232,38219483530618670629929661365341126678),(1233,842273746773524594),(1234,9334998371030180708458),(1235,8486186851289478258712),(1236,29319845722916825407553568),(1237,101716906573991),(1238,986407080079573106),(1239,8597025012095827361942),(1241,76171477279255118197964914),(1243,36572404367797585294180384),(1244,118761685377159),(1245,3247018815222586794006),(1246,118209782145162),(1249,1581242),(1252,100949475365906288218857486),(1253,1139534964968824946),(1254,16926990841650492131688462),(1255,11806479192865420607517),(1256,29319698144468883111936022),(1257,9150449855604658192552),(1258,3579064711049474465806),(1259,123153624793184),(1260,4206335084793312657414),(1264,13960339595),(1265,1139539913509396685),(1268,3209985700644520198175),(1269,26599578134303431016497166),(1270,3579064711049474465814),(1271,13577312604388730871887),(1273,12987052816778052313120),(1276,100616656593031),(1277,968391028141899890),(1279,8523233532200489115763),(1282,968387732626915470),(1283,118761685926023),(1284,114363102478471),(1285,968389382498762887),(1287,34156139369260888311283782),(1288,1040455771018895529),(1290,1544801199621603384),(1292,123155906756641),(1293,1288077325875019807),(1294,554652149554246349471216975904),(1297,74962256311735308865028210),(1298,1080987070435565772),(1301,71032952232058840738758770),(1306,896319142465953906),(1307,1058466873409683661),(1308,138555109621880),(1312,871610736541923756916582121486),(1313,9298276030114432434290),(1314,11437373169657520209951),(1317,8670983144970466771151),(1318,100949475365906288218857546),(1321,2292152473388800892537029227970585),(1322,113809051148334),(1323,105563586494497),(1324,986406525491798130),(1327,299608391316660265001536274438),(1328,1950094376806318112),(1329,9298240006267967611082),(1332,1917114),(1333,986407080079450226),(1334,824242854582960266),(1335,8523224525001234464906),(1336,120960976576587),(1337,1099002568590942322),(1339,64987511270063823201181838),(1341,1058466322848489614),(1342,842274297670066290),(1343,846779546565165170),(1345,842274297670320242),(1346,1139534962686836850),(1348,972895730301067417),(1350,132503030833198),(1353,127008761258150),(1356,3579082725447983947798),(1359,118207768879242),(1360,1139534963089514610),(1361,571996609764109550677863374870),(1364,55916988589755603762937888),(1365,1008911880117485601),(1366,9298176929482153582706),(1367,9335110974215340597362),(1368,139100906021032),(1373,194065950040078),(1374,8338910223695174844530),(1376,1040450275608289415),(1380,76473598062703732787036274),(1381,9799065734),(1382,842273747645841542),(1383,842273747646120104),(1384,968374537346556018),(1386,12986944727088460570656),(1387,130306826453197),(1388,1099007517198532722),(1390,116010490347654),(1391,990912328974811250),(1392,1058473471284396146),(1397,10551929453568162258958),(1398,71032915262005098922950770),(1399,14698373254),(1401,91277921235013572783104045),(1402,1008911880318771233),(1406,8486430102296889712670),(1407,14508844018487257410486286),(1409,9298276029016866521177),(1410,8375772172352155369586),(1411,12987642858157554401312),(1412,1974490),(1413,127008023109779),(1416,299615645461932318730632953888),(1421,113647623771502378138214455),(1422,96718677764131256539545629),(1424,824246703410585742),(1429,8855364983771751915550),(1430,968387729405624455),(1432,279798327561762288056119066655),(1445,71032730812578762820239498),(1447,103366643761299),(1449,972895730300936330),(1450,571996609764109550677930729494),(1451,123158188458017),(1456,6125438744705404038538038238920710),(1464,1058470171944542378),(1466,164380478373928),(1467,279794095952418218034696757270),(1471,127008760782983),(1476,8486511180284925698087),(1477,2064618),(1478,1040445877024710791),(1479,74051170959814380025741344),(1480,86866720579599),(1481,113260301246479),(1482,138553096405056),(1484,138553096519758),(1485,138554573013104),(1486,123159933067360),(1487,138553499271264),(1488,255042247670909137507758366745),(1490,279805581116675472230868787222),(1492,138553901924454),(1494,138553096323126),(1495,138553499009120),(1496,12987070831177165439005),(1500,26296202859679909463449614),(1501,138553096126494),(1502,12322934001327489499150),(1505,7600923336362504347663),(1516,69520872336584250657857686),(1518,109412682375302),(1522,102816753819818),(1525,9334894775044209459368),(1527,995415378779332754),(1529,100616455315603),(1531,1139539913509134509),(1533,1135026963334570077),(1534,1008893736698773562),(1536,101717107900569),(1537,102815948431406),(1546,108202698242195238399959087),(1547,932338592495231022),(1548,65289927304997658451706002),(1552,129758144512139),(1553,12987016787981905813536),(1554,13577348635934797389872),(1557,138551350943808),(1564,981901830581215370),(1569,1117015863091470423),(1571,138551351525440),(1573,1785971),(1574,8892344068353730928655),(1576,8634058125027780444298),(1577,8855364996965891448886),(1578,7600878300365559554063),(1579,12987016787981637378080),(1580,1044962120432017454),(1581,933474495296642634549762899982),(1583,96768432914478),(1585,9150666051479267508390),(1586,9298276032309361516649),(1590,6789226065277897228334),(1593,981871590655582346),(1597,96723215973969593341706272),(1600,1523827),(1601,13872496542763753201720),(1605,1914091971019407408),(1607,74961887183172657987985472),(1609,6899911046515666509959),(1615,8855256894083166642233),(1617,69823804974949733793865862),(1619,968375087236694151),(1624,8486430115490425069607),(1626,126447528566823),(1627,126456051392551),(1628,65289927304997659861041304),(1632,1040450275608043655),(1633,9150620988537844391975),(1634,279803768724178316658479456278),(1639,129758144315531),(1642,1445703312832987167),(1644,11806425149670160719904),(1646,6899911046515666370695),(1649,23878056036510077672480790),(1651,279794095952431733781381193750),(1654,1824026575072108616),(1655,747805852612901954708832616486),(1656,86441110935733452277014553),(1658,1040455772965273639),(1659,1040432681274515591),(1664,83566574952471),(1665,1499200),(1667,1058466322915647623),(1668,8892389113697330872488),(1669,1139539912234213546),(1670,1085496716705767594),(1674,11437733493362508881970),(1675,1751930493697449994),(1677,100065758928919),(1681,129207784521867),(1683,7121285482350571135129),(1686,131954281685039),(1687,11806461178467179749408),(1688,16913350874),(1690,1785981),(1691,123159932985440),(1692,128656686399566),(1694,129205167022126),(1699,96768433111086),(1700,108202661326189092844003375),(1702,1288129554824822815),(1703,136345952133207),(1704,106394770402078992993280032),(1705,2064602),(1707,106114953125934),(1710,102816485367922),(1712,842267148361449518),(1713,100065759207481),(1715,1085496717980688557),(1716,10551893420373096783894),(1717,86441406191725022686732313),(1719,9335110971468507898056),(1720,136343804387383),(1723,1917146),(1727,132503030800430),(1729,279803768724178326555627741209),(1730,9298239962829606625341),(1731,995415378242396298),(1732,279803768724178326555694850080),(1735,14315218390085811142728),(1738,2064475),(1740,138555109884024),(1741,138553498427488),(1742,2064570),(1743,138552290164795),(1745,37783396393906147640672288),(1746,238046415151126),(1747,106114751733806),(1748,119857371906183),(1749,792357796324418850233786949664),(1750,138554572750960),(1751,138552291049550),(1753,96768432947246),(1757,93469629595694),(1758,91282754745906970233266218),(1760,113643491624268673533354039),(1761,9150512902143969075257),(1762,1040430481513177223),(1763,195611453197918226425913270297),(1764,1058448727910498350),(1765,10552249226735435120654),(1767,136355146842232),(1769,86871888371745),(1772,238054870876174),(1773,16913350842),(1774,74962256293718160435380270),(1775,128655344189494),(1780,138553498271835),(1782,8486466127797655748697),(1784,119859250921496),(1787,1040432681274703918),(1788,123155906789409),(1792,9150422813660022513722),(1793,8486367031562886520896),(1796,9298275991627162722397),(1797,9298239962829606887517),(1799,871584749913088801011032358944),(1800,138554572169328),(1801,138555109081203),(1808,132503232192558),(1809,9150593984536695742522),(1810,34155991687204313848209440),(1811,9150512907648506642489),(1813,12987070831177367224352),(1816,1837521980254511180),(1822,2398324455051618361358),(1823,26297162157928485549760526),(1824,131956429406289),(1828,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1541c6843914bd 0x30543fd80b10172 0x86c198864109ae 0x1f2c5c4879d101e) (w 0xe414e805b0f8e 0x9d404e801f084a 0x1bdc0f780330a16 0x27c21940338ba6)) (q (w 0x27ec0704039865a 0x9ec01c894e80b7 0xe60b8863d0ffa 0x12da019c0331b39) (w 0x110c50a409d823e 0x175401940b1912e 0x2e64e18c468067 0x3672058c3310161))) (q (q (w 0x295400740338066 0xce3e8803281c3 0xdec1698a630209 0x47e1ec8574822f) (w 0x2a8a0cec05b0e31 0x70c70087030852 0x124067809f018a 0x270c04386dd04ea)) (q (w 0x1e040198c81098e 0x9ec117853a83df 0x84429084e7102e 0x308441a8b5502d2) (w 0xe4c214844709fa 0x27c06281c3001e 0x39413a8049019e 0x21c64086dd098e)))) (q (q (q (w 0x18ca117c9c30066 0xa14542808f0462 0x1564035817f02ce 0x1ae26385d301ca) (w 0x1ac277822f10b1 0x21c36e85d50ba6 0x320413a80331386 0x2e3440d8adc80d7)) (q (w 0x15ac1df8ad90aca 0x16ac2c484b90ee2 0x1944711882b112a 0x1ddc30381ef0c9a) (w 0x1b743b783dd0efa 0x174c13a89c3010e 0xcc64084c700d6 0x12406785ca811f))) (q (q (w 0x121a0f7c4c70102 0x27c0608421065a 0xb2c167862a845f 0x1242146c21b0b52) (w 0x170c3488589071e 0x225432586c10972 0x1592167c6430c7a 0x217c11982cb171e)) (q (w 0xa343e587b1059e 0xcac1a78a9302d2 0x16d4236821d13c6 0x7bc37484c70ba6) (w 0x270c04386dd00d6 0x23c13a80331902 0x2b82165c3fb053a 0x19340b4882b1636))))) (q (q (q (q (w 0x20cc37f8607051a 0x174c1fd829d0596 0x1b7403581ef0dd2 0xcc64089c3010e) (w 0x33d2047c08f04ea 0x2164146821d13c6 0x174c3f2878104ea 0x1ac0198c81098e)) (q (w 0x7fa146c9c30f2a 0x5a40dc82390366 0x2fc549883d0c7a 0x8744f18e270656) (w 0x86c146885903ee 0x1e043ca87e50f9a 0x7bc37484cf011e 0x174c4e180870dba))) (q (q (w 0xcc640806b098e 0x2262047c5d504ea 0xc4c10641b39696 0x208400741b9898e) (w 0x38c0dc80e503ef 0x16ac6d740e3898e 0x2ebc374843d1b5a 0x144445241b9853a)) (q (w 0x7bc26380b90372 0x320436e827501c6 0x270c0478033010e 0x11fa0dcc08f1472) (w 0xfc422a8163049e 0x8741d089b309f2 0x7be45280e3098e 0xcc640808f0372)))) (q (q (q (w 0x11dc23341b984ea 0x3410e89b3021e 0x23c07181b9041b 0x131c4e180870dba) (w 0x23e64082750066 0x6e60b484e715c1 0xdac57081a508a9 0x24a44d541a5898e)) (q (w 0x8ba10ec0f304d6 0x5a410e809f10ce 0x230c117423984ea 0x6c427380f31b82) (w 0x10f4469823915c2 0x109409b84c70296 0x8be14e8275034a 0x70c24381330c85))) (q (q (w 0x27c05d80c104f6 0x21c36e8169043a 0x69404781371386 0x320403584c70ba6) (w 0x10b2060c2750066 0x3cc27f80bb1592 0x318c0d8816302c2 0x270c04386dd0182)) (q (w 0x174c0d2808f026e 0xcc640806b098e 0x270c14e8b5704ea 0xcc047801f0716) (w 0x175437b83fb1902 0x2eba05cc0b900d7 0x23c00f838b045e 0x1b7403580e30172)))))) (q (q (q (q (q (w 0xcc64089c3010e 0x32040f7806b1472 0x83403582750066 0x1b74263806b01c6) (w 0x9d44e180871902 0x80a019c7d10066 0x5a41cc406b8a42 0x23e0e086e8810f)) (q (w 0x18205ccaf50075 0x1861e183870652 0xe1a019c03314d1 0x13c19f40bb88be) (w 0xd0438c874f072e 0x2ee05d80610786 0x1b82060c0330f65 0xc941bb41338066))) (q (q (w 0x31441a641c38786 0x1eb418a41ef924a 0x29ea106c7cb0f8e 0x11408288cd00da) (w 0x19c06a8b2c80db 0x35611086dc80cf 0x21e0ff80870759 0x352082c8950445)) (q (w 0xec0d540d59386 0xa4412080968357 0x1f04069863b18da 0x35400380090016) (w 0x198a110cc810266 0x149447f863700be 0x884099830101aa 0x1ada02fc7d11902)))) (q (q (q (w 0x29dc21a82930b56 0xfac4d68a5910f2 0xa3a110c00701ae 0x27e421a82930292) (w 0x13a46f8874b1c4a 0x216c42c83c70b5a 0xfec11080c1080a 0x320409980d7000e)) (q (w 0x526060805f01aa 0x28dc171847b1351 0x3b421a80fd0992 0xfac4d688790b2a) (w 0x1ce406b89c30ba2 0x174417040ed8182 0x5241fd821b01da 0x320406a89c30266))) (q (q (w 0x1e52076c0c100be 0x1e143ff878d04be 0x52606089c30ede 0x10f42748e410e95) (w 0x1d2a110c7a70f3e 0x1e043b9877909d2 0xf1c6a78012845f 0x336407e89048027)) (q (w 0x1ebc42d868f0ca6 0x8841e3822f0026 0x30402f8c810292 0x1f4406a80ed0dd2) (w 0x4cc06b80648027 0x3b60098c8101aa 0x33640b482cd0ccd 0x377c41e865315c2))))) (q (q (q (q (w 0x1d2c392868f09ce 0x314c467876b18ae 0x320401987590eba 0x86c07680130182) (w 0x40a099c05f07f6 0x40e263810f0216 0x7da085c0c11a71 0x328c0b3852d1842)) (q (w 0x52655784c70182 0x131c0a480d308e9 0x32043b88d9f0216 0x29ba085c0d50182) (w 0x16ac1258293021e 0x40c6e7813909a2 0x42c06a86e91902 0x4c07683fb0266))) (q (q (w 0x1c9405f410380be 0x62457640bf878e 0x270c26385e508ea 0x2fc41e86c30182) (w 0x133c64086e30206 0xfec099810b0436 0x2fe02f801301da 0x95c16e82cd0029)) (q (w 0x1a3c32985fb19b2 0x310c2d58c5706ce 0x4cc08580bf0186 0x4c26780d50066) (w 0xfec10d80ed0dd2 0x1bb437987d100be 0x3c069814e8027 0x5607b80f90076)))) (q (q (q (w 0x1b8c2d284030025 0xee2ea8dda8027 0x13c05c87ef10d1 0x1bdc3778e411642) (w 0x3044e186e716ae 0x4c3708425026e 0x17e10480690066 0x2e603480eb0025)) (q (w 0x2fcc44380c30355 0x5647f8d03002a 0x63401283cd0075 0x2c8401f807113fe) (w 0x2e400a80c1026e 0xcc370806900be 0x160c05c40158026 0x1dec07e800c8067))) (q (q (w 0xfec44385d50df2 0x17c05c80150066 0x1f44379801300d2 0x5611582f28027) (w 0x4e6ce85d30025 0xfcc09640338592 0x283c35a86970c22 0x4ec701878513de)) (q (w 0x1e4439d87950f16 0x41c1b7837b0bae 0x153c282851f0a42 0xee0098d3d0996) (w 0x13d202fc5d70dc9 0x24417881671b4e 0x1b94034c0131a7a 0x15b418b403b8076))))))) (q (q (q (q (q (q (w 0x320c39a85390ade 0x1934327882b122a 0x1e9c3ce812109d2 0x153c2908dc30f46) (w 0x2ef2038c0130996 0xcc436b86e907e6 0x13a44f78a0f0d56 0xfcc400812c8173)) (q (w 0x40409086e90c96 0x2e43b187430c1e 0x1bdc00983090276 0xdbc1bd86f300e2) (w 0x4ec2a785210a3e 0xc2469e84cb020e 0x482038c0130076 0x1cac14e8017802e))) (q (q (w 0x1d943eb879f0f8e 0xdec09d86f300e2 0x141428f85b5020e 0x34f4285846d0996) (w 0x1c6009803b0612 0xdec1d2811301c1 0x2e60098d3d01ba 0x4b4255804f0325)) (q (w 0x40432587991002 0x389c3ae873d0242 0x2fe00980b90612 0x1b8414e80170db5) (w 0x1bdc009850b08da 0x4c37981070b6a 0x41c09d80bf0dda 0x4c038803b0612)))) (q (q (q (w 0x5e01d83090bca 0x4841b8829319b9 0x1ad441d8653000e 0x14142ac86f3184a) (w 0x4c265854f0a42 0x1e7c1e3866880e3 0x84409d80710f8e 0xdbc1bd804f0dee)) (q (w 0x14846e48d47020e 0x132c2a780cd0a3e 0x1bcc01d83091a7a 0x1542038c013002e) (w 0x5c0388a7f02f6 0x4c69e803b0612 0x132c06580b8802f 0x4c1d3837b02ca))) (q (q (w 0x132c2e885048077 0x1b9a038c013002e 0x7840af40b98076 0x484187899d0a7a) (w 0x194c34c86850d56 0x19ac36b84370876 0xf1c3f984bd0ce2 0x2c1205fc0130662)) (q (w 0x14cc3628ad705b2 0x34f422e81e30a42 0x30600982110a0a 0x1d143ec87b506bd) (w 0xf1c060836f017e 0x4c10885050986 0x1d2466a87a4817f 0x1ba437680bf0ed2))))) (q (q (q (q (w 0x84436d800f0956 0x2e427a81070226 0x174437281151a7a 0x4c03880170bba) (w 0x1c600b85dd073a 0x12bc0f58305001d 0x14142658a7f0226 0x5c03885d1022a)) (q (w 0x4a00bc0131a7a 0x8fc0094071820e 0x2fe6ae80128173 0x4a060c2f90025) (w 0x73400940cd838a 0x38669e801281ab 0x4a075c8510025 0x44c00940ed822a))) (q (q (w 0x3e6088801281ef 0x4a07ec10d0025 0xb44009410385aa 0x4260848012820f) (w 0x4a07fc0ff0025 0xbfc009410b85ae 0x43e01981bc821b 0x4a088c2490025)) (q (w 0x71c00941139806 0x4ce1268012822b 0x4a09cc2470025 0x2354009414991be) (w 0x57e4d18012829f 0x4a0b2c0330c31 0x1174009418988ae 0x6f65a780128357)))) (q (q (q (w 0x4a0e2c03317f9 0x126400941c78926 0x7866e48012839b 0x4a0fbcbe50025) (w 0x324c0094209959e 0x8ae35980128443 0x4a117ca7f0025 0xcc67742399506)) (q (w 0x9064cd8012847f 0x4a123ccdd0025 0x139400942498956 0x93655080128497) (w 0x4a127caad0025 0xbac009425f89e6 0xb2627a8012851b 0x4a165caef0025))) (q (q (w 0x228c00942cd9562 0xb462878012859f 0x4a15cc2b90025 0x3bc00940bd817a) (w 0xb4e1d1801281df 0x4a16acd270025 0x153c009425184a2 0xb762ce801285af)) (q (w 0x4a170c9350025 0x48400942e392a2 0x24604880128243 0x1ea12ec25d0025) (w 0x32c009407b8066 0xbae5fb80128197 0x4a179c4af0025 0x179c00942818502)))))) (q (q (q (q (q (w 0xbfe280801285f3 0x4a180c0330bd9 0x359c00943058632 0xc2e39880128613) (w 0x4a189c0330811 0x11cc00943158ab6 0xc6651a8012862f 0x4a192c4c10025)) (q (w 0x11ac00942438486 0xd361a880128653 0x4a0f3c1e70025 0x5ec009434f8c26) (w 0x6be0d7801282f7 0x4a178c2f10025 0x3740094351935e 0xd7e282801281bb))) (q (q (w 0x4a114c2290025 0xba400943678b32 0x5ce0b9801285d3 0x4a1b5c3710025) (w 0x198400943718eea 0xcd619a801286ef 0x4a1c6c4a90025 0x29f40094225844a)) (q (w 0xe666b08012871f 0x1a8a0cfc033033d 0x57400940338066 0x46e08d801282bb) (w 0x4a1d0cacd0025 0xecc009407780ee 0x64e0c980128747 0x4a1d6c4130025)))) (q (q (q (w 0xfe400943b197d6 0xbd617a80128767 0x59a009c1010025 0x5c2d341018892) (w 0xfc6081800287bb 0xa743cb43f9802e 0x114c53543fb8b42 0x11432a89cb01d6)) (q (w 0x12944f686dc880b 0x56c10e883b0f5a 0xe5c1dd83bf144a 0x295400e802b004e) (w 0xdc400180eb0c02 0x1c42eb84050ba2 0xfe41ee80170992 0xd84007421d808a))) (q (q (w 0x77a08ec3eb023a 0x286c05b8711087e 0xd640ad86e906ca 0xeec04883d700e2) (w 0xac0138101072e 0x1d1c007860114aa 0xdc4121882f0f92 0xf7400b8045043a)) (q (w 0x26346dd402787f2 0x3b41f580eb14b2 0x5c00183f907ba 0x2934538857483bf) (w 0xb9423d87d70662 0x19e4336868503e6 0x183440085711c4e 0x2dc50d89e90c16))))) (q (q (q (q (w 0x13a4198819a83e7 0x1d943ae8767119e 0x66e37487690ed6 0x2cac26d843d00f1) (w 0x1d2439e87450e9a 0x8cc236819b03e6 0x287203cc6e90006 0xc11980790c1e)) (q (w 0x77c2eb85d10dd2 0x9e01383dd002e 0x4742bf86cd05ed 0x1e61338a7307d6) (w 0x9e00b80271715 0x175c0cdc0710505 0x1f240388dd283bf 0x9e00b802703be))) (q (q (w 0x5ce0b98a550b35 0x5e00b850d004d 0x1e9a013c0f7001d 0x10f43a687d70b92) (w 0x77e374841d119e 0x169a0f9c0e10005 0x40c0f9421d81c2 0x132c16e883683e7)) (q (w 0x286c39d4267802e 0x194c308830f0eb6 0x183c009878a85bb 0x1a3c6a887630e86) (w 0x3c12486e905ba 0x8442568d7f059a 0xb6403880f705e6 0x36ca16ec10b01da)))) (q (q (q (w 0xb9605f81331c42 0x7cc00b826705ba 0xa16ec5a704cf 0x7cc13382dd05ca) (w 0x17841ce4267802e 0x99e00b826705bb 0x99e13385d9002d 0x3c1b587c1050d)) (q (w 0x42c166830703ee 0x3dc1648a8d0412 0x38412d807101da 0x99c00b850d0556) (w 0x7de0158924802f 0x35da12dc0171895 0x1a9c6e94267802e 0x369c16a86da85cb))) (q (q (w 0x29540fb42d582ce 0x42c0de80eb0c02 0x173c09184a483ef 0xbac296855d06f2) (w 0x42c05f827f02ce 0x64c1718da9021a 0x4ac027809f03c2 0x2692091cd0b025a)) (q (w 0x42c0868119011a 0xefc39288e08233 0x295401582110776 0x4cc07586011b66) (w 0x183440089150232 0x1b7208cc6f701ba 0x179428581190246 0x19ec62581f30de6)))))))) (q (q (q (q (q (q (q (w 0x41c0014119802e 0x312c08c81f7020f 0x4660f980dd002e 0x48e52a82cf1bf1) (w 0x5c0fb82e50739 0x9fe1148b9483ef 0x240c5dd81230286 0x7cc08c8c4b03ee)) (q (w 0x73208cc01701ba 0x1584085412392aa 0x64c171898d059a 0x286c02786e903c2) (w 0x1e120a1c0e1025a 0x43469782071846 0xb4c1c141f785b2 0x14840d585cf008e))) (q (q (w 0x42c108855d0e6a 0x192c34281f705c2 0x50c3068801122a 0x1b842eb812301c2) (w 0xb6410882e08287 0x1cec27483570bee 0x1cf43a28b2b09b6 0x16d428581430e6e)) (q (w 0x50e37b85d70de6 0xb7c5fd8685011d 0x36cc17a8801010a 0x59c0278da7025a) (w 0x38417881270452 0x5c0a18bbb0bca 0x5c6bb825b0232 0xbc416a82b0811f)))) (q (q (q (w 0x2eec07081270282 0xe742eb8c4b1aee 0x23e00b808f027a 0x1bb208cc3790325) (w 0xb3a047c5d1011e 0x782093cc7306d6 0x5c6a9413d8056 0x4f4218408f811e)) (q (w 0x6a462b413d9372 0x27c02d835c8283 0x192c37488010256 0x1e2414e81210026) (w 0x38468687610bc2 0x27c052819c8287 0x48432588010256 0x1e5c0ca8797053a))) (q (q (w 0x50c2d1876d0bc2 0x23c2e98d0d1896 0x1b7407086f7002e 0x23c16e808f0bb2) (w 0x65626581228287 0x145468b8d8f0969 0x4ac02189f315aa 0x192c3288801112a)) (q (w 0x1fb43cb829d0242 0x10e3b687c50f52 0x4f421a8da30969 0x17c416f8035001e) (w 0x1640e7809f015a 0x1ba440088950256 0x484009864b0ca2 0x1e6c3e18789053a))))) (q (q (q (q (w 0x2eec02185a30ec2 0x50c2f081950ba6 0x174c5cf8017011e 0xe7404780170bb2) (w 0x3452009c08f0bc2 0x192c11986010c7a 0xa74077810b037a 0x4e00982668087)) (q (w 0x51a02cc173028d 0x2602c81cd0012 0x132c00480171a6d 0x1502004c013002e) (w 0x90413488771872 0x3c639808d0516 0x36a416685e50a6e 0x5ec1178077074e))) (q (q (w 0x38400480cb0222 0x29c00982ab002e 0x792004c013002e 0x166096830f009e) (w 0x18442d187410f12 0x1214611868f0ca6 0x8bc03b86f905b2 0x32c15580e10ba2)) (q (w 0x34c2047c5d90de6 0x5c04784c911d2 0x4c004825b0222 0x1ee42e88d94811f) (w 0x260048017011e 0x103409d84a1059d 0xaac12d81110012 0x4e07c80098026)))) (q (q (q (w 0x374162842f03dd 0x312a00bc15d12de 0xa74090408f8026 0x175c2e988e0814f) (w 0x25bc1a784a7077e 0x2454053827f037e 0x53434786890ca6 0x844370801302ba)) (q (w 0x2f6437b81091b66 0x218c1b58449182e 0xd3c25383bf01c2 0x29e00481bf12de) (w 0x16d416680430b19 0x112405387b91bd2 0x1b84009896f0dee 0x173a053c0e10012))) (q (q (w 0x59c29681e31b0e 0xb3408580bf0aba 0xa7432980ee8243 0x36642e18b950d1e) (w 0x12141148b9f01c2 0x3c31d82e30242 0x4246d980a70246 0x1b8407081bf007a)) (q (w 0x23c004815d0dd2 0xc4c44b408f8026 0x23c0098d76814f 0x122c11281c4811f) (w 0x4dc2eb803d1556 0x5c1b583bc81df 0x3f408486a0802f 0x4f6004808f007a)))))) (q (q (q (q (q (w 0x5e4b780170269 0x23c077813d173d 0x57a047c0090026 0x3c06987c11896) (w 0x2400980fd0212 0x2ac45c4009811e 0x3be2e88d52811f 0x1e2004c0130012)) (q (w 0x177c1af40138baa 0x3c40ac8264826b 0x50e2ea8008827b 0x51e26582c90a8e) (w 0x536625821d0b4e 0x274c1ba84610135 0x129400e833b02ce 0xe940f08229088a))) (q (q (w 0x13c08c81930892 0x384004812b025a 0xec06e8143024e 0x46617885688137) (w 0x4640acc993060d 0x351c60b81eb059e 0x2e6c27484d502d2 0x26c30586991752)) (q (w 0x38437b803b029a 0x26e0a1835f0986 0x1c1425d84bf01e5 0x355c16083bb0086) (w 0x5f400e86e10c3a 0x2fc3008a550056 0x6f4085800f0466 0x534004809b05c2)))) (q (q (q (w 0x37409380e10dee 0xec0a18bbb0076 0x1b7200ec0090bbe 0x741f8402b9a9a) (w 0x26e1788d568087 0x5a436e81d3105d 0x41c08582330c02 0x3dc00986e90baa)) (q (w 0x10c264814d0012 0x7600e8d77003a 0x27a2021c1eb02b1 0x8cc37081198dea) (w 0x1ba407080430216 0x13a42de40438492 0x257c2bb873b0e9e 0x1ba402187450e9a))) (q (q (w 0x1a426182490de6 0x8440a1835f001e 0x1c407680f70592 0x7600e80e1029a) (w 0x16146d9812705bd 0x50c6a9404381c2 0x242ef801d00d3 0x22093c3f1003b)) (q (w 0x46441741438bc6 0xfec4a141198dd2 0x42c119811882b3 0x49c0a185d5020e) (w 0x53400e84c90026 0x742ea87470012 0x4e00e8d770012 0xa0a00ec0e1028d))))) (q (q (q (q (w 0x7403882c90136 0x7603480e10026 0xa0c03885d51a61 0x24009801d0286) (w 0x3e4009c0090bb6 0x1a6084800e803b 0x129a04dc01d1895 0x4664b7834f097e)) (q (w 0x5c08c83f10c41 0x74009800901ba 0x2ac45c8b94802f 0x54c0b481210562) (w 0x8440f082e302aa 0x3c6d9863b06d6 0x6fc37081cd0212 0x574374800901c2))) (q (q (w 0x5c00e809b0026 0x26e4688768802f 0x5e00b801d1aed 0x35dc007836b0ce9) (w 0x4dc07c80fd0212 0xa1a009c013002e 0x31cc0b38145092a 0x384085810d0182)) (q (w 0xe8408581f1026a 0x32c26582d70b5e 0x2403183a70076 0x3a00bc0e10026) (w 0x18c165401d81da 0x1a3201dc0130012 0x384117804315a2 0x5c09184cb02f6)))) (q (q (q (w 0x184402c40c18026 0x1f0c269869f0ca6 0x2ea42d183310f12 0x32c15586e91776) (w 0x16637c822f05b2 0x1e243e182a90641 0x97c0ed809f0b46 0x10c06081eb0db2)) (q (w 0x175416c86f900b2 0xb3c11785db0506 0xec09184c30996 0x2403182ab0de6) (w 0x177c00b80e10026 0x143400940098012 0x1f0400740098012 0x3c0698290802f))) (q (q (w 0x42400b83df0222 0x26004801301fa 0x1fc2009c09102cd 0x1e5c390878b0d0a) (w 0x5e575852b1002 0x23ca01dc29d03f1 0x37e2021c053004a 0x312a029c2830bc6)) (q (w 0x68411840598596 0x9416485d7064a 0x240f9818b1b76 0x24662588370596) (w 0x94060c54b1099 0x3c0c580d39b76 0x24407b80ed0592 0x246625800903e6))))))) (q (q (q (q (q (q (w 0x2433982f10025 0x3761658d768027 0x24408d81f30b7e 0x46c06e41198012) (w 0x162a06ec0910012 0xe4c25287ad18b6 0x128c486815b01ea 0x17542e78e411aee)) (q (w 0x273441740f58236 0x13c1c984a50e8e 0x48409e80f28243 0x8cc2ae80f50bca) (w 0x7b44dc83270216 0x139c240850903d6 0x68427181670582 0x8401280191326))) (q (q (w 0x36cc6dd804f0dee 0x374005818b01ca 0x46c0f980130232 0x3ca06ec0090122) (w 0x68427182c10902 0x9400c813f1326 0x36cc0c58dbb0042 0x4dc02980ff059e)) (q (w 0x244009800901ba 0x151c6d940dd83e6 0x39600488b1098e 0x1b7437480171759) (w 0x23416c84dd0866 0x13c37b8821010a 0x317c6d982cf038e 0x177c00982c91a8e)))) (q (q (q (w 0x24400480dd0ba6 0x90c0b3401383e6 0x3942d98013151a 0x24400480dd0ba6) (w 0x34c6d9401383e6 0x5e004800b0316 0x5c00982cf00a5 0x37da009c1f301ba)) (q (w 0x23fc6ee81b11422 0x138c27385f6802f 0x94149839d1c82 0x974037828f00c6) (w 0xcd410881390c02 0x133407081e11a8e 0x1bcc47f8d030556 0x14e0048013002e))) (q (q (w 0x5c02984c70a19 0x202a00bc0090026 0x138404c83510052 0x3840898115099a) (w 0xa6004801311fe 0xbe4546825f0489 0x5c47f80291a8e 0x742014c0090026)) (q (w 0x192400783190182 0x4440af8335022a 0x4c47f80170052 0x7ac12840138012) (w 0x24c2ee82311326 0x62c6dd8d47004a 0x24009821d00b2 0x5c08d83f0802f))))) (q (q (q (q (w 0xb3c18340298012 0x40401f80eb0216 0x16fc00985dd0ba2 0x2b2c0e140538012) (w 0x46c08340599616 0x802031c009002e 0x1f42528a99075a 0x2f7448b85910b26)) (q (w 0x149c1df891d09ba 0x11c4f083050dba 0x92c007860101da 0xb3c0ad805900c6) (w 0x17442df805302c2 0x5c00985dd0bb6 0x36ea023c0290012 0x3ac0b3803f02fe))) (q (q (w 0x14e00483070216 0x1b9425b82ed11b1 0x3c18286ed0df2 0x8440f58e410496) (w 0x34c202cc0130ba2 0x1b6c02980590592 0x17742ed85d1059e 0xa4004811b0026)) (q (w 0x1e92029c017008e 0x200448a864b0a7e 0x34c4038802b0c1a 0x139c2cb89b90dd2) (w 0x844012884d1c82 0x2c0c58db31b76 0x1744014804700a6 0x46c00985dd0bb6)))) (q (q (q (w 0x176c1ce8009002e 0x90a005c0130bba 0x5c00580090236 0x3162005c0130bb2) (w 0xddc007802506ce 0xabc04b803f0752 0x2c47f80130502 0xfc4177400b8012)) (q (w 0x4241ef811b001e 0x4e005800901fa 0xe6200bc3df0015 0x44c0b380430212) (w 0x96009800b0012 0x3f401282ef00d1 0x38c12180090016 0x4c00b85d30bb2))) (q (q (w 0x38fc3ad40098012 0x1ba45e186970e76 0x7f443a83e88017 0x1ef2009c21b0cce) (w 0x5e004829d196a 0x960eb8b75047d 0xa60ec8b750065 0xae11b829504ed)) (q (w 0xeec1df8c4d160d 0x10e2cf8348807f 0x8ea023c5d1106d 0x5c3c64053815a) (w 0x1f4c2e887d70bae 0x25421140178ba6 0xdec44685fc80b3 0x18e0048b71036e)))))) (q (q (q (q (q (w 0x1ba4196811f12c5 0x13c1f9895714f6 0x132c1bd85d700c6 0x14c5b040639896) (w 0x336410d821f0056 0x15c35c8bc31962 0x25cc0ff402b80ba 0x5c41b405382e2)) (q (w 0x1f742ab8d48802f 0x5c0b881ff0262 0x174c2eb80630012 0x182c34c80b7106e) (w 0xac50d860d0c5e 0x200431f862f0c96 0x2450d860b0c1a 0x20dc2e985d700c6))) (q (q (w 0x18bc02980168057 0x1ba41f9812d0c1a 0x242eb85d30056 0x336200bc6dd106e) (w 0x86c10f8667004a 0x19bc44a8140804b 0x169c00b86e08057 0x14e30386f2802f)) (q (w 0x139c41e86d7010d 0x86c3038e250c96 0x1be4a0806c80c7 0x1b6403ec40b05b5) (w 0x2943798b31036e 0x2166258009013e 0xa242c4835511ed 0x86c2aa82371056)))) (q (q (q (w 0x4bc48589cd0c16 0x21600484cf010a 0x6dc38b809f00f9 0x86c598833f1216) (w 0x312c00480850fca 0x102c081831480fb 0x75c0148202810b 0x3c57f888f006a)) (q (w 0xb6c66083d3013e 0x21cc35a8085107e 0xa6414a894b0436 0x133c03e8571053a) (w 0x312c00485d70a16 0x1f7471382048053 0x174c2eb80090052 0xa600b85a70dba))) (q (q (w 0x16242c3844111ed 0x181c2aa82370fca 0x20ac05b8bb91216 0x2bac400864b0c16) (w 0x8b42ea87cc806b 0x86c66c8aff03ae 0xd46e18571053a 0x2dc57588010c96)) (q (w 0x175c26780290dd2 0x242e986dd002e 0x245c985d70dca 0x2104225835a8053) (w 0x1744014407d8d06 0x89c04486ec8053 0x5c2d381ad1896 0x2162e880290dba))))) (q (q (q (q (w 0x106407985d502b5 0x252c03880210032 0x1b4037855f0526 0xa42678c4b006a) (w 0x1ba436e805f0ba2 0x5c2d385d7010a 0x1bc62540198012 0x169c0048019009e)) (q (w 0x1b842e98029002e 0x5e4000810e802f 0x75c2f5861f0c46 0x223c57f8197054a) (w 0x812000cce31216 0x5c41b40198436 0x86313810e802f 0xad422182a10a35))) (q (q (w 0x255c07b885c8053 0x3c40f84b6806b 0x17e022837d1c12 0xfa01ac0450069) (w 0x1c438e403f865a 0x1b63478c23091e 0x7241f68ac10039 0x1bc21a89d480df)) (q (w 0x2ca037c6e9078e 0x63406c8ac104a6 0x1e2a042c1390742 0x214185878500de) (w 0xaac37486f307e6 0x1be07685d10012 0x2161e3805d13a9 0xc541498cf70741)))) (q (q (q (w 0x10f43d6879500c6 0x2402e83c7010a 0x1c1a031c41b0556 0x1e1414982a919ee) (w 0xe8410280858556 0xaac3ee87850616 0x26ea043c7a70012 0x197c1ed85f1015e)) (q (w 0x173424684890796 0xb2a044c43d0382 0x1a3c3298607010a 0x21c02880570112) (w 0x2403187850f4e 0x15e03886db0556 0x27c14782930031 0x61d08001031a))) (q (q (w 0x16343e6830b0436 0x2402b879d0c6a 0x16d4267850b04ea 0x5c03780ed0ba2) (w 0x2ca02bcc4b0de6 0x18e013818d06ce 0x15ec1d0898f0e29 0x1ea43cb83c7062a)) (q (w 0x366c15580090b3e 0x18c37486f3002e 0xaac02b85e501da 0x30aa02bcc4b002e) (w 0x15c00b85d50556 0x174000831480c7 0x9d42cf8e130f52 0x142c004821b099e))))))))) (q (q (q (q (q (q (q (q (w 0x175407680630de6 0x312c00b80570bb6 0x8844cb40018dba 0xbf42fa87050526) (w 0xc7c0e483e30656 0x1e143ca878b00e6 0xa4c10240578556 0xae40078181194e)) (q (w 0xc2c10480090436 0x3b44f182eb00ae 0x42658c4b07e6 0x1bcc02380170012) (w 0x11e41b85d5106e 0x17433f86711391 0x1f9c3d487cf0f6e 0x242cf85d10fb2))) (q (q (w 0x154a02bc0470002 0x1e543c58787087a 0x18e3c687910f0a 0x23ba037c20d0f99) (w 0x72434d83f50936 0x27e402e87ad00de 0x2e409c83a102ce 0x3b426582eb062a)) (q (w 0x91a042c0091896 0x10f406384690526 0x1e9c3cc86b7000e 0x24042879f0f3a) (w 0xaac03184cb05d6 0x11c00080170de6 0x154c3e7406380ae 0x14bc3ec87a91606)))) (q (q (q (w 0x18c2cf8e111c26 0x1754000804700ae 0x62d386dd106e 0x85c15182e70619) (w 0x192c34280150426 0x60218000802b 0x10e6b488bf10d9 0x2023c955001d)) (q (w 0x348a000c0170082 0x323c3c5401786fe 0x1c409d40418556 0x167c00086f90bae) (w 0x6625859f0806 0x1bea02bc43f13a1 0xa6c38c8713163a 0xf7c00040639b56))) (q (q (w 0x21619880588003 0x9ea043c1511159 0xcf42434089996e 0x2360008009098e) (w 0x131c024832901b5 0x24e02e82048123 0x20ec35b85ab12e2 0x24404ac5f50436)) (q (w 0x10342e883930012 0x25204bc0010de6 0x437980970102 0x2420685d10726) (w 0x210c62a812e812b 0xcb4210867d0c22 0x2426386dd090e 0x7e204bc6e90002))))) (q (q (q (q (w 0x1d2435c8769100e 0x17d411e86b70b56 0x1e9a04cc40d0726 0x18443608d690b16) (w 0xcb4210867d0cee 0x61457083cd09ce 0x25c12682eb02ce 0x1eb404c84c70dba)) (q (w 0x2404a86e9094a 0x10342e883930002 0x2460408090812b 0x1e3204ac5d30129) (w 0x1cec3ad87850696 0x2562ea8094812f 0x11d204bc0970e09 0x6bc410800f076a))) (q (q (w 0x26600085d3098e 0x1042fa8293071d 0x1d0c4b885aa8083 0x86c00080cb0126) (w 0x17433240938012 0xa4c445834d0766 0x32c004821b0126 0x103402086f30002)) (q (w 0x17409640418002 0x24e00080cb0012 0x174c04c85d50081 0x15ea020c5d1012a) (w 0x1e2c3c287050ffe 0x17440081e8812b 0x86c303890b0c96 0x200400a40b3894a)))) (q (q (q (w 0x1f9c3b48aeb1216 0x1ae43e587a30e26 0x2ce25286e90166 0x95c48a806b11d5) (w 0x223c30681b703ae 0x402e8d6915fe 0x1ae004821b099e 0x2e6383829b0eb9)) (q (w 0x2cc05c806b193d 0x1b740208009012a 0x404884a50dd2 0x2e62c085d9081a) (w 0x103437480b30129 0x2ce26f860a812b 0xc9c0b384fb1455 0x131c1848977050a))) (q (q (w 0x180c00887068183 0x14402e86530c22 0xf6420f89eb0cfa 0x1eb404a86e50182) (w 0x2420680b90726 0x129437486dd0082 0x1da2008c0010122 0x182c10d87e509be)) (q (w 0x2402e8d691216 0x8d430340958002 0x1e8c3ae87a70173 0x1b7400486e5012a) (w 0x4fc2ef80958002 0x129400885db0726 0x88a008c0010122 0x200438d8b890d0a)))))) (q (q (q (q (q (w 0x40048d6919c6 0xc04002810e81a7 0x18fc30a827d0c4a 0x2684305884f03aa) (w 0x340414b8cf102e2 0x2f0c3c68097053e 0x1cec3ad87850e0a 0x22f2002c0090002)) (q (w 0x2468d86e1196e 0x358c36e80110dce 0x4fc2858011000a 0x9c468485c0800b) (w 0x8e41d983a30306 0x23c4115824f063a 0x460008111098e 0x3c04bc3190865))) (q (q (w 0x1e2407683eb137a 0x82c3c385a301a2 0x1e3400480010196 0x1cec3c587051786) (w 0x1400886f90012 0x1bea06cc40d0082 0xc4403b8729002a 0x24c400864b139e)) (q (w 0x5600480010196 0x58c0b08077060d 0x36e0c483b300ef 0x5206ec0090002) (w 0x4437c80dd0526 0x2eec0828650802b 0x38600080090c0e 0xfac039831f012d)))) (q (q (q (w 0x1d242ec8bbb0e9a 0x4400080cb01c2 0x17643a640978e86 0x10fc2d580e70e92) (w 0x38600480010196 0x1be407080970e7d 0x36a04bc7430dfa 0x36400a80970526)) (q (w 0x440048001081a 0x14a00ac041000a 0x200432580dd0526 0x1b9436e80090126) (w 0x542ef80410022 0x339a002c13f000a 0x23f471e401591fa 0x1b9437086e700ba))) (q (q (w 0x1b7436c8009000a 0x104002850c8083 0xa4c0b48238800b 0x2410d860703fe) (w 0x2004317864b0002 0x24049805d0c1a 0x11a020c0010196 0x426380cf0102)) (q (w 0x9ec0dc858a808f 0x19f433b86450d82 0x131c551832d1c92 0x360c5d64053887e) (w 0xf424282b1173e 0x174437986e50012 0x3e45cc800501f2 0x234a04bc0050ba2))))) (q (q (q (q (w 0x3e400240cf8296 0x148c579876a81b3 0x204420083551026 0xf1c2d587350bee) (w 0x192c41e821b1c1e 0x194444a864f122a 0x203c49b40db8c0e 0x1d8c5c487c70f9a)) (q (w 0x1ada06ec0010012 0x16d402380dd01b6 0x7c303864d0a16 0x142f280090de6) (w 0x38604b83930dca 0x3e455e81030365 0x426381af1042 0x1cb405387e481c7))) (q (q (w 0x1adc06d87690e26 0x33c004823d0002 0x242da80e3047a 0xe4c28586e5000a) (w 0x179407086e9012e 0x212c0024097812e 0x1fc00a4097812e 0x7c000870d0ec6)) (q (w 0x3e4584407f8012 0x176c04bc005012e 0x36e65b8666819f 0x1c6c158821b011d) (w 0x168c632408f9736 0xdc4ec83b909aa 0x7ec3de80a30152 0x175438d8ba91172)))) (q (q (q (w 0x181c325883d0ffa 0x3428586f30436 0x1b642ef80010012 0x33c1c980970dca) (w 0x13a4058403781b2 0x2ea42d1879b0f86 0xac421286f91736 0x177c1c980970baa)) (q (w 0x401b80f9001a 0x1b840678097000a 0xde01e8a56801b 0x3606c800d1aed) (w 0xec441e81b70ccd 0x181c0b481810c96 0x344379800f02be 0x4a400480d71156))) (q (q (w 0x41c6811101fa 0x173a04bc5d10132 0x9b4131851317de 0x60416383b1059a) (w 0x1c0af828b017a 0x25c174806f0bd2 0x3f41c685d10132 0x44437280050012)) (q (w 0x143406c8001001a 0x36245ce406f801a 0xa2c01e8293090a 0x44400480d70de6) (w 0x25e00086f90196 0x22541598c231739 0xa4c2428dab0ca2 0x444004828b007a))))))) (q (q (q (q (q (q (w 0x25c00086f90196 0x1b9400680d900de 0x3f42f4406f800a 0x1be006800500de) (w 0x14037803d1555 0x25e0ee8b9c80df 0xc6436d8b53086a 0x22ac0af82d1007a)) (q (w 0x444094800901ae 0x28e07c80010df2 0xf414980970db5 0x28c3d685e90516) (w 0x3f400885d901f2 0x143400086f90222 0x1bc2e986e5000a 0x34d2006c5d5001a))) (q (q (w 0x34037c6f901f2 0x320c1fb4005800a 0x10d44a9400d8b12 0x1daa04bc3430862) (w 0x3402787171106 0x15ac00d8a050afa 0x35bc2b283d5066e 0xe9c06580090046)) (q (w 0x24b2006c00102ea 0x145c00781fd009e 0x24085814f036e 0x3c1bf8cce8147) (w 0x28c08685c7012e 0x344d2801b07de 0x142c2e8842b0de6 0x1d7c3a2400d8002)))) (q (q (q (w 0x10d44ad803904f2 0x2426185611832 0x409982330c7a 0x114469681b48073) (w 0xcdc43e80310a06 0x35bc07581670036 0x272c00b82eb0ac6 0xdb400680bf0072)) (q (w 0x20f441580dd112a 0x192c32686511002 0x142c372821b18f6 0xe4c00480230de6) (w 0xe9c06585d10586 0xcaa006c001000a 0x6dc685899501be 0xf440c3804f03fa))) (q (q (w 0x113c65c401b8012 0x20f400d83e502ea 0x1b9410d86070c96 0x1bcc2e88393001a) (w 0x141d380cb0012 0x3714243400d8002 0xbac6b783391526 0x242638a850d9e)) (q (w 0x6e00083a70196 0x3ac0b383450829 0x6c126801705d6 0x1e5200dc001098e) (w 0x1d6c3c8878d10d6 0x17bc31c40318e0a 0x107c1fe890b0142 0x37b443087450e1e))))) (q (q (q (q (w 0x9e413d8cc302e2 0x18f433b882b0136 0x181c325864d1002 0xe4c01884a50436) (w 0x342e886f30dd2 0x41d380cb0012 0x362e980050036 0x1cec3c5826f1aed)) (q (w 0x3dc52c800e8063 0xefc36985430776 0x1fc32888950972 0x1bcc29880310c0e) (w 0xe1c21a83410012 0x141d380cb0726 0x9cc6bb40318002 0x3400285d10062))) (q (q (w 0x29cc6bb40318002 0x3401884c90ae6 0x1b2c2c540398002 0x2946d284e9089a) (w 0x1d6c3c5878d0f2a 0x32c1c9873b0e0a 0x1fe0008005074e 0x18f43f0809f04f1)) (q (w 0x192c11986e107d6 0x1fc30380031aee 0xe9c06583930012 0x32e203fc001000a) (w 0x35dc1f584970606 0x272c01c807f0006 0x32c37980310992 0x40068005074e)))) (q (q (q (w 0x1c439040318ba6 0x1e5423787890116 0x1cec382875b0f16 0x146201cc3a70196) (w 0x1daa03fc4d10466 0x1c043b4876304c2 0x1d22045c0010012 0x22c03f86fd002a)) (q (w 0x2425286e90072 0xc42e88393001a 0x400283a70196 0x3609f85d30baa) (w 0x1e5c052818f025d 0x1c143ad878b0f12 0x2aec71540318e76 0xcfc386870b0073))) (q (q (w 0xf0c1cf84270176 0x10d40e1804f0002 0xe43b6408b870e 0x32c04587610ec6) (w 0xf0c1cf8427074e 0x10d40e1804f0002 0x294c3a14039870e 0xe437e87371202)) (q (w 0x13c21a80310436 0x70c1c386f3073e 0x32c00484270786 0x340008005074e) (w 0xe626381168063 0x2400ac0150fb5 0x25e370808b8e22 0x1b9400083a70196)))))) (q (q (q (q (q (w 0xc4252800d0072 0x400283a70196 0xc62ec800d1aa6 0x18a04dc3eb1415) (w 0x18e0048071100a 0x26c25286e50dc2 0xdec02280f7001e 0x3400083a70196)) (q (w 0x2e943a240a1800a 0x28437e87370e92 0x3c04d84a50dca 0xe9c065837b01ee) (w 0x2400280450002 0x1fd456f40a18062 0xd0c52c8373076e 0x195460c80eb08b6))) (q (q (w 0xe9c06583eb0652 0x1042051c0450002 0x28c2528097001a 0xe9c06580a10992) (w 0xc40068001000a 0xc60068d530bb2 0x25e00083810009 0x131c01a80f70b89)) (q (w 0x1bb201ac0450002 0x248c2ef83bf0b9a 0x3ac3438e3d009e 0x1c4426884df0466) (w 0x20bc000808b0fbe 0x25c37484a5006a 0xc41c9800d008a 0x400283a70196)))) (q (q (q (w 0x1b740068d530dca 0x3dc04d800e806b 0x25e000804506f6 0x26e0068d53000a) (w 0x28626480791a61 0xc401a800d0136 0x400283a70196 0x19e4221807a8137)) (q (w 0x5ac66182131056 0x2ee40fc890b0c16 0x1eb4460407b95d6 0x1ba44ab8199065a) (w 0x1ec4d340a386f6 0x18c051804f03f2 0x32c37483930012 0x1b840008005074e))) (q (q (w 0x400283a70196 0x129401a800d1aa6 0xe9c06580310136 0x18e3728001000a) (w 0x1f2444a83c50775 0x22ec2ef8643065a 0x110c119804f148a 0x1f7c38884d100f6)) (q (w 0xe9c06580090116 0x1294031882f0002 0xe4c006809b0dd2 0x32c01880350dca) (w 0x360008005074e 0x1b72018c999001d 0xbea006c13f001a 0xd63cb8b950072))))) (q (q (q (q (w 0x5a42b2858f15c1 0x86c67388b90466 0x2ac00084c70012 0x174401c8b9b0562) (w 0x18e00086e90bb2 0x1c4400480ab0029 0x17642e8803500c6 0x3437080610dd2)) (q (w 0x400283a70196 0xf342a487f6802b 0x3c5c68345106a 0x426380171042) (w 0x3400a884b002f 0x19c0a44015800a 0x2404786e9006b 0xe9c06586e1002a))) (q (q (w 0x1400680f90002 0x1862e885d90dca 0xd600280350019 0x18e6618b770fc9) (w 0x18e40b7865b0665 0x2184278807507fe 0x11942ff8ce71172 0x1d622180ab0436)) (q (w 0x1d440389731171 0x110c0538313083e 0xe4c00480ab00c6 0xe9c065801500c2) (w 0x18e3728001000a 0x17dc0c882550721 0x13a44db84410872 0x86c0b886af08d2)))) (q (q (q (w 0x18c38b87130e1e 0x5400480350dd2 0xe9c06580610726 0x16d43728001000a) (w 0xe9c06586e10ba6 0x32002c001000a 0x3401b800500de 0x3602e81c8800b)) (q (w 0x243a2879f0f8e 0xd62eb8004802b 0x1e9c3f288410f99 0x1c344208712806f) (w 0x18d447c40618e0e 0x2a8c150832d00a6 0x426386dd0012 0x1da4420876280c7))) (q (q (w 0xdc03080630eba 0x178c37484a50f5a 0x177436e85e10122 0x1415580010012) (w 0x1862ee8004806f 0x1f40b68215080d 0xf1c02e80d31b8e 0x203c3d380a50012)) (q (w 0x369434f84d509d2 0x1b640048171014a 0x3b400a811d0986 0xdc01a82ab07d6) (w 0x400285e10de6 0xe246cc406380c2 0x24052871b1732 0x18401a80630562)))))))) (q (q (q (q (q (w 0x18e00282ab006e 0x1d143a686bd0e85 0xdc03186fd0e7a 0x18400285e10de6) (w 0x18e00282ab0dc2 0x19e421f892f1c91 0x1f1a03acd6b0c16 0x19e434c8075010a)) (q (w 0x246b5860b0c7e 0x1ee37486e700eb 0x174662847b075d 0x1c1c389870f0e1a) (w 0x1ee374800900f6 0x1ec15880751731 0x2cac02b40758dd2 0x15e37e8afd0e86))) (q (q (w 0x1c043b2820b0ec5 0x1d403dcc550eba 0xd400485d900ae 0xaac03184a50dd2) (w 0x24f202bc037000a 0x20ac34285c30b6e 0x20043ec87c70fae 0x1d66b58ba10c16)) (q (w 0x36942db868f0b85 0x1e9c3ce87a90052 0xa600480751962 0x1c5c38780430e19) (w 0xaac00480290e0e 0xf847244029800a 0x2bf43a2874d0e86 0xd400480290dfa)))) (q (q (q (w 0xa403d87368053 0x1ba425280570f5a 0x14155800900c6 0xa600285e3006e) (w 0x1c4201bc5e30009 0x1743ef80030fd2 0xa401a86e10012 0x1e8400282ab00c2)) (q (w 0xa636e8029006a 0x20d451183630775 0x2af4075834516fe 0x131c01c81af1042) (w 0x175c15580090046 0x15e00085dd0bc2 0x1c4415082330c2d 0x177402b87df0006))) (q (q (w 0x1b7401480050bae 0x15e00282ab0dc2 0x113405288190b15 0x366415884e90542) (w 0xd437680971752 0x1784379805700c2 0x405080050052 0xd402b80050556)) (q (w 0xdf45c4406380c2 0x1a1402f40759986 0x4ac02fc0711002 0x13c0fc407b81ee) (w 0x8f43e682a10146 0x2403a807b0e1a 0x1ba402b80350052 0x18400282ab094a))))) (q (q (q (w 0x13c01f8b9a80eb 0x1a3c0fc84e90842 0x369415089490cfa 0x2ea46cc82b10e36) (w 0xd4014800900ea 0xaac25286e900ae 0x18403187ad000a 0x142f180351716)) (q (w 0x21242f08748807f 0x1d0c0078d07077e 0xa8402285e301ee 0x1d143a687471776) (w 0xa4002803f0dfa 0x1b84030803500ae 0x14a014c0050556 0xac45cf82a10156))) (w 0x20437480f91b32 0x131c0d78821001e 0xfe00280010bae 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,1917106),(2,1573016),(3,9150666050926625734753),(4,46),(5,38219645824560844143699809809333608480),(6,542281209981927381693565763615),(8,138554237575351),(9,50183022305175722226365433067197554730),(10,4665508872173921232111320171331616),(11,1117021915707990175),(12,34154552733070276230897678),(13,139103993389263),(14,14698037382),(15,1761313),(16,1819512526527094794),(17,71032915266509249379713071),(18,53175245398903425531660500433637785632),(19,14697971846),(20,10604445728),(21,8701433526455779793781003018428448),(22,596758131408097923638817374322),(23,8744743097464490475634),(24,7933045821426375999626),(25,1342132619454013450),(26,2072728),(27,1843352),(28,76171182131349939314876530),(29,299607786041963093164753674254),(30,1302685),(31,74962071826276322217492535),(32,824220858578108447),(33,2454426607009606124568040807063574),(34,14698537099),(35,129208120172703),(36,1058472920454709362),(37,123158188515361),(38,968389382498361479),(44,59489890163013391590610494728813535254),(45,7933032308978427805810),(47,3200499981825835504651101361344761554763243542),(48,2039960),(50,127008022642802),(51,118211392823431),(52,10671440006),(53,39050757909940111800190972420874821654),(54,8762543221525465607149762717859872),(55,2064543),(56,1794205),(57,1035928528602734689),(59,1135012671898706089),(60,623996741834741925980799418482),(63,70725370433156450032541718),(64,1058472920454586482),(65,1103506163989913714),(67,932351236409335943),(68,93700237342093589631852566),(70,8671010164368402202758),(73,157242443956255),(74,41210936219627833374845072916718288918),(75,129207314866383),(76,1139547060939055287),(78,58491792259051911681173513910461136925),(89,86748950498109927931174934),(92,38383912832135971192018503835284930582),(96,5111781311226158137396284316303474),(101,12281856078),(102,15772000427),(106,15771984011),(109,91282385702895668034920490),(110,1042420474965617478759961329729),(113,1058472920388059295),(117,98415552807026),(118,1794187),(119,2040026),(123,1794195),(124,1794207),(125,8486470661086244921458),(126,1302667),(129,1466539),(132,1302675),(136,12282388594),(142,623996741539562493402816790642),(146,26296165943667166837727254),(169,1013397337601654926),(172,76171477274730071985692727),(175,100616455241842),(178,1801508028320399450),(181,86743637538542289527496718),(187,4543794599350173914218779511013512),(200,299616552525263421529146122272),(205,120409409437729),(207,2515298594621383736943424573800476),(209,1058472920723677298),(210,614090803705735640322612805679),(211,833266547921461383),(215,129208119550066),(216,9150666051479267647654),(228,542281209981927381692559122446),(229,76473229078271665967931506),(231,123323420671536547729367072),(239,56829527426906984994210541569772888146),(243,100616924930162),(250,792352958149339777467081490464),(263,8892389116447519457394),(268,123155772538913),(279,103366375325810),(294,139103388999794),(300,4612122915974116933661),(306,116560246309013),(309,7969808679346279465096),(321,105563720744993),(326,124259511984242),(341,1581239),(344,138553096077336),(350,18777313059522759498007223687528570894),(371,1842040971433844776),(372,1017933376915955826),(373,139103993348269),(382,118210990121095),(383,846777345394131058),(395,100614911615090),(396,109413688991858),(401,220457719136328),(404,124259243548786),(407,3579060206902842753046),(419,2373319253934111589753369781477423),(425,1040394189776609303),(429,279803768244540444497489870862),(436,824258247879999602),(440,1917075),(450,139101106733120),(453,74962071826276326110314610),(454,1139539910623338610),(455,101167351783538),(458,15200626076826045120544),(459,113813212414094),(461,129207784546474),(462,123158188507169),(469,2951834876848168493070),(474,127008760848519),(484,279805582297415733729370046478),(487,132505379938511),(488,123709286916303),(489,986407080079597715),(499,120410819158130),(501,120410953375858),(519,1103511116020621519),(520,138554170146880),(523,8670956117324985417866),(561,123158188490785),(564,299615645461891771489036132384),(572,542281209391555010140188172302),(578,1135030266030686301),(579,8523413684433464639535),(590,130869429999517199419834399),(600,8486331036855090610223),(611,129208120270962),(621,9150449851754554531870),(623,127247965455200005283831830),(635,33853797202363193859080249),(646,1917111),(661,299607786041985620508739362830),(689,134155586912370),(690,134155586650226),(691,134154512908402),(696,9150666030035837517881),(700,1974336),(724,279794095989347741577211330592),(742,12987052816778589241376),(759,1823983689688825871),(760,224851335921670),(761,224853617901608),(763,34155991687204313848217632),(764,3514655),(770,3416349),(771,11806425149669892284448),(775,9150593972441799458873),(781,195166803951656),(788,3350827),(789,19647258394225192691089440),(791,3481903),(794,8265069173412978876431),(798,3383607),(799,3449143),(803,8194254430216298598464748829982734),(810,1017933926738837618),(811,1843418),(812,1085496717980950733),(814,222656742391880),(822,3481935),(828,3449175),(831,1950102072515100703),(837,279807093454708262015361998880),(843,8486466157489234174016),(844,3449191),(850,36271648864101102483046444),(852,794794079433583558814008270886),(856,255041945181199821217651351566),(860,8855364983772758269967),(863,8302021239695461113970),(890,136352328237113),(900,4340945741489597362302450498011150),(909,9298194960922890854439),(915,1058470170803470504),(918,8855473096552094556231),(922,911198830801286066893874798640),(976,138554170261582),(978,792357796324581029851909455904),(996,138554170409056),(1005,138554573144176),(1007,138555110015096),(1018,14832836817),(1023,8855365002463449587776),(1024,3383583),(1027,8855473083357954695207),(1031,9150621011627119288416),(1043,2941215),(1045,3449209),(1047,138554170064950),(1054,3383599),(1055,119311441690777),(1056,279803768576604364068803043350),(1059,36573843403009611417452576),(1063,14206428078128464511811598),(1065,9298023790046486437952),(1076,299615645461887276137289482254),(1079,36574286124867380379582496),(1080,1364638519540318239),(1082,11142297321521979711530),(1088,1771099123350495289358),(1090,2040042),(1095,19647258394216945615552526),(1098,3514721),(1101,3579078221848289452046),(1107,1121496924475826326),(1115,240186664156269352916145717279),(1117,26599578080273431238426646),(1118,195611453197918226425913270294),(1127,9150593984536427307062),(1146,23879015370789649801011222),(1155,1581110),(1157,19647110820264355939139598),(1159,14508844000472858901004302),(1162,3481969),(1176,113812742193233),(1186,19647258394225192691040270),(1191,13208332681418425950255),(1202,1445686270402904086),(1209,131954280636463),(1238,986407080079573106),(1253,1139534964968824946),(1259,123153624793184),(1268,3209985700644520198175),(1269,26599578134303431016497166),(1270,3579064711049474465814),(1276,100616656593031),(1277,968391028141899890),(1283,118761685926023),(1284,114363102478471),(1292,123155906756641),(1293,1288077325875019807),(1307,1058466873409683661),(1312,871610736541923756916582121486),(1313,9298276030114432434290),(1317,8670983144970466771151),(1328,1950094376806318112),(1334,824242854582960266),(1337,1099002568590942322),(1348,972895730301067417),(1356,3579082725447983947798),(1359,118207768879242),(1364,55916988589755603762937888),(1373,194065950040078),(1397,10551929453568162258958),(1407,14508844018487257410486286),(1416,299615645461932318730632953888),(1422,96718677764131256539545629),(1424,824246703410585742),(1429,8855364983771751915550),(1450,571996609764109550677930729494),(1476,8486511180284925698087),(1477,2064618),(1480,86866720579599),(1481,113260301246479),(1482,138553096405056),(1484,138553096519758),(1485,138554573013104),(1487,138553499271264),(1492,138553901924454),(1494,138553096323126),(1496,12987070831177165439005),(1500,26296202859679909463449614),(1505,7600923336362504347663),(1536,101717107900569),(1546,108202698242195238399959087),(1553,12987016787981905813536),(1577,8855364996965891448886),(1578,7600878300365559554063),(1605,1914091971019407408),(1624,8486430115490425069607),(1633,9150620988537844391975),(1634,279803768724178316658479456278),(1642,1445703312832987167),(1644,11806425149670160719904),(1649,23878056036510077672480790),(1654,1824026575072108616),(1669,1139539912234213546),(1681,129207784521867),(1688,16913350874),(1700,108202661326189092844003375),(1705,2064602),(1716,10551893420373096783894),(1720,136343804387383),(1723,1917146),(1730,9298239962829606625341),(1740,138555109884024),(1745,37783396393906147640672288),(1746,238046415151126),(1749,792357796324418850233786949664),(1758,91282754745906970233266218),(1760,113643491624268673533354039),(1765,10552249226735435120654),(1772,238054870876174),(1788,123155906789409),(1797,9298239962829606887517),(1811,9150512907648506642489),(1816,1837521980254511180),(1824,131956429406289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13a4150844d108d 0x36641588485173e 0x178437980351752 0xfc002803d01f2) (w 0xa201ac02900c2 0x178c01a8d7701f2 0xa60028907000a 0x1600285e31432)) (q (w 0xa4002803d0431 0x40d14005806e 0x26b40768a9e8053 0xd6000800508be) (w 0x18d43e5821b121d 0xde3a1878b1712 0xfe3c288531989 0x22dc485805d1961))) (q (q (w 0x2bac413894e80a7 0x1d2435c872d0fa6 0x18612c87a880af 0x1e1400583d90391) (w 0x1832005c0091786 0x18e50d83c71916 0x186a015c02b0d39 0x22f426281d5052a)) (q (w 0x2bac0b5884f19c6 0x1e8c4038057016e 0x43a487910d72 0x19fc03640578012) (w 0x1d8c3b687690eba 0x1a7c31f805880db 0x2bac6d2860b0cfa 0x2f0c3c2878d0d2e)))) (q (q (q (w 0x26b202cc0b70012 0x40768005153e 0xa746618ce280eb 0x2c10d80531c4e) (w 0x1ba400480b7006e 0x1ee21e84688017 0x1d0c3a287490e9a 0x1e3203ec73b09b6)) (q (w 0x2163c287950086 0x370402983470b11 0x1f5c14e843d0a56 0x182c415805d065e) (w 0x1082045c0b71ad2 0xcc460a88bd09ee 0x11e41e0808b02e2 0x19e434c81df07b2))) (q (q (w 0x2402e8d690c16 0x2982045c6e9016e 0x12d4437868f0b72 0x6ec4a2408f9b46) (w 0x3dc02f8a1a8123 0xfc3c8405f816e 0x361404e8bb0807f 0x26e3f387a51c16)) (q (w 0x26c58e806b0f51 0xfe004803f1b56 0x1e2c3e58b1d13ad 0x18143258685007e) (w 0x2dc50d86091002 0x1c403686db0012 0x17442c080090dba 0x1a9201fc0350dd2))))) (q (q (q (q (w 0x223c57f86b103ae 0x1741e3832f00c6 0x18e14a821b016e 0x12d204dc8011435) (w 0x2762dd82e71c62 0x26c325839519b2 0x18c3d48da50d1e 0xdc10d80530532)) (q (w 0x142c05b805700b2 0x1b437485810012 0xfc2e880350012 0x1a2c019862a806f) (w 0x154676862905ce 0x13ac27686930d2a 0x86c60a84c50d62 0x1d3c0b8802b1a92))) (q (q (w 0x1d143a4873d1656 0xdc39d87370e86 0xd42e886e9007e 0x24236850b0002) (w 0x6140d881768057 0x9340078167076a 0xe2c0d7828d05d6 0x242638029034a)) (q (w 0x179403880050002 0x20fc24f8a368067 0x1400083eb00ea 0x1ba40058056806b) (w 0x86c62988688017 0x1da43ae876518aa 0xde3ad87630ed6 0x1ba401b800b00f9)))) (q (q (q (w 0xac2f28033006a 0x592005c50b0012 0x10dc246848f0646 0x27b454c86db0876) (w 0x11b4285800100e2 0x1ba437086ed016e 0x3c50483bf012e 0x2c1bd80f7008a)) (q (w 0xf64060400b8dba 0x2f0c3ca843d13d6 0x436e80090f16 0xcb4107402b8dd2) (w 0xf9c33c84230656 0x35a423c860b07b2 0x131c32c800900ba 0x10f404740338002))) (q (q (w 0x197421b84b4806b 0x1a1404e864719da 0xcbc1e0816b1002 0x1e9c3f6805d1ad2) (w 0x19f42104037816e 0x10f45aa849d065a 0xca01fc0b7053a 0x2401f87a7006e)) (q (w 0x426385d90ba6 0x2cc5754033816e 0xcc30787cd0c6a 0x174c00480b70056) (w 0xa437480010dba 0xae370800b0bb2 0x2f0c31a805d00c1 0x141c2a682111102)))))) (q (q (q (q (q (w 0x159c3fa857f02c6 0x6dc0818a370db6 0xb421a883f00e2 0x281c17e89fb005e) (w 0xfac07d800f0192 0x17642e980050002 0x1e9a017c00901da 0x22c3d48e27006a)) (q (w 0x2405b86ed010a 0x84c04840338dd2 0xa9417385f10be6 0x2aec01a81cf054e) (w 0x1db402180af016a 0x1dac3ae876518aa 0x1ba4019875b0ec6 0x242e98535005e))) (q (q (w 0x1b7400585d90056 0x147408185668057 0xf3c2a283e7081e 0x11407b800f1412) (w 0x4005802b06f6 0x1453688a68017 0xe3a015c0010222 0x17941c6800f034e)) (q (w 0xae00280010056 0xd440080930e99 0x15e40fa864b0dda 0x334294802d0dd2) (w 0xa4c156816703ce 0x1be41c780c713f2 0xac2e985d9001e 0x400580f701da)))) (q (q (q (w 0xca4007400b800a 0xae00084c70102 0x92016c00b01dd 0xa5404d864b10e2) (w 0x11c41ad4025916e 0x24024809f198a 0x10f4420402f8002 0x1e1401786e9016e)) (q (w 0x1d6c36e80091786 0xbc00d8b94805f 0x1e2c3c887950f12 0xe6a017c02d0016) (w 0x234007832b01aa 0x131c04083291396 0xa7403540338002 0x1b7405b80951c4e))) (q (q (w 0xde01986e90036 0x233c629889b033d 0x1d8c3ae876118aa 0x1b740058009006e) (w 0xcc00d85b5005e 0x2dc04a4037805a 0x1ba401b87690ae2 0x1b74016801b0066)) (q (w 0x2e641b788f48037 0x27c2438d23065a 0x12401180810056 0x8e00084c70012) (w 0x246cc829d0171 0x8c37480b70002 0xb436e802f0036 0x2c00d8bad0016))))) (q (q (q (q (w 0x6e005801b1736 0x181c325863d0111 0x8e00486f7053a 0x1e9c02e83c70579) (w 0x82015c7cd0f86 0x76400c80510bde 0x37448a80130e6a 0x192c326864f107a)) (q (w 0x86c015829d0c0e 0x13c09640138012 0x17e426c832d072e 0x21d431686310d32) (w 0x36a00cc7d71986 0xa74303864b107a 0x130c68581b70032 0x2b400981cb00b6))) (q (q (w 0x140008023013e 0x6c016800b0a16 0x4e00486e50436 0x86c66180250f99) (w 0x335430340198012 0x4c3748019053a 0x1b94016801b0a16 0x1aa2009c6e10012)) (q (w 0x181c0b8801989d2 0x1cdc26d87450e9a 0xb400080130e76 0x2ea2009c0090036) (w 0xa74303871b0032 0x2e5400080091b32 0x6c3798013175a 0x2902009c00b005a)))) (q (q (q (w 0x1043c587890ffe 0x32c004805d074e 0x1a14306866d0002 0x1ca00cc0931002) (w 0x1f943e58c01071e 0xe3a00dc0050002 0x86c00384e91552 0x1d0c3a2874d1656)) (q (w 0x26400d80190e76 0xe9c005838d0ba2 0x2400080130196 0xbfc03b84b0800f) (w 0x2445382bb018e 0x440008111000a 0x174c00980070bca 0x176c003c00b1aa6))) (q (q (w 0x462ea80068017 0xa74713806b0ae1 0x1b8400580b7012a 0x1ba42ef80390dca) (w 0x4400380010052 0x4e1f38a4a8023 0x1afc22c83d30039 0x1bda00cc0050002)) (q (w 0x2e4c37781710076 0x105a00dc6e10012 0x11407b801307a2 0x1b9400c86e90036) (w 0x2c00380010022 0x2e36e80070cae 0xb6404f888f0dc9 0x6dc0b4822f02be))))))) (q (q (q (q (q (q (w 0x18343178dbd03fe 0x32c5c883a70126 0x1b7400489730002 0x1e00580070bbe) (w 0x66c003400b873a 0x22003c00b0cae 0x2594188400b801a 0x460038884801b)) (q (w 0x389a009c0071aed 0x2c00680eb008a 0xfac10d809f0192 0x400486f300ca) (w 0x1fa00cc233000a 0x6437480b71ae2 0xd4c00640198006 0x643e5860f0436))) (q (q (w 0x400480030466 0x1c0088d770dca 0x86c00640198dc2 0xc3ed829d0466) (w 0x174c00c400d8fbe 0x194064801c8033 0x6e1b88001000a 0x1732010c1590fbd)) (q (w 0x1a1c19687a11262 0x137c45d804f00ba 0x2dc21e80211772 0x1f24119801b0dd2) (w 0x400487df0006 0x1b8400c8011000e 0x6600380191a62 0x41f5800b0709)))) (q (q (q (w 0x11454f80308037 0x143c5801b0f0a 0x16a200dc00107d6 0x240058e271962) (w 0x1f3430781908017 0x174c379800b101e 0x8cc539856b07d6 0x419486550036)) (q (w 0x1c00480110992 0x134075400b8032 0xfac32a800b008a 0x6426480050002) (w 0x8cc092400b800e 0x243c681710006 0x330c092401b816e 0xc11980b70012))) (q (q (w 0x8c14e89e88047 0x1ba400d80030466 0x4400c80070016 0xd437c40038dc2) (w 0x10443ef87c90042 0xc03c86e9105e 0x6400384c90002 0xe36e80130022)) (q (w 0xc005c0070a19 0x462ea8003873a 0x1400086bf0039 0x32009cd3106e2) (w 0x4c37480b70bbe 0x20bc00180090bb6 0x1b7400380110822 0x1c0388d30801b))))) (q (q (q (q (w 0x3400182830baa 0x174403740038016 0x11c07140078006 0xa005c003002e) (w 0x2c006cd7701f2 0x308c3cf4007800e 0x19442748483112a 0xa7430385f70db6)) (q (w 0x1d942418b108017 0x1bac005875d0e3a 0x3e437986ed0dee 0x39044b98003007a) (w 0x174400480070dca 0x342c06a80688017 0x4062806700b6 0x1bd403d4011800a))) (q (q (w 0x1ba437686ef0dee 0x242e886e50022 0x1bcc001800b000e 0x12c001806f001a) (w 0x1bc00140078006 0x175400385d30017 0xd43d540078016 0x1b942d187b90f86)) (q (w 0xba4264838d0df2 0x2c8423180e91512 0xc5c18c818d02a6 0xa4c15b800f02ce) (w 0x3f407c803d0212 0x57c14588a706d2 0xc00381110186 0x175c001c0050002)))) (q (q (q (w 0xdbc1d58708800f 0xafc52187270466 0x14079826b0526 0xaac2f081a50dba) (w 0x426383b51726 0x992005c0090006 0x20c2b2856307ce 0x40ab831b01e2)) (q (w 0x37e2006c003000a 0x34005801180e2 0xe2c0d283b51c82 0xa42ee828d001e) (w 0xaac00484c7035e 0x400185e1000e 0x360038b8a8017 0x123c25b400b8016))) (q (q (w 0x372c40086850db6 0x177400140139726 0x376434f894e802f 0x130c0648433065a) (w 0x3b400a811d001e 0x1b841f580fb0de6 0x1c0028001003e 0x2c00b80091726)) (q (w 0x4a00ac0030556 0x243768e4100e2 0x1d9446783c88027 0x1be4009875d0ed2) (w 0x1bb400b8b93000e 0xaac00480150dd2 0x1784008800b0006 0x260038d530006)))))) (q (q (w 0x22005c0071aa5 0x9a004c00b01f2 0x1400083eb009a 0x17c3704001808a) (w 0x1bb400b80070dba 0xaac00480010dd2 0x44005800d0006 0x3a000c0071aa6)) (q (w 0x1407e8109010e 0x178c00080090006 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s2573367 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3437⟩,⟨(R u65 Z440 65),Z1370,Z2332,Z3745⟩,⟨(R u77 Z651 77),Z1538,Z2683,Z3923⟩,⟨Z951,Z1898,Z3071,Z4063⟩⟩,⟨⟨(R u65 Z125 65),Z1210,(R (R Z2195 u47 47) u59 59),Z3500⟩,⟨Z513,Z1404,Z2364,Z3794⟩,⟨(R Z695 u13 13),(R u34 Z1723 34),Z2753,Z3946⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),(R u63 (R u61 Z3126 61) 63),Z4109⟩⟩,⟨⟨(R u65 Z232 65),Z1265,Z2231,Z3577⟩,⟨Z543,Z1442,(R Z2483 u111 111),Z3858⟩,⟨Z784,Z1789,Z2897,Z3971⟩,⟨Z1053,Z2013,(R u128 Z3215 128),Z4130⟩⟩,⟨⟨Z341,(R u18 Z1308 18),Z2262,Z3642⟩,⟨Z564,Z1504,(R (R Z2642 u119 119) u123 123),(R (R Z3901 u8 8) u72 72)⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2958,Z4040⟩,⟨(R u18 Z1094 18),(R Z2089 u33 33),(R u128 (R u127 Z3299 127) 128),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3462⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),Z2342,Z3761⟩,⟨(R u77 Z656 77),Z1606,(R Z2699 u114 114),Z3929⟩,⟨Z961,Z1905,(R (R Z3094 u59 59) u64 64),Z4069⟩⟩,⟨⟨(R u65 Z129 65),Z1217,Z2211,Z3525⟩,⟨Z520,Z1413,Z2375,Z3823⟩,⟨Z724,(R u98 Z1739 98),Z2783,Z3952⟩,⟨(R u82 Z1007 82),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3136 61) 63),Z4113⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2240,Z3613⟩,⟨Z547,Z1447,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3863⟩,⟨Z793,(R Z1794 u97 97),(R u128 Z2902 128),Z3977⟩,⟨Z1064,Z2025,(R u128 Z3219 128),Z4136⟩⟩,⟨⟨Z345,(R u82 Z1325 82),Z2274,Z3680⟩,⟨Z610,Z1514,Z2652,(R (R Z3907 u8 8) u72 72)⟩,⟨Z917,(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),Z4046⟩,⟨(R u82 Z1109 82),Z2100,Z3318,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,(R u98 Z2154 98),Z3467⟩,⟨Z471,(R (R Z1393 u95 95) u123 123),Z2354,Z3765⟩,⟨(R u77 Z660 77),(R (R Z1631 u31 31) u64 64),Z2732,Z3935⟩,⟨(R Z966 u81 81),(R u34 Z1917 34),(R u128 Z3109 128),Z4075⟩⟩,⟨⟨Z177,(R Z1234 u72 72),(R (R Z2221 u111 111) u123 123),Z3542⟩,⟨Z528,Z1425,Z2435,Z3830⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),Z1763,(R Z2802 u114 114),Z3958⟩,⟨(R u82 Z1011 82),Z1988,(R u63 (R u61 Z3140 61) 63),Z4120⟩⟩,⟨⟨Z314,(R Z1285 u81 81),Z2252,Z3618⟩,⟨Z554,(R u77 Z1479 77),Z2604,Z3870⟩,⟨Z809,(R u34 Z1810 34),(R u61 Z2917 61),Z4023⟩,⟨(R Z1072 u81 81),Z2042,(R u128 (R u127 Z3291 127) 128),Z4153⟩⟩,⟨⟨(R Z349 u72 72),(R u82 Z1332 82),(R u61 Z2284 61),Z3688⟩,⟨Z615,Z1527,Z2664,(R (R Z3913 u8 8) u72 72)⟩,⟨Z935,(R Z1877 u33 33),(R Z2990 u50 50),Z4053⟩,⟨(R u82 Z1120 82),Z2109,Z3327,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1189,(R u98 Z2163 98),Z3493⟩,⟨Z498,Z1399,Z2359,Z3787⟩,⟨(R u77 Z666 77),(R u128 Z1650 128),(R (R Z2747 u119 119) u125 125),Z3939⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R u128 Z3115 128),Z4103⟩⟩,⟨⟨(R u1 Z207 1),Z1247,Z2226,Z3560⟩,⟨Z532,Z1429,(R (R Z2460 u47 47) u64 64),Z3847⟩,⟨Z778,Z1778,(R (R Z2880 u55 55) u64 64),Z3965⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),(R u61 Z3184 61),Z4124⟩⟩,⟨⟨Z318,(R u18 Z1302 18),Z2256,Z3635⟩,⟨Z558,Z1500,(R (R Z2620 u55 55) u59 59),(R (R Z3895 u8 8) u72 72)⟩,⟨Z816,(R u98 Z1826 98),Z2932,Z4034⟩,⟨(R u18 Z1083 18),Z2064,(R u128 (R u127 Z3295 127) 128),Z4157⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨(R u77 Z646 77),Z1533,Z2679,(R (R Z3917 u8 8) u72 72)⟩,⟨(R Z941 u17 17),Z1887,Z2998,Z4059⟩,⟨Z1135,(R Z2116 u97 97),Z3337,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1156,(R u34 Z2131 34),Z3439⟩,⟨(R u65 Z441 65),Z1375,Z2333,Z3756⟩,⟨(R u77 Z652 77),Z1540,(R Z2694 u114 114),Z3924⟩,⟨Z952,(R Z1900 u97 97),Z3091,Z4064⟩⟩,⟨⟨(R u65 Z126 65),Z1212,(R (R Z2196 u47 47) u59 59),Z3517⟩,⟨Z515,Z1406,Z2365,Z3799⟩,⟨(R u77 Z701 77),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2778 u50 50),Z3949⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R u63 (R u61 Z3127 61) 63),Z4110⟩⟩,⟨⟨(R u65 Z233 65),Z1268,Z2233,Z3578⟩,⟨Z544,Z1443,Z2488,Z3860⟩,⟨Z787,Z1790,Z2898,Z3972⟩,⟨Z1057,Z2014,(R u128 Z3216 128),Z4131⟩⟩,⟨⟨Z342,(R u82 Z1316 82),Z2267,Z3649⟩,⟨Z565,Z1510,(R (R Z2645 u119 119) u123 123),(R (R Z3902 u8 8) u72 72)⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z4041⟩,⟨(R u82 Z1103 82),Z2091,(R u128 (R u127 Z3300 127) 128),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3463⟩,⟨(R u77 (R u65 Z449 65) 77),(R (R Z1390 u95 95) u123 123),Z2343,Z3762⟩,⟨(R u77 Z657 77),(R (R Z1628 u31 31) u64 64),Z2700,Z3930⟩,⟨Z962,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z130 65),(R Z1231 u72 72),(R (R Z2217 u111 111) u123 123),Z3536⟩,⟨Z522,Z1421,Z2376,Z3826⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,Z3955⟩,⟨(R u82 Z1008 82),(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4114⟩⟩,⟨⟨Z293,Z1277,Z2241,Z3614⟩,⟨Z548,(R u61 Z1454 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864⟩,⟨Z796,(R Z1795 u97 97),(R u128 Z2903 128),Z3978⟩,⟨Z1065,Z2028,Z3220,Z4137⟩⟩,⟨⟨Z346,(R u82 Z1328 82),Z2275,Z3683⟩,⟨Z612,Z1515,Z2653,(R (R Z3908 u8 8) u72 72)⟩,⟨Z922,(R u98 Z1841 98),Z2965,Z4048⟩,⟨(R u82 Z1113 82),Z2102,Z3319,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1184,(R u98 Z2157 98),Z3488⟩,⟨Z472,Z1394,Z2356,Z3773⟩,⟨(R u77 Z663 77),(R u128 Z1645 128),Z2733,Z3936⟩,⟨(R Z967 u81 81),(R u34 Z1918 34),(R u128 Z3110 128),Z4076⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1235,(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z529,Z1426,(R (R Z2456 u47 47) u64 64),Z3831⟩,⟨(R u77 Z761 77),(R Z1769 u33 33),(R Z2805 u114 114),Z3959⟩,⟨(R u82 Z1012 82),Z1997,(R u61 Z3149 61),Z4121⟩⟩,⟨⟨Z315,(R Z1286 u81 81),Z2253,Z3619⟩,⟨Z555,(R u77 Z1481 77),(R (R Z2615 u55 55) u59 59),Z3872⟩,⟨Z810,(R u34 Z1811 34),(R u61 Z2918 61),Z4028⟩,⟨(R Z1074 u81 81),Z2043,(R u128 (R u127 Z3292 127) 128),Z4154⟩⟩,⟨⟨Z406,(R u82 Z1334 82),(R (R Z2298 u13 13) u47 47),Z3697⟩,⟨Z616,Z1528,(R Z2670 u50 50),(R (R Z3914 u8 8) u72 72)⟩,⟨Z936,Z1880,Z2992,Z4054⟩,⟨(R u82 Z1121 82),(R Z2112 u97 97),Z3328,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1191,Z2170,Z3495⟩,⟨Z501,Z1400,Z2361,Z3789⟩,⟨(R u77 Z670 77),(R u128 Z1651 128),(R (R Z2748 u119 119) u125 125),Z3940⟩,⟨(R u18 Z982 18),(R u98 Z1937 98),(R u128 Z3116 128),Z4104⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z1251,Z2228,Z3561⟩,⟨Z539,Z1430,(R u128 Z2478 128),Z3848⟩,⟨Z780,Z1779,(R (R Z2881 u55 55) u64 64),Z3966⟩,⟨Z1026,(R (R Z2009 u111 111) u119 119),(R u61 Z3187 61),Z4127⟩⟩,⟨⟨Z319,(R u18 Z1303 18),Z2257,Z3637⟩,⟨Z559,Z1501,Z2630,(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z827 u72 72),(R u98 Z1827 98),Z2946,Z4035⟩,⟨(R u18 Z1087 18),Z2067,(R u128 (R u127 Z3296 127) 128),Z4158⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2329,Z3722⟩,⟨(R u77 Z647 77),Z1534,Z2680,Z3918⟩,⟨Z948,Z1892,Z3001,Z4060⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z3339,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1167,(R u34 Z2132 34),Z3452⟩,⟨(R u77 (R u65 Z443 65) 77),Z1381,Z2339,Z3758⟩,⟨(R u77 Z653 77),Z1542,(R Z2696 u114 114),Z3925⟩,⟨Z953,(R Z1901 u97 97),(R (R Z3092 u59 59) u64 64),Z4067⟩⟩,⟨⟨(R u65 Z127 65),Z1213,Z2200,Z3521⟩,⟨Z518,Z1407,Z2371,Z3800⟩,⟨(R u77 Z704 77),(R u98 Z1735 98),Z2781,Z3950⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R u63 (R u61 Z3128 61) 63),Z4111⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1271,Z2235,Z3579⟩,⟨Z545,Z1445,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3861⟩,⟨Z789,Z1791,(R u128 Z2899 128),Z3975⟩,⟨Z1058,Z2016,(R u128 Z3217 128),Z4132⟩⟩,⟨⟨Z343,(R u82 Z1322 82),Z2270,Z3661⟩,⟨Z588,Z1512,(R (R Z2646 u119 119) u123 123),(R (R Z3903 u8 8) u72 72)⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨(R u82 Z1107 82),Z2093,(R u128 Z3316 128),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3464⟩,⟨(R u77 (R u65 Z450 65) 77),(R Z1391 u123 123),Z2344,Z3763⟩,⟨(R u77 Z658 77),(R (R Z1629 u31 31) u64 64),(R u61 Z2705 61),Z3931⟩,⟨Z963,(R u34 Z1911 34),(R Z3097 u64 64),Z4073⟩⟩,⟨⟨Z175,(R Z1232 u72 72),(R Z2218 u111 111),Z3539⟩,⟨Z524,Z1423,Z2377,Z3828⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),Z1746,Z2788,Z3956⟩,⟨(R u82 Z1009 82),(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3138 61) 63),Z4115⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1280,Z2242,Z3616⟩,⟨Z550,(R u61 Z1456 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866⟩,⟨Z804,(R Z1796 u97 97),(R Z2908 u119 119),Z3979⟩,⟨Z1069,Z2039,Z3222,Z4139⟩⟩,⟨⟨(R Z347 u72 72),(R u82 Z1329 82),Z2276,Z3684⟩,⟨Z613,Z1516,Z2654,(R (R Z3909 u8 8) u72 72)⟩,⟨Z924,Z1850,Z2968,Z4049⟩,⟨(R u82 Z1115 82),Z2103,Z3324,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1186,(R u98 Z2160 98),Z3489⟩,⟨Z486,Z1395,Z2357,Z3774⟩,⟨(R u77 Z664 77),(R u128 Z1647 128),Z2736,Z3937⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z3113,Z4077⟩⟩,⟨⟨Z194,Z1236,Z2223,Z3553⟩,⟨Z530,Z1427,(R (R Z2458 u47 47) u64 64),Z3832⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1770 u33 33),Z2859,Z3960⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),Z3177,Z4122⟩⟩,⟨⟨Z316,(R u18 Z1297 18),Z2254,Z3620⟩,⟨Z556,(R u77 Z1490 77),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨Z813,(R u34 Z1813 34),(R u61 Z2919 61),Z4030⟩,⟨(R u18 Z1077 18),Z2045,(R u128 (R u127 Z3293 127) 128),Z4155⟩⟩,⟨⟨(R u1 Z414 1),Z1341,(R u77 Z2309 77),Z3706⟩,⟨Z617,Z1529,(R Z2671 u50 50),(R (R Z3915 u8 8) u72 72)⟩,⟨(R Z938 u17 17),Z1881,Z2995,Z4055⟩,⟨Z1126,(R Z2114 u97 97),Z3333,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1197,(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨(R Z510 u66 66),Z1401,Z2362,Z3791⟩,⟨Z671,(R u128 Z1652 128),(R (R Z2750 u119 119) u125 125),Z3944⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),Z3117,Z4105⟩⟩,⟨⟨(R u65 Z227 65),(R Z1260 u17 17),Z2229,Z3572⟩,⟨Z541,Z1432,(R u128 Z2480 128),Z3849⟩,⟨Z781,Z1780,(R (R Z2883 u55 55) u64 64),Z3969⟩,⟨(R Z1048 u17 17),(R (R Z2010 u111 111) u119 119),Z3195,Z4128⟩⟩,⟨⟨Z320,(R u18 Z1305 18),Z2258,Z3639⟩,⟨Z560,Z1502,Z2636,(R (R Z3897 u8 8) u72 72)⟩,⟨(R Z829 u72 72),(R u98 Z1828 98),Z2947,Z4038⟩,⟨(R u18 Z1088 18),Z2068,(R u128 (R u127 Z3297 127) 128),Z4159⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1367 u31 31) u59 59),Z2330,Z3724⟩,⟨(R u77 Z648 77),Z1535,Z2681,Z3919⟩,⟨Z949,Z1893,(R Z3015 u114 114),Z4061⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3341,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1176 u95 95),(R u34 Z2134 34),Z3460⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2341,Z3760⟩,⟨(R u77 Z654 77),Z1552,(R Z2697 u114 114),Z3928⟩,⟨Z960,(R Z1903 u97 97),(R (R Z3093 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2205,Z3524⟩,⟨Z519,Z1412,Z2374,Z3813⟩,⟨Z723,(R u98 Z1736 98),Z2782,Z3951⟩,⟨(R u82 Z1000 82),Z1958,(R u63 (R u61 Z3135 61) 63),Z4112⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1273,Z2236,Z3602⟩,⟨Z546,Z1446,Z2525,Z3862⟩,⟨Z790,Z1792,(R u128 Z2900 128),Z3976⟩,⟨Z1063,Z2019,(R u128 Z3218 128),Z4135⟩⟩,⟨⟨Z344,(R u82 Z1323 82),Z2272,Z3670⟩,⟨Z590,Z1513,Z2647,(R (R Z3906 u8 8) u72 72)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4045⟩,⟨(R u82 Z1108 82),Z2096,Z3317,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3465⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),Z2345,Z3764⟩,⟨(R u77 Z659 77),(R (R Z1630 u31 31) u64 64),(R u61 Z2708 61),Z3934⟩,⟨(R Z964 u81 81),(R u34 Z1916 34),(R u128 Z3108 128),Z4074⟩⟩,⟨⟨Z176,(R Z1233 u72 72),(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z525,Z1424,Z2381,Z3829⟩,⟨(R (R Z749 u31 31) u47 47),Z1751,Z2789,Z3957⟩,⟨(R u82 Z1010 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3139 61) 63),Z4118⟩⟩,⟨⟨Z300,(R Z1282 u81 81),Z2250,Z3617⟩,⟨Z551,(R u61 Z1465 61),Z2594,Z3868⟩,⟨Z807,Z1799,Z2912,Z3980⟩,⟨(R Z1070 u81 81),Z2040,(R Z3228 u125 125),Z4140⟩⟩,⟨⟨(R Z348 u72 72),(R u82 Z1331 82),(R u61 Z2282 61),Z3686⟩,⟨Z614,Z1525,Z2655,(R (R Z3912 u8 8) u72 72)⟩,⟨Z934,Z1852,Z2969,Z4050⟩,⟨(R u82 Z1119 82),Z2106,Z3325,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1187,(R u98 Z2161 98),Z3491⟩,⟨Z497,Z1397,Z2358,Z3784⟩,⟨(R u77 Z665 77),(R u128 Z1648 128),Z2745,Z3938⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R u128 Z3114 128),Z4078⟩⟩,⟨⟨(R u1 Z206 1),Z1239,Z2224,Z3559⟩,⟨Z531,Z1428,(R (R Z2459 u47 47) u64 64),Z3842⟩,⟨Z777,Z1777,Z2878,Z3964⟩,⟨Z1023,(R Z2006 u111 111),(R u61 Z3183 61),Z4123⟩⟩,⟨⟨Z317,(R u18 Z1299 18),Z2255,Z3632⟩,⟨Z557,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z815,(R u34 Z1815 34),(R u61 Z2930 61),Z4032⟩,⟨(R u18 Z1081 18),(R Z2063 u72 72),(R u128 (R u127 Z3294 127) 128),Z4156⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),(R u77 Z2320 77),Z3716⟩,⟨(R u77 Z645 77),Z1530,(R Z2673 u50 50),(R (R Z3916 u8 8) u72 72)⟩,⟨(R Z940 u17 17),Z1886,Z2997,Z4056⟩,⟨Z1129,(R Z2115 u97 97),Z3335,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1200,(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨Z512,Z1402,Z2363,Z3792⟩,⟨(R Z694 u13 13),(R Z1653 u95 95),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R u63 (R u61 Z3125 61) 63),Z4108⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1262,Z2230,Z3575⟩,⟨Z542,Z1437,(R u128 Z2481 128),Z3854⟩,⟨Z783,Z1781,(R (R Z2884 u55 55) u64 64),Z3970⟩,⟨Z1051,Z2011,(R u128 Z3214 128),Z4129⟩⟩,⟨⟨Z340,(R u18 Z1306 18),Z2259,Z3641⟩,⟨Z562,Z1503,(R (R Z2641 u119 119) u123 123),(R (R Z3900 u8 8) u72 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1829 98),Z2948,Z4039⟩,⟨(R u18 Z1089 18),Z2080,(R u128 (R u127 Z3298 127) 128),Z4160⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1369,Z2331,Z3733⟩,⟨(R u77 Z650 77),Z1536,Z2682,Z3922⟩,⟨Z950,Z1894,(R Z3017 u114 114),Z4062⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2126 34),Z3434,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
