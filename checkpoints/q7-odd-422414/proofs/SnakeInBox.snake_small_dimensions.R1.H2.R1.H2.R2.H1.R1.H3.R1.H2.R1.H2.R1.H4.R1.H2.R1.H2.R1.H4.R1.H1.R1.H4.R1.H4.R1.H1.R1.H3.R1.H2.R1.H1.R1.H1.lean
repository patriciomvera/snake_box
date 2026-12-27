import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s932943 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1679561) (lf 3162443) (lf 141838208024582)) (node (lf 47830836371475) (lf 114912791199888) (lf 102265050841116) (lf 47830836371475)) (node (lf 2214830097) (lf 761947) (lf 2214830097) (lf 2214830097)) (node (lf 11879686289) (lf 134156727894226) (lf 11879686289) (lf 11879686289))) (node (node (lf 5033385995) (lf 1035941177416278150) (lf 3490145) (lf 5033385995)) (node (lf 7969822190145161576596) (lf 14564368595) (lf 119859250413626) (lf 7969822190145161576596)) (node (lf 11342766215) (lf 6376087639) (lf 11342766215) (lf 11342766215)) (node (lf 16443154611) (lf 8255332443) (lf 16443154611) (lf 16443154611))) (node (node (lf 96217938927759) (lf 12175328519691929477130) (lf 3449251) (lf 96217938927759)) (node (lf 120409073901723) (lf 103367511432038939215151174) (lf 128658296356966) (lf 120409073901723)) (node (lf 129204361732267) (lf 16242262243) (lf 129204361732267) (lf 129204361732267)) (node (lf 1515673) (lf 3350935) (lf 1515673) (lf 1515673))) (node (node (lf 12013707411) (lf 12322848423588720623630) (lf 102264245534736) (lf 12013707411)) (node (lf 86441664369572614550798358) (lf 119311374549144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11142112670088899674150) (lf 129758144512202) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 12685107373) (lf 3359023) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1543626759) (lf 1630279) (lf 3457359) (lf 1543626759)) (node (lf 10268893319) (lf 63228026183699) (lf 126454307012636) (lf 10268893319)) (node (lf 10805829777) (lf 761933) (lf 10805829777) (lf 10805829777)) (node (lf 12550840499) (lf 133605831098546) (lf 12550840499) (lf 12550840499))) (node (node (lf 112161729937549) (lf 14027399367) (lf 3457383) (lf 112161729937549)) (node (lf 50031738724379) (lf 14832836821) (lf 117661569302606) (lf 50031738724379)) (node (lf 15503515783) (lf 6376054815) (lf 15503515783) (lf 15503515783)) (node (lf 9002857885867424759956) (lf 8255283293) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 113810124955783) (lf 119860593524939) (lf 3391869) (lf 113810124955783)) (node (lf 981886983818403986) (lf 118211661586583) (lf 1982578) (lf 981886983818403986)) (node (lf 128654538801323) (lf 127558852821190) (lf 128654538801323) (lf 128654538801323)) (node (lf 94905178124558541550665754) (lf 3383707) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 12013756563) (lf 114363102478534) (lf 126453501706256) (lf 12013756563)) (node (lf 88521357615247) (lf 51133398278171) (lf 88521357615247) (lf 88521357615247)) (node (lf 97318524510375) (lf 1941613) (lf 97318524510375) (lf 97318524510375)) (node (lf 851282596235411612) (lf 3359035) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 11208351879) (lf 12027736550504451858438) (lf 3424599) (lf 11208351879)) (node (lf 14429642899) (lf 120410953375891) (lf 113260301500446) (lf 14429642899)) (node (lf 725166411895472272) (lf 121510733389981) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 16308986035) (lf 7986896999) (lf 16308986035) (lf 16308986035))) (node (node (lf 25840603766799) (lf 14564335817) (lf 3457387) (lf 25840603766799)) (node (lf 87421711769747) (lf 14832803989) (lf 1687630) (lf 87421711769747)) (node (lf 12416589993) (lf 1585318751787155488) (lf 12416589993) (lf 12416589993)) (node (lf 12013854871) (lf 1007711) (lf 12013854871) (lf 12013854871))) (node (node (lf 927837191354310790) (lf 5436448781) (lf 3408255) (lf 927837191354310790)) (node (lf 6936696433977169445004) (lf 118211594469526) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684992683) (lf 127008761233574) (lf 12684992683) (lf 12684992683)) (node (lf 102816351084699) (lf 3359007) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 99516339658901) (lf 1712209) (lf 86871619387416) (lf 99516339658901)) (node (lf 87971601793166) (lf 104576584825608357357961242) (lf 87971601793166) (lf 87971601793166)) (node (lf 96768768688270) (lf 130307900154029) (lf 96768768688270) (lf 96768768688270)) (node (lf 1548473) (lf 3350935) (lf 1548473) (lf 1548473)))) (node (node (node (lf 13356032135) (lf 127008023109831) (lf 3490139) (lf 13356032135)) (node (lf 14429642887) (lf 1089990970819895442) (lf 119858445107246) (lf 14429642887)) (node (lf 1482925) (lf 778331) (lf 1482925) (lf 1482925)) (node (lf 1482805) (lf 1007723) (lf 1482805) (lf 1482805))) (node (node (lf 43433863667727) (lf 15638012041) (lf 3482023) (lf 43433863667727)) (node (lf 120407060603027) (lf 48934106587159) (lf 126458467762266) (lf 120407060603027)) (node (lf 58827831894059) (lf 194621209362531) (lf 58827831894059) (lf 58827831894059)) (node (lf 11946737814) (lf 778303) (lf 11946737814) (lf 11946737814))) (node (node (lf 7674638256168252850316) (lf 14832771277) (lf 3539327) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 5973401625) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 1925227) (lf 15906250925) (lf 15906250925)) (node (lf 103366643761306) (lf 3490079) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1237015) (lf 663629) (lf 119856968712216) (lf 1237015)) (node (lf 2214846493) (lf 120960977617050) (lf 2214846493) (lf 2214846493)) (node (lf 3288719377) (lf 202317387923504) (lf 3288719377) (lf 3288719377)) (node (lf 1515681) (lf 3227973) (lf 1515681) (lf 1515681))))) (node (node (node (node (lf 1204359) (lf 1745097) (lf 3244363) (lf 1204359)) (node (lf 47830836371463) (lf 114912791167120) (lf 113260167282716) (lf 47830836371463)) (node (lf 2214797329) (lf 6241869853) (lf 2214797329) (lf 2214797329)) (node (lf 11879653521) (lf 134156727894194) (lf 11879653521) (lf 11879653521))) (node (node (lf 5033517067) (lf 1035945575462789254) (lf 3514795) (lf 5033517067)) (node (lf 1269787) (lf 14832804051) (lf 128655343566906) (lf 1269787)) (node (lf 15503532199) (lf 6376087631) (lf 15503532199) (lf 15503532199)) (node (lf 16443187381) (lf 8255332411) (lf 16443187381) (lf 16443187381))) (node (node (lf 113810124972175) (lf 120410416455883) (lf 3187075) (lf 113810124972175)) (node (lf 120409073868947) (lf 103366625961301253300994070) (lf 1884262) (lf 120409073868947)) (node (lf 129205167038635) (lf 1892455) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416524441) (lf 3482023) (lf 12416524441) (lf 12416524441))) (node (node (lf 10403111059) (lf 12322848423588720590862) (lf 113259361976336) (lf 10403111059)) (node (lf 86441664369572614550798350) (lf 119311240331416) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11142112670088899674126) (lf 129758144512170) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 12685107357) (lf 3457327) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 9597689991) (lf 47834058006599) (lf 3490127) (lf 9597689991)) (node (lf 14429659287) (lf 133605092925651) (lf 128653330300956) (lf 14429659287)) (node (lf 10805813401) (lf 6241755165) (lf 10805813401) (lf 10805813401)) (node (lf 12148170899) (lf 2007157) (lf 12148170899) (lf 12148170899))) (node (node (lf 112161730035853) (lf 14564270279) (lf 3539303) (lf 112161730035853)) (node (lf 32437673615379) (lf 16443449557) (lf 119860592590926) (lf 32437673615379)) (node (lf 1035923583082487942) (lf 1585318752055656528) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12416606375) (lf 1711434936395464764) (lf 12416606375) (lf 12416606375))) (node (node (lf 113811198697607) (lf 128656686547147) (lf 3416479) (lf 113811198697607)) (node (lf 981886983952621714) (lf 118761685926086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 128655344107691) (lf 127558852821158) (lf 128655344107691) (lf 128655344107691)) (node (lf 94905178124558541550600218) (lf 3522841) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 14161240211) (lf 114363102478478) (lf 133050571571216) (lf 14161240211)) (node (lf 88521357582479) (lf 67626206978075) (lf 88521357582479) (lf 88521357582479)) (node (lf 97318524510351) (lf 893035) (lf 97318524510351) (lf 97318524510351)) (node (lf 4228341807) (lf 3391803) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 13355835527) (lf 127007486189767) (lf 3490135) (lf 13355835527)) (node (lf 10671546503) (lf 133605092909203) (lf 119857371365406) (lf 10671546503)) (node (lf 160532187676712) (lf 121510666338508) (lf 160532187676712) (lf 160532187676712)) (node (lf 16308920467) (lf 7986896983) (lf 16308920467) (lf 16308920467))) (node (node (lf 43433863553039) (lf 15638077641) (lf 3539307) (lf 43433863553039)) (node (lf 102815008792731) (lf 9003002018649834406036) (lf 119861129461846) (lf 102815008792731)) (node (lf 15637881001) (lf 1585317652275527712) (lf 15637881001) (lf 15637881001)) (node (lf 12349489318) (lf 1007679) (lf 12349489318) (lf 12349489318))) (node (node (lf 1187857) (lf 14027432139) (lf 3441023) (lf 1187857)) (node (lf 8117288054694580748428) (lf 1777753) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11611234445) (lf 1908841) (lf 11611234445) (lf 11611234445)) (node (lf 846779546229620890) (lf 3408159) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 810733705035423890) (lf 663631) (lf 95667712540696) (lf 810733705035423890)) (node (lf 87971601760398) (lf 104576584825608357357895706) (lf 87971601760398) (lf 87971601760398)) (node (lf 96768768655502) (lf 15906717900) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548465) (lf 3547567) (lf 1548465) (lf 1548465)))) (node (node (node (lf 900812294652502150) (lf 118211393151111) (lf 3375457) (lf 900812294652502150)) (node (lf 7895918115861830975622) (lf 1089990970954113170) (lf 1425454) (lf 7895918115861830975622)) (node (lf 12081004712) (lf 778327) (lf 12081004712) (lf 12081004712)) (node (lf 12416622771) (lf 1007707) (lf 12416622771) (lf 12416622771))) (node (node (lf 87420906365063) (lf 8560262142083443769480) (lf 3506545) (lf 87420906365063)) (node (lf 120409073885339) (lf 48934106488855) (lf 128657491050586) (lf 120409073885339)) (node (lf 58827026554891) (lf 133606435250403) (lf 58827026554891) (lf 58827026554891)) (node (lf 1515577) (lf 1720442135784439870) (lf 1515577) (lf 1515577))) (node (node (lf 7674638256168252850312) (lf 15906611405) (lf 83572547584016) (lf 7674638256168252850312)) (node (lf 1302559) (lf 5973385241) (lf 1302559) (lf 1302559)) (node (lf 12684992653) (lf 13355992207901063921738) (lf 12684992653) (lf 12684992653)) (node (lf 102816283967642) (lf 3522847) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 17044108140563) (lf 663625) (lf 1245208) (lf 17044108140563)) (node (lf 2214846489) (lf 120960977551514) (lf 2214846489) (lf 2214846489)) (node (lf 11879702701) (lf 202317119488048) (lf 11879702701) (lf 11879702701)) (node (lf 1450145) (lf 3342661) (lf 1450145) (lf 1450145))))) (node (node (node (node (lf 1196166) (lf 1745101) (lf 3342667) (lf 1196166)) (node (lf 10268893331) (lf 1728595) (lf 117658213859356) (lf 10268893331)) (node (lf 10805829789) (lf 761941) (lf 10805829789) (lf 10805829789)) (node (lf 797232803100295312) (lf 134156727763122) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 95118293082253) (lf 1646665) (lf 3539297) (lf 95118293082253)) (node (lf 32437673631771) (lf 16443416787) (lf 133053390143546) (lf 32437673631771)) (node (lf 11745419399) (lf 6376087583) (lf 11745419399) (lf 11745419399)) (node (lf 16443220149) (lf 8255266875) (lf 16443220149) (lf 16443220149))) (node (node (lf 113811198713999) (lf 129206509478091) (lf 3219847) (lf 113811198713999)) (node (lf 837756402579759250) (lf 103367511432038939215151126) (lf 133056611369066) (lf 837756402579759250)) (node (lf 129205167055019) (lf 13208400238163494748198) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963))) (node (node (lf 12013723795) (lf 12322848423038629232654) (lf 117657408552976) (lf 12013723795)) (node (lf 86441664369572614550765582) (lf 1794139) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11142112670088899641358) (lf 129758144315562) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12685058205) (lf 3506479) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 13355786375) (lf 56630687948871) (lf 3539279) (lf 13355786375)) (node (lf 10671546515) (lf 133605361361107) (lf 1277980) (lf 10671546515)) (node (lf 10805813393) (lf 761885) (lf 10805813393) (lf 10805813393)) (node (lf 16308936883) (lf 16443654324) (lf 16308936883) (lf 16308936883))) (node (node (lf 1171471) (lf 15638012103) (lf 3359083) (lf 1171471)) (node (lf 32437673615371) (lf 14564368533) (lf 128656685744206) (lf 32437673615371)) (node (lf 12416524455) (lf 1585318752055656480) (lf 12416524455) (lf 12416524455)) (node (lf 12416606359) (lf 1711434935858593852) (lf 12416606359) (lf 12416606359))) (node (node (lf 113811198828687) (lf 128657491853515) (lf 3359103) (lf 113811198828687)) (node (lf 85837127663781805736280084) (lf 118761685926038) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128655344124075) (lf 1044962122311188646) (lf 128655344124075) (lf 128655344124075)) (node (lf 94905178124557991190806554) (lf 3391773) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 14161436819) (lf 114363102445710) (lf 1179664) (lf 14161436819)) (node (lf 87421577519247) (lf 67626072694811) (lf 87421577519247) (lf 87421577519247)) (node (lf 97318524477583) (lf 893005) (lf 97318524477583) (lf 97318524477583)) (node (lf 4228341791) (lf 3506491) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 11208417415) (lf 127008023060679) (lf 3359067) (lf 11208417415)) (node (lf 118208171532423) (lf 133605361344659) (lf 1294366) (lf 118208171532423)) (node (lf 1417385) (lf 121510666338460) (lf 1417385) (lf 1417385)) (node (lf 133603213598867) (lf 7986798679) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 25840603750411) (lf 14027399305) (lf 3375473) (lf 25840603750411)) (node (lf 120407194837147) (lf 1761367) (lf 128657222615126) (lf 120407194837147)) (node (lf 15637749897) (lf 1859683) (lf 15637749897) (lf 15637749897)) (node (lf 12349489302) (lf 974943) (lf 12349489302) (lf 12349489302))) (node (node (lf 6493974569610265067656) (lf 14832738507) (lf 3473791) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 5973401685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906218155) (lf 7047274537) (lf 15906218155) (lf 15906218155)) (node (lf 103366643826858) (lf 3440927) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 954862087250813074) (lf 5436465169) (lf 102264782405656) (lf 954862087250813074)) (node (lf 87421510402190) (lf 120410684874907) (lf 87421510402190) (lf 87421510402190)) (node (lf 96218677297294) (lf 15906472108) (lf 96218677297294) (lf 96218677297294)) (node (lf 1548449) (lf 3178821) (lf 1548449) (lf 1548449)))) (node (node (node (lf 1006739467) (lf 127007486173319) (lf 3408225) (lf 1006739467)) (node (lf 1253401) (lf 5973385299) (lf 113262180548666) (lf 1253401)) (node (lf 1368103) (lf 778319) (lf 1368103) (lf 1368103)) (node (lf 12685058227) (lf 1007675) (lf 12685058227) (lf 12685058227))) (node (node (lf 96216999387271) (lf 1663051) (lf 3539313) (lf 96216999387271)) (node (lf 102815008776339) (lf 65426915254295) (lf 133055537627226) (lf 102815008776339)) (node (lf 10994736881380184383498) (lf 15705358563) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1515701) (lf 3162371) (lf 1515701) (lf 1515701))) (node (node (lf 7674638256168252833928) (lf 1695823) (lf 85771570872336) (lf 7674638256168252833928)) (node (lf 18144022454295) (lf 5973286937) (lf 18144022454295) (lf 18144022454295)) (node (lf 15906349229) (lf 13355992207901063921706) (lf 15906349229) (lf 15906349229)) (node (lf 4094124061) (lf 3326245) (lf 4094124061) (lf 4094124061))) (node (node (lf 17044108140551) (lf 663569) (lf 86871887822876) (lf 17044108140551)) (node (lf 2214846481) (lf 120410617757850) (lf 2214846481) (lf 2214846481)) (node (lf 11879702697) (lf 65428794531891) (lf 11879702697) (lf 11879702697)) (node (lf 103366442483872) (lf 3211591) (lf 103366442483872) (lf 103366442483872))))) (node (node (node (node (lf 1105927) (lf 14228750536) (lf 3359055) (lf 1105927)) (node (lf 10671562903) (lf 63228026216531) (lf 119857237147676) (lf 10671562903)) (node (lf 10805829785) (lf 6241820701) (lf 10805829785) (lf 10805829785)) (node (lf 1466419) (lf 1099011914909499570) (lf 1466419) (lf 1466419))) (node (node (lf 112710479126669) (lf 5973352521) (lf 3342691) (lf 112710479126669)) (node (lf 50029859676187) (lf 14295916693) (lf 1523770) (lf 50029859676187)) (node (lf 15503581351) (lf 6376054863) (lf 15503581351) (lf 15503581351)) (node (lf 16443154581) (lf 8255135803) (lf 16443154581) (lf 16443154581))) (node (node (lf 96217938911367) (lf 129207314800843) (lf 3375485) (lf 96217938911367)) (node (lf 981871590655615122) (lf 103367511432038939215052822) (lf 1917034) (lf 981871590655615122)) (node (lf 102266259734699) (lf 127008828350631) (lf 102266259734699) (lf 102266259734699)) (node (lf 94905178124558541550665770) (lf 3547567) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 14161207443) (lf 113813078204559) (lf 119856431841296) (lf 14161207443)) (node (lf 88521357615255) (lf 67626206978131) (lf 88521357615255) (lf 88521357615255)) (node (lf 11142112669538808283150) (lf 129207784521898) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12684992669) (lf 3522863) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 10134610055) (lf 12027736546106405347334) (lf 3359063) (lf 10134610055)) (node (lf 118208171532435) (lf 133605361377491) (lf 102265185058846) (lf 118208171532435)) (node (lf 10805780625) (lf 121510733455517) (lf 10805780625) (lf 10805780625)) (node (lf 12550824083) (lf 16443408564) (lf 12550824083) (lf 12550824083))) (node (node (lf 17043571204107) (lf 13490512009) (lf 3391851) (lf 17043571204107)) (node (lf 50031738740763) (lf 16443482325) (lf 133054732320846) (lf 50031738740763)) (node (lf 15637749927) (lf 1585318752055590944) (lf 15637749927) (lf 15637749927)) (node (lf 12416508055) (lf 1007735) (lf 12416508055) (lf 12416508055))) (node (node (lf 927837190414786694) (lf 5436448843) (lf 3383707) (lf 927837190414786694)) (node (lf 85837127663781805736280076) (lf 118761685827734) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11879686315) (lf 127558852591782) (lf 11879686315) (lf 11879686315)) (node (lf 103916399648923) (lf 3490077) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1220629) (lf 113813011087502) (lf 85772107743256) (lf 1220629)) (node (lf 87971601793174) (lf 104576584825608357357961290) (lf 87971601793174) (lf 87971601793174)) (node (lf 96768768688294) (lf 892973) (lf 96768768688294) (lf 96768768688294)) (node (lf 4228243487) (lf 3522875) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 13355901063) (lf 118210990497927) (lf 3391835) (lf 13355901063)) (node (lf 14429708439) (lf 1089988771796639890) (lf 113261375242286) (lf 14429708439)) (node (lf 1482921) (lf 121510666272924) (lf 1482921) (lf 1482921)) (node (lf 1089973376486105234) (lf 1007731) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 25840603750407) (lf 15638143177) (lf 3457393) (lf 25840603750407)) (node (lf 102814874558611) (lf 65426915254355) (lf 1753174) (lf 102814874558611)) (node (lf 1400875) (lf 63229100089443) (lf 1400875) (lf 1400875)) (node (lf 12349390998) (lf 974911) (lf 12349390998) (lf 12349390998))) (node (node (lf 7674638247921714299016) (lf 15906480331) (lf 3506559) (lf 7674638247921714299016)) (node (lf 8117414157133615939724) (lf 5973401673) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685025453) (lf 15638003880) (lf 12685025453) (lf 12685025453)) (node (lf 103366643826842) (lf 3473695) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 954862087519248530) (lf 5436465169) (lf 113259898847256) (lf 954862087519248530)) (node (lf 1318945) (lf 120960977617098) (lf 1318945) (lf 1318945)) (node (lf 1450033) (lf 202317388120144) (lf 1450033) (lf 1450033)) (node (lf 1515697) (lf 3195205) (lf 1515697) (lf 1515697)))) (node (node (node (lf 2885902347) (lf 127008023044231) (lf 3473761) (lf 2885902347)) (node (lf 84628054252200188107210772) (lf 7852433429) (lf 117660227125306) (lf 84628054252200188107210772)) (node (lf 11745435815) (lf 778271) (lf 11745435815) (lf 11745435815)) (node (lf 12148170901) (lf 8255332459) (lf 12148170901) (lf 12148170901))) (node (node (lf 113809185431687) (lf 12175256455500821782538) (lf 3252619) (lf 113809185431687)) (node (lf 120407194820755) (lf 65426781003799) (lf 1785946) (lf 120407194820755)) (node (lf 102816082665643) (lf 16242229475) (lf 102816082665643) (lf 102816082665643)) (node (lf 1515689) (lf 3326211) (lf 1515689) (lf 1515689))) (node (node (lf 1543675923) (lf 12322848423588720623686) (lf 86871082516496) (lf 1543675923)) (node (lf 17044242358287) (lf 119311374647448) (lf 17044242358287) (lf 17044242358287)) (node (lf 1433647) (lf 129207851638955) (lf 1433647) (lf 1433647)) (node (lf 12685107381) (lf 3326251) (lf 12685107381) (lf 12685107381))) (node (node (lf 47830836387863) (lf 114912791199944) (lf 95667980976156) (lf 47830836387863)) (node (lf 2214830105) (lf 1810525) (lf 2214830105) (lf 2214830105)) (node (lf 11879702673) (lf 133605898215603) (lf 11879702673) (lf 11879702673)) (node (lf 178126521466952) (lf 3342663) (lf 178126521466952) (lf 178126521466952))))))
set_option maxRecDepth 65536 in
private def p932943 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97e139831d04bd 0x9aa265c231040d 0xf42266c26f0452 0x28c0eb43d1889e) (w 0x8c611882e2899f 0x106a1f0c44f07c1 0x134e07284d187a2 0xf261e4844d0775)) (q (w 0x113226ac44f0835 0xeec26bc41b089e 0xfa226dc33109b3 0x137620d83e9889e) (w 0x10a2234c27d08d1 0xbda214c3450786 0x4bc1ab44df848e 0x132e12984ca825f))) (q (q (w 0x64c0da44e184da 0xf1c1ed44e3810a 0x139e0c881b489cb 0x752274c3e10869) (w 0x115c1dd44eb8322 0xeec1e3845888af 0x10e41eb43db87b6 0x82413644ed87c6)) (q (w 0x13c603c81b489df 0x13ce13e81030661 0x13d618c831b0965 0x13de2618395096d) (w 0x9ba27cc0af01c5 0xc7c24944e189c2 0x25c07a44fb8632 0xb34155838089fb)))) (q (q (q (w 0x68c1c744ff8516 0x14060fc80f28347 0x1076224844b0839 0x1022281c4230841) (w 0x108c20544098872 0x141613183e50817 0x1052283c0b90009 0x142620d8415889e)) (q (w 0xfb2285c39b0941 0x112c1f5450d878a 0x1436286841887d7 0x12287c5070941) (w 0xfea287c50f016e 0xf061ee81ff0782 0xeea1eec21904d1 0xf0c1f1445388a6))) (q (q (w 0x144605f800487c7 0xf54208c4410821 0x103a220c2c707ab 0xf1c1f3440f889e) (w 0x144e207841a87cf 0xf62224c44b0891 0x108419743d9878a 0xfd40ff43c5878a)) (q (w 0x5941f0841a8a2b 0x146614882cc8a2f 0xcca28dc0bd0009 0xcec1b1451d883a) (w 0x148605f80ee8a3f 0x106c203c44f080d 0x105a292c2630a47 0x49c1a745278896))))) (q (q (q (q (w 0x1de0cf80768a53 0x7bc0b284ed01c9 0xf6e1ed80e4833f 0x214276c18f0369) (w 0xf0e1e184368a57 0x5760a8815d06c9 0x9b2216c44f0859 0x4e40e54437843a)) (q (w 0x23c00241cb83ba 0x110c1de444f812a 0x123c0218460877b 0x53c0a5452d893a) (w 0x129c09c849a8297 0x14c618e84b08a5f 0x14ce18c831d0955 0x3d21e3c3c707dd))) (q (q (w 0x12400243ef80f2 0x14de1f484468a6b 0xd8a29cc04901e5 0x9ba29dc13706d2) (w 0xc6c254453d848e 0xc7427a82470a7f 0x14fe18e853e8a83 0xbe211dc3530475)) (q (w 0x10e421845438186 0x5440ab81708863 0x55e225842e82a3 0x14ca217c4e902c5) (w 0xc6425c44398a6a 0x13a618c84ba8973 0x12fa200c4430801 0xdac1d644438a22)))) (q (q (q (w 0x151e1b583788a8b 0x152600a801905a1 0xb422a5c06305f1 0x134137454d8436) (w 0x6d4096812a8a9f 0x154e03485518372 0x7fc00083bd07e9 0xfd60d2838e877b)) (q (w 0x3ba2aac1910371 0x156605f8557811a 0x12b2089c3c10225 0xc7424b43c1863a) (w 0xc5410283168ab7 0xc5e13e8330862b 0x9a22aec4230875 0xf54162455f848e))) (q (q (w 0xec61d883af01c2 0x2441eac0990009 0x384268832c8ac3 0xbf412a82f88ac7) (w 0xca403f80e084ab 0x15960c883888653 0x6d22b3c347067d 0x112c1e945698316)) (q (w 0x136626c832c8ad7 0x15b61198229069d 0xd6a125c24b05ed 0x6a1adc39906d6) (w 0xcc2006c00d045e 0x382289c2c70a26 0x105a2b7c0af03da 0x134419844178ad6)))))) (q (q (q (q (q (w 0x7b405280e08ad7 0x1fc16c84408ae3 0x2c00d44418652 0xb422b9c05d00b2) (w 0x142419645758432 0x1574210450985e2 0x157627283288843 0xeea2bbc56b01c1)) (q (w 0x64c002445188a2 0x4840e181b68af3 0x15ee18084d88387 0xe121fdc3fb03fd) (w 0xe6c2bd457d8af2 0x113426a832a8af7 0x104e2118412889b 0xeec0e683c708b1))) (q (q (w 0x134626880e0839b 0xb3226ac0650009 0x4c134457f8132 0x3c137458184d6) (w 0x7222c1c54d0436 0x884165458583ba 0x6841c745878afe 0x4aa0d0c3810712)) (q (w 0x16260d981b5002a 0x6ca2c5c33b0341 0xfe40ff458d837e 0xd24097835087f3) (w 0x163e1a98376825f 0xeea2c8c0af05e5 0xeea2c9c39b064a 0x1494198444d889a)))) (q (q (q (w 0x106621184188b2b 0xc042c984d7065d 0x97e106825e89af 0x13ea03bc06100ed) (w 0xabc1fa44398872 0x13ee192856e87eb 0x72a0e1c0890385 0xc6c28941cb873a)) (q (w 0x15be18c857a8a27 0x15da220c31f0881 0xc642844577863e 0x135e18f84d68a13) (w 0x7fa000c3bf0001 0x11641dd41ff87ee 0xeee22a83ba877f 0xf3a1e6c44b0799))) (q (q (w 0xfcc1e543cf8846 0x7fe22281fe8797 0xf7a1f9c43f07f1 0xfc400043df87e2) (w 0x72e0f581ca8003 0x16121f8c0fb0881 0x1b42a843f78152 0x5221fcc00300ce)) (q (w 0xe220a4c1d50232 0x6da211c383054a 0x2340da443f8252 0xa1417c44418326) (w 0xb42222c2c50146 0xf64070444b843e 0x105c178445588ae 0x11660468004882f))))) (q (q (q (q (w 0x5541ba457b8126 0x164e1b083670b0b 0x13c22cbc0110009 0xec07944f1830e) (w 0xb1c01684ee8b33 0x166e031800489df 0x44e1b7836d0225 0x164a2cec0a305f1)) (q (w 0x4c1684593848e 0x1136139844c8b3f 0x122d0c1370a3d 0xa4400245a380ce) (w 0x112e04c844a8b4b 0x169e1d5841d0659 0x122d4c28f0599 0x8f413045ab801e))) (q (q (w 0xd44116834a8b5b 0xae086802a845b 0xa5a2d7c21f059d 0x6d214bc2fb00d6) (w 0x8241a445b180d2 0x83416045b386a6 0xd840a183748583 0x50c0ec45b586ce)) (q (w 0xe8c1e445b783c2 0x16ee0c881b28b73 0x81a20bc41701c1 0x1612187c311061e) (w 0x96e1b0836704b6 0xeb2188c3c508ad 0xc340ee832f083a 0x6dc0cd8196875b)))) (q (q (q (w 0x24c094819b8372 0x107615084ca878b 0xd841b38371028d 0x161604c85ae8997) (w 0x16f618282d50655 0xbe214bc29705ed 0xa1c16042f78172 0x22421f42c18722)) (q (w 0x96612c8206887f 0xbc22dfc1910b11 0x81414b40df81be 0x51a14bc59304b6) (w 0xa9426f415582aa 0x61c0d942a5855e 0xa5e123829689bf 0x3822e0c42106f1))) (q (q (w 0xb32176c2c505da 0xbf22e1c2930122 0x6da2e2c2950186 0x132c2c945c780f2) (w 0xbde14a82f68997 0x15d22c9c2a10531 0x4ba2e4c06b00c6 0xdea097c349046e)) (q (w 0xd2613e83170842 0x155a2e5c2870589 0x65c0da45cd8162 0x9f42e083168b9f) (w 0xc3408085a68b83 0x174605482f08b4f 0x168a2e9c1bd0235 0x99c17e45a3802a))))))) (q (q (q (q (q (q (w 0xcaa2eac29105a2 0x8242ca45d78a4a 0xc7416682d105a6 0xb3c15084e08bb3) (w 0x1512270c54d0436 0x2b400045458732 0xe9c2c840ad8156 0x16e61c885b88b23)) (q (w 0x176e15582a10701 0x52e0b9814b02e9 0x9820bac2530499 0x80c17042538a46) (w 0x6540eb42df85be 0x4d411c8572832b 0x1a40ea405d80ba 0x56c014413583b2))) (q (q (w 0x172a014c0d301aa 0x2a40e540d38726 0x29c19280e28153 0xb86080847c8473) (w 0x7740e585370a89 0x86c01f826c8397 0x9f428e85448a47 0x14de10d80048a3b)) (q (w 0xb2e16585a3059d 0xbe22a2c0650b55 0x4e421742a98552 0xc7c24a41398a8e) (w 0xaa61548206885f 0x15ce04780bf01e9 0x16ae09281fb02e5 0x164c16745cb81e6)))) (q (q (q (w 0xbec15182588b27 0x52a12cc22905fa 0x5c00a854f0a82 0x9b20a5c42f012a) (w 0xb3a0bac54f02ea 0x15342a7826d083a 0x14040da42a38436 0x1a40dc441d80d2)) (q (w 0x3cc04a80048a83 0x14fc299842f0ae6 0x148604785208a9f 0x10bc2a78047000a) (w 0x88229fc53f0a66 0xb4416682218456 0xe2614783888a9f 0xb3412a822b0551))) (q (q (w 0xaa6148825585a2 0x14462998511085d 0x14fc21780e90b56 0x11c15480048a7f) (w 0x25c299853f09fa 0xc6c18e84a9085e 0x14fe09381b68553 0x3d22b9c0930009)) (q (w 0x10bc154804d0af6 0x140a585ca8b57 0x1342d580c1017e 0xa8a0a5c42f0552) (w 0x12151c04d012a 0xa8c02680f5083a 0x52c18d842f0966 0x12cc04b82a90632))))) (q (q (q (q (w 0x10bc18d83190296 0x3bc2e484388297 0x14cc217844f01e6 0x1242a942a389ea) (w 0x25c07980ef0872 0x13d4299814b085e 0xa8416742a38546 0xd82154c21b0a9a)) (q (w 0x66a0aac36702aa 0x4400982d1051e 0x30405f851101da 0x23e04780ee81db) (w 0x12a415180ed085d 0xd3a076c31d0636 0x3bc2174361846e 0x10bc254809701da))) (q (q (w 0x12076c31d0636 0x14d4076441d8aae 0x10bc1518559085e 0x3b4079842e81db) (w 0x9bc12c826a81db 0x3b42b9842e84b3 0x3b6151842f0ab2 0x173a135c09701e5)) (q (w 0x66c0958117025a 0xa8e0fc81b684df 0x52c00285c90aa5 0x10e6076842f01ce) (w 0xcce2a384210665 0x10bc07384e10871 0xc340e5442181da 0x113e1f381608873)))) (q (q (q (w 0x126227ac31908cd 0x13f229ac14b0632 0x12f2210c42f0842 0xa8c07643198632) (w 0x156c21c83c08aa7 0xcfc0a581550296 0x154c0948549051e 0xbd4299831d093a)) (q (w 0x144405185530a92 0x2d418e84830182 0x10bc210853301ea 0x8821e0c42f012e) (w 0x88616882cd0026 0x108613780110335 0xa8a21cc1790a69 0x10bc1e080ed01d6))) (q (q (w 0x1b40fc81b48547 0x3ac02480050aea 0x10bc1e0853101da 0xcdc0aa84e88a23) (w 0x12e408e83b5068a 0x64c18c833f031e 0x1b416882670412 0x140a585110aa2)) (q (w 0x10bc07580490546 0x52e1e0853101da 0x10ac1f3843902c9 0xee429a84f50296) (w 0xa8c08e8043005a 0x175421783c10a62 0x3ac2988049000a 0x3b421783c101d2)))))) (q (q (q (q (q (w 0x1352075c31b096e 0x47426f40ed8126 0xf9c1e38161038e 0x6dc07681b28297) (w 0x71e033838481db 0xd82133c049086d 0x95c1b342138426 0xe422f425786c6)) (q (w 0xc423142a38066 0x98a151c2a30922 0xe41ed4319841a 0x9cc1298330868b) (w 0x1244052848284a7 0x5ec08d4361893a 0x165c0b743b582fa 0x4fe09f813502e2))) (q (q (w 0xf061c184230345 0x14e41e3c04d0255 0x441e3442b81e6 0x10be03682fc878f) (w 0x1221cc44b0441 0xa3c0644491808e 0x137e04b85008973 0x13a61108127009d)) (q (w 0x98a1e3c575078d 0xcb420d840704e6 0x128429684f58606 0x144601683b90902) (w 0x126423f84f5092d 0xb41dc851103d6 0x11fc07f8472892f 0x11d407f848088e7)))) (q (q (q (w 0xb4c24b847303d6 0x2fc05880db00a6 0x13a40e08209059a 0x4b41e38221024e) (w 0xb4403481b909be 0x14e04b800500d6 0x14c04b81f901dd 0xee413a859480a7)) (q (w 0x126c0f584a681b7 0x14c0fc80f3008e 0x442804053812e 0x23e05e808e825b) (w 0xf1e2a480190b25 0x11ce04a804701e9 0x3ca23ac1250371 0x23c04b847f8922))) (q (q (w 0x1422248c05303f2 0xec00244978602 0x4c2c984388077 0x12606080050092) (w 0x10e6180830d090d 0xb3c15085550531 0x44009808f05a2 0x25407780c101e6)) (q (w 0x23c002805303f2 0x75a029c05303f2 0x36a04ac0f10a8a 0x540b94499841a) (w 0x80414144df801e 0x9cc19742818502 0x13a61d385d08507 0x4ce099823706ad))))) (q (q (q (q (w 0x6d211bc2930009 0xe741dd44f58782 0x144609480048a03 0x6dc0d9803d09a9) (w 0xac02b452d82e6 0xae100822f00b6 0xe7c19b84290775 0x8be0e080a080af)) (q (w 0x11ea119c23306ad 0x15042ab442985b2 0x10a425b4531811a 0x12248c4910853) (w 0x14ce16681b500da 0x65a239c09708e6 0x14d60db81b300ca 0x1ac2a0c1250009))) (q (q (w 0x25c23982cd036e 0x125416984910852 0x11ce0f5849b03da 0x41c11780610009) (w 0x21c0db81b5024a 0x11cc24d81c105a6 0x8be0f6849503d6 0x11ce0f381e50235)) (q (w 0x1332248c51b09f9 0x13b2126c201049a 0x13540eb44cd811a 0xbfc17c843889db) (w 0xcac1d483788a93 0x102420d84350776 0x8c0b14553880e 0x10041dd824107c6)))) (q (q (q (w 0xcac28a83010752 0xf7c20243a98b7a 0xe740118241027a 0xf9c1e481630736) (w 0xdbc1d484250836 0x100a09ec37906da 0x8c184824107e6 0x58c1cd85bd0656)) (q (w 0x10ec1f383c90a06 0x82c09e843d086a 0xc742a9826104c6 0xe2c0d4402384e6) (w 0x7241d5806f030e 0xf341f58449019a 0x209ec39d03ba 0x16420b1c3fb006a))) (q (q (w 0xc8406941a9864a 0x82e04c847481a7 0x13e2120c39b07ed 0xc8c1604321864a) (w 0xc8e1d983b08583 0xeb2192c0030789 0x7ac0a5436d873a 0xc860f683208297)) (q (w 0x94a141c31d0505 0xc742264253863a 0x5d60268174863b 0x65202bc39100ad) (w 0xe3c1c1419587ea 0x3c2cf436f8846 0x31600180c48707 0x36c289802d07dd)))))))) (q (q (q (q (q (q (q (w 0x140c19640db876e 0xea60df85d28717 0x153a1d6c08d0ad1 0x14c0da800500da) (w 0x65c001812a8763 0xede0ce81b48767 0x6d40db80690a81 0x8b41ab406980a6)) (q (w 0x11c24a422d8696 0x5041a08193000a 0x6e40df822d0752 0x5cc0b781ed036e) (w 0xd5e0f684948697 0xd2c0078005011a 0x15140d9434b82e6 0x106c27943c5836e))) (q (q (w 0x9dc1068263080e 0x12c426184b708da 0xb411783b908f6 0x10402680530382) (w 0xf140b9834b06ae 0x1264236427782e6 0x46a1a5c4b1096e 0x16c42ab43c5875a)) (q (w 0x150413b43cd811a 0xfae1ab83cd07bf 0xd2a1f7c1e70235 0x130c246847b01fe) (w 0x3cc058802d0082 0x14c215847f01de 0x8bc1f581c1035e 0xd5c13b8127023e)))) (q (q (q (w 0x2c613984b080a7 0x11b20d7c3cd0009 0x14c084834b84fa 0x46c1d483ac87d7) (w 0x88c12683ad8282 0x3d403480bf023e 0x1340b88005011a 0x1a613b8125024e)) (q (w 0x2fc03483ad02e9 0x5c4002808d01ea 0x9dc092811f009a 0x1a604683b0809b) (w 0x834160844301b5 0x130c258846d0992 0xcc420d840f0212 0x9dc093804d024a))) (q (q (w 0xee402980f7045e 0x7e422040db87d6 0x1a425b805301b6 0x13413b8127024a) (w 0x126c0f6849507be 0x7ac24d404d83d6 0x1a62a080ec80a7 0x95c1ba40db878a)) (q (w 0x5ec2e9417586c6 0x4c6029804d0262 0xd5a0f5c36b0b81 0x5f40bd813101b6) (w 0x46a026c04d00a6 0x75a029c1e103be 0x77c0a440db80c6 0x52604581b48263))))) (q (q (q (q (w 0xcf20f6c1910781 0x6442dd836f0246 0x93600b809a845f 0xbca12bc1890235) (w 0x31c0ec4277847a 0x10bc0eb40c7826a 0xa3c1c041358186 0xb06147857e83b3)) (q (w 0x95a1abc1890769 0x74a1bac1810306 0x6d205bc1e3016e 0x74e0c885bb002a) (w 0x5409082570369 0x4400781b6802b 0x5d40ac83628703 0xeb604881b486c7))) (q (q (w 0x6d40db812304ad 0xee60df811a8763 0x38c19080a5090d 0xe8c1cf84a2878b) (w 0x40407f845a873f 0xe8e22783be8203 0x134a12ac28f04a9 0x14021efc2830072)) (q (w 0xd7c2b243eb809a 0x30c2e2829503b6 0xfce0a184ea83b7 0xee60f881bd0772) (w 0xfde078800f01dd 0xfdc07a81f90701 0x4b40dc40f58126 0x6da096c093036a)))) (q (q (q (w 0x2140db4015802a 0x71c0da43f78382 0x13540e344038326 0x101601c819e838f) (w 0x35406880270625 0x7be0f78494804f 0x108e03680650599 0x1a2215c4cd00d1)) (q (w 0x2540774069879a 0x6dc2cb80f2812b 0x16ec2d184e6885f 0xc141fd443b8aca) (w 0x7b421d443d8612 0x110e03c80e08877 0x10da224c2950a85 0xda42d0444d807e))) (q (q (w 0x10c6218835c889f 0x10f223ac301065d 0xcec21d447f8002 0x12660a381748877) (w 0x5ca266c2710b01 0xfaa275c381024a 0x10c61ce836b0862 0xef223ac27d08e9)) (q (w 0xa7c02f8009044e 0xcbc1d58251003a 0x33407180e1065a 0xf642818447019e) (w 0x7241f683e9079e 0x1340ee80a5061a 0x13a2004c31f073a 0x9f41bc401d8606)))))) (q (q (q (q (q (w 0x3360bc854680bf 0x33e0a7815906c9 0x14fc0d984df09a9 0xcdc21840e1824e) (w 0x726278845482b3 0x14d2128c0390641 0x4742e3429f823e 0x12ea190c16701ca)) (q (w 0x12f21bcc3990736 0xe4c26443ab872e 0xcbc13a84b0879f 0x83402b84c684eb) (w 0xcb415f84d080af 0x105a106c3af0a12 0x83610682b7057a 0xd9215bc2e70645))) (q (q (w 0xe6c1d542bd86e2 0xe641cb84c4857f 0xaf60a182bc85cf 0x123213ac27508d9) (w 0x9cc2314323861a 0xaec131439b84fa 0x115c26d83db0816 0xeae05385628577)) (q (w 0xcba1f4c27d0621 0x15bc255441784fa 0x1fc01c80e4888f 0x106415c82f088c7) (w 0x12f601881648573 0xa74127803702c5 0xbc417982390512 0x1364293822709ca)))) (q (q (q (w 0xc0c2288311077e 0x123426483a1014e 0x115c15c8454814f 0xebc106416389b2) (w 0xc0c1d5416382c6 0x104c17482c4841b 0xa2622b84d908aa 0x15e26480570985)) (q (w 0xfea14ec30108cd 0x58a15cc30b060e 0x14d2174c0af074e 0x48c2dd43038246) (w 0xade17582b6860f 0x106c272840f05d9 0xadc19642eb884a 0xc06542b785d6))) (q (q (w 0x12fc18082e885d7 0xbb629784c685d3 0x282185c0ad0879 0xf3c25b406180c2) (w 0xe9e18084ba8743 0xa1c06980dd05e1 0x15e02b84b081a7 0xe7c25283a50989)) (q (w 0xe407c83c481bb 0x12842558493090e 0x3e407e845c873f 0x123405484be874b) (w 0x128a054c4a7098e 0x8e41cf43ab873a 0x45c08c81848473 0xe94170845e879f))))) (q (q (q (q (w 0x127401c848e85c3 0xfee1ce850a874b 0x120221ec0f90ae1 0x121e1e282398472) (w 0x124e1ce83970949 0x1fc14482d9056d 0x834246428985b2 0x1fc23d420d897e)) (q (w 0x3ec07c846e856f 0x11c407f847c894b 0x19412644a5894a 0x118c139856a849b) (w 0x121e0f784868977 0x10a423d84bb096d 0x12c412884a689a3 0x40c22e44f1897e))) (q (q (w 0x129a080c10108de 0xe9411c446f85d2 0x118c23d4239891e 0xe9621284e5092a) (w 0x9d2231c30d0905 0xc1c27b42758602 0x2c419743078742 0x3f40818470865f)) (q (w 0x117c07d845a88e3 0x147426344f988e2 0xccc263450188da 0x12ac01984668667) (w 0x144e0d5822c8a17 0x3fe23b80ff0905 0xa74081830108f1 0x11ec081846c88ef)))) (q (q (q (w 0x140c139832a88f3 0x13dc28f80a907da 0x142c13044838872 0x110a130c2f30956) (w 0x29409e81b507a6 0x35c1588074827b 0x134424a40d181a2 0xad406bc4b103de)) (q (w 0x6d4094809a8563 0x11fa179c5890366 0x9ec01a80370156 0xf4e04e82b08157) (w 0x2740f783a50961 0x4340c081fc874b 0x79c13e846d0887 0xbdc179818d0236))) (q (q (w 0x27415a815f0742 0x1112268c2ff0646 0x142e22984550822 0x142a1d5c3990755) (w 0x1604287451f80fe 0xe741d5824705f6 0x110c22f42e585ca 0x147c239811b04fa)) (q (w 0xbdc179818d05ca 0x27415a81ef02be 0xf4c268827105fe 0x1fc1ce850a8a4f) (w 0x7bc293847d0902 0x11f618684d105fe 0x114c1ed841109dd 0x1254229c07f0823))))))) (q (q (q (q (q (q (w 0x9c4268847d0926 0xff223ec3d303de 0x81c112820f03fe 0x90c142828d0586) (w 0xe5412e82fb05f2 0x39405180370742 0xad40f7807f0652 0x111419441ff892a)) (q (w 0x103c21284e500fe 0x115a107c3310836 0x7fc107848f073a 0x106c28184e5081e) (w 0x7bc23e8331084a 0xf4c184830505fe 0x11b4226800483ff 0x27a121c27104fa))) (q (q (w 0x28c1e580d500de 0x90c1988577084a 0x46c17b81e703f2 0xe8424a82b70646) (w 0xbfc04e82b509ee 0x1202037c1bd0376 0x9c428f839d05ca 0x1bc18682ff041e)) (q (w 0x12540f783d303fe 0x6ee07d8494813f 0xe94196409f813e 0xd6c26341ff813e) (w 0x109c11e82470672 0x28c25380ad04b2 0x1362107c393072a 0xb1c104853d0756)))) (q (q (q (w 0x83c196841b081e 0xca4072802d006e 0x109427281ef00fe 0x27c196841b085a) (w 0xde0dd849503fe 0x27e26d82710821 0x3ec01b81ef08dd 0x6ee0bc81ea806f)) (q (w 0xdfc2bb830f0b39 0xd44138856d091a 0x5c00784370012 0x6cc032809b030e) (w 0xe842538123036e 0x2740f782b109ee 0x6fc03f82b501f6 0xe9a0f5c2d9006e))) (q (q (w 0x11ba0ffc29d0376 0x7ae07d81ef03d6 0xb6407d84bb095d 0x3ec04e80d6841f) (w 0x6540e340d7856a 0x6d417980c30892 0x15720cac19103a6 0xcb40eb84250146)) (q (w 0x2740ca806f03e2 0xe840c882d901f6 0x133c0b1406f856a 0x12fc106830103c6) (w 0x57c1d0819100de 0xb6415a80fb03de 0x35c0f583af00fe 0x1bc0df830680df))))) (q (q (q (q (w 0x1152037c2b503d6 0x35e0f7834506c2 0x147a0b1c4bb0939 0xda0e3c4d905fe) (w 0x3ec0e3403785b2 0x7841f941c785b2 0x16fc0de811b03d7 0x90e0af820d8876)) (q (w 0xe6412184bb0959 0x96616c80fb038e 0x15520cac3b90329 0x9c40948437001e) (w 0x28c0618577000a 0xcf408d81e103ae 0x9640ca813106de 0x1fc16c80fb03de))) (q (q (w 0xad401b819100de 0x12aa061c15f013a 0x90c2b78379068a 0x65603f82d901f6) (w 0x6541068379013d 0x3ec0f7815f0186 0xdc037807f05b2 0xd1416c84468187)) (q (w 0x65603f80fb057e 0x8361078397038d 0xbca107c2e7038d 0x95c1d881df01b6) (w 0x9c422640db8236 0x7f400285770222 0x33c09a80a30176 0x91c06d81e10b6e)))) (q (q (q (w 0x15dc26680048177 0x4d408d85b70146 0xcfc05d81bd03e2 0x8341078247052e) (w 0x3ec04e81ef02be 0x1bc03f82d9056a 0x65201bc0c3006e 0x30c01b82bf013e)) (q (w 0x1fc16c80fb03de 0xdd42c4403780de 0x71c1ce81628177 0xd42061c2d901f6) (w 0xcec0db81b3049a 0x18c17e40db8246 0x6d4090809b07f2 0x96a09ac1bf0b1a))) (q (q (w 0x58e17d82fd06fe 0x15dc10482710abd 0x4d40b180a307e2 0x3ec04e824701b6) (w 0x6fc03f82d9056a 0x36c1d581c681b7 0x1bc0f7815f0186 0x2ac25040c3806e)) (q (w 0x115426c83db09b6 0xb6407d80ab8512 0x1bc06183fb00fe 0xc0c19f40c383de) (w 0x37404f40db822e 0x3ec0f7820d052e 0x1bc03f82d9056a 0xdc0df80c301b6)))))) (q (q (q (q (q (w 0x30c1fd80aa8187 0x1fc16c80fb03de 0xa2425f40ab80de 0x74c04d822f03b6) (w 0x2740f7819109ce 0x45c03782b501f6 0x30e0558037037e 0x14f206ec20d0329)) (q (w 0x19404d821d0702 0xcfc09183b10366 0x2741078115052e 0x27a09ac1bf056a) (w 0x30c06e8135057e 0x1fc16c80fb03de 0xde055803700de 0x162c27f81b10711))) (q (q (w 0x1be147833b045a 0x6dc16880190a9d 0x30e04c84d48157 0xa3c03785890156) (w 0x3760af8037096e 0x112c09ac3ad0009 0x112c0024163851e 0x58e0b18193051e)) (q (w 0x65610182ab0b0d 0x58c19e81d90342 0xdc06e84b7051e 0x58e2ed82e281bb) (w 0x12c20cac1950345 0x94151839b0bb2 0xb8c18782ad01b2 0xb442a780c5042e)))) (q (q (q (w 0x46c0d685a904aa 0x3161478195070a 0x68c10282af0495 0x112c037857d01b3) (w 0x7e40f8828f018a 0x27406e81bd096e 0x136a062c03701f6 0xdc25b40dd84e6)) (q (w 0x76e26a81b68363 0x6fc091844b0b1a 0x2440024123851e 0x48c2b080aa83bf) (w 0x3140d8828f037e 0x9f40bc8138818b 0x76c2c441238062 0xa940d141398256))) (q (q (w 0x160c03781390afa 0x15d2037c28f048e 0xe2209cc44b03be 0x176c27f82c109aa) (w 0x4e40d8c33d0342 0xe3a037c28f00de 0x100c00241db854a 0xa3c123858303b6)) (q (w 0x45c0df81390362 0x31425b828f00de 0xa0a037c03702be 0xc0412883d10836) (w 0x316259849f0952 0x139411c84fb073d 0x7bc21c832f084a 0x121c06f839e8273))))) (q (q (q (q (w 0x109420d84e5082a 0x7bc21c8139065e 0x165425840df87f6 0x12fa0d8c2a30736) (w 0x144411641db84ea 0xa8c26981da83bf 0x11cc0fe420383de 0x434258840502ee)) (q (w 0x6cc03c811d0406 0xdfc0ef420d836a 0xdc0628293041a 0x3ec037828501be) (w 0x94119805c83bf 0x1e41648203069e 0x9614985110372 0x46c012837f0a25))) (q (q (w 0x77c0de81f903ee 0x31404e828501be 0x9607d803700de 0x6d403c820d0271) (w 0x77e0f3844280bb 0x8360db834705a1 0x4e609c81df0405 0xb34106821502c5)) (q (w 0x46c09c807905a2 0x1202ec05d031a 0xe140d182ab0b86 0x112c02e85790896) (w 0x1bc062809d004a 0x13c2012c0fb006e 0x1760ed842509ca 0x3ec06f811b03be)))) (q (q (q (w 0x46c03c813882c7 0x6340b182850156 0x1bc062815f0b12 0x4e601280fb006e) (w 0x9a02ec0fb00b9 0x37c03a805d0196 0x27414282930516 0x3ec01b806f018a)) (q (w 0x4e40f881f9037a 0x81413f805a804f 0x85c16982e30362 0xb441668209001a) (w 0xe140d6854f0442 0x7e40fb8027032a 0x31404e80250272 0x3607d803700de))) (q (q (w 0x12012c2ab070d 0x6d40db81930242 0x340df8561004f 0x1bc01b80fb018a) (w 0x131c091846c801b 0x11d4236405b894e 0x158425b405d897e 0xb3a065c037018b)) (q (w 0x8641bf80df825e 0x8c413641218aea 0x86c1c082a90596 0x6d40db81210256) (w 0x2740af84b70196 0x16a091c00d006e 0x44270412f83de 0xcec0b1c5510273))))))))) (q (q (q (q (q (q (q (q (w 0x15e40cac1b909ea 0xf1417784a08363 0x109420d84e5082a 0xc4c0148439065a) (w 0x554169823d048a 0xdfc1678075005a 0xbac15484e1050a 0x64c0d8854d0436)) (q (w 0xfec07d809d032a 0x15840fc81bd025e 0x340918037096e 0xa60af81ef00de) (w 0x64c002803f09c1 0x15d40948236807f 0x6e427a8195067a 0x12dc2b08029007e))) (q (q (w 0x36006803702be 0x340df80cb004d 0x74c09a84b6801b 0x9e0c881eb0752) (w 0xd1c094823705a1 0xdbc19e85610aaa 0x6440138131096e 0x3601b815f001a)) (q (w 0x9e18680a50395 0x562014c3910991 0x24246403f8722 0xe41294009894e) (w 0x1d610c80de80df 0xfa06fc2470995 0x132426184c705da 0x894108403f894e)))) (q (q (q (w 0xbec24683ff061e 0x12fc05180a5015a 0x944071826300fa 0x106c272840701ca) (w 0x1bc198823d084a 0x2b607d803904e6 0x157c25f80af092d 0xa1416782a10462)) (q (w 0x2b425885750432 0x2be1a180fb013a 0x38c197807d0615 0x101c272841b01ca) (w 0xe41398263081a 0xb3c10482190962 0xe7405782d305ba 0x11fa057c0fb094e))) (q (q (w 0x14440cd412384f6 0x7bc05784b6825f 0x12c2057c0cb006e 0x38a056c4a7015a) (w 0x2b200fc167003e 0x2b61a1803703de 0x9cc104850502cd 0x12c416782ed0072)) (q (w 0x47403a80ad05a6 0x57c0578341045a 0xdc0f784b7001a 0xe4406e40ad8196) (w 0x132426184b1073a 0xf9c00f40af894e 0xd422b83bf07b2 0x3ec0f780ae803f))))) (q (q (q (q (w 0x37c2b784be806b 0x1324261803f0722 0x3407d8035067e 0xd60af80ad03de) (w 0xfe40cd801904dd 0xd416982cd059e 0x57c25b80cb015a 0xc0a01ac00d006e)) (q (w 0x126401f40ad822e 0x4540df80db015a 0xd6006815f006a 0x12c41c883970689) (w 0x130a065c4c30992 0x4cc1a640298052 0x6ac002821f0b5e 0x6da06dc1d7031e))) (q (q (w 0x6d40c780dd8a22 0x16dc1a080da8263 0x109427280e30146 0x12c401c82730662) (w 0x4c40de81f10236 0xd40f784b70ac2 0x36e07d8037001a 0xd7c06380b70531)) (q (w 0x84c134855f0356 0x4c4171823103e2 0x15d416783410542 0x31425b821900ea) (w 0x3401b809d01b6 0x1e406540b7806a 0x2dc00680fb03de 0x16dc17a85b4818f)))) (q (q (q (w 0x1ec1a2846281b7 0x7c1cd812303be 0x36c17384db09b2 0xa8417182990402) (w 0x46c0038019059e 0x6240c7811d0256 0x2742c481b70156 0xa40af833f01f6)) (q (w 0xb9c15e85b4800f 0x1bc139823d09b6 0x1c0de84b10236 0x7bc06384b70052) (w 0xcfc01a803701f6 0x4aa003c0b7001a 0x63c1ea81b70272 0x58c0dc40198b12))) (q (q (w 0xd9c1238298803f 0x140a182a90a9a 0x11b4291800480df 0xb9c26d827104fa) (w 0x158400f818f00de 0xa400c81bd0236 0x2dc19f8007096e 0xdc07d81ef02be)) (q (w 0x7f2003c035001a 0x1200cc1e3021a 0x6d400a801f831e 0x4540df84b70ac2) (w 0x1e01a8037000e 0x98c12780210779 0x38c167820904ca 0xe403c807b00fa)))))) (q (q (q (q (q (w 0xb4c07d84b10196 0x27421482dd05b6 0x10242d682fa802b 0xc8c1eb84bf0a1e) (w 0xf7c07282ff0602 0x861398039038a 0xcbc18085a5097d 0x82413184070836)) (q (w 0x8403c82cd059e 0x12c42c2803904e6 0x3ec04e81ef0852 0x8600382d3006a) (w 0x10a40628219059d 0x1c169809d0042 0xfe429b4021806e 0x542b082cd059e))) (q (q (w 0xe5c22b83d90816 0x8421484c90052 0x3404e81ef02be 0xb8a003c00705a6) (w 0x3616682d10456 0x2ea00ac38b07d9 0x1c24a40218306 0xd628983c0800f)) (q (w 0xde1f9833d03d9 0xc418b81790a2d 0x1ee003847a80df 0x9e26380270919) (w 0x1f60f7809f01ad 0x1204ec1e903f9 0x2de271809f887e 0x61c09e40bb80f6)))) (q (q (q (w 0x46c191848d0012 0xdf42d340c5894e 0x474037846c818f 0x1be0af83cf0a6a) (w 0x22c0a4818b025d 0x32e056811b0742 0x12fc17f850701a9 0x1c4065856f09b2)) (q (w 0x77c05684930236 0x42c21f81fd00de 0x2ec23d80ad08e6 0x12fa037c1ef000e) (w 0xc0406a80050172 0xfdc00240b985fe 0x35e06f855f0ace 0x34c11e83dd096d))) (q (q (w 0x12c406b84bf0352 0x2e4195831d04e2 0x115c20d84130832 0x129c26480cb0792) (w 0x2b4239843f0926 0x15a205cc1df0216 0x34e00280cb810a 0x3f423680710171)) (q (w 0x1c23d815f00de 0x77c08d80bb03de 0x3f405d80ad08da 0x774063406f80de) (w 0xc8c246800909b2 0xb8425384c908da 0x31205cc49303de 0x43c0fe8181015a))))) (q (q (q (q (w 0x1c23d806f0172 0x1232062c0bb03de 0x1bc06280c781f2 0x12dc1d0807c818b) (w 0x6741db814900f2 0x35e0c3800880fb 0x16206dc3a10292 0x10e4138824700a2)) (q (w 0x56c06d84d909b6 0x57c03e81e902ba 0x2e4087849303de 0x10fc06280c703e6) (w 0x1bc00380bb08f6 0x98c2d9837a80a3 0xf941f0840b086a 0x12c401c827302ca))) (q (q (w 0xe61d0808b00ea 0x5dc01c82ed0745 0x4740af849303fa 0x42c0568341045a) (w 0x2ec23d80ad08e6 0xe602881ef000e 0x124c06d832309b1 0x1c05d847b0072)) (q (w 0xe601c80c703de 0x14607e80310641 0x1e41dd82cf0741 0xc40b2819f07c6) (w 0x159c23680fd08da 0x53c29a8363023a 0x7f40bb8185079e 0x42c169815f08e6)))) (q (q (q (w 0x1c40cb406f8926 0x22c0a480a10846 0x10fc069811a80e3 0x2dc056806f03be) (w 0xc8c1f4846c80df 0x1bc17080db00fb 0x124c0f7803900f6 0x2940e440b78176)) (q (w 0x2e6253848d0012 0xb3405082a700ed 0x2e203bc08b0292 0x1dc1d0848d01f2) (w 0x2ec24980b7021e 0xb4c0f7807b00de 0x9c253406f8072 0x7940bb81fc804f))) (q (q (w 0x474176811b0746 0x77c03883a1045a 0xd04056815f05a6 0x16c23d8027021e) (w 0xe403783ab0176 0x4aa01cc00703de 0x2ac16881b70436 0xe74253406f8116)) (q (w 0x2860e1800480e3 0xaec17482470961 0xe7407e803104fa 0x13dc25b84a708da) (w 0xd8c067837f00de 0x11cc0fe8185029e 0x284085815f0b12 0xe403d81ef09c6))))))) (q (q (q (q (q (q (w 0xb8406b85888063 0x28401c815f0062 0xd8a018c07b09c6 0x11cc0fe8185029e) (w 0x1bc08a849880df 0x7bc170807c815b 0x11b409b8050816f 0x42c037811502ea)) (q (w 0xefc1ec83e7016e 0x124c19f802908ae 0x1ec0f7815f0062 0x63408d40318072) (w 0x138c050858900a3 0x22037c15f03be 0x272004c48d01f2 0x27608b81150306))) (q (q (w 0x2742c481870011 0x43c01c815f00de 0x14d2050c03100f6 0x126205bc5890766) (w 0xd8a05cc33f03be 0x4640ce81fd028e 0x2e404e8589016e 0x1ec08780a1067e)) (q (w 0xc6018803902be 0xe40f7806f00b5 0x9a02dc07b0062 0xfa013c05b0062) (w 0x9c01c803102be 0x70423d4027892a 0x27a013c007004e 0x70401380318a56)))) (q (q (q (w 0x74c002403980f6 0x11b202dc1c10a56 0x6dc1ba811d097a 0x5dc0e180890b12) (w 0x78c08581fd000a 0x1be0af81c10a56 0xd74200813b047d 0xcdc1b5851506b6)) (q (w 0xa5c25b84c705aa 0x89c13c84b100ee 0xa0c25f810f05a6 0x29c03e84d90622) (w 0xf9c0ab806f0646 0xf241df84510836 0xcfc01484c9072e 0x70401c84c300b6))) (q (q (w 0xe601381ef00f6 0x62018c1c10061 0xc4246846d0042 0x3e407e847b0382) (w 0x9c003815f0072 0xa41a584da800f 0x8602f846c8033 0x52003c0070929)) (q (w 0x5621c80a90852 0x9e26083950969 0xe6a018c27d08b9 0x136a01cc27104da) (w 0x121202dc39b08f2 0x119202fc489072a 0x136401383950a3a 0x11a4018830d03ba))))) (q (q (q (q (w 0x17c1b5836c80df 0x9e03784db004e 0x9c23081bb0945 0x9e08084290756) (w 0x17e18681dd0a01 0x334245406f8062 0x107c1e1805f08ba 0x90202fc06f0662)) (q (w 0x7625f801d0a1a 0xc2037c04d094d 0x129a018c4db061a 0x1de080805f80be) (w 0x1203dc1050159 0xf0c066409d8702 0xcc420f846d098e 0x4142b9842e813f))) (q (q (w 0x52a050c0070882 0x7741b68425089e 0x1234196827d02f2 0x29e253832308da) (w 0x2a6220809701b9 0x12740bc80330045 0x37c1d7839d08c2 0xd640af80a707f6)) (q (w 0x2a425b84290676 0x8e0508101000e 0x1c4018c03109b1 0x2ac2a6800480e3) (w 0x14ec0b040a7812e 0x119a054c1790b82 0x2a4230845d09d2 0x109420d83e7082a)))) (q (q (q (w 0xa3c1bf8439065a 0x6dc08e80a7050a 0x1c427b8097036a 0x28408080070882) (w 0x61c00e40ab8046 0x29c0da85a9050a 0x12342538429012e 0x110401180ab05a6)) (q (w 0x1200ec0a1000e 0x27c138839b04ce 0x1c2208101000e 0x902011c01d0142) (w 0x48425f81db09ba 0x25c0da85a9030e 0xb4c24684a70852 0x28408080070046))) (q (q (w 0x90428684e88047 0x10e4253848d097e 0x6840c38285051e 0xcf404b84ff036a) (w 0x28400e8023004e 0x1200ec06f000e 0x9e08280238b9a 0x28600e8007064a)) (q (w 0x4ba018c4930061 0x11b4054820d00da 0x6dc212811d07ce 0xc8c04b832d036a) (w 0x1b600380310742 0xb4c21480970a65 0x1c00e832500da 0x1492036c0a10202)))))) (q (q (q (q (q (w 0x12c4197846d0066 0xb3c03a82090736 0x1234214830d012e 0x1b41a0807705a6) (w 0x7400380a10202 0x1c03d803e8067 0x740af8033067e 0xfc080807c807f)) (q (w 0x7424980330052 0x4a4076401d80de 0x24c2cc4033800a 0x4242e68005007f) (w 0xee01d826a80db 0x1d626c831d01fd 0x1c084803f035d 0xf3404e401d803a))) (q (q (w 0x41c043807781e6 0x1a00ec007003a 0x11e404f4027804e 0xd203dc4290736) (w 0x1bc02d40358676 0x10a403d803509ee 0x142425f407b87f6 0xbc425f407d83fe)) (q (w 0x11dc195841b082a 0x804124815500fa 0xa14145837f05c6 0x1ec167838305a6) (w 0x4c1fd81b90736 0x3cc05180b50022 0x9c049853901de 0x704003815f020a)))) (q (q (q (w 0x92008c01d037e 0x96168800d068e 0x40421484f700e1 0x7642a680d8804f) (w 0x7e400e4071851e 0x10a401a805e80f7 0x7040088101037e 0x1724002405f803a)) (q (w 0x12e4225404f809e 0x3bc079804f0006 0x1c0af805f012e 0x14c202fc07b0022) (w 0xe0a03ec0030256 0x3cc0648005051e 0x134013809701de 0x1ec02f807d094e))) (q (q (w 0x704003815f0022 0x12008c01d037e 0x17e084803f0ab2 0x5403a848301fd) (w 0x1bc214843907f6 0x10c0d1820506e6 0x155c03580f3070a 0x534002808d0326)) (q (w 0x17c084803f02be 0xd4003801100da 0x5600e81c1037e 0x15402c82350035) (w 0x170c01285308037 0x25c01d81930526 0x42400e81c1002a 0x1200ac0070022))))) (q (q (q (q (w 0x42401f801500fa 0x6fc003815f0022 0x13c0794011803a 0xc200ac09701de) (w 0xe84011810100de 0x57c19280150852 0x4400e81c1000e 0x1084079401580f6)) (q (w 0x16a012c09700fa 0x9c01180930a72 0x9421484a7009a 0x57c03d80150052) (w 0x740df81c1000e 0x1d200ac0110926 0x2fc07984390086 0x424249808d0aae))) (q (q (w 0x1c00a806d00de 0x741d081c10852 0x42401f80050022 0x175a011c007002a) (w 0x82416984b10162 0x1ac2e482d1059a 0x14840168439004a 0x25c01d80ef01e6)) (q (w 0x54084806d0046 0x57c00e81bf0022 0xc9c18c4011800e 0x7618f843c802b) (w 0xaa011c04d0b71 0x1340e640258452 0xae18d8416804f 0x23c077804901e5)))) (q (q (q (w 0x39c0fa81d68063 0xd60fc8191036a 0x7d407a801f03ad 0xcca01dc0070022) (w 0x1312021c46d04fa 0x1424143846b0376 0x3dc25b8429097e 0xafc05181070212)) (q (w 0xec0608439006a 0x12600381050022 0xd9c20a8277097d 0xcc196833f0836) (w 0x1240da842903a2 0x30405e82bf0872 0x3dc01d80a301ce 0x4401a8107020a))) (q (q (w 0x5e42364033800e 0x7e401940358086 0x3bc00784588067 0xee060800f81e2) (w 0xfc28d803f0839 0x24c1c080f2807f 0x1c019800f0a36 0x10e401a40438022)) (q (w 0x75a01ac1010852 0x2cc0f180ef035a 0x10c0e080350093 0x1c00880330076) (w 0xcc0088007007e 0xddc11d8206806b 0x50c1b2836906e2 0x4c130811b047a)))))))) (q (q (q (q (q (q (q (w 0x3cc1cd82810016 0x101c20a83c30566 0xa6c03980930a72 0x2f428d841b083e) (w 0xc54007832d0146 0x6fc02481010872 0xe340e0842905be 0xec15f8043037a)) (q (w 0x4401a80070066 0x2c01f80108017 0x12005c0070066 0x78404a80bd025a) (w 0x10c00581910752 0x2e00880070066 0x25c0da818f0139 0xf1c248400f89fa))) (q (q (w 0x3c04b80e90182 0x25c0db81b5031e 0x2c008800703f2 0x2c04b80110062) (w 0x4a428d400f800e 0xea40f0803703ae 0x3c0c88555036a 0x1c008800b012e)) (q (w 0x2e04b8076800f 0x8b2007c07f0ae1 0x29422a4011824e 0x5140ba4031809a) (w 0xc4253403383c2 0x11ec24a807f00a6 0xe8417384b7091a 0xd602b84b68063)))) (q (q (q (w 0x129c246800f0929 0xa7a007c4b708f6 0x47c0d9403b822e 0xee0df803a807f) (w 0x119422f845308b5 0x136c18b82710736 0x2021c4570a06 0x20c04082b9005e)) (q (w 0x29400e802b01c6 0x123424a846d05ae 0x126a000c4b7094e 0x63c1d64007800e) (w 0xbe2cd81d6803b 0x7e4024c4eb0009 0x444295804f83f6 0x13b202ac1f90856))) (q (q (w 0x6d202bc09b00c6 0x1540878057003e 0x7ec0fc84eb0856 0x63c027405583ea) (w 0x1540858057036a 0x7ec27581f50856 0x73c0fe405583f2 0x6dc0da80f302da)) (q (w 0x166003857b01de 0x6fc0fb813f0ba5 0x15402c805b83e2 0x95c0d94059800e) (w 0x137c092817b02fa 0xc40c7803e80bf 0xc602f80570136 0xcc0a2836303f9))))) (q (q (q (q (w 0xc617080308067 0xc4044852b0009 0xcfc02a803300b2 0x47c0294031800e) (w 0x5fc0fe817f0a5a 0xc600380550062 0x6dc0da8125003d 0x75200fc0070062)) (q (w 0x5f412b81b302d2 0x78c018c1fd02f6 0x16c0038055003e 0x14c017401f800e) (w 0x139c2dd81d3023e 0xdc1d4402f8322 0x122017c02f03e2 0x74027803103e6))) (q (q (w 0x16c003802f003e 0xd5c070401d800e 0x7402d81270366 0xdac010401d800e) (w 0x1bc1dd83c3098e 0x1c0bf8177003f 0xbe014801d0926 0x136c07d847108b5)) (q (w 0x129c2148039009a 0x1424a8089002e 0xbc1b1816b0af6 0x124c003817f00ca) (w 0xbe014833f003a 0xc60b48175003d 0x5fc0bd8177036e 0xcfc00e8493000e)))) (q (q (q (w 0x6ca017c02f0052 0x5ec0bb802f0062 0x74249800702fe 0x7a017c029067e) (w 0x6da00fc0290926 0x7c1b181690186 0x7a018c33f02ee 0xc40d9816902ea)) (q (w 0x5dc00e833f005e 0x7e003817f02f6 0xbe0be817b00a1 0x15ec170859b01a9) (w 0x69c26d832b05fe 0xa1410483850072 0x104c28182c5058e 0x44a018c07908ae))) (q (q (w 0xb5c010837b06aa 0xfac01883c305aa 0x11b4026839d04fa 0x46c0cc84c3094e) (w 0x6d40d9812502da 0x7425b84f7005e 0x5fc0bd81fb02ee 0x8600f800702fa)) (q (w 0x84017820b0269 0xc8a00fc007003e 0xac010c4290216 0x115c281846d062e) (w 0x12dc037802901ee 0x108c002402b8926 0x129c026801905a6 0x124c07b800709d6)))))) (q (q (q (q (q (w 0x7400f81fd0056 0x4240048494805f 0x7f40c3802f021a 0xc42017c01d003e) (w 0x4d401540218042 0x7c0fe800709d6 0x3a015c02f003a 0x1524196842509ca)) (q (w 0x10a404d806700c6 0x4240878135001f 0xbc0da802b021a 0x3dc00384eb003a) (w 0x136a015c01f03fa 0x15e2010c27d0042 0xac00f800709d6 0x1341ce8020805f))) (q (q (w 0x7427b84a708da 0x4d400f81fd01ee 0x7c00384eb005e 0x6d4087800e8043) (w 0x8408681090af2 0x13ac0fe80f70056 0x4d4003801d003e 0x7c275802b0af2)) (q (w 0x11cc000400f800e 0x115c20d801907b2 0x129c0348023009a 0x13dc0fa84c30992) (w 0xb82000c03b0926 0xec000806908e6 0x1c00781f5003a 0x6627180048003)))) (q (q (q (w 0x10a200fc4eb0086 0x1341ce801f0032 0x13dc275801d094e 0x7cc0fa800100d2) (w 0x11ca00fc007001e 0x6427c4021823e 0x7d40008069003e 0x1c00781f309d6)) (q (w 0xc4423983228003 0x129c026846d04fa 0x1c249803b0052 0xeb200fc00f003a) (w 0x13ac00f80050326 0x3c000800703e6 0x22c01081b6803f 0x2c00f82e109f2))) (q (q (w 0x3c0fa80070002 0x9b401282228003 0x136c138804502a2 0x13424984f7015e) (w 0x1840da401f894e 0x7c1698005010a 0x125417481c708f6 0x124c2538069009a)) (q (w 0x7cc27581f5003a 0x12dc0008007001e 0x152c0da401f89ee 0x100c0c9829507ea) (w 0x8627583fb000a 0xba40e3801908f5 0x842538495009a 0x12dc27b801f00d2))))) (q (q (q (q (w 0x7cc27581f5003a 0x2200cc007001e 0x61c0ce811b03ce 0x7424a8005075a) (w 0x47c0fa800b09d6 0x7cc00080190a5a 0xfba005c007001e 0x3e423d848d0196)) (q (w 0x1a424a800501f6 0x13ac0fa801d0076 0x2c003800f03e6 0x6941f784a48033) (w 0x47c002840309c6 0x7d400c80690a5a 0x1c00781f309d6 0x14fa000c00b0002))) (q (q (w 0x1c09381b309aa 0xd24236400b8002 0x13e4214852906a6 0xc9421f8099002e) (w 0x5fc0bb801d0016 0x38429f83b5031a 0x400381270366 0xe14155800c8003)) (q (w 0xa4c2e181930122 0x47402280348017 0x10c409b816f02e2 0x13426184c7066e) (w 0x12c2006c4c90052 0xd9c022823d04be 0x11b4006814102e2 0x11ec25b842909e6)))) (q (q (q (w 0x102c1e4841b067e 0x1341ce802908ae 0x24428c400d8986 0x40c169805d000a) (w 0x70423d846d09e6 0x1341e4841b0002 0x3e00e84a7073a 0x5e0b881530035)) (q (w 0x9cc07d84d7097d 0x153c25884950522 0x24400b80450082 0xa4006800f000a) (w 0x46c0fc81f7000e 0x70423d81bf037a 0x74253804d0002 0x12c41398014801b))) (q (q (w 0x11b400b802d008a 0x115c20d840b09e6 0x12dc27b84290792 0x12007c4c308f6) (w 0xe74006800f0016 0x1c253811b009a 0x7e40fb81bd003a 0x2e00081bf0382)) (q (w 0xbac013807109ed 0x2419e80d10146 0x12541ce814102a6 0x4dc0c384a70236) (w 0x5bc0cd81b9008e 0xc09284df02e6 0x6f400e80070016 0x6fc0e081f903ee))))))) (q (q (w 0x392001c00103e2 0x6e424a807901f6 0x14a2004c1930a62 0x12c009839b0b1e) (w 0x10d40048005007a 0xd74219842d09ca 0x11ec263804d06d6 0x5041d58341094e)) (q (w 0xcd41d4802d026e 0x49c008817302de 0x7dc00e80070006 0x40df81c103f2) (w 0x1d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok932943 : (runProg 5 (evenMask 217) (s932943,get4 s932943 0) p932943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h60 h69 h91 h96 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u48 := (R (R (R Z4139 u60 60) u112 112) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u56 := (R (R (R Z4163 u60 60) u120 120) u124 124)
  have u62 := (R (R (R Z4167 u60 60) u124 124) u126 126)
  have good : Claims4 f s932943 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1735 98),Z3661,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z525,(R (R Z2061 u112 112) u120 120),Z3945,Z525⟩,⟨(R u48 Z792 48),(R u62 (R u48 Z2332 48) 62),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u96 Z1222 96),(R (R Z2959 u123 123) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1795 u97 97),Z3762,(R u1 Z212 1)⟩,⟨Z614,(R u98 Z2145 98),Z4055,Z614⟩,⟨(R u91 Z951 91),(R u63 Z2394 63),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨(R u82 Z1323 82),(R u63 Z3136 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z334,(R Z1877 u33 33),Z3861,Z334⟩,⟨Z660,Z2191,Z4153,Z660⟩,⟨Z1053,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1053,Z1053⟩,⟨(R u96 (R u91 Z1426 91) 96),Z3328,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1982 u55 55),Z3902,(R u65 Z440 65)⟩,⟨Z747,(R (R Z2274 u112 112) u124 124),Z747,Z747⟩,⟨(R Z1151 u55 55),(R (R Z2747 u119 119) u125 125),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u96 Z1528 96),Z3536,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1746,Z3684,(R u1 Z99 1)⟩,⟨(R u91 Z546 91),Z2083,Z3955,(R u91 Z546 91)⟩,⟨(R u96 Z811 96),(R u62 (R u48 Z2343 48) 62),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u91 Z1262 91),(R (R Z2964 u123 123) u125 125),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1826 98),Z3789,(R (R Z296 u66 66) u69 69)⟩,⟨Z628,(R u98 Z2154 98),Z4103,Z628⟩,⟨(R u91 Z963 91),(R u63 Z2401 63),(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z1337,(R u62 Z3185 62),Z1337,Z1337⟩⟩,⟨⟨Z344,(R (R Z1900 u69 69) u97 97),Z3874,Z344⟩,⟨(R Z669 u69 69),Z2211,(R (R Z4165 u60 60) u124 124),(R Z669 u69 69)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2641 u119 119) u123 123),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1470,Z3341,Z1470,Z1470⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2005 u111 111) u119 119),Z3912,(R u65 Z449 65)⟩,⟨Z752,Z2283,Z752,Z752⟩,⟨Z1156,Z2753,Z1156,Z1156⟩,⟨(R Z1551 u126 126),Z3589,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1770 u33 33),Z3719,(R u65 Z126 65)⟩,⟨(R u91 Z554 91),Z2103,Z3969,(R u91 Z554 91)⟩,⟨(R Z825 u112 112),Z2364,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u91 Z1274 91),(R u63 Z3029 63),(R u91 Z1274 91),(R u91 Z1274 91)⟩⟩,⟨⟨Z308,(R u98 Z1836 98),Z3806,Z308⟩,⟨Z645,(R u98 Z2161 98),(R (R Z4112 u60 60) u124 124),Z645⟩,⟨(R u82 Z1007 82),(R (R u48 Z2460 48) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u91 Z1381 91),(R u63 Z3239 63),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨(R Z352 u69 69),(R u34 Z1918 34),Z3882,(R Z352 u69 69)⟩,⟨Z718,(R (R Z2222 u111 111) u123 123),Z718,Z718⟩,⟨(R u82 Z1107 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1490,Z3460,Z1490,Z1490⟩⟩,⟨⟨Z497,Z2011,Z3919,Z497⟩,⟨(R (R Z774 u95 95) u111 111),Z2299,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2789,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3613,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1789,Z3739,(R u65 Z130 65)⟩,⟨(R u91 Z558 91),(R Z2115 u97 97),Z4024,(R u91 Z558 91)⟩,⟨(R u82 Z910 82),(R u63 (R u48 Z2385 48) 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1288,(R u63 (R u62 Z3126 62) 63),Z1288,Z1288⟩⟩,⟨⟨Z320,(R u98 Z1841 98),Z3830,Z320⟩,⟨Z651,Z2174,Z4127,Z651⟩,⟨Z1038,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1038,Z1038⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R u63 Z3246 63),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1942 98),Z3886,Z403⟩,⟨Z723,(R u48 Z2230 48),Z723,Z723⟩,⟨(R u82 Z1115 82),Z2700,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3465,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z512,(R u56 (R u48 Z2025 48) 56),Z3930,Z512⟩,⟨(R u48 Z781 48),(R (R Z2325 u111 111) u125 125),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u56 Z1192 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3635,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1736 98),Z3665,(R u65 Z25 65)⟩,⟨Z530,(R (R Z2062 u112 112) u120 120),Z3949,Z530⟩,⟨(R u48 Z795 48),(R u48 Z2333 48),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u96 Z1225 96),(R (R Z2960 u123 123) u125 125),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1796 u97 97),Z3763,(R u1 Z213 1)⟩,⟨Z618,(R u98 Z2148 98),Z4060,Z618⟩,⟨(R u91 Z952 91),(R u63 Z2396 63),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u82 Z1329 82),(R u63 Z3137 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z335,Z1880,Z3866,Z335⟩,⟨Z663,Z2192,(R (R Z4156 u60 60) u124 124),Z663⟩,⟨Z1058,Z2594,Z1058,Z1058⟩,⟨(R u91 Z1428 91),Z3335,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1983 u55 55),Z3906,(R u65 Z443 65)⟩,⟨Z748,(R (R Z2275 u112 112) u124 124),Z748,Z748⟩,⟨(R Z1153 u55 55),(R (R Z2748 u119 119) u125 125),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u96 Z1529 96),Z3540,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1751,Z3686,(R u65 Z115 65)⟩,⟨(R u91 Z548 91),Z2093,Z3956,(R u91 Z548 91)⟩,⟨(R u96 Z815 96),(R u48 Z2344 48),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u91 Z1264 91),Z2965,(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1827 98),Z3792,(R (R Z298 u66 66) u69 69)⟩,⟨Z630,(R u98 Z2157 98),Z4104,Z630⟩,⟨(R Z966 u81 81),(R (R u48 Z2456 48) u64 64),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u91 Z1369 91),(R (R u62 Z3200 62) u64 64),(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩,⟨⟨Z345,(R (R Z1901 u69 69) u97 97),Z3875,Z345⟩,⟨(R Z670 u69 69),(R (R Z2217 u111 111) u123 123),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2642 u119 119) u123 123),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1471,Z3439,Z1471,Z1471⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2008 u111 111) u119 119),Z3915,(R u65 Z450 65)⟩,⟨Z755,Z2286,Z755,Z755⟩,⟨Z1158,(R u62 (R u56 Z2755 56) 62),Z1158,Z1158⟩,⟨(R u63 Z1568 63),Z3591,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1778,Z3722,(R u65 Z127 65)⟩,⟨(R u91 Z555 91),Z2106,Z3971,(R u91 Z555 91)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2376 u112 112) u126 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u91 Z1277 91),(R u63 Z3030 63),(R u91 Z1277 91),(R u91 Z1277 91)⟩⟩,⟨⟨Z310,(R u98 Z1837 98),Z3809,Z310⟩,⟨Z647,Z2166,Z4114,Z647⟩,⟨(R u82 Z1011 82),(R (R u48 Z2461 48) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R u63 Z3240 63),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1932 98),Z3883,Z353⟩,⟨Z719,Z2223,Z719,Z719⟩,⟨(R u82 Z1108 82),Z2647,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1494 u95 95),Z3462,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z506 u66 66),(R u56 (R u48 Z2019 48) 56),Z3922,(R Z506 u66 66)⟩,⟨(R (R Z775 u95 95) u111 111),Z2300,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2800 u114 114) u120 120) u126 126),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3620,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z1790,Z3758,(R Z191 u66 66)⟩,⟨Z560,(R Z2116 u97 97),(R (R Z4032 u60 60) u124 124),Z560⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 (R u48 Z2388 48) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1316 82),(R u63 (R u62 Z3127 62) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z331,Z1850,Z3831,Z331⟩,⟨Z654,Z2179,Z4128,Z654⟩,⟨Z1039,Z2525,Z1039,Z1039⟩,⟨Z1394,(R (R u63 (R Z3247 u55 55) 63) u64 64),Z1394,Z1394⟩⟩,⟨⟨Z404,(R u98 Z1948 98),Z3895,Z404⟩,⟨Z724,(R u48 Z2236 48),Z724,Z724⟩,⟨(R u82 Z1119 82),(R Z2721 u55 55),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3467,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z513,(R u56 (R u48 Z2028 48) 56),(R (R Z3938 u60 60) u124 124),Z513⟩,⟨(R u48 Z784 48),(R (R Z2326 u111 111) u125 125),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u96 Z1210 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3641,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R u98 Z1739 98),Z3670,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u91 Z541 91),Z2064,Z3950,(R u91 Z541 91)⟩,⟨(R u96 Z806 96),(R u62 (R u48 Z2341 48) 62),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R Z1231 u120 120),(R (R Z2961 u123 123) u125 125),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z287,Z1799,Z3764,Z287⟩,⟨Z621,(R u98 Z2151 98),Z4062,Z621⟩,⟨(R u91 Z960 91),(R u63 Z2398 63),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R u82 Z1332 82),(R u63 Z3139 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z336,Z1881,Z3868,Z336⟩,⟨(R Z665 u69 69),Z2193,Z4159,(R Z665 u69 69)⟩,⟨Z1064,(R Z2620 u55 55),Z1064,Z1064⟩,⟨Z1447,Z3337,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z446 65),(R Z1984 u55 55),Z3907,(R u65 Z446 65)⟩,⟨Z749,Z2276,Z749,Z749⟩,⟨(R Z1154 u55 55),(R (R Z2750 u119 119) u125 125),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u96 Z1538 96),Z3542,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1763,Z3688,(R u65 Z118 65)⟩,⟨(R u91 Z550 91),Z2096,(R (R Z3959 u60 60) u124 124),(R u91 Z550 91)⟩,⟨(R u96 Z817 96),(R u62 (R u48 Z2345 48) 62),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u91 Z1265 91),(R (R (R Z3013 u114 114) u124 124) u126 126),(R u91 Z1265 91),(R u91 Z1265 91)⟩⟩,⟨⟨Z300,(R u98 Z1828 98),Z3801,Z300⟩,⟨Z632,(R u98 Z2158 98),Z4109,Z632⟩,⟨(R u82 Z998 82),(R (R u48 Z2458 48) u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u91 Z1370 91),(R (R u62 Z3201 62) u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩,⟨⟨Z346,(R (R Z1903 u69 69) u97 97),Z3880,Z346⟩,⟨Z694,(R (R Z2219 u111 111) u123 123),Z694,Z694⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2644 u123 123),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1473,Z3452,Z1473,Z1473⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2009 u111 111) u119 119),(R (R Z3916 u60 60) u124 124),(R u65 Z452 65)⟩,⟨Z761,Z2295,Z761,Z761⟩,⟨Z1161,(R u62 (R u56 Z2767 56) 62),Z1161,Z1161⟩,⟨(R u63 Z1569 63),Z3595,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1780,Z3733,(R u65 Z128 65)⟩,⟨Z556,Z2109,(R (R Z3979 u60 60) u124 124),Z556⟩,⟨(R u82 Z906 82),(R (R Z2378 u112 112) u126 126),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1280,(R u63 Z3035 63),Z1280,Z1280⟩⟩,⟨⟨Z314,(R u98 Z1838 98),Z3826,Z314⟩,⟨Z648,Z2170,Z4119,Z648⟩,⟨(R u82 Z1012 82),Z2488,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R u63 Z3242 63),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨Z400,(R u98 Z1936 98),Z3884,Z400⟩,⟨Z720,(R u48 Z2224 48),Z720,Z720⟩,⟨(R u82 Z1109 82),(R u56 Z2654 56),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3463,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z509 u66 66),(R u48 Z2020 48),Z3924,(R Z509 u66 66)⟩,⟨(R (R Z776 u95 95) u111 111),Z2320,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3632,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1791,Z3759,(R u1 Z195 1)⟩,⟨Z565,(R u34 Z2119 34),Z4053,Z565⟩,⟨Z917,(R u63 (R u48 Z2390 48) 63),Z917,Z917⟩,⟨(R u82 Z1319 82),(R u63 (R u62 Z3128 62) 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z332,Z1852,Z3832,Z332⟩,⟨Z656,Z2180,Z4130,Z656⟩,⟨(R Z1048 u17 17),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z3317,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨Z405,Z1958,Z3896,Z405⟩,⟨Z725,(R u48 Z2241 48),Z725,Z725⟩,⟨(R u82 Z1120 82),(R Z2722 u55 55),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u62 Z1510 62),Z3496,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z517,(R u56 (R u48 Z2031 48) 56),Z3940,Z517⟩,⟨(R u48 Z786 48),(R (R Z2328 u111 111) u125 125),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u96 Z1213 96),Z2916,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3644,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3680,Z88⟩,⟨(R u91 Z544 91),Z2076,Z3951,(R u91 Z544 91)⟩,⟨(R u96 Z809 96),(R u48 Z2342 48),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1235,(R Z2962 u123 123),Z1235,Z1235⟩⟩,⟨⟨Z288,(R u34 Z1810 34),Z3774,Z288⟩,⟨Z622,(R u98 Z2152 98),(R (R Z4063 u60 60) u124 124),Z622⟩,⟨(R u91 Z961 91),(R u63 Z2399 63),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u82 Z1334 82),(R u63 Z3140 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z343,Z1892,Z3873,Z343⟩,⟨(R Z666 u69 69),Z2195,(R (R Z4160 u60 60) u124 124),(R Z666 u69 69)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2636,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1469,Z3339,Z1469,Z1469⟩⟩,⟨⟨(R u65 Z447 65),Z1997,Z3908,(R u65 Z447 65)⟩,⟨Z751,Z2282,Z751,Z751⟩,⟨(R Z1155 u55 55),(R (R Z2752 u119 119) u125 125),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u96 Z1540 96),Z3543,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1769 u33 33),Z3716,(R u65 Z125 65)⟩,⟨Z551,Z2102,Z3965,Z551⟩,⟨(R u96 Z820 96),Z2362,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u91 Z1273 91),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z302,(R u98 Z1829 98),Z3803,Z302⟩,⟨Z634,(R u98 Z2160 98),Z4111,Z634⟩,⟨(R u82 Z1000 82),(R (R u48 Z2459 48) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u91 Z1375 91),(R u63 Z3237 63),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨(R Z349 u69 69),(R u34 Z1906 34),Z3881,(R Z349 u69 69)⟩,⟨Z695,(R (R Z2221 u111 111) u123 123),Z695,Z695⟩,⟨(R u82 Z1103 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1479,Z3456,Z1479,Z1479⟩⟩,⟨⟨Z459,(R (R Z2010 u111 111) u119 119),Z3918,Z459⟩,⟨(R (R Z773 u95 95) u111 111),Z2297,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 (R u56 Z2768 56) 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 Z1573 63),Z3596,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1781,Z3735,(R u65 Z129 65)⟩,⟨(R u91 Z557 91),(R Z2114 u97 97),Z4022,(R u91 Z557 91)⟩,⟨(R u82 Z907 82),(R (R Z2379 u112 112) u126 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1286 u81 81),(R u63 (R u62 Z3125 62) 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z317,(R u98 Z1839 98),Z3829,Z317⟩,⟨Z650,Z2173,(R (R Z4122 u60 60) u124 124),Z650⟩,⟨Z1023,Z2499,Z1023,Z1023⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R u63 Z3243 63),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨Z402,(R u98 Z1937 98),Z3885,Z402⟩,⟨Z721,(R u48 Z2228 48),Z721,Z721⟩,⟨(R u82 Z1113 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3464,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z510 u66 66),(R u56 Z2021 56),Z3928,(R Z510 u66 66)⟩,⟨Z777,(R (R Z2323 u111 111) u125 125),Z777,Z777⟩,⟨Z1182,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1182,Z1182⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3633,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1792,Z3761,(R u1 Z211 1)⟩,⟨Z588,(R u34 Z2137 34),Z4054,Z588⟩,⟨(R u91 Z948 91),(R u63 (R u48 Z2392 48) 63),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u82 Z1322 82),(R u63 Z3135 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z333,(R Z1874 u33 33),Z3854,Z333⟩,⟨Z657,Z2186,(R (R Z4131 u60 60) u124 124),Z657⟩,⟨Z1051,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1051,Z1051⟩,⟨(R u96 (R u91 Z1425 91) 96),Z3327,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1979 u55 55),Z3897,(R u1 Z408 1)⟩,⟨Z735,(R (R Z2272 u112 112) u124 124),Z735,Z735⟩,⟨Z1129,Z2745,Z1129,Z1129⟩,⟨(R u96 Z1527 96),Z3525,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z519,(R (R Z2058 u112 112) u120 120),Z3943,Z519⟩,⟨(R u48 Z790 48),Z2329,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u96 Z1216 96),Z2958,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3651,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p932943 ok932943)
