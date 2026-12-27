import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s1968179 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 14564335817) (lf 139104933028021)) (node (node (lf 25840603766799) (lf 133053792796736) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607919) (lf 5973385299) (lf 3359007)) (node (node (lf 100615582834823) (lf 133056611369066) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558581) (lf 12986944727638820388896) (lf 3490145)) (node (lf 53330676293661) (lf 106115557138589) (lf 139104127639757) (lf 105563317338136))) (node (node (node (lf 2617368583) (lf 11677679662) (lf 2617368583) (lf 2617368583)) (lf 3020251149) (lf 1679437) (lf 136905641107641)) (node (node (lf 82209907429036952849072140) (lf 16241942642) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031319405306755432466) (lf 14564352151) (lf 3506479)) (node (lf 1269787) (lf 106115288703129) (lf 1892455) (lf 3359091)) (node (lf 1466531) (lf 106115557171361) (lf 876591) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 12214599734) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189316623) (lf 15906611405) (lf 139104127525053)) (node (node (lf 3422724115) (lf 1876058) (lf 3422724115) (lf 3422724115)) (lf 7852171315) (lf 16711885001) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 108807751456828358694338600) (lf 3391869)) (node (lf 127005338443943) (lf 1728707) (lf 132506990739664) (lf 11677319198))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 35737416622125) (lf 62128917192721) (lf 3547567)) (node (node (lf 86321931657363) (lf 15436914790) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796951) (lf 68725718605853) (lf 3342667)) (node (lf 1288046537603203086) (lf 35738221977629) (lf 130307900334251) (lf 9664315408)) (node (lf 7046766601) (lf 15503794375) (lf 134156727894194) (lf 16912449566)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 14564270217) (lf 9298276040563618513076)) (node (node (lf 43432789794827) (lf 1597518) (lf 43432789794827) (lf 43432789794827)) (lf 132503030833297) (lf 6241820693) (lf 3490079)) (node (node (lf 12282159239) (lf 136355548954736) (lf 12282159239) (lf 12282159239)) (lf 66524279136281) (lf 133606435250403) (lf 3309923)) (node (lf 88521223381137) (lf 139101174472861) (lf 139104396091565) (lf 10201284632))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 5167996941) (lf 136905573990584)) (node (node (lf 114908697059465) (lf 737358) (lf 114908697059465) (lf 114908697059465)) (lf 102816485367955) (lf 1728663) (lf 3309875)) (node (lf 50031738724379) (lf 136902151184553) (lf 127008828350631) (lf 3539315)) (node (lf 1417379) (lf 106115490054320) (lf 13503521123394619293742) (lf 13087506460))) (node (node (node (lf 1812045835) (lf 128655075131446) (lf 1812045835) (lf 1812045835)) (lf 11142049619144025096206) (lf 5302214671) (lf 139104060407996)) (node (node (lf 10403094675) (lf 16241279066) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 136903761928345) (lf 3473729)) (node (lf 121508719763613) (lf 103366643826858) (lf 136904835915977) (lf 3539325)) (node (lf 100617059360903) (lf 1646787) (lf 132506722107568) (lf 548894))) (node (node (node (lf 13624500363) (lf 133053390143546) (lf 13624500363) (lf 13624500363)) (lf 35737416605713) (lf 131955422757064) (lf 3244303)) (node (node (lf 99516339658901) (lf 16108003440) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 139103053717661) (lf 3162451)) (node (lf 35736342749213) (lf 68723839311901) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 15637749927) (lf 1646665) (lf 68727597867123) (lf 12482723875)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 50033081294923) (lf 2039929)) (node (node (lf 96216999387275) (lf 1597536) (lf 96216999387275) (lf 96216999387275)) (lf 132504104607889) (lf 16443416787) (lf 3227941)) (node (lf 84628054252200188107210772) (lf 101717107974297) (lf 827491) (lf 3342697)) (node (lf 88521156264080) (lf 9298010295745849426076) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 7305658333200028598407) (lf 136351119769646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 7315496973) (lf 68727329235005)) (node (node (lf 7674566190327676371080) (lf 15435874382) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213631667) (lf 1777753) (lf 3506487)) (node (lf 50031738740763) (lf 9150449853405433594024) (lf 127558852591782) (lf 3252619)) (node (lf 1876137) (lf 869298094524989600) (lf 7584161873) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 96218744414351) (lf 53331750412361) (lf 3219847)) (node (node (lf 12013756563) (lf 1876064) (lf 12013756563) (lf 12013756563)) (lf 12685090997) (lf 1558296054712647706) (lf 3178821)) (node (lf 8117414157133615939732) (lf 1548349) (lf 136905372803241) (lf 9663922192)) (node (lf 6715398561535624495238) (lf 1745097) (lf 1666395641519816786) (lf 786462))) (node (node (node (lf 86321394720907) (lf 13087801408) (lf 86321394720907) (lf 86321394720907)) (lf 91882494582086001678942224) (lf 1728595) (lf 3277077)) (node (node (lf 1237015) (lf 16912449637) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 138553297895580) (lf 3440987)) (node (lf 53328528793625) (lf 106115557187757) (lf 1941613) (lf 136349106503696)) (node (lf 12416524425) (lf 5436416009) (lf 112434676557187076642734132) (lf 1597603)))) (node (node (node (node (lf 873787397950750854) (lf 105564793733166) (lf 873787397950750854) (lf 873787397950750854)) (lf 8633913991695749628042) (lf 58829979607051) (lf 1693419988130136120)) (node (node (lf 95667176464518) (lf 15704342595) (lf 95667176464518) (lf 95667176464518)) (lf 1466419) (lf 14832803989) (lf 3244331)) (node (lf 7969822190145161576596) (lf 136902151184567) (lf 1876195) (lf 3285391)) (node (lf 417827) (lf 1441187618913452064) (lf 925775) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 13758980237) (lf 1711436585126035516)) (node (node (lf 7674638256168252833928) (lf 16643981390) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929043885775664726162) (lf 66526963769369) (lf 3440955)) (node (lf 102265051635858) (lf 1414163272303001642) (lf 62129454243913) (lf 3506553)) (node (lf 1026919682631073954) (lf 680003) (lf 132507057856721) (lf 133051376877596))) (node (node (node (lf 10403029131) (lf 12482887738) (lf 10403029131) (lf 10403029131)) (lf 96768768688270) (lf 62127843434513) (lf 3350935)) (node (node (lf 15944596496403) (lf 16241279072) (lf 15944596496403) (lf 15944596496403)) (lf 16443220149) (lf 53332555817045) (lf 3293509)) (node (lf 10551681742394114621454) (lf 68723839311931) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 2751782921) (lf 1876181) (lf 134706483716307) (lf 15704342558))) (node (node (node (lf 918828892453707914) (lf 15369502784) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783081) (lf 16309199059) (lf 3375389)) (node (node (lf 30238650327059) (lf 133056342933606) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 1585320401323098192) (lf 3375457)) (node (lf 35736342732825) (lf 139100906021045) (lf 110016382146554406048989228) (lf 10939990040)) (node (lf 1400875) (lf 99135754527527676485877768) (lf 139104664576213) (lf 1335386))))) (node (node (node (node (node (lf 155659) (lf 15704342563) (lf 155659) (lf 155659)) (lf 129204361732267) (lf 15638077641) (lf 136905641074869)) (node (node (lf 43432789811215) (lf 136352327729216) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849681) (lf 7852433491) (lf 3408159)) (node (node (lf 10268893319) (lf 136355146301546) (lf 10268893319) (lf 10268893319)) (lf 35737953558569) (lf 1859683) (lf 3514795)) (node (lf 53328528744465) (lf 139101174472885) (lf 139104127639725) (lf 10201096216))) (node (node (node (lf 9597689991) (lf 11677728814) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 5436448843) (lf 136904835801273)) (node (node (lf 82209907429036952849072136) (lf 16644595832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816619602099) (lf 1777863) (lf 3211569)) (node (lf 32437673631771) (lf 136902151184565) (lf 128108608643271) (lf 3391859)) (node (lf 1859747) (lf 106115557105825) (lf 843855) (lf 102265050841116))) (node (node (node (lf 900812294652502150) (lf 12214640694) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719399) (lf 14832738445) (lf 139104597410012)) (node (node (lf 3422740499) (lf 15435874394) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 14564270233) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 103916399648923) (lf 136905372803303) (lf 3416479)) (node (lf 100616656707719) (lf 1859779) (lf 132506990739632) (lf 12214255646))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 35737416622121) (lf 101553901283135817486237712) (lf 3383707)) (node (node (lf 99516071190675) (lf 15704342629) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501828646) (lf 68725987057749) (lf 3359055)) (node (lf 1318945) (lf 68723839311925) (lf 130307900137643) (lf 9664413712)) (node (lf 11879653543) (lf 13490512007) (lf 134156727763122) (lf 11677319203)))) (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 15638012041) (lf 9150688575524852891828)) (node (node (lf 25840603750407) (lf 737347) (lf 25840603750407) (lf 25840603750407)) (lf 106114751733905) (lf 7852433429) (lf 3522847)) (node (node (lf 819738705199775878) (lf 138554572243056) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524816023605) (lf 8634112179769926238370) (lf 3342691)) (node (lf 106113677893785) (lf 139100905971869) (lf 132507057627309) (lf 10201333784))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 6241787981) (lf 136904768684216)) (node (node (lf 114909770817679) (lf 786510) (lf 114909770817679) (lf 114909770817679)) (lf 133603213615283) (lf 14161600663) (lf 3359031)) (node (lf 50029859659795) (lf 136902151184537) (lf 127558852821190) (lf 3277173)) (node (lf 1482915) (lf 106115490054304) (lf 1974385) (lf 10469621788))) (node (node (node (lf 2885787659) (lf 131953610063926) (lf 2885787659) (lf 2885787659)) (lf 97318524510375) (lf 12322785372643846045710) (lf 1139544861982818492)) (node (node (lf 12013707411) (lf 16643981402) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 1117012018828214424) (lf 3506497)) (node (lf 121506572181645) (lf 103366643826842) (lf 136904835915945) (lf 3383707)) (node (lf 127005875364007) (lf 1679555) (lf 1085497268139327664) (lf 1597470))) (node (node (node (lf 7453250302387237781643) (lf 136351925076026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446957) (lf 114912656949392) (lf 3457297)) (node (node (lf 117108525703317) (lf 16242221170) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957927) (lf 139103053652125) (lf 3211609)) (node (lf 53328528793629) (lf 68723570745373) (lf 129758144315562) (lf 128652524994576)) (node (lf 12416589993) (lf 4899528713) (lf 66528306159701) (lf 12483584058)))) (node (node (node (node (lf 1597579) (lf 16912769148) (lf 1597579) (lf 1597579)) (lf 6862972516324592599178) (lf 58829979623499) (lf 66528306077753)) (node (node (lf 96216999387271) (lf 1876163) (lf 96216999387271) (lf 96216999387271)) (lf 7084346957107568115856) (lf 14832836821) (lf 3260709)) (node (lf 84628054252200188107210760) (lf 136901614297269) (lf 860261) (lf 3244397)) (node (lf 105563922071704) (lf 9298023808193998979228) (lf 9298240007367613317292) (lf 131951596797976))) (node (node (node (lf 13745036271623) (lf 138550143057966) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 14027432139) (lf 1711436585663037532)) (node (node (lf 7674638247921714299016) (lf 15704342606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945163411) (lf 66526963769429) (lf 3522871)) (node (lf 102814874558611) (lf 9150418326558640242840) (lf 127008761233574) (lf 3375481)) (node (lf 1482925) (lf 1597507) (lf 7584161841) (lf 126454307012636))) (node (node (node (lf 5033385995) (lf 105565599039546) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 62127843434569) (lf 3227907)) (node (node (lf 14161240211) (lf 15435874400) (lf 14161240211) (lf 14161240211)) (lf 12416622741) (lf 1558296054712582170) (lf 3195205)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 136904835670185) (lf 10939924496)) (node (lf 8486285992611741450374) (lf 1876169) (lf 1666395641519816754) (lf 827422))) (node (node (node (lf 95118293082253) (lf 12885540928) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 63228026200147) (lf 3375385)) (node (node (lf 17044108140563) (lf 16913309820) (lf 17044108140563) (lf 17044108140563)) (lf 828762948696850582) (lf 138553297830044) (lf 3490139)) (node (lf 35736342749201) (lf 106115557187741) (lf 68727060930667) (lf 138548129792016)) (node (lf 15637881001) (lf 7047159881) (lf 139104933028083) (lf 639011)))) (node (node (node (node (lf 1006706695) (lf 11677491246) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 99740291179273090748661770) (lf 1693419987324829752)) (node (node (lf 95667109314694) (lf 15705071722) (lf 95667109314694) (lf 95667109314694)) (lf 63225878470707) (lf 16443416725) (lf 3309867)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 1908965) (lf 3309935)) (node (lf 811043) (lf 1441187618913386528) (lf 925743) (lf 10469228572))) (node (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 14832771277) (lf 139104664527069)) (node (node (lf 1204243) (lf 16912449614) (lf 1204243) (lf 1204243)) (lf 8929061900174174208146) (lf 12691900403601361141784) (lf 3506491)) (node (lf 102265051635850) (lf 1414163272303001626) (lf 66528037642313) (lf 3187075)) (node (lf 1368103) (lf 811075) (lf 132507057856689) (lf 136349911810076))) (node (node (node (lf 11476770955) (lf 12482986042) (lf 11476770955) (lf 11476770955)) (lf 96768768655502) (lf 62128917192781) (lf 3449251)) (node (node (lf 29139004497941) (lf 16643981408) (lf 29139004497941) (lf 29139004497941)) (lf 16443154581) (lf 53332555817037) (lf 3342661)) (node (lf 1288047087694594070) (lf 33539064438813) (lf 1925227) (lf 105562780467216)) (node (lf 3825606697) (lf 1026937276964864194) (lf 134706483716275) (lf 16107044894))) (node (node (node (lf 1171471) (lf 126456722931776) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 14295916691) (lf 3391773)) (node (node (lf 30238650327047) (lf 136354877866086) (lf 30238650327047) (lf 30238650327047)) (lf 101167352037526) (lf 1585320401323098144) (lf 3408225)) (node (lf 53328528777241) (lf 103916399599773) (lf 139104396091627) (lf 95667712540696)) (node (lf 58827831894059) (lf 14027399367) (lf 139104664576181) (lf 786467))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 14027399305) (lf 139104664330421)) (node (node (lf 43433863553039) (lf 138551351017536) (lf 43433863553039) (lf 43433863553039)) (lf 106114751766673) (lf 7852466261) (lf 3440927)) (node (node (lf 12282175639) (lf 138554169589866) (lf 12282175639) (lf 12282175639)) (lf 35737953558553) (lf 63229100089443) (lf 3539297)) (node (lf 53330676293657) (lf 106115557073053) (lf 130307900154029) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 11677769774) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 6241755211) (lf 136905574121688)) (node (node (lf 82209907429036952849055752) (lf 16912449603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100617462112403) (lf 1777815) (lf 3162419)) (node (lf 50029859676187) (lf 136901614280857) (lf 128108608643239) (lf 3424627)) (node (lf 10773348927599370633250) (lf 106115288670369) (lf 843823) (lf 105563585773596))) (node (node (node (lf 1138699) (lf 15369420854) (lf 1138699) (lf 1138699)) (lf 3288719375) (lf 5436465227) (lf 139104597409980)) (node (node (lf 5570224147) (lf 15704342618) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 16711884953) (lf 3408193)) (node (lf 121506840682651) (lf 102816351084699) (lf 132506789404873) (lf 3441021)) (node (lf 127005875314855) (lf 630857) (lf 1085497268139327664) (lf 12482723870))) (node (node (node (lf 11476885643) (lf 128655343566906) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 132505178579089) (lf 3178761)) (node (node (lf 117108257235091) (lf 15705350250) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828630) (lf 68725987057741) (lf 3457359)) (node (lf 18144022470681) (lf 35738221912093) (lf 129758144512202) (lf 9664462864)) (node (lf 12416524455) (lf 15503777927) (lf 133605831098546) (lf 11678277678)))) (node (node (node (node (lf 1597575) (lf 16643981347) (lf 1597575) (lf 1597575)) (lf 129205167055019) (lf 8560262142083443769480) (lf 9298262528114529304756)) (node (node (lf 43433863667727) (lf 1597530) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607913) (lf 14564368595) (lf 3178789)) (node (node (lf 1253401) (lf 138554706460786) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 8929260084949279064226) (lf 3178857)) (node (lf 106113677893777) (lf 139100905906333) (lf 139104127393965) (lf 15369175064))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 7315529805) (lf 1121530463204868280)) (node (node (lf 114910844690577) (lf 827470) (lf 114910844690577) (lf 114910844690577)) (lf 133602810945683) (lf 1630359) (lf 3408183)) (node (lf 32437673615371) (lf 136901614182553) (lf 127558852821158) (lf 3309941)) (node (lf 1417385) (lf 106115489988768) (lf 7584194641) (lf 10469720092))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 97318524510351) (lf 1712209) (lf 3162371)) (node (node (lf 10403111059) (lf 16912449626) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 50033349713947) (lf 3522881)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 128108608430249) (lf 83572547584016)) (node (lf 127005338427527) (lf 1745091) (lf 1990771) (lf 639006))) (node (node (node (lf 42333143965709) (lf 138550948364346) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 131955422757008) (lf 3522833)) (node (node (lf 117110136348821) (lf 16643981413) (lf 117110136348821) (lf 117110136348821)) (lf 101717107957911) (lf 138553297895628) (lf 3359067)) (node (lf 18144022437905) (lf 95509714816837451367415836) (lf 1062978719843958954) (lf 131951059927056)) (node (lf 11879653513) (lf 5973352521) (lf 68727329415253) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 58829979639883) (lf 1693419988130267224)) (node (node (lf 79174434898054) (lf 15435874371) (lf 79174434898054) (lf 79174434898054)) (lf 8855234388183685070992) (lf 16443449557) (lf 3309861)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 893029) (lf 3309933)) (node (lf 105563922071696) (lf 1581121) (lf 925803) (lf 133051108442136))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 14832738507) (lf 1711436585663037500)) (node (node (lf 7674638256168252850316) (lf 16107044942) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213598867) (lf 53332287332377) (lf 3359035)) (node (lf 102814874558603) (lf 9150449853405299277976) (lf 1908841) (lf 3424633)) (node (lf 1876141) (lf 581699) (lf 7583965233) (lf 128653330300956))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 62128917192783) (lf 3293443)) (node (node (lf 14161436819) (lf 15704342624) (lf 14161436819) (lf 14161436819)) (lf 16443187381) (lf 1558295504352788506) (lf 3227973)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 8855486620552901755048) (lf 95667175669776)) (node (lf 8486322021408760414342) (lf 1745101) (lf 1666395641519685682) (lf 1875998))) (node (node (node (lf 112710479126669) (lf 12885639232) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526737) (lf 63228026183699) (lf 3490073)) (node (node (lf 17044108140551) (lf 128658296356966) (lf 17044108140551) (lf 17044108140551)) (lf 101167352135846) (lf 53332555800609) (lf 3539291)) (node (lf 53328528793617) (lf 139101174472891) (lf 68727060930637) (lf 85772107743256)) (node (lf 15637749897) (lf 5973286921) (lf 136905641320661) (lf 1335374)))) (node (node (node (node (lf 2617319431) (lf 13087653934) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 129206375243915) (lf 136905641238745)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 9003002018649834406036) (lf 3326251)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 1941733) (lf 3457393)) (node (lf 1368227) (lf 1441187618644951072) (lf 876647) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 12214452278) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349391) (lf 15906513101) (lf 139104664527037)) (node (node (lf 1543675923) (lf 786522) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 16711885013) (lf 3522875)) (node (lf 102264984453258) (lf 1414163272302936090) (lf 66528037642281) (lf 3219847)) (node (lf 100617059377319) (lf 1630403) (lf 132507057660081) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 12483035194) (lf 13624254603) (lf 13624254603)) (lf 96218677297294) (lf 53331750395921) (lf 3482023)) (node (node (lf 46731190542357) (lf 16912449632) (lf 46731190542357) (lf 46731190542357)) (lf 9002857885867424759956) (lf 68725987057755) (lf 3375433)) (node (lf 1288047087694594062) (lf 68723570860077) (lf 7315742795) (lf 9664225296)) (node (lf 7046832169) (lf 1630279) (lf 134706483585203) (lf 16241279006))) (node (node (node (lf 17043571204107) (lf 128655746220096) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849705) (lf 16309182611) (lf 3490077)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 100617260679318) (lf 1585320401323032608) (lf 3440993)) (node (lf 35736342732817) (lf 139100906021037) (lf 132507057873101) (lf 100065759117336)) (node (lf 90068884478223274941366282) (lf 14564270279) (lf 134706483601589) (lf 1335392))))) (node (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 15638143177) (lf 9298276040563618513108)) (node (node (lf 25840603750411) (lf 639043) (lf 25840603750411) (lf 25840603750411)) (lf 132504104607917) (lf 5973385237) (lf 3473695)) (node (node (lf 12282159251) (lf 133057014022256) (lf 12282159251) (lf 12282159251)) (lf 66524816023607) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 53330676293649) (lf 139101174472877) (lf 139104396091597) (lf 10201186328))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 7315497035) (lf 136905574121656)) (node (node (lf 88520417992841) (lf 16913031292) (lf 88520417992841) (lf 88520417992841)) (lf 133602945179827) (lf 1728711) (lf 3277107)) (node (lf 50029725442067) (lf 106115288604825) (lf 128108608413863) (lf 3506547)) (node (lf 1384611) (lf 869298094524989600) (lf 647215) (lf 10469531676))) (node (node (node (lf 1006739467) (lf 126456051843126) (lf 1006739467) (lf 1006739467)) (lf 3154468879) (lf 5436465167) (lf 139104597278908)) (node (node (lf 3422773267) (lf 16107044954) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 136903762026649) (lf 3440961)) (node (lf 121506572230805) (lf 846779546229620890) (lf 132506789404841) (lf 3506557)) (node (lf 127004935774343) (lf 11953940565911115726914) (lf 132506990543024) (lf 12885426206))) (node (node (node (lf 13624369291) (lf 131953878499386) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 132505178546321) (lf 3244301)) (node (node (lf 117110136283283) (lf 16107044965) (lf 117110136283283) (lf 117110136283283)) (lf 1396146674501730326) (lf 68725987057693) (lf 3211601)) (node (lf 18144022470673) (lf 68723839311917) (lf 129758144512170) (lf 15369109520)) (node (lf 11342766217) (lf 1035937878814244998) (lf 2007157) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 1663051) (lf 9298276040562678857908)) (node (node (lf 81605370723237347941498886) (lf 786499) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030800529) (lf 14832804051) (lf 3195173)) (node (node (lf 31337759285257) (lf 138555109113976) (lf 31337759285257) (lf 31337759285257)) (lf 106115288719541) (lf 8929278099347788546210) (lf 3211625)) (node (lf 106113677861009) (lf 7084401006900703232156) (lf 8855504637150434525356) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 11611234445) (lf 5436448781) (lf 2072701)) (node (node (lf 6493974569610265067656) (lf 1876046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 118761350283414) (lf 3424567)) (node (lf 50029859659787) (lf 7084382990303170461848) (lf 1044962122311188646) (lf 3342709)) (node (lf 1482921) (lf 106115221553312) (lf 7584194609) (lf 10469769244))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 97318524477583) (lf 53331750412365) (lf 3187075)) (node (node (lf 12013723795) (lf 827488) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 1558296054712647754) (lf 3547567)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 136905372803273) (lf 85771570872336)) (node (lf 127005875298439) (lf 1679561) (lf 64329148424243) (lf 737310))) (node (node (node (lf 9887797121270329483274) (lf 12885450816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446953) (lf 131955422724240) (lf 3178773)) (node (node (lf 954862087519248530) (lf 16644874360) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107859607) (lf 121510263619740) (lf 3391835)) (node (lf 35736342749209) (lf 106115557187765) (lf 129207784521898) (lf 133050571571216)) (node (lf 15637815465) (lf 7047094345) (lf 112434676543674628493180980) (lf 1335363)))) (node (node (node (node (lf 1597587) (lf 102266258800686) (lf 1597587) (lf 1597587)) (lf 8633913990596238000266) (lf 50033081278475) (lf 1693419988130267192)) (node (node (lf 95667176464522) (lf 15436636262) (lf 95667176464522) (lf 95667176464522)) (lf 8855301943827363070096) (lf 16443482325) (lf 3326245)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 958565) (lf 3342701)) (node (lf 352291) (lf 35738222010417) (lf 925799) (lf 136349643374616))) (node (node (node (lf 9740205152083657170950) (lf 105565330604086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906349229) (lf 15906480331) (lf 1711436585662906428)) (node (node (lf 7674638256168252850312) (lf 16241279054) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 66526963769417) (lf 3391803)) (node (lf 85772310036618) (lf 1531963) (lf 66528037642343) (lf 3449251)) (node (lf 1876149) (lf 614467) (lf 13577312604388730732592) (lf 131951865233436))) (node (node (node (lf 9597722763) (lf 13087752250) (lf 9597722763) (lf 9597722763)) (lf 792729753094504590) (lf 53331750412305) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 16107044960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058197) (lf 1810525) (lf 3260741)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 1384489) (lf 1876173) (lf 1666395090623021106) (lf 15435874334))) (node (node (node (lf 918828891648401546) (lf 12885688384) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849709) (lf 12470512450370236071954) (lf 3522841)) (node (node (lf 30238650343447) (lf 131956831289446) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135830) (lf 53332287299617) (lf 3318163)) (node (lf 53330676293663) (lf 103916399665309) (lf 68727060930605) (lf 10200793112)) (node (lf 8560118009301034123400) (lf 7047028745) (lf 136905641320629) (lf 737315)))) (node (node (node (node (lf 1543626759) (lf 11677581358) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 112163810721930) (lf 136905641238713)) (node (node (lf 44533509398543) (lf 16107724912) (lf 44533509398543) (lf 44533509398543)) (lf 92484965266054652776169490) (lf 1777875) (lf 3408175)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 2007269) (lf 3482023)) (node (lf 1400995) (lf 106115557171377) (lf 876623) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 12214550582) (lf 110511187435657) (lf 110511187435657)) (lf 3288719403) (lf 14027432077) (lf 139104664395965)) (node (node (lf 1812111379) (lf 827482) (lf 1812111379) (lf 1812111379)) (lf 4094074931) (lf 14564368537) (lf 3277117)) (node (lf 1286173) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 96218610196615) (lf 1663171) (lf 132506789224625) (lf 1335326))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 53331750363153) (lf 3514795)) (node (node (lf 10182981059645553156114) (lf 15435874405) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1499191) (lf 53332555816989) (lf 3162443)) (node (lf 1288047087694561294) (lf 68723570860061) (lf 7181262891) (lf 13087408144)) (node (lf 7046897705) (lf 56630151028807) (lf 134156727894226) (lf 16643981342))) (node (node (node (lf 17043571204103) (lf 131954281152576) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783057) (lf 1744981) (lf 3522845)) (node (node (lf 10268893331) (lf 131957099724906) (lf 10268893331) (lf 10268893331)) (lf 1515577) (lf 1585320401054597152) (lf 3473761)) (node (lf 53328528777233) (lf 139100906021021) (lf 132507057873069) (lf 102264782405656)) (node (lf 102816082665643) (lf 15638012103) (lf 139104933028053) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24462cb85991161 0x20a2489c40107b5 0x20b248ac8f70b36 0x245648a85970b4a) (w 0x1b0c48bc74b0d01 0x1b0a48dc15b1233 0x24641cd491d8e96 0x235c25c8792923f)) (q (w 0x4c40ad49219212 0x1b3633086cc9247 0x197c3654925873a 0x1cd2493c689073a) (w 0x24ae36389298e6e 0x132a496c39d0c2e 0x1424295492f8802 0x24ce26183da9263))) (q (q (w 0x24d639a87370df9 0x24e630c893789fe 0x1be249dc17709fd 0x24fe0af893d922e) (w 0x1be24a0c74b0e65 0x1d2c35a49438e96 0x1b6437b86948d6b 0xbda4a2c3c7034a)) (q (w 0x2504355494783ca 0xefc1e185649283 0x252e17f82f69293 0x1a2a4a6c1e90ab1) (w 0x83412e468b8cc2 0x4040e482fa929f 0x231c26f87b692a3 0x25561ab87b692a7)))) (q (q (q (w 0x255e3e0820d0f89 0x23da4acc0f105ed 0x5724adc5950b3a 0x257e0bb895d8262) (w 0x25860bb81730ec9 0x258e0d082b50031 0xb8a352c73b0d49 0x149c2ab4965860e)) (q (w 0xb54307496787fe 0x25ae031856a92d3 0x3dc0af496d84b2 0xb2415b496f82e2) (w 0x8b4118864492e3 0x25d635a86c292e7 0x5dc1ac83990672 0x25e62bd85c092ef))) (q (q (w 0x18aa4bdc1cb0a59 0x25fe2a1897d898a 0x15924c0c5f30bc5 0x24640af49838af6) (w 0xc840dc49858736 0x1d043a186fa930f 0x194437584ba9313 0x1946331873e8977)) (q (w 0x1b2c375c7030e01 0x1b924c5c4fd0e03 0xa341d746e58e3e 0x1abe32d86ae931b) (w 0x1944340498f85ce 0x264649e84fc8d03 0x264e3a087430d89 0x1d2c37649958736))))) (q (q (q (q (w 0x1aea4ccc6f9132f 0x1d0c35b499b8cbe 0x1bca4cec6830d6f 0x1fe400c499b9336) (w 0x4cc09a87f9911a 0x265c39f499f90b6 0x204c45380189343 0x21c43f68018914f)) (q (w 0x1ff444880188fdb 0x215c3f580189347 0x261e19389868fd7 0x952499c4bf1265) (w 0x1c041cd49a58396 0x4ec0078138934f 0x4ee3a586aa8273 0x18624a0c94105cd))) (q (q (w 0x4ec36149a99256 0xcea4d6c2e71357 0x197c35849af8532 0x26ce34482e71363) (w 0x26d628e851f0c85 0xba24dbc6af0d09 0x624d8c6891362 0x9623f3c83b0fce)) (q (w 0x9cc1d649b98402 0xbf24dec3871377 0x1d0c3a049bf8396 0x197e32f86889383) (w 0x236a344c4c50c51 0x270e4208877060e 0xdd44798813130d 0x9cc0dc49c586e2)))) (q (q (q (w 0x272636883c6938f 0x272e0cf81a10691 0x273628e851f0c89 0x6e24e5c9cb130e) (w 0x272c409c8f31026 0xeb24e7c321064e 0x16643e649d1870e 0x169429f49d38fb6)) (q (w 0x166443949d58b36 0x196434b49d790fe 0x17cc3144659834a 0x271e13c89c68d2f) (w 0xdc41d4822b0691 0xd2c032834893b3 0x208c10589a293b7 0x277e106825493bb))) (q (q (w 0xea24f0c20d0ad5 0x1adc35649e38502 0x279628485668d5b 0x1bba371c74b0dc5) (w 0x26dc0ac49e78e86 0x27a62f9862482b3 0x171a343c6e50d0d 0x151c29846e58b0e)) (q (w 0x271c4e849eb8382 0x234446e88230372 0x150c41647fd8ffa 0xa1c1d649d19052) (w 0xf1c25d86d293db 0x6740d082f48977 0x27c616582f493df 0x27ce44b8597113d)))))) (q (q (q (q (q (w 0x27bc0e589f1138d 0x27be2cf882a938f 0x27c63ed85950fb1 0x9724fac1cb0a61) (w 0x168c3e649f78396 0x167c3ec49f98fae 0x169c43949fb8f9a 0x14ca4ffc81913fb)) (q (w 0x57a500c3bd0786 0x150c4e94a03924e 0x207400c4a0593f2 0x1fd400c4a078fca) (w 0xb3407747f59112 0x1ebc09288bc81df 0x146428f85de9413 0x74e0ce81d29417))) (q (q (w 0x171c2e184030aad 0x16742cb88fe941b 0x6f413c825a941f 0xdbc15183489423) (w 0x146c28f86269427 0x3f415782f6942b 0x100420385c8942f 0x197632e871c9433)) (q (w 0x1c7647f85a11059 0x1c742cd85951055 0x19c2b5850e8e3b 0x168446a4a1b8026) (w 0x22f250fc823143b 0x28863d788dd09c2 0x288e11682370ad5 0x28960d681b30665)))) (q (q (q (w 0x1c92513c2650739 0x1d2c39047258e6e 0x6b40d983308e6f 0x28ae4c983989453) (w 0x1d12328c6510e41 0x196e39a86370cb6 0xd2a39ac51d0b21 0xe62516c2c905a2)) (q (w 0x1cec3264a2f8d86 0x17ae2f586189463 0x1f7a519c4b90c31 0x1d0c3914a358bd2) (w 0x28de12f85c68e47 0xa6433187210ba5 0x1c8620480408cc7 0xbca51aca350fc1))) (q (q (w 0x193400242f38532 0x12e4280464d8c9e 0xc1418387968a03 0x28e64ba83988c9f) (w 0x206251dc9750679 0x1af251ec815060e 0x15c431c46618cc2 0x28ce1848a328d7b)) (q (w 0x14360d185190a19 0x15ba51fc6b50e7d 0x11aa520c06500ce 0x290e2e185c70806) (w 0x291603080630add 0x186a523c3070739 0x15ec2b34a49926a 0x6ec0fc825c9497))))) (q (q (q (q (w 0x293e24b84ee949b 0xb8a528c20d04b1 0x15ec3214a538d5a 0x295e18387c694ab) (w 0x296643883071145 0x296e1cc89ab05c9 0xc2407b815905c9 0x192416c864282b3)) (q (w 0x8b4119825894bb 0x29860f1825894bf 0xea2531c29b0675 0x15142e04a65862a) (w 0x29a62b885c094cf 0x1ba2535c4970c91 0x29b636886e98e76 0x22ea36fc73b0dbd))) (q (q (w 0xdd43234a6f8bd2 0x29ce184888294e3 0x185a4a3c94703a5 0x124c1ed49419282) (w 0x29de0d9829694eb 0x17042e381ef0aad 0x29ee2b88a3694f3 0xf6a53ec1ad0669)) (q (w 0xb543064a7f891e 0xcba540c6250c56 0x7cc2aa4a838592 0x185a542c6250c52) (w 0x83c12e4a878bce 0x2a2e4a382fc9513 0x1de63c287790031 0x2a361d782d10759)))) (q (q (q (w 0xf1c0028a310da1 0x18fc16c860e8da3 0x69e0d380189463 0xeb41d581eb0665) (w 0x189428f8a80951f 0x2a4e15882fc9523 0x190a54ac2b1069d 0x14642854a97892a)) (q (w 0x2a664d384fa8a17 0x13c627883d509e5 0xb4410381e50371 0xd2c1a782f705fa) (w 0x125c2ef44f38562 0x154c26086249537 0x18940f98628953b 0x56c49e84fa953f))) (q (q (w 0x2a8e15885e49543 0x1a0a552c2a505ed 0x105c3684aa78e86 0xfec29844178822) (w 0x26dc0af4aa98806 0xda41cc4aab85ca 0x26a64d48398955b 0x170a2c8c4410b21)) (q (w 0x150c2e44aaf851a 0x2ace0c583aa9563 0x248c377caa70ddd 0x1722553c13109a6) (w 0xe7430d825f0a6a 0x4942694ab5861a 0x8d42c84ab7882a 0x6e255cc5c90b82))))))) (q (q (q (q (q (q (w 0x7340e080190402 0xb3c16c83489577 0x57449e84fe957b 0x2b060418457157f) (w 0x186a561c12302b5 0x2b1629b84b9126e 0x2e405a80230085 0x2b2626e84d2958f)) (q (w 0x13ea530ca6104b9 0x2b362688acb9332 0x1bcc2e887030e4d 0x195c36086e0959f) (w 0x1782568c0050836 0x15fc2ac4ad38562 0x17f42fa81b915ab 0x6e43148ad495af))) (q (q (w 0x178424682a705d6 0x7a41ed8ad70bbe 0x2b562cc882c891b 0x7a40e8848d0a8a) (w 0x209c3f2852b0a66 0xe62246c509103a 0xd4440c8a3d02c6 0x13cc1a68373029e)) (q (w 0x4c409288170f3e 0x1d2c36286ed1592 0x18cc3a0873f0e86 0x125c418883309ba) (w 0x179c2fa85f90936 0x1f042ef882307b6 0x123425383e1095a 0x19c2b8881f1042)))) (q (q (q (w 0x159c207841d00ba 0x207441387e50ade 0x17f415b414f8a12 0x53c2ef85e50422) (w 0x123600787e50a12 0x20a2279c2990bc5 0x1d2e40f87418b46 0x179c279448d891a)) (q (w 0x2b661a5881689e7 0x1aa56dc3510699 0x151c296406b80e2 0x6e42c981c515bb) (w 0x177c10485fd0bf2 0x209c3f28509029e 0x114427f414f87aa 0x12340a7874a95bf))) (q (q (w 0x258c1188212829f 0x1d2a246c5e50ade 0x20740a7848d0a12 0x20740a7841f0fca) (w 0xdfc3cf414f87aa 0x137426f8833091b 0x2b8e18d82fa95c3 0xf1a572c3731565)) (q (w 0x4643bd46db8db6 0x164c0e38adc95cf 0xbc2964add8372 0x2b740d68ad70a56) (w 0x14242ef85fd0bf2 0x1f940a7874b07aa 0x4143bd414f904e 0x1aae4a186aa95af))))) (q (q (q (q (w 0x13f24a1c9930c71 0x26243194add889a 0x189a575c4f915d3 0x8444b14aed8aa2) (w 0xadc007821295df 0x261e4c383ae95e3 0x185a359c6cf0d65 0xd7c19d4af385fe)) (q (w 0x2bde14683a895eb 0x2be627e893d02b9 0x245257dc31d0c55 0x20740a783db0afa) (w 0xb40e94afd904e 0x2bc257fc2f505ee 0x14b401781c515de 0x6e4307854b0a56))) (q (q (w 0x177c2f2856f059e 0x16042c28afd0a12 0x1f940a783db086e 0x13f20a7c81d104e) (w 0x5dc3e045859332 0x15f423c83da9333 0x1dec148898695e3 0x5d40b888190eaa)) (q (w 0x209c3f2816302ee 0x14b40f2862a930f 0x7142964afd8a96 0xf1a581c54b1603) (w 0x166440f46d58daa 0x25342994b05905a 0x150c312494d8a56 0x209c5788b04960f)))) (q (q (q (w 0x190a0a7c14f103a 0x7a42aa4af18be6 0x17dc15385e29613 0x2c3609884d29617) (w 0x183a36cc6d9078d 0x2c3e2ef85e5059e 0x13e4588c9350c29 0x192432284d70bce)) (q (w 0x2c5623285c69627 0x4c4092848d102d 0x2c5e11585c6891b 0x1d52536ca6d078d) (w 0x5dc0ba88190522 0x1bce38186f29633 0x1272376c91d0dd9 0x1a420f491d81d6))) (q (q (w 0x2b5a58dc5670aca 0x2b5e40c8a3d061a 0x186c58ec92b0731 0x2c863218832963f) (w 0xea2591c4d709ba 0x60458f4b2586a2 0xd2a51ec819147a 0x8b41094b1f86e6)) (q (w 0x207420f4b278682 0x15944f283d500d2 0x2ca63a5814f0a12 0xce4595ca3f0c6d) (w 0xea440b881906b2 0x187c0dc822b040e 0x7e441387e50a96 0x2cb616782990bce)))))) (q (q (q (q (q (w 0x6457e82b303a1 0x14ac296802f0946 0x20cc58784dd165a 0x1a459385df0c92) (w 0x208c3f289e50bca 0x2ca41ed8821086a 0x14242b28827103a 0x17023a5c74b029e)) (q (w 0x20c0ae47e58a86 0xbdc01682f4964f 0x2cb604187549653 0x1432597c3190c51) (w 0x32c077450d8786 0x142e0d1850a81df 0x74215dc1a10575 0x147c30341d1833a))) (q (q (w 0x182e28f860a8c0f 0x143a306c51f0c19 0x68415c450f8346 0x84e0cf82128573) (w 0x85210bc19f042d 0xefc20f4215833e 0x7560ce81d4883f 0xf9a4b3c51b12cd)) (q (w 0x147c30443e7877a 0xade0d082b68c13 0x183a4b4c51f12d1 0x67c10c460f8a3e) (w 0x163e28e858e8433 0x15622aac51b0aa9 0x14742c945598a36 0x155e28d85568b27)))) (q (q (q (w 0x28c24b8c1a112e1 0x65c0fe4a31892e 0x14fe289853e83fb 0x106a2f7c5170bdd) (w 0x144c2a0441b876e 0x145e28b85f08a83 0xa7a150c1990541 0x14542bc429f8332)) (q (w 0x11de1dc84768af3 0x27520cdc19b0a0d 0x27144e745078a26 0x27161cf89c68be3) (w 0x2b424e3c19f1575 0x68c50d49cf876e 0x105e1db841693ab 0x1232ac6550009))) (q (q (w 0x194c00246578cae 0x194e34681a4800b 0x692346c68f0349 0x1a4c0d2468f8d22) (w 0x69634a81a48d23 0xf1a349c6d3078d 0x1b741fc43c78dae 0x16a638d85a887f3)) (q (w 0x19aa33dc7430cf5 0x1c0c33a466b8e3e 0x19f6381867c8ceb 0x19da336c6cf0cd9) (w 0x1b3c33f46778d9e 0x1a5639d87068cff 0x1a4a346c73d0d19 0x1cc400246938e7a))))) (q (q (q (q (w 0x1a3e398868e800b 0x1a42367c7310da9 0x1c641e346918e32 0x195637b8654878f) (w 0x1a72369c6f70db1 0x1b0432b469d8d82 0x6760ce80188caf 0x620d5c1ab0031)) (q (w 0x67c00c41a38346 0x6860d08018833f 0x620d4c1a90031 0x1efc00c46c18fde) (w 0x1b5e40080188dab 0x6236cc80b0031 0x1e7400c46dd9012 0x1c0e40780188def))) (q (q (w 0x62383c8050031 0x2c0dc40198ea6 0x4600881b88017 0x6e200ac0150371) (w 0xeec0cd41b98fe2 0xf0c285419b8a22 0x143e28c850e8a17 0x28c2288c1e912cd)) (q (w 0xf0c0d147198a3e 0x1b061d986c08347 0x1b520dcc8930371 0x225c36b46d58f96) (w 0x1b6645086d88daf 0x1bda36ec89f0db9 0x228c38146f78f52 0x1c1e44d87068e07)))) (q (q (q (w 0x272a00cc75f0031 0x1944ea471b86ea 0x1cc60ba8ac08e3f 0xcea39dc1cf056d) (w 0x4a457a473d8d6e 0x1d4e17689708e87 0x1d7e008800b0341 0x171a3cec3570731)) (q (w 0x19410a47a98882 0xd2c03281368f7f 0xd2c11682148fdf 0x1b341cd47f1869e) (w 0x201625082f69003 0x1aa2404c6ef02b9 0x1cf434146a98caa 0x202e2c38a788e7b))) (q (q (w 0x1792407c48f1535 0x1f02248c5e10922 0xd9c32c48a182ba 0x18e44d084d292cf) (w 0x26861af84e10252 0xeb24e5c5f5160d 0x250c1cd49d5870a 0xe74495861a9437)) (q (w 0x170412f85351257 0x2c5034a318b8e 0xa1c54dc011002a 0xeac1d683270642) (w 0x11c42f14abb904e 0xcd2568c2991583 0x2bd654982f7038a 0x252a598c5431571)))))))) (q (q (q (q (q (q (q (w 0x97c50d494b8532 0x150c2e085c90ae2 0x2c9617f8b249437 0x134c599c475082d) (w 0x15c43194b3589a2 0xc8c1948a9a966f 0x15c42e34b39904e 0x265431b4b3b8c72)) (q (w 0x26562f484e106d2 0x2cf62b782310b25 0xbfc56b830d15cd 0xa40ce4ad79032) (w 0x196e32d861895cf 0x2cfe2bc86d30e29 0x1c3c29f4b41844e 0x2ad25a2c68d1687))) (q (q (w 0x1a1448b89290d86 0x2d1e21389ce956b 0x15d62bb85751289 0x15de14383710759) (w 0x2c9a4a2c57f0b85 0xc643154b498262 0x49427084d09697 0x179c2f48b20969b)) (q (w 0x2d3e16c86489643 0x133a5a8c2d90c15 0xc5c5594acf959e 0x185429a85c096a7) (w 0x133c5aac6f11252 0x190c5a8864896af 0x2d6621a856496a3 0x2b841c682130acd)))) (q (q (q (w 0x2c8c324879f0bb2 0x2d5a570c4d709be 0x2a6a5abc40f0866 0x60454c4a9b904e) (w 0x2a6c1c1881916b7 0x1e7c2a3825f0466 0x13ac1a885c10b8e 0x161c32186450876)) (q (w 0x29b6536847696bb 0x2b842ec841d0ac9 0x10ec52a4ae19646 0x2d7e28485d914f2) (w 0x2b845af8b570ac9 0x1d2c238847907b6 0x20742cf882b029e 0x2b864178831104e))) (q (q (w 0x2d5e26b8a5513dd 0x1d025afc415099d 0x2d5e40f8b5716ba 0xf6c23c874b13dd) (w 0x2c1457085e716ae 0x208440f8827103a 0x2a6a570c82f1066 0x170452a85470bf6)) (q (w 0x10cc21a820714f2 0x207458d85650ace 0x11aa5abc14f104e 0x151c2e185c1051e) (w 0x18141ea838d1536 0x29545a8864916bb 0x167c414882b0af6 0x1e7c2cc882d0b46))))) (q (q (q (q (w 0x207c41184d709be 0x77c29f4b618b9a 0x186c16b8ad696c7 0xa2429a86451536) (w 0x1d542f3828f0522 0x115c5aa85c70b82 0x24a437d84f9089a 0x166441686f113ce)) (q (w 0x191424687c08de3 0x1cdc2e88b658bce 0x159427c85030df2 0x133c268840f088a) (w 0x2a6a5b3c59f1056 0x18141198ad7155e 0x29545a886490936 0x2da62bd85c31062))) (q (q (w 0x11ac24c829115ad 0x17045b4843b07b6 0x185430c85350b86 0x15ec4188827103a) (w 0x1bf44948b6516d3 0x1f025b2c57b0b9a 0x13ec22685c71632 0x6044504b6b89f2)) (q (w 0xdfc1ba879f1032 0x19140fc833f102e 0x11242f385cf0ad6 0x24a42698b69081e) (w 0x1bf45b2868b0cc2 0x1bc45b38b6b0e0a 0x20b42cf882b0af6 0x207c4118b610b32)))) (q (q (q (w 0x2b8441885cd1066 0x2062378c8211046 0xd441c48ad70732 0x2c8c5a886490936) (w 0x137c3cf84d71062 0x75c29f86169143 0x1b1c54d8ad71252 0x126c3028389071a)) (q (w 0x2d4459086491142 0x20b4415857b14aa 0x1c3c2d185990b3e 0x13d426f86930f3e) (w 0x206c41284d709b6 0x20c42e684b3096e 0x13a427583da89eb 0xe24570c6491143))) (q (q (w 0x5ac0bb879f1032 0x1912590c827103a 0xe741a88ad705b6 0xa2454d88190736) (w 0x1d5412f828f0522 0x13f422684570b8e 0x15ec59087c095af 0x1234570879e9647)) (q (w 0x2d86413881d024a 0x134c5b2c44902b9 0x167c415857b16c2 0x1c143458599105a) (w 0x2da63e086f9132e 0x265c2698b610f81 0x2b5c27e86c3088a 0x20ac2bd8b2316d2)))))) (q (q (q (q (q (w 0x13d42cc859f105a 0x13d64188821103e 0x11c42b2840f099d 0x192256bc74b0a12) (w 0x10d410985c70466 0x159c2b2841d0866 0x14240a78b1b16ae 0x167c414882d1056)) (q (w 0x207c40e85a30b32 0x13d45abc82f1647 0x13d641988230de2 0x27ba378c1c515c5) (w 0x2d864198ae38af6 0x2a5a5b5c38b0c89 0x41417c4a978926 0xb441658383147a))) (q (q (w 0x4a456c42f986a2 0x11145aa84d30242 0x191458985e7059e 0x2a6c17c85c10a6a) (w 0x149411585350a8e 0x15942b585c70b82 0x13ac21a843b0f3e 0x2a5c1ed8b510996)) (q (w 0x168c2cf88291056 0x209c40e85cd16c2 0x12c441988311046 0x28f61448a9a85f3) (w 0x20cc40f82f916ad 0xbe641084f5160a 0x17345718a9716a1 0x2c1417c84d716ae)))) (q (q (q (w 0xbe6419881f09ea 0x182a27ac1850731 0xe2455986450642 0x13bc3e081771032) (w 0x15ec1e783d116a2 0x12e43bd883305f2 0x14d45794ad99062 0x2c6440c85c30762)) (q (w 0x89c2bc43b182ee 0x2cd2579c6330c6e 0x15e2582c15d003e 0x15142954b138e26) (w 0x14d45344b3587c2 0xd2a534c6150c66 0x191440b860b059e 0x2c9c24681310242))) (q (q (w 0x1a2c23387550f82 0xf442a287050b82 0x15ec56c82f909fa 0x6cc305448d9066) (w 0x5240c586450526 0x14c427780ad03c6 0x15145a885c30b82 0x2da41e783d107c2)) (q (w 0x1734246816309fa 0x12e43bd85a31052 0x20ac419857b1062 0x202426940ad8b3e) (w 0x6243cf87c1024a 0x17043aa854505f2 0x13dc222844708ae 0x20cc2bd80ad089a))))) (q (q (q (q (w 0x168c4148599105a 0x12e43bd859f1056 0x261c3e040ad9062 0x261e415857f091b) (w 0xec440c83850f3d 0x12343e0817702d6 0x17a44c387451252 0x2aec4cc88188763)) (q (w 0x17a41d8863706a2 0x123623884d08763 0x261e0988b051245 0x1b4a4cccb651591) (w 0x66c58d87090842 0xd2c14c85d30a06 0x261c40b89990242 0x18dc2b883510f82))) (q (q (w 0x265c39b89c10c66 0x1c1437c86fb0d16 0x209440e83b109fa 0x167c41587e31036) (w 0x2a6a1d8c5e90b46 0xbdc15e837b0636 0x3ec40a829f0696 0x205c14c879f0cae)) (q (w 0x484092812f01e2 0x5740af89870ba6 0x1cfc34589970e6e 0x11d43e08af30e92) (w 0x1a9c384819b159e 0xf1c36986db0e26 0x1114223844f0d9e 0x1f8c40d882509ee)))) (q (q (q (w 0x112a27bc5a30b3e 0x11c426684af07ba 0xa640af85d501e2 0x6243aa834b0106) (w 0x205c09081250f3e 0xd443e089871332 0x265c39b89c10c6e 0x1be437d868b0dc6)) (q (w 0xec40b184fd0e0a 0x209405685e909ee 0x12c42cc882d0fc6 0x12e43bd84b3096e) (w 0x4140e840ad9062 0x2aa425781e3005a 0x170458c8b6907c2 0x167c415857b0b86))) (q (q (w 0xec62d188290f82 0xec42a28b2116d1 0x167c415857b0f82 0x2da21d8c5a31052) (w 0xec426182f902c6 0x1be44cb8b6708e2 0x2b42cc882d0af6 0xec6419859f1056)) (q (w 0xe241eec2910759 0x20643aa879f099b 0x58c0c2818302f6 0x1f04596815e89ef) (w 0x12bc2e080f108ce 0x168c41483e10a8a 0x20ac419857b16d2 0x1756382868b0b3e))))))) (q (q (q (q (q (q (w 0x2a5c265892f14cd 0xec43bd84f70baa 0x1be44cb8b6708e2 0x20b4419857b015a) (w 0x20a42cf882b0b32 0x151417c43b18b46 0x13ec22681630b82 0x20cc1d8857b09f2)) (q (w 0x168c4148599105a 0xbe6056859f1056 0x11cc0ef86931685 0x24a426786150c32) (w 0xec639f8745132e 0x2d543678473099d 0x18cc57985710e26 0x1114228844f0762))) (q (q (w 0x17a42cf85a3089a 0x14fc1e28af28763 0xb0c32c87110e2e 0x185430c822703be) (w 0x270449486330c6e 0xec427c86fb0dfa 0x206c41282f90bd2 0x166441688310fc6)) (q (w 0x2b6056859f0b46 0x190c32483d116b9 0x20a4415857b16a2 0x20cc3cf85a30b3e) (w 0x2b426b84dd09be 0x2b62e68599105a 0x2cd2113c3e10a55 0xbe63a082c38a12)))) (q (q (q (w 0x167c415882f029e 0x2c8c16188288763 0x20ac56a88330b46 0x13de056882f0b3e) (w 0x17562e384030b85 0x17844b482db0235 0x84c54d80250556 0x40c11585470a66)) (q (w 0x281c2e385c107ca 0x10741ea843308fa 0xb0c2b28b1b0e96 0x168c41489e50a12) (w 0x20ac1d884f70c5e 0x20bc258881d0b3e 0x20c425c877b015a 0xb0c0a744f795aa))) (q (q (w 0xf940e78532829f 0x1d2c20e847d140e 0x142416185651636 0xa442e446a7903a) (w 0xa401280b08d9f 0x115c0b185330eaa 0x281c27c84fb07ca 0x107421c84330df6)) (q (w 0x142456b856513ce 0x11f41ed85a31052 0x209c40e874b08f2 0x2b441784f70762) (w 0x20bc17c8599105a 0x27bc0568599105a 0xec62848b0e85f3 0x20b20a7c14f0d4d))))) (q (q (q (q (w 0x1374419859915c6 0x13de28485648873 0x170c0f18aa91645 0x2a6c3a085470b82) (w 0x20b4324838d0716 0x1e7c26b84390b32 0x20bc26e883309be 0x177a056c2f9015a)) (q (w 0x10e624a82f988f2 0x1782353c5f905f1 0x2d8c30c47098bf6 0x1c4e349870f0c2a) (w 0x42056c0ad1041 0xa441d747458702 0x13ea40bc18d0f3f 0x1c0427d48319312))) (q (q (w 0x1584295492f8732 0x3be077811a930f 0x266629983ff0a59 0x2d6a55dc3750699) (w 0x18ec2ef4ad786ae 0x13dc21a8b1a95b3 0xb2c15c4ae38a12 0x2c161a7834d15e7)) (q (w 0x25e258cc99102b5 0xd3258dc401080e 0x2cb61088b23826a 0x15bc2b282070b25) (w 0xdc4103834c9687 0x27044948a6896ab 0x2d5e15882f494d3 0x20a4415854512f1)))) (q (q (q (w 0x166441685a30b3e 0x2b6056882296b7 0x18dc17f85e70c4d 0x1bec36689c10732) (w 0x286c22684fd0e0a 0x1a3c34c81fc9437 0x286e2a18a1a8d33 0x18e25aec3190751)) (q (w 0x7425b0c4fd1312 0x2d8e296852b005e 0xbf417d82c90575 0x2d9e258862896cb) (w 0x17040f58a3d08d5 0x153c1ed4a3d8b86 0x130425e83da96d3 0x89e2a4822696db))) (q (q (w 0x131e26484c707b5 0x2a02264c32b075d 0x2dbe2a18b07092e 0x244e249843b1225) (w 0x2dc61e8854f1501 0x2a6a5b9c57d0b81 0x1804315823303d6 0x29542a186490b86)) (q (w 0x16041ed4b758af6 0x1c14400881896ef 0x113454d84ff155e 0x2c841a8825f0466) (w 0x19242e185c10c02 0x15ec52a85431636 0xa1c40c48018962 0x97c0f5839d1536)))))) (q (q (q (q (q (w 0xe62590c2ff0baa 0xd641cd4b7986b2 0xbce17f82f296f7 0x2df630083790c8d) (w 0xae61a680d10571 0x15fc54d4b7f8692 0x18ac3018a3d065a 0x150c5838b711502)) (q (w 0x168c2cc8829105a 0x150c5404b81904e 0x2e04414882d07aa 0x2e0641385a30b32) (w 0x180c1ea8b371479 0x2c1c540862b0bce 0x2cde41988270a86 0x41c5c1c2af05f9))) (q (q (w 0x7ac2268ab0970b 0x15fc3758a9b09fa 0x2cdc1ea8a3d0e8e 0x5c4540862b0c06) (w 0x1dec2a18b0716e2 0x16645c08829105a 0x20a641188270b46 0xd2a540c3130c51)) (q (w 0x1f0259bc3770546 0x20cc26e80ad1052 0x1922414c8231042 0x2e062c18b71871a) (w 0x61c27e87011641 0x119c14387551032 0x113421d8a3d1536 0x135c315860103d6)))) (q (q (q (w 0x150c58385c30b82 0x2b4411857b16ea 0x18aa380c82915aa 0x15ec2a885c303d6) (w 0x28f629a89789053 0x2742380c7010e81 0x274605685a30b32 0x1b42380c70113dd)) (q (w 0x28401983eb0092 0x1f02024c0a30896 0x11cc23a80490106 0x206c4128ac9099e) (w 0x209c5b684210fc6 0x13143bd8183103a 0x1c1433680ad105e 0x13e437c89970dc6))) (q (q (w 0x1c04258882109ba 0x2862398b328093 0x175c2f680c7082d 0x14aa1f5c0a10ba2) (w 0xfac28184178946 0xcc01a80a109a2 0x1cdc02484490146 0x1be40c1866d132e)) (q (w 0x97c27c87550e0a 0x17042e1844d08ca 0x20942cf882b0afa 0x166441685430fc6) (w 0x1dec40e882716da 0x208426e84b1098a 0xce38080ad105e 0x20b44bc89131001))))) (q (q (q (q (w 0x2b4413881d0b32 0xcc41989d10e02 0x143c20b40338f82 0x1c0440e89d10066) (w 0x2a02019c7411046 0x28ac31b40358bee 0x28657e8b628093 0x286a1f5c49f0bbd)) (q (w 0x8dc323441786b2 0x17b607b815a8ba3 0x1d2a380c2b10695 0x2b44f784c1093e) (w 0xaac2f1474b8066 0x53c05047558bee 0x167c416882b0a12 0x2b401989d10b32))) (q (q (w 0x2ba019c7410e96 0xdfc27740ad80e6 0x53e2f98af10c8a 0xea23a0c5890c89) (w 0x1424113474b86e2 0x15560f78554844f 0x84a3bdc57d07b5 0x1a3435147e38462)) (q (w 0x1b7c20d427184e2 0x160c32246a39392 0x15fc14485c68dbf 0x18ac18f80a09003) (w 0x1bec53486fc9043 0xe72416c4fb104b 0x18da2d9c61b0b66 0x24d427d48338bd2)))) (q (q (q (w 0x27461e884ee926b 0x27be135826f0cb1 0x177a515c43514e9 0x2a4a534c4790bea) (w 0xf6a4a3c2b1128e 0x2a062bd8b1b152e 0x2aba492c9250e09 0x10d453f4a978a8e)) (q (w 0x14242a1882094ff 0xd6414d8a5a9043 0x2b560f1853094b7 0x2d42588cb1109fd) (w 0x18aa590c3d50b0e 0xcc40f4b33865a 0x2d461ea858e8067 0xd2a4d4c5e91351))) (q (q (w 0x3fc08b4b7592c6 0x2e264cd833c970f 0x191a5c5c6010c51 0x161c5b64b8d8c02) (w 0x2e4607b8aa6971f 0x2ce454d86010c4d 0x189259cc287051a 0x3dc5554b939226)) (q (w 0x2e5e2fd8644972b 0x2e661ed84410b81 0x17025cdc3290c55 0x2e762c386430c3a) (w 0x18325cfc2350c89 0x2e8e3138ba1892a 0x13425d2c2d90c4d 0x14244a64ba78252))))))))) (q (q (q (q (q (q (q (q (w 0x21242cf883c9753 0x2eb6105834c9757 0xd3a5d7c30d109d 0x262c5bd4bb1841a) (w 0x14242b7498b89ba 0x2ed60fc82589767 0x14ee29d853d0ae9 0x24ba29ec94316f5)) (q (w 0x1d5a2bac4b9061a 0xd8c1cc492f8506 0xb1431b430b8616 0x194a162c3630732) (w 0x2dea4a1c26104c6 0x19525dbc3591476 0x2b5a095c12b025e 0x11943724bb989be))) (q (q (w 0x98413181a48dcb 0xd34165834e834b 0x5400887e69777 0x115c3ab4bbd908a) (w 0x2864412828309f2 0x21042d388150962 0x212c4bc88510bd2 0x24c442684010b32)) (q (w 0x168c423859f1092 0x213a412c40707fa 0x1c4a412c8250982 0x138c0c38457126e) (w 0x21042cc85a309ca 0xa0414188370eae 0xfa425888431072 0x17a441285a7102a)))) (q (q (q (w 0x25e442884c1109e 0x213420085991096 0x211c2cf88491262 0x172420383fd0b46) (w 0x100420385991096 0xa0412a43e9907a 0x17a426e882c89c7 0x20960058bbc8e27)) (q (w 0x171c1d78237064e 0x1e8414883ad0702 0x5ac3be8757106e 0x21140b8817502ee) (w 0x210438987c302c6 0x2db2389c4b1109e 0x168c423854316e6 0x1c4c41e88451076))) (q (q (w 0x1c4e41f884d1756 0x49440a8731125d 0x1e8441e87c30b4e 0x12c459084eb1082) (w 0x20b641d88451502 0x18742868b5914a9 0x171c41f882d0a86 0x21444bc857b1502)) (q (w 0x2eac422883b0e26 0x211c2d1883c8e27 0x92c2d38814905b 0x15f42e389e5107a) (w 0x1424299843907b6 0x211441d8713105a 0x20f2389cbab07d2 0x1c4e389884b0b32))))) (q (q (q (q (w 0x1cc2416c09304b5 0x20fc3e188438262 0x1d5c42089e1106a 0x12c4232843d0866) (w 0x20542cc884b0e26 0xe041d6492f8b4e 0x24ec27388370f42 0x1f0c5de86eb09f2)) (q (w 0x185404980ab0e72 0x151c29285e904b6 0x13dc2e1884d0a6a 0x168c423844d0aca) (w 0x212c2d388150506 0x16e44c349378b32 0x168c4238203126e 0x169c40a85991096))) (q (q (w 0x24ee26e883e926f 0x142442685e915d6 0x24dc2b5856f0ae2 0x21362d18847089a) (w 0x5dc41a893b082d 0xb2441b83490f86 0x15845de832305a2 0x170c0e081cd0afe)) (q (w 0x150c313852b0a62 0x2144141884d109e 0x12c452a884108d6 0x168c42387131226) (w 0x169c40a85991096 0xfa449783db092a 0x962426c83b108a 0xfa423589378506)))) (q (q (q (w 0x83c2cc884b0e26 0x107c03185a7102a 0xd321f4c84d125e 0x20560908713841a) (w 0x96a1f4c3e91079 0x962426c5250b7e 0xfa45d5492f84ee 0x24ee165864687d3)) (q (w 0x14b24c3c1630759 0x128c1f44aeb8382 0x159c21b841e87d3 0x21144124b738ade) (w 0x211619383ae904b 0xc841d54bbd8516 0x275614289d4977f 0xeaa5e0c2b50695))) (q (q (w 0x3240ab4bc38702 0x102c56340c982a6 0x1922563c0b903ea 0x7525e2c233046a) (w 0x142459e4bc783d2 0x17dc2f04b3d89ee 0x70412a4bc98556 0xd3406883489797)) (q (w 0x2f3e11985c6979b 0x1e6a5e8c12502b9 0x14d42e24bd382fe 0xa6c2e945c584be) (w 0x16f4118825897ab 0x9dc5064bd78e6a 0x10cc2354bd9835a 0x28ee51d839a97b7)))))) (q (q (q (q (q (w 0xe725eec2cb0725 0x33c0d049ad935a 0x177c16782b697bf 0x82c5824be18bca) (w 0x2f960e582fa97c7 0x2f9e0cf819d04b9 0x7424d6c3051359 0x2fa6295853303d2)) (q (w 0x1592529ca530675 0x21623f1c56f0fc6 0x2fae14c829b069e 0x13ba5f6c3e107b5) (w 0x2fbe32386450882 0xb8a5f8ca1511dd 0x199c0374bf38536 0x8dc2c9406f800a))) (q (q (w 0xa401585328ccf 0x24a42f4861697eb 0x2fe62a1852c97ef 0x196e2f484b90cb5) (w 0x1dea2c6c58d0c91 0x149c0e9477b9432 0x49c06c814097f7 0x49e2f98ad281b3)) (q (w 0xada5fec54f0b81 0x10d4165856d0682 0x15b62c086430c8a 0x3542b683c116d9) (w 0x2ffe2f985e10bbe 0x6dc28e814f056d 0x3542b6843917fe 0x15b62f985e10bbe)))) (q (q (q (w 0x1d7c2c1837d0c89 0x18944b882c90a36 0x3542b68629153e 0x17cc2f085df0782) (w 0x159c21b856e8adb 0x214046875097ff 0x1f340408760810b 0x5d43ad4085810a)) (q (w 0x1eaa600c8770f8e 0x2164601c7cd0246 0x1f6c09187b6980b 0x139c27d4c0790ce) (w 0x302e2bf85669813 0x3002534ca6907b5 0x30360b180b912c2 0x8dc1a68067083d))) (q (q (w 0x81c5ff856f0ace 0x18a4164875f12e2 0xfac312851b153e 0x17842ef83c101aa) (w 0x159c333834c87d7 0x9fc440466797fe 0x2c36c4c0f8ede 0x2a36cc8eb0022)) (q (w 0x1d7a608c27904e6 0x1faa609c27904e6 0x305643080110016 0x2c0cf819d04a9) (w 0x2b9a60bc1b90022 0x2b9e12c825500be 0x2b9a60ac0151829 0x5460b4c19979a))))) (q (q (q (q (w 0x306660c834c982f 0x1f5460b8c1b83fe 0x4436a4c1d8f96 0x1f5400a87d50016) (w 0x4400a87ec983f 0x2b9a610c8790016 0x12444b44c2384ee 0x10f439a49698bc2)) (q (w 0x1862612c5c30b92 0xbac1984935926a 0x14ca613c1e50592 0x14242964c298a12) (w 0x30b616883489857 0x952617c0d30bc5 0x2dfa618c1eb03ca 0x29ac3054c3386fa))) (q (q (w 0x30d62c1856694d7 0x297c1a64c378406 0xb246164c3983fe 0x7ac0f28252985b) (w 0x1826535860884a7 0x29ae22b84611169 0x30ee26e84df0f79 0x30f63dd84b90ee9)) (q (w 0x30fe46584b90f11 0xbf2620c57b0b85 0x139c4664c438392 0x22da622cc3b0f5a) (w 0x17cc3224a6f94de 0x2dc21f8078988f 0x270435e443f815e 0x3126220858e8d7b)))) (q (q (q (w 0x15ba625c20d16e5 0x179c5604c4d841a 0x28866228a209583 0xeba627c20d1861) (w 0x11f42f14c518652 0x2f066178bc098a7 0x30be3228c490c8d 0x2fd65fa81cd04b5)) (q (w 0x1b52624c1bf1059 0x96a62ac0930122 0x2f7c62bc027005a 0x316e17d82f518b3) (w 0x317613e8277183d 0x125c450843b09dd 0x8c4324897318bf 0x6cc60e4c61845a))) (q (q (w 0x307611b8235035a 0x2c22631c2031815 0x31963138629080e 0x12541e88b090c55) (w 0xda306cc650c1a 0x11ba01bc3f5003a 0x11aa1fac46d079e 0x7ac2e1446d87aa)) (q (w 0x2af4032834a88df 0x952584c2cf05b2 0x13f2633c231046a 0x18410b4c6988aa) (w 0x7940d68c3104b6 0xa3c60f4c6b83d6 0x176c2864c6d8512 0x31c601f811698df))))))) (q (q (q (q (q (q (w 0x2952639c3750751 0x19225a7c57b169e 0x170a62fc64518be 0x169c3e04c758a86) (w 0x17543e6827718ef 0x169c3e64c798b12 0x31f6292825498f7 0x134c63fc40f1445)) (q (w 0x13f437c899713f6 0x1f3c0c084df0252 0x1f143cd87c70fa2 0x317c1be838d070e) (w 0x1f543e5844d18f2 0xde43224c798b12 0x16743ec4c818c02 0x124c58387d71907))) (q (q (w 0x17242a788a109de 0x110430087d50f96 0x3216640857b16fa 0x1f543e585b91725) (w 0x61449284fa8b73 0xbfc19187770f8e 0x189431384b1098e 0x135c30087d50f96)) (q (w 0x321412f85bb0fa2 0x2df464084410b72 0x18ec23745b98c02 0x11be2a88a9f0c56) (w 0x15440f58b8f0b95 0x2e4e3e587d51226 0x2e4c313863b0b81 0x1f543e5846f1226)))) (q (q (q (w 0x2e3c321446f8aa2 0x2e3a5c9c7d50f96 0x1702642c7d50f96 0x1b2c37584ff089a) (w 0xe6c12f85c2990f 0xdfc3cd8181190e 0x12c4642864906a2 0xbea643c55108de)) (q (w 0xa346394c89894a 0x2e4c3108c870f8e 0x27e2237c7d108de 0x18860f2850f0a5a) (w 0x20a454f862b0be6 0x16e460f855108de 0x1884315446f8f96 0x17cc2a887cb1052))) (q (q (w 0x180431245b9953e 0x2e4e52a8c828c43 0x10bc06e83ed14d9 0x50427e84fb0536) (w 0xcec5d380d90286 0x1ad44cb867b0dd6 0xe6436186c50d96 0x1f3c3cd83570252)) (q (w 0x6145c984d71142 0x1f1c3bb87c30fa2 0xbfc19183250626 0x1f4c3e487d50f96) (w 0x153c3008b070fae 0x1f4e2bd864481b3 0x180431080d90c51 0x11bc3e285b9183e))))) (q (q (q (q (w 0x1f5c30e8b9281b3 0x13140c845b98a86 0x2b5c3e382910756 0x1f4425885c704be) (w 0x28dc5dc46218f36 0x161c31083830f8e 0x124c3e7879b07b6 0x16e426b88a11226)) (q (w 0x153c3118c1f0fa2 0x1f143ea87cb0aa2 0x11be06c84b108de 0x17022dcc2d10c4d) (w 0x1f2c3ea8913190a 0x2db2310c46f01b2 0x188e3ea87cb173a 0x1f440c389a709fd))) (q (q (w 0x1f543e58c5f06a2 0x1f1c200844d0962 0x31b414685bd0ea2 0x170a2dec62304be) (w 0x1f543e585bd171e 0x188423780d9183e 0x18042dc864a8b7b 0x11bc31085bd171e)) (q (w 0x3663ea87cb01b2 0xf6a237c41509a5 0x13743e745b988ce 0x101c1fe89308b7b) (w 0xadc00787e28c43 0x307c311c1c50382 0x177c2f285f715de 0x14b2325c5090f96)))) (q (q (q (w 0x188c29649a78a96 0x8c45778c1f0a8e 0x1f2c27b856f167a 0x5543cd46238a12) (w 0x164c4d08239046e 0x274a4d0c7e10ae2 0x84c0e0852d0a8e 0x28de0348509183e)) (q (w 0x107c32483d5161d 0xab451b822d15c6 0x14243ea87cb01aa 0x1b5251bc0690ac6) (w 0x28de0348a3707ca 0x1f2c51b83e512c5 0x11f436a4a3780d2 0x17945c7c3e515af))) (q (q (w 0x28de2848069146e 0x1f1460e82b116c5 0x307c60585591342 0xf6c248880f0ace) (w 0x14243e587d517fe 0x14b40e08c769343 0x26840d685930a8e 0x1a9c2ef85fd0936)) (q (w 0x1f3c20f806708f2 0x159c5ff83e107b6 0x1f543e5840f146e 0x188a24dc7cd0a12) (w 0x11e435385df0bfa 0x188e28483d50922 0xa9c4d0c96905ed 0x28de0d7855916c6)))))) (q (q (q (q (q (w 0x71429681f305f5 0x183c60f85e1056e 0x160458784ab146e 0x84431183db0afa) (w 0x1f2c003800f041e 0x15bc27b82310faa 0x2c3a255c5090936 0xf945c7862316ee)) (q (w 0x13dc28487d50f96 0x126e1f084ab0936 0x152c296802f0c95 0x142427b8231183e) (w 0x1f944e944ab8936 0x2ffc2558433086e 0x17d43ea87cb07b6 0xf84284849b0bee))) (q (q (w 0x2e3c2ef4437971e 0x177a21bc509086e 0x18aa255c509094e 0xff42a4899905d6) (w 0x2ffc25585f507b6 0xa9c5818c1f0412 0x126c21b87d50f96 0x307460f44ab8a12)) (q (w 0xff42a48afd0142 0x2bbc2b38bff07b6 0x1f2c2fa85f7056e 0x3c00385090faa) (w 0xfac255849b086e 0x28624d85090956 0x1f543e58bff17d9 0xff628480a10922)))) (q (q (q (w 0x15f41ed8a1915f9 0x152c29681e313a6 0x1a410484f7183e 0x178424885f707fa) (w 0x1f2c24d84370142 0xf6a050c5090faa 0x2cf21fec57d0a8a 0x17ec1fe8559079e)) (q (w 0x178424885f7086f 0x13dc5f48c1f054e 0x1c034820f0412 0x14cc0f487d50f96) (w 0x82605089310a12 0x84c06a81cd0da9 0x17dc5e485df0bc2 0x1b540e682128937))) (q (q (w 0x177c2f080d50556 0x12ac2fe84368957 0x8c42b18c1f0936 0x14cc0f487d50f96) (w 0x82405089310a12 0x158e2cd87c0886f 0x2b5a311cc7b0f81 0x17ec5878623039a)) (q (w 0x6cc24d84ab0bfa 0x28428485330faa 0x1cec36a449b8412 0x1f6a325c0d50957) (w 0x183c2a1873b8b36 0x82432585e10922 0x18bc10382030f82 0x14cc0f4849b183e))))) (q (q (q (q (w 0x192e05089310a12 0x12ac00482b317d1 0x11f42f244ab8a66 0x2b5e63c85c6946f) (w 0x179432587e10e76 0x80c10387c10956 0x10dc24d8c1f0456 0x142429981e90412)) (q (w 0x274a104c0a11262 0x8242b384378af6 0x307415b449b8a12 0x17842b181b30396) (w 0x7a42ac83d10c1e 0x1f6c05089310a66 0x126c5ff85930366 0x126e28482090ace))) (q (q (w 0x1f2c24d854914d1 0x2ffc05089310faa 0xbe224dc5090412 0x302c1fe8c1f0bfa) (w 0x7a43ea87cb0936 0x159c05089310a66 0x124217cc5090412 0x302c1fe8c1f055a)) (q (w 0x14cc0f487d50f96 0x8242b380a11262 0x2ea224dc2f90a12 0xf6a255c3d10bea) (w 0x160c2558b0f0a92 0x35415685df183e 0x14cc0f487d50f96 0x2ffc2b380a11262)))) (q (q (q (w 0x126c17c85090412 0x307c2c1860e855b 0x6cc2fd859285f3 0x12441ed854905f2) (w 0x2ffc24d82ad0bc2 0x14cc0f482090ace 0x1f2c28480a11262 0xc6417a40a18faa)) (q (w 0xab625c87768413 0xbe613c8315075d 0xb3c2ee80d50575 0x12ae16782f48937) (w 0xea22b1c6510c69 0x952325c273070e 0x33c15d406180c2 0x2e9a328c2fb05ea))) (q (q (w 0xbea39dc4710de6 0x307a534c1e3020a 0x25b2577c3850702 0x18412d496d841e) (w 0xa341438c1e80c3 0xca41918c1e9607 0x189c24a877a967b 0x96a24ac62b184a)) (q (w 0x30923bdc1ef03d2 0x5942f64b778aa2 0x1b8634e86e0971f 0x25843a881870fa1) (w 0x2e4e074811e92c3 0x143a5cec60507b5 0x14742c8450f8786 0x25864b08c008b23)))))))) (q (q (q (q (q (q (q (w 0xda515c3bf1455 0xf0453f403783b2 0x29fe2d38b5a83b3 0x310a3afc0150ebd) (w 0x146438f4b5b8212 0xff628e83fc8e3f 0x29b2587ca0b161d 0xedc3514a6d8772)) (q (w 0x2ea650a8c648d47 0x14ea5bbc1ad16ed 0x1c04c453b8a26 0x1a420f4097812e) (w 0x1d7a04cc5650ace 0xad45e0475f8372 0x2f260da8bd89783 0x15d25ecc00f17c5))) (q (q (w 0xa0459c4575830a 0x163e118858e9673 0x2f8e0028669011d 0x1ef25f6c2d50751) (w 0x3052600c8dd02d6 0x183c2f04c1590c2 0xe0c1d444918922 0x115c3b94c1d861e)) (q (w 0x115c3d54c439176 0x8c410b4c658e9e 0xea263bc25500c2 0x320e60b8c79861e) (w 0x321618a830f182d 0x1fb239ac3cf0e69 0x107a643c013002e 0x147404c4c8b8866)))) (q (q (q (w 0x1464647c3d7191b 0xc541878a9a9923 0x146c28e85c29927 0x72c0de8a0c992b) (w 0x326601382fa992f 0x2ea22abc7350aad 0x8040d447358396 0x321c15382b31842)) (q (w 0x128625085de8403 0x2b9a643c73505f5 0x26642ac4c9b80ca 0x41c0cf4c9d8a5a) (w 0x15940348212993f 0x8ac1094ca18ace 0x1a64f284f700d2 0x22aa651c5430c4d))) (q (q (w 0xbd222cc76508b2 0xb3c17b4ca5854a 0x2bbc1d54ca78c4e 0x32ae1af88329953) (w 0x32b62b38bff0b25 0x445f3c01517cd 0x9cc13c81b91822 0x4400a8702995f)) (q (w 0x2212658c8ef0016 0x162456b4cb3969e 0x32d6066813695af 0x10a65bc20304a9) (w 0xdbc60b40438816 0x3341a54cb986e2 0x1efe3df834a9977 0x32f61b781b31426))))) (q (q (q (q (w 0xbda532c28d14c9 0x15842e14cbf820a 0x25a615889689983 0x330e2c486090e81) (w 0x3212662c2310691 0x17a44794c858a32 0x1b62663c8ef11d6 0x5438188a70bd2)) (q (w 0x331e663800b0022 0x2c00880150345 0xa8c3af4cc98a32 0x333600a819c9997) (w 0x1afa667c2730e95 0x9e41d446918d22 0xd3403381368d7f 0x14dc30b4cd1979a))) (q (q (w 0x334e1068c188a6f 0xf0c1df83cb1685 0xdbc1458c1e99ab 0x1d441d583af06e2) (w 0x6043e3816302fe 0x3366049825c99af 0x336e142828b1995 0xd2266ec10905f5)) (q (w 0x41c17b4cdf8562 0x2d5c01682f699c3 0x18243224ce38562 0x339e27d87d099cb) (w 0x33a61f380d3095d 0x30bc6728b510c15 0x142c1f2853096a3 0x32660148c9899d7)))) (q (q (q (w 0x100620184010c55 0x3382201cc5d04a9 0x33417b4ced855e 0x29144a74cef869e) (w 0x2d4411a8ce499e3 0x33d611a856699e7 0x155c6124cf7995a 0x33e60e582f48aaf)) (q (w 0xbdc17d81c51995 0x1344560863699f7 0x13ec4c488329583 0x2e8e5d18b4a9313) (w 0x1f0467ec2791795 0x1f6c4f8859b12ae 0x335c193877692af 0x307c1b9879b02f6))) (q (q (w 0x1f5a4f8c37106de 0x255e3ed89570b2e 0x1f043ec820d0805 0x151c3eb85a50b3a) (w 0x11345b0440383d2 0x100c2e185c90ae2 0xcdc4f88957051a 0xdc41b78c1f06a2)) (q (w 0xdd43f087d109ce 0x18aa201c3730f36 0x255e31387c19742 0xb924f8c3290c4d) (w 0x2ac04a4cd78536 0x162411b8bd7075a 0x3c2e1843d0afe 0x74408582870b92)))))) (q (q (q (q (q (w 0xbbc0168cc9065e 0x14ac29882d503ca 0x1294256862b160e 0x158c2e94bd78a86) (w 0x30b46188cc88ac7 0x27c41918cc899ff 0xc7466449f18c4e 0xde41a54d018626)) (q (w 0x341619786289a07 0x1de24c9c9931065 0x2c3c68011002a 0x2c3834d078f1a) (w 0x342647280150022 0x342e18d81bd05f5 0x67a686c1ff1799 0x1242687c0150016))) (q (q (w 0x2c3fa4d119992 0x344e45780150022 0x1c1a68ac5bb0c4d 0x23d268bca070b42) (w 0xcc68cc5a50b42 0x347609187ac9a37 0x191268fc15d12ba 0x2d8a68ac3a91a2a)) (q (w 0x168454d4d218a86 0x67c5258d09050e 0x6e400a80110016 0x345428f86011992) (w 0xea41438af713c6 0x16842718a9a95ef 0x33240cf8a4b1a12 0x54008800b033a)))) (q (q (q (w 0xe1c0dc861117e2 0x1a12271caf70706 0x2aba68ac5d30e4a 0x2bdc2a886270c7a) (w 0x17cc31344e389c6 0x22ac20a88bc95ef 0x34760988d1c9a47 0x2c2a1859d0dad)) (q (w 0x342428e8011002a 0xca4191857b0b12 0x10545534d2589c6 0x2a6c59c8254954f) (w 0x44005819f033a 0x14742c480150372 0x349427183290646 0x34961ba83489673))) (q (q (w 0x162468485a11671 0x138c19483230af6 0x349e2d286d69673 0x2382694c3750c89) (w 0x349c0058d2b8b4a 0x349e27183290646 0xca46938d2b0021 0x52693c4e30646)) (q (w 0xca41918d271a56 0xc6411d8d2109c6 0x138c19183291992 0x34ae64a8c169a4f) (w 0xc8c6938a9b0502 0x952693c4e30652 0x34be0dd8d2d83f2 0x138c2e1861f0e81))))) (q (q (q (q (w 0x2ce46938387050e 0x5400589a289c7 0x4c42f6461f8022 0x4a4098879a8bdb) (w 0x349e2cf88a89673 0x1d92698c1250f45 0x62699c16d02e2 0x234430f4d358022)) (q (w 0x5400586d68c3f 0xeaa69bc8e10022 0x5436c4d398706 0x31a4046893e8db3) (w 0x34ee0918b8e927f 0x30d2384c2ab0e11 0x81c66f4c35840e 0x34fe11982549a7b))) (q (q (w 0x350607f8103033d 0x22aa5cdc54b1735 0x6726a1c8d70b32 0xb416c8b091976) (w 0xb3c16a82f505ee 0x351e2d388aa9a8b 0x20450148239046 0x179c5b34d4984ca)) (q (w 0x1025b3c63709f6 0x1892054c4050152 0x22ca6a5c51f0a36 0x353e2d38d4d8b42) (w 0xeb26a8c00f056d 0xbac12a4d5384fe 0xf345874d558692 0x344a6abc3c30782)))) (q (q (q (w 0x178a6acc325065a 0xa141d64d5b8562 0x29f60d98a7c9abb 0x319a6afcb8909a5) (w 0x2040ae4d618396 0x1c542bc4d638262 0x359636684f48e2b 0x2b7a4b3c36312cd)) (q (w 0x40417d4adf896e 0x17343284101839e 0x35a6154834a9acf 0x9626b5c99907b5) (w 0x35be5228d6d841e 0x2cfa6b8c4dd09f9 0x7044d34d7388be 0x1a3c58949a78a12))) (q (q (w 0x18e453d839a8d1f 0x2c4e21186da94f7 0x2b02536c3ed14d9 0x2ed2560c9c113ce) (w 0xc845594bb580f6 0x26740b04d758702 0xc8c3144161867a 0x11846b84d778bee)) (q (w 0xfee1fd85c89ae3 0x1b426bcc0fb0c99 0x2f400f8d7b87da 0x18dc21780470916) (w 0x5740ad84fb09fa 0x1bac39f81430282 0x1aec35a867d0cbe 0xd7c09184e70676))))))) (q (q (q (q (q (q (w 0xb2c16489e29afb 0x36062a38c409aff 0x162432485d51141 0x102c20285c89b07) (w 0x36162848998880b 0x46408a80250e41 0x2f1a012c2d105ae 0x137c5d34d878052)) (q (w 0x120e24185169b13 0x191a28bc5e714a9 0x1ad45314d8b8be6 0x31046354d8d8d86) (w 0x2b742e34c6b83e6 0x1c143308a6295bb 0x15c422687e49b1f 0x286422083da9b23))) (q (q (w 0x179c5ea4d938b8e 0x365e345895c9b2b 0x142403485bb16c5 0x35e607c8d7880d3) (w 0xeaa6ccc4b709f1 0x137431b4d9b8646 0x185c1f985069b3b 0xfce39b87330c32)) (q (w 0x66c2e984830bad 0x196434a84838e5e 0x14242b645078ca6 0x2aa65548a669b3f) (w 0x120a6d0c0d5056d 0x15ec2e344838e16 0x14242fc8d6a8e17 0x364e2498d929ad7)))) (q (q (q (w 0x2b026d1cd790ca5 0x4c44d784dd0262 0x369e101856a9b4b 0x36a611582350ad5) (w 0x171c2e4858b16d1 0x16e623285b88b17 0x18462c458b8b16 0x2da60e58be505ea)) (q (w 0x18365d482cf0c19 0x31aa62cc2d10c89 0x325c12a4c6b84fa 0x316616a8c589b57) (w 0x95262dc06118b5 0x15526d6c061042e 0x155634b8af7080e 0x2bdc6c584071141))) (q (q (w 0x7cc5804d8b8d2e 0x299e2338a669603 0x17ba6b5c5811ad5 0x36be30b861b090a) (w 0x119e2a284670b91 0xbd2570ca6715c1 0x170a6d8c2cb05a2 0x2344ae4db383e6)) (q (w 0x36de0de86509b6b 0x36a26dcc99d12b9 0x12542e14dbb80c6 0x12c114806e892b) (w 0x18e407980f50862 0x27045618143067a 0x1bec345867f0cc2 0x1be091835f0e0a))))) (q (q (q (q (w 0xc642a1828115fd 0x1ee42f487bc81e7 0x256c50788f481eb 0x24042cf88b692b7) (w 0x283e18387a09203 0x232a354c6a90541 0x291a6dec90f09ba 0x72462d4dbf84ca)) (q (w 0x82c5914dc1801a 0x14e02986a29647 0x18641cc863109f5 0x245c49486c30df2) (w 0x67417e46318d0a 0x6e400a800b0022 0x8c41a64dc39996 0x27045b34dc5846e))) (q (q (w 0x2d9e48b86f90d06 0x6ec120825b0065 0x1aa2120c25f00f6 0x1722063c199018e) (w 0x9b41ce41998aa2 0x1a441b6426d8606 0x1a461b487aa86db 0x27e2354c5510929)) (q (w 0x33626e3c9fb0142 0x139c3cd4cd9841a 0x8dc1198c749b93 0x167c2ca88b49b97) (w 0x1aa614686a89b9b 0x29ac3b084550ed9 0x169c2d288b09b9f 0x2a860928aa09ba3)))) (q (q (q (w 0x1b426e9c54b0a61 0x5141a54dd588ba 0x115c4544dd78292 0x376627d84ff09ba) (w 0x376e2a8854b1229 0x2ebe3278baf0ef9 0x193e3278a730f01 0x29ce0dc80111a1d)) (q (w 0x343e30083250c51 0x377600a8011026d 0x377e4ed837d0021 0x3786144828f0ebd) (w 0x378e3b6857b0ed5 0x168443f857b10f9 0x15ec3ec4de58b36 0x379e2cd85a10fb6))) (q (q (w 0x370a231c6e708c5 0x331218dc31b0622 0x351432246e786fa 0xc6c17b4cc586f2) (w 0x2a8626f8aa08637 0x4bc25984b71ba9 0x1bac0ae84fb09fa 0x1b2c07d80f9122e)) (q (w 0x2046df8d490d86 0x6cc11882b88103 0x1efe3df83488573 0x35162a8828f0b85) (w 0x159a36cc8eb0db1 0x22d26a4ccc914e6 0x169c6a7859b0af6 0x169c2cd88b49bab)))))) (q (q (q (q (q (w 0x1dc418387569bd3 0x37b60ce82f49bd7 0x26d26f7c00b0022 0x37c61eb83d909de) (w 0x344c458828f1b01 0x169c6a785a51bd2 0x37d66a780329be7 0x37de3b984dd0ec5)) (q (w 0x179c3198d9109f9 0x22c458389c10dd6 0x169445a86c50d96 0x1d8426e859b144e) (w 0x364645488bb10e6 0x1f826fcc5a70065 0xda448545bd8b7a 0x17c09b4dfb8f6e))) (q (q (w 0x231a6ffc0b31bfb 0x12ba700c7b7024a 0x3fc6744e0387ce 0x202674c1370012) (w 0x37543244081860e 0x22b43b0808109ae 0x21cc45c88870fe6 0x20645487cd107a)) (q (w 0x37cc458828918e9 0x38162d28dd51bd2 0x381e5398ddd069d 0x2682704c59f1131) (w 0x3392705c2b10a12 0x22c4662864915c6 0x22246a785a51baa 0x1d243458bd09c1b)))) (q (q (q (w 0x265441982451c1f 0x16944588e0b116e 0x1eac45d83691a9e 0x288445c88a90f9a) (w 0x33141be8df29c23 0x384e4448dd51c1a 0x38561968ddb0c55 0x1b0c19e823f0735)) (q (w 0x8fe34189170d6e 0x25645614e1782ba 0x31024accb670532 0x328414982f50a4a) (w 0x18240d781b3059e 0x71432842938c8a 0xa4c1c6838b1a92 0x1ad4123833c8527))) (q (q (w 0x9141238bb68ca3 0xd64098823f12ba 0x22d438588b29c33 0x1c2c2ea8bda9c37) (w 0x216270ec57b0ad6 0x1c8c5ea4e1f8b4e 0x140c34185e7116e 0x34844af8b071042)) (q (w 0x385441e88a91162 0x169c6a785a51bd2 0x2fea410c085098a 0x126c0f484af005e) (w 0x32fc4be862905f6 0x13144108105063e 0x24644af402f8066 0x22e445487611b7e))))) (q (q (q (q (w 0xa4a24dc085107a 0x19245138ae305fe 0x245c1a88dd50d86 0x38644af823f1176) (w 0x22a43b088b10262 0x16946f488af1112 0xa4e04285a71a9e 0x2c1c45d86011c09)) (q (w 0x37a445488b11c32 0xcf2410c5a70b4a 0x1b2c35d839b047a 0x2f42178d7a847b) (w 0x248c27e84fb090e 0x197c37581410286 0xd5c26f823d0cfa 0x22b44548c030f56))) (q (q (w 0x23404388870fe6 0x169c454423d8116 0x1eac1ab823e885f 0x18aa11ec23d1a3e) (w 0x10b45a0423f8a86 0x29ca48cc6330c6e 0x1d7a373c3490dce 0xae64e686e70572)) (q (w 0x1b9e1e183bd0a55 0xae46a4820716fd 0xaac3df42b99b3e 0x1a14121898e9683) (w 0x90e0bb815f1406 0x4da4c7c2050699 0x381a5eac0070012 0x8bc0a64bfb8ebe)))) (q (q (q (w 0x263a117c37b069a 0x5469a498f86f6 0xb3c3af4c038016 0x17545ed85c69a6b) (w 0x251614489449af7 0x16361c684eb0b19 0x37b26dfc75f1bdd 0x5dc70b4ded8342)) (q (w 0x37bc32886c29bdf 0xae2328c1770736 0x25142e18d910466 0xc7c1928d590afe) (w 0x150c70a897d05fe 0x22bc6f48d4f098a 0xcc2d385a51162 0x134421180528573))) (q (q (w 0x14242ef8471099e 0x24642f385e9116e 0x13ec27e84b70966 0x265c456888709ba) (w 0x1bac36289c10d86 0x28f430b40538d96 0x191453385e718be 0x22e445788890102)) (q (w 0x37cc0428bd08103 0xdfc1bc837d0f56 0x14c45d8dd50102 0x1b0c36389171252) (w 0x37a46a785a10b36 0x22e42d288b11152 0x2c4c27e40818b4e 0x1be425b84b309a6)))))))))) (w 0x1a0c48b863113ce 0x259c0d2812b02ba 0x98c0bb84dd06c6 0x257))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,467996044942069503757403734160),(23,5050780557597798602519729284800543),(25,1425454),(26,1121529912375042229),(27,1188999232510689289),(33,1049431082355728518),(36,37783211921949166198521888),(41,436961609884407309018235349725262343946272),(48,96768768655499),(52,4929222291819206602202799395946664),(53,61057026490673648194666635),(55,480499473145944359174848778923432426545168),(64,53340303843876954097235129470860656671),(66,9664061455),(75,11678122127),(76,129758144512204),(80,133606435250206),(84,941344690694856838),(86,53199119357155448965939336),(99,282270278373146871828672757766),(100,8117414157133615882380),(108,1139547611097038878),(119,534854176828931903333271257224),(121,616566985941803192001534238888),(122,9298248970029465772060),(128,1040432681274515591),(147,9335174031210079281335),(149,766338322517847296610783050947801823328670279235537059846),(156,12483526811),(157,3383607),(167,76473745663678468708729019),(172,299598114081900267279946555406),(176,18136064199188363872485390),(204,1121528812326486185),(205,194620672491619),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(220,107214464712872),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(236,1026942225236975816),(254,10994736874783114616842),(256,4929100957977402469016370397888576),(260,1121502422369714342),(265,837765199746654346),(266,1053937981860438154),(267,1053944578930204810),(268,1053944579064422538),(275,1121529913650503881),(279,6899861494274374975636),(286,3164296082113733774862171465048090),(287,1121528813870317752),(288,3288653839),(289,240180014732215571130098040846),(297,833262149740863630),(310,11806208971389213605905),(312,2271877479334687806636249575604240),(329,22655416503368544781088526836034673979615508430879),(335,11289668611578937106450),(336,11289920815357093109778),(342,684613670324084766),(347,837769598330101906),(348,75262716663003768691630112),(349,1089973376486105234),(353,1094507216374653129),(354,114859759342597481028821024),(377,824250001340702771),(380,869295345141883040),(389,11806479223652350337056),(397,68915671624574030218207382),(438,2515266397298923014271456770277404),(472,623996742166823858302160109778),(483,14794739153262386675778),(494,1085473625686147217),(499,126457260597382),(500,14564114486),(501,9187577560622870315190),(505,112141151969989257175883816),(506,16107839632),(508,124523196739434889154707464),(509,1085495067035623600),(510,72846525446946367144100034),(512,136903225057464),(513,106115557187614),(514,132504641470601),(523,5050916748228279694518374927654944),(525,12175328513094859710474),(527,13691871370),(535,737327),(539,139104127639582),(540,133605831155925),(543,435806883542358030672054009992),(556,79172421288017),(561,118478862757740625932124176),(563,1085494517279621265),(566,117112015749264),(567,12765628834750780792858),(571,1522279351851835410),(577,8276139231400080858977336694308914),(582,1558361475721682970),(584,9298276039463032750258),(586,5111783787106126014170596113776812),(589,41209759624436307307335193110075670559),(592,1099011914909556887),(597,1103483076057931942),(605,297135835857880420980431011864),(611,9187505488733100589209),(612,1121502421899804825),(614,9335137974920840192145),(625,139104932995265),(632,16913244316),(633,133604756594739),(634,11806353092076122865689),(635,1094504467595583690),(640,106389936675052951844421657),(643,4125806661722910743014263376384913609589063714),(645,15705358563),(646,16242229475),(647,16242262243),(648,136355079839911),(651,1139543212648267893),(667,13872496542763753201720),(669,2535600816102142132265419658395682),(670,309517654212968340240143351840),(671,13282160193960348811304),(672,13282196222757367775272),(682,76473745663680668939780273),(683,5111781311226231937892171847663784),(684,1117024664621220008),(689,37783212025555599678210098),(694,9335174031210683580598),(698,4464548965583463874585),(699,1085473625619144864),(700,13429734148749316948012),(706,1562802403186180128),(709,616566985757421325704538464401),(710,139101979648157),(711,1080994218401956011),(712,1135037413930541228),(713,1135039063399170220),(724,14905473672996545216558),(729,931027628072796158036596424736),(732,8892357580805304238225),(734,138544975421470),(738,1085497266527871025),(744,1139544862049927341),(746,132506990485680),(757,13872496542212319518776),(758,86441553675610017862246425),(759,13724936101522781667380),(760,7121285487298574753916),(771,1135043461982863572),(772,9150688575525389566132),(773,1117027414004367540),(774,5111783787408652626005323712716967),(775,1135043461982617780),(783,98967590600800),(784,1094503917571219657),(785,1425438),(805,1139516820946280621),(806,14351864145614343323654),(807,1116998270905163831),(808,240180014879807538669113565210),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,309521584070576447955929595929),(814,3481969),(815,3514655),(816,3547451),(817,1860085060180271202),(819,76171182131347188388020378),(821,3481873),(822,3547409),(826,3514649),(827,3547417),(829,3416349),(830,3514653),(831,3547421),(832,3121439),(835,2744607),(836,136905573728409),(837,3547423),(838,14499591230488700059682),(839,2271899778577775211286597128749090),(840,702630266581557309),(841,14499591248083033849922),(842,3187043),(843,1139547611231617208),(844,2150183021712667094620374800023562),(846,3350827),(849,262473514573395310948597170186),(850,3186995),(851,139104530219221),(852,5111783787105978287095069350920361),(853,2892087),(854,2580791),(855,3449143),(857,3547447),(858,3383611),(859,3416379),(862,1878131345130750012),(863,869298094524981417),(864,80273610948675),(870,3547457),(871,1085495067505336465),(872,2028448957264014187361744988487686),(873,14942313105852063088706),(874,80273610948638),(875,1035908187906162790),(876,1089970077414260850),(877,15052993570294320398402),(878,1080944184179867760),(879,1139544861915447469),(880,2711851),(881,3383631),(882,1139543210634641553),(883,15571148995),(884,3187027),(885,3514721),(886,2842945),(887,2842911),(888,1040432130579177622),(889,3514715),(891,702641815480746012),(896,1094478076094898330),(897,1116972981198831736),(899,1053922586415644778),(900,1139544311555645621),(901,1139543212648169648),(905,1058449279075868826),(906,14905473674646081077292),(908,136355885326525),(909,9334921798841869369497),(910,16108044462),(911,1090000867430719627),(912,977373487780929670),(913,3416435),(914,3449203),(920,3579064710499651502097),(922,75264635363083714307678375),(923,3383667),(925,15828256725347812728861),(926,1292566082363998234),(928,1139544862318100653),(929,11585118278274758623261),(930,68915893012521213693763723),(933,869297544769175725),(937,837771247530205330),(938,1121529911972421813),(943,1026919683100868776),(956,684627416971264024),(957,128104850071694),(974,11806208973589243494429),(975,1085473625417711761),(980,1085489020191482032),(991,8633923006042299809964),(992,76171514217785310546690228),(1001,1139544862318485692),(1009,8670987639222433071242),(1010,1121528814205984976),(1011,819735405792378934),(1013,837749804301860922),(1014,864771402066083904),(1015,6936818042713121456274),(1016,8633918497494601515146),(1018,80273610948686),(1020,80273610948698),(1022,58337312380965099768905774),(1024,1085496716772614289),(1026,977397129965658290),(1028,1562766664964194318),(1029,626472622171585122908373622984),(1031,133605831188693),(1033,1135006073687965820),(1034,1058449279075868699),(1035,1085473625417687185),(1040,616559426908227114665494446111),(1041,1425504),(1042,819754099772031030),(1044,9335174030111171870889),(1046,792729752825897095),(1048,1715924790516842528),(1049,14020088512500852293692),(1057,29319808829436374502596625),(1058,869291496448458905),(1062,72846377854976078946623630),(1104,9335079443521531822237),(1107,1134987379708313724),(1152,16242262130),(1160,1884273),(1161,1026942225639678146),(1162,16108011694),(1163,3383583),(1164,517249969260297448407461202620828797698114),(1165,1445673074652561430),(1166,73752592536779443454320793),(1167,1292568831210160160),(1168,1117024659184681049),(1169,10551947470165694996502),(1170,1589806406348177440),(1171,1292568830941724704),(1172,3449209),(1173,36573843362462369216593952),(1174,36574286156377732283760672),(1175,1085463729074946190),(1176,1094503917638443206),(1177,1026940025743884441),(1178,36574286124867380446691360),(1179,1085463728873414798),(1180,36574286124865180886564896),(1181,1139544860908757171),(1182,2892063),(1183,279803768724178316658479456278),(1184,36574286156372784414244886),(1185,117269494144196338226946082),(1187,73450729886136376067539078),(1188,15839617219),(1189,100615380738099),(1190,74962256293719262832951494),(1191,1058448728514674830),(1192,828762948495417479),(1193,1080949679992873053),(1194,8855139778499468304443),(1195,9298280542513306992820),(1196,2776693255447742336798888149223309763525468189),(1197,16108044518),(1198,10551947470165694996494),(1199,86441775180659589822799886),(1200,12886081569),(1201,8965991420966902775942),(1202,11437526296992653131814),(1204,76171477315281164759933111),(1205,1062978716085379211),(1206,1062978716488294539),(1207,10551974489564368805902),(1208,837771247731761298),(1209,139104596893867),(1210,2629947),(1211,309514328670813196232205615135),(1212,1139543212648366288),(1213,1044962122311065775),(1214,136904768422041),(1215,1121528813870055577),(1216,1139547611231568050),(1217,1139543212648317130),(1218,19647258394216945615552526),(1219,106115489988641),(1220,309521584070576447957808676896),(1221,309514329630138468605683433504),(1222,1085473625417785504),(1223,842268248611438731),(1224,1292586425543950368),(1225,11843372711803125203004),(1226,309521584070549411513952895005),(1227,3383643),(1228,127008761258150),(1229,2842939),(1230,2580767),(1231,707150362641645626),(1232,76171477315281164491440278),(1233,80273610948704),(1234,1040432131049119914),(1235,9187573052624927580329),(1236,309521584070535900715876286496),(1237,2629943),(1238,19647073926779507122053142),(1239,1414228693312036890),(1240,1292563332980850710),(1241,1292563883072208918),(1242,16980418780),(1243,2547999),(1244,792729753295634571),(1245,869298093920985248),(1246,1139516820342284448),(1247,1040432131183337622),(1248,3416445),(1249,1116998272918749241),(1250,69823878667341090608521391),(1251,571997214079711165617330774162),(1252,14315123807345938333762),(1253,9187573055923462799573),(1254,16980418748),(1255,262466865186225991416331452422),(1256,121509726724252),(1257,1966110),(1258,869289846577012881),(1259,16107700288),(1260,869297544769192109),(1261,103366643826827),(1262,6899852479376994861102),(1263,1058448728581857446),(1264,1062978718233223343),(1265,1085473625686343855),(1266,1094504467595583658),(1267,3416411),(1268,1139547611231748312),(1269,1085494517078286505),(1270,1085473625686253728),(1271,123616834470152191827386402),(1272,9187577554575019221164),(1273,16108011715),(1274,1044962120432017583),(1275,1040432130981970062),(1276,1884190),(1277,1916958),(1278,12885426223),(1279,12886327360),(1280,15503745190),(1281,19647110820264355939139598),(1282,16712015902),(1283,783706608773414958),(1284,85768349671451),(1285,16309330130),(1286,74962293209726508034556072),(1287,6715317470896962609180),(1288,869295345141883022),(1289,869297544702107818),(1290,16711983288),(1291,842274297670213779),(1292,132505715417264),(1293,5050916748228279694518374927663136),(1294,15704260655),(1295,15704899680),(1296,16912711773),(1297,129206173802669),(1298,1116994424628682904),(1299,11806208971939372072977),(1300,1116998273120780461),(1301,1026942225639629000),(1302,102816753819802),(1303,1855518784631537696),(1304,596758433233301074223644999712),(1305,13872496542762679066649),(1306,1135043453391888414),(1307,133605830836371),(1308,1418669620776599584),(1309,19647258443765338347929626),(1311,3121467),(1312,129207784136843),(1313,1085497266260017296),(1314,129207784038539),(1315,11806461178466844147744),(1316,1589837195895308344),(1317,1139543212648317098),(1318,96216797241383),(1319,134705007132828),(1320,1058448728581857422),(1321,18136064262251954405949466),(1322,1139544862318485724),(1323,864757652734271518),(1324,1116999922856960055),(1325,309519768837001462063827255318),(1326,139104060407989),(1327,103915594293390),(1328,96218677321870),(1329,11585073225236054728730),(1330,1085473625686335657),(1332,828762948629766297),(1333,131947905556497),(1334,282280555386455861530536280082),(1335,1135040155125456974),(1336,1139544860908855483),(1337,1026919682631098536),(1338,8412710712439907877058),(1339,8855301946026721869968),(1340,74962293209726508034818248),(1341,7708108003858232444792497196466208),(1342,1116998273120706712),(1343,1139525068424331343),(1344,76473450479740094625972418),(1345,7084382990303103352984),(1346,75264635363109006095352008),(1347,1693488158186733624),(1348,1058442130840731787),(1349,8486326530506415587462),(1350,106115020226720),(1351,74960522106096258303393944),(1352,9298280542513307254996),(1353,1094477526070509718),(1354,1094477526070542490),(1355,1085497268072095913),(1356,29319845722916825407553568),(1357,810743601982406702),(1358,136905573867689),(1359,136905573990569),(1360,29319808829410534100279318),(1361,1094498968359362743),(1362,828762948898046099),(1363,264946977058585753522872246294),(1364,1085497268072161446),(1365,16926990841650492131688462),(1366,11806479192865420607517),(1367,1085497268139204777),(1368,1121528813870252208),(1369,869298094524833945),(1370,710650428004830577800832614425),(1371,104576031414278396255133725),(1372,76171219020335037466517712),(1373,1139516821147566234),(1374,134702725243050),(1375,29319698112917294823981070),(1376,1032515441575152628765896966170),(1377,10551803340134145040406),(1378,299615645461932312132019552281),(1379,70427603630808318149271692),(1380,12765709902292852490266),(1381,1562802403186245664),(1382,29319845736440270149648410),(1383,35063091961364546388115530),(1384,134156726722611),(1385,1099011914909311159),(1386,1044962120431968425),(1387,1139543208688459806),(1388,9335147006313780453586),(1389,102815746965565),(1390,106394364519677170971017248),(1391,12987052816778052313120),(1392,5132046388157954950503711359869073),(1393,8966180598543021744322),(1394,869297544769020057),(1395,7158129430352400441490),(1396,1589839395724034140),(1397,1044962122311000233),(1398,1121530463808585897),(1399,869298643206905886),(1400,1139547611231781084),(1401,1089975025887764626),(1402,41210997066852412905024768521708699798),(1403,1139547611231748280),(1404,29319845686869884500393998),(1405,1121523865061089449),(1406,1121523315976634537),(1407,8486331036855090659496),(1408,1040455771153162409),(1409,1085473625149415454),(1410,8929066404872709161106),(1411,1121530463808970968),(1412,134702725243019),(1413,1121529911972389045),(1414,12765561280205473407007),(1415,9298276039463033012434),(1416,36574286156395326617550880),(1418,1085497266327126161),(1419,1085497266528428203),(1420,29319845686869884500394006),(1421,1139543212648243401),(1422,1697892797673570336),(1423,869297544366366874),(1424,9335169527061703000269),(1425,846779546028187787),(1426,106114683740217),(1427,10551893412126692425745),(1428,101167352135815),(1429,1418702609883824188),(1430,1058449279075721355),(1431,1121530462130938039),(1432,623997044324487282064988283088),(1433,1121523865060974745),(1434,132506655146185),(1435,842273747780214938),(1436,85768014356507),(1437,114856845130878787506634812),(1438,1121502422503882782),(1439,2271899778577775247328590166507564),(1440,73450877464594764864536748),(1441,76171182131347189529133243),(1442,2271889873848535090615370251567138),(1443,269902967976462551764787347462),(1444,86441553765684209432911889),(1445,1121523865061171383),(1446,12765709898993713274909),(1447,1139543212648267957),(1448,626472622208523650349258932396),(1449,869298094457725081),(1450,1058452027854921882),(1451,1094477526137757862),(1452,1062978719844114637),(1453,100617260753031),(1454,1121502422705299632),(1455,12765628834750780817487),(1456,37782916796576829731733536),(1457,8560329705972183711912),(1458,8929061901822569136274),(1459,710652844971044110869247524896),(1460,8523269561548874842287),(1461,1139544861982498973),(1462,1121521666105114818),(1463,623997044361412295409798979800),(1464,1139540462862180509),(1465,129207784259722),(1466,73449401725068866288173190),(1467,9298280541963685331113),(1468,11806479192865622130720),(1469,11806479192865622065184),(1470,1139547609687875765),(1471,8929070911221921120426),(1472,1139539913106366621),(1473,842273746773524627),(1474,102816619479187),(1475,7969714099905478418568),(1476,1562782060006162458),(1477,1139547609419415733),(1478,1139547609687883957),(1479,10551785325185745502233),(1480,227808473021290068920909422617),(1481,65288783476248604570755208),(1482,16926990841650492131713038),(1483,1139544312226742453),(1484,596757225045801650684908077250),(1485,1121523315305357481),(1486,76473598022154291630325941),(1487,1139544858761240749),(1488,1135041812513890484),(1489,623997044361371742119478616244),(1490,1121523863249158325),(1491,12765561280206010277917),(1492,9187577558973266985127),(1493,15704965174),(1494,846779546028163211),(1495,1116992773347090489),(1496,1058448728716075162),(1497,1094503917571096746),(1498,96768767647759),(1499,37781330205425513064038426),(1500,29319808829428677921341469),(1501,102816485294234),(1502,869287647553724561),(1503,869298094323531929),(1504,1099011912359174291),(1505,869295895300276381),(1506,139102986313901),(1507,1049465169229701254),(1508,9150670557827942441133),(1509,1040428282691272873),(1510,103366643761299),(1511,1085497266528559277),(1512,10551947455322220896270),(1513,702614870398582801),(1514,10470252679),(1515,1121528813869793431),(1516,8929066404873044705419),(1517,114912589840528),(1518,9298023808193931870364),(1519,873796744135131270),(1520,8966135548799832473746),(1521,1582191371073917348503010435743750),(1522,1040432681274695830),(1523,4624869764775942602002249773301894),(1524,8523413684433464967302),(1525,6272586602631016144947),(1526,1103488024195801264),(1527,1139544860371943580),(1528,15369437304),(1529,11437499272096421175334),(1530,1040455770549117063),(1531,15532721526545035624504),(1532,1121528813870399654),(1533,8412557569709464420508),(1534,1121528814205796553),(1535,129207784546474),(1536,1134992876326101023),(1537,8412526040113757683728),(1538,102265051004955),(1539,1080966175620202523),(1540,12987070831177165439005),(1541,1085496717980573866),(1542,62871226962395530910769183),(1543,8929021365024385925136),(1544,8412584591307564245127),(1545,564559297937638673671957897362),(1546,837768498281513018),(1547,8412526042313250930856),(1548,7158183480145401471146),(1549,7158183480145401471149),(1550,1139516820879220912),(1551,98967590600734),(1552,864790096045736000),(1553,72844938756707061037490322),(1554,9298244509318241452204),(1555,1116998273120755879),(1556,1094503917571063974),(1557,1094503917638443174),(1558,102816753819818),(1559,9335151511563211866284),(1560,101716571013289),(1561,76473487157030168680571050),(1562,1139539913509134509),(1563,1139539913509036205),(1564,842269349196808334),(1565,1134992874514653275),(1566,9150287705671201398812),(1567,1116976276981891161),(1568,1139543212648366256),(1569,1134986279256858705),(1570,138548934877277),(1571,1139547611231781052),(1572,792729753027223687),(1573,1058470169796796554),(1574,1058470170803527855),(1575,1058448729185837225),(1576,1121502421899878560),(1577,134156727500947),(1578,788210208870621214),(1579,96768768532615),(1580,139104060121269),(1581,7158165463547868733606),(1582,1085466478122491934),(1583,76473265980763713637466300),(1584,76472970747285193159450795),(1585,1085496717980590253),(1586,702640713217220636),(1587,130303873360038),(1588,12987016787981905813536),(1589,9335137971074227364009),(1590,1085466478122246174),(1591,134705611301043),(1592,65289410570967669760229521),(1593,1139516821147680944),(1594,1121528814205984944),(1595,8744810635517526139046),(1596,869298094457921712),(1597,385054),(1598,8597223194668955984042),(1599,129205301256267),(1600,1139547610761617589),(1601,564558995521729838427049132200),(1602,68613661539609205741576364),(1603,75264635363083714307678358),(1604,119309361143974),(1605,14027415690),(1606,129207986045132),(1607,15772459234),(1608,1925349),(1609,7121276478999942758446),(1610,16175112368),(1611,614091105974070521880817033383),(1612,101167351849095),(1613,7158129430351393734795),(1614,9150666051479267508390),(1615,7158160953349493571718),(1616,8707921672960638042284),(1617,1121530463808970936),(1618,828762948898177171),(1619,9187523484988258820246),(1620,7121271967153038532638),(1621,114852565094406981989916701),(1622,9298240006267967209642),(1623,8412584591307564245134),(1624,1116991675178483832),(1625,72846451592393534550802496),(1626,85772310077578),(1627,1058442681200779430),(1628,68915893012529460567990440),(1629,846779546229465235),(1630,70729281732942006387622062),(1631,101167352135833),(1632,8892389116999019921579),(1633,76473708765689468830515373),(1634,9335115457474271305909),(1635,76171477310752275358351477),(1636,124806650757288),(1637,8412557571359201657000),(1638,564559297457987292910505246854),(1639,869297544769167533),(1640,914334090999971996),(1641,8670843516337842946223),(1642,1135039063264878779),(1643,11437499272096421175318),(1644,8670811983992216232071),(1645,68915893003520062491336849),(1646,101167352037511),(1647,1094478076094898346),(1648,101167352135827),(1649,1094477526137757831),(1650,9335169527061367193780),(1651,1585317652275134494),(1652,69521204522086717856096394),(1653,1053969871388590215),(1654,102816686727315),(1655,6899911046516069187731),(1656,8670987630975357599883),(1657,626472622208523650349258932401),(1658,1058470169125691562),(1659,9298240006267967250602),(1660,1040432681274720431),(1661,69823878640316744065187990),(1662,1040437628540108969),(1663,8375664084311025746090),(1664,1121521114201645228),(1665,1139513522210095258),(1666,616567892008974100318041473176),(1667,810742502202212376),(1668,1053941280395296874),(1669,824254950418882710),(1670,846779546028318867),(1671,1139547609419391129),(1672,76171477315255875388407976),(1673,98967590600782),(1674,1292596872448065586),(1675,1053937980115337350),(1676,15705358383),(1677,15705358510),(1678,85765866643483),(1679,10552240204141474078734),(1680,75264524642109965081100456),(1681,7181434955),(1682,1139516821147631786),(1683,876634),(1684,1139544861982597307),(1685,8892141388229699272872),(1686,96768768655403),(1687,96768767647783),(1688,6862891406993494630427),(1689,79167052046361),(1690,1103507265045233832),(1691,1035926881885814886),(1692,1139516820946329760),(1693,10551803352778528759833),(1694,8966176069101918019757),(1695,851276548451680422),(1696,873792346222944394),(1697,1966176),(1698,1121528814205477009),(1699,786479),(1700,8707921674059747000488),(1701,16711983320),(1702,15704113199),(1703,1916975),(1704,837769598330101899),(1705,869298093920878737),(1706,56826413437437686773571754),(1707,138555110088899),(1709,1099011913835569335),(1710,869298093786661009),(1711,27808651491857247890653210),(1712,1067480117562171565),(1713,86441553675605619815735313),(1714,15975317252734481530905),(1715,6863017558368784269427),(1716,846779546430816403),(1717,5132056293794110810345937164583078),(1718,1058442681200525451),(1719,1058470169058599051),(1720,106390084321065885076029457),(1721,152464613262206036424844822986513319297041),(1722,106115020071065),(1723,1121529912375124149),(1724,117570471175457090184601610),(1725,1085497266192908432),(1726,20771215915279992755492794126762762269),(1727,1085473625216540847),(1728,9335137998015349260457),(1729,626470506071623299811903905949),(1730,1094503917571088550),(1731,1049465169229701263),(1732,12765583798204147130397),(1733,626472924476817976968210743453),(1734,11843327642267988451354),(1735,13023919262985399754778),(1737,72846193342493847952310448),(1738,13651694059682269716535),(1739,15975290227836303171598),(1740,12987052816778924785737),(1741,1121502422705283232),(1742,14020088509750865256508),(1743,9335174031210683621558),(1744,950361788171845811),(1745,16616688722534411402086030355577626634),(1746,8458542304514273450104985848602655),(1747,1062978718233125037),(1748,129206173704365),(1749,614091105974070521880817033386),(1750,8633913992795529773222),(1751,931043344219167655751412285492),(1752,103916131229862),(1753,1085497264984948905),(1754,86441553765684210439553055),(1755,73146875104243433854066857),(1756,11621858626440848990222),(1757,1058443230822129803),(1758,1135043453593067613),(1759,564559297605610791693488291986),(1760,828762948562706567),(1761,68915671624575129729958038),(1762,130304678666394),(1763,1990686),(1764,702630267856855070),(1765,1121528813870096557),(1766,1966187),(1767,131951059804241),(1768,1884207),(1769,1121523314097201318),(1770,16980484143),(1771,995398333932773533),(1772,12987070831177165438993),(1773,136904835449001),(1774,8412526040113757782171),(1775,76472970648195005167239307),(1776,8892357563211104788625),(1777,9335119933581074186256),(1778,1139541010738053167),(1779,139104126099486),(1780,1966127),(1781,9150404794861318774800),(1782,7158165463545855164550),(1783,240180014879807538118283968526),(1784,16980418716),(1786,1917102),(1787,1134986277444886544),(1788,1425487),(1789,9298239962829606625341),(1790,85772310036623),(1791,515036254834863527255426039944),(1792,1080949679992332315),(1793,8486475166888049688710),(1796,15704121411),(1797,623996742166823858299408408726),(1798,76473708522465401802178607),(1799,14056828829327035703310),(1800,41875712367851444415774387240966676512),(1801,76473708517959600601415727),(1804,37782289463144991374442527),(1805,9334989346784066486350),(1806,9335137998011658223760),(1807,12482723887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968179,get4 s1968179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ec6ea8c5f1c35 0x119c12180fb0256 0xd4412f82450ec2 0x2041cc839d144e) (w 0x166c0bb883d060e 0x221c4548de90b42 0x22bc44488ad0fe6 0x169c45c85a51162)) (q (w 0x285c08087f48103 0x2cb4029839d05fe 0x166c7068e111176 0x22c44548d4f0b42) (w 0xcc2d388b90b4a 0x2f443d54101820a 0x22ec709837f010a 0xe6c3618053122e))) (q (q (w 0x166c0bb810106a2 0x22c44548d4f0b42 0xcc2d388b90b4a 0x414f85d28203) (w 0x17a41cb812b07e6 0x1a3438789430d4a 0x32fa000c26104c6 0x18dc17f873f0cc6)) (q (w 0x1a540cd80010732 0xc2c45b89430bd2 0x22ec70584dd00a6 0x99412287611c26) (w 0x20416f81050202 0x22b445882b91172 0x353c45488870fe6 0x169c2cd85a50b42)))) (q (q (q (w 0x619b81770066 0x14e196855112f9 0x107c257800707cd 0x4061be8d3c8103) (w 0xba095c2b10635 0x216445c84c51042 0xbe0bb80330b4e 0x66e2c1838d188d)) (q (w 0x69618882a7197d 0x2b82017c001005d 0x90e4588de91baa 0xd6411e88bb0b4a) (w 0x2224457849b0262 0x10bc308817710b2 0x1942131c5a706a2 0x9960988def048a))) (q (q (w 0x10bc13185a710b2 0x387c01942638066 0x16941218292853f 0x22ec457888902ee) (w 0xd443088177047a 0xd64019842f0262 0xbc131829f0b4e 0xa7a017c0330002)) (q (w 0xcc217802f04ca 0x4cc4d140018002 0x107c2b5402f826a 0x8f62c682070b06) (w 0x90e0f981e50a59 0x351a131cae30c91 0x1d3a000c0330002 0x22c2132c181030e))))) (q (q (q (q (w 0x16946ea888904c6 0xb3c32242638b4e 0x34f4095429399ca 0xa7e2288d988257) (w 0x2c52000c0010c45 0x126408b42b98afa 0x5c36b430b8926 0xddc689431b8026)) (q (w 0x283c3dd43638f56 0x20f418388b8872f 0xe341c58c1487e7 0x2c00a86dc88a3) (w 0x6043d5449b8022 0x241426e88c48b43 0x159c1168ca08c63 0x178406a89708ca3))) (q (q (w 0x36842f046638bbe 0xefc3f1468d8bbe 0x192234ac3c30026 0x1c3e3288565086a) (w 0x20861a485db0c89 0x27fa387c70f0131 0x5ac3d240018002 0x251626f8ab69287)) (q (w 0x29ca4b3c1350fd9 0x283e0f789718456 0x57250bc16b0f45 0x299e0b58a3d8246) (w 0x2ade3e68d630ec1 0x1f643da808d14cd 0x347a533c8651166 0x1f3c3d6808d02d6)))) (q (q (q (w 0x1a2c589c8a910b6 0x219c29b886a962b 0xe0c664453790c6 0xebc1468d59870e) (w 0x27b46644d918756 0x364419383211ab2 0x137c4c88bd09b23 0x7bc0f1852c9b33)) (q (w 0x1d3a6d0c327075e 0x30ba3a7c16b02ea 0x17826f7c1b30706 0x2c4a6f9c2cb05b2) (w 0x30043f04e0597a2 0x21b44ae87e09803 0x34463af8d109c0f 0x12ba5dfc36f177d))) (q (q (w 0x546df4e0b8962 0x3bc65f4dbf8372 0x63c3cf40ef820a 0x1d3c5e987508f3f) (w 0x216404687c497a7 0x384628e86509c1b 0x36462bd8d910e1d 0x540088b630dad)) (q (w 0x14742dd85a50016 0xcc6ba8cc90ca2 0x22c2328c28d0466 0xa6c2d288b700d2) (w 0x22ec3e687ab1afa 0x221c3f988ad107a 0x2f4c2d3803310b2 0xebc14683ab0ca2)))))) (q (q (q (q (q (w 0x37d46c880330f3e 0x1a60198d470002 0x2b0a328cd991151 0x1a46f44b6382d6) (w 0x35ec51140698066 0x1af42e34d7b8afe 0x384e70287a28d7b 0x356445b8d950c89)) (q (w 0x1c3c54b85030a12 0x35ca6cac8590af6 0x13ec242842d0446 0x18dc31c833d09fa) (w 0x365445d835f09ce 0x1adc39189c10df2 0x22c40ae8683122e 0x1f343d58c050ec2))) (q (q (w 0x216444388ad107a 0x169c2cd85a51bd2 0x62c0b18df50ab6 0xcc034818f010a) (w 0x1a60198d470002 0x387438585d518c1 0x63c1d285191992 0xc9c2bd8d910e1e)) (q (w 0x3282216c6950642 0xa6c6be44858a3a 0x27943d588b702d6 0x1fcc443822d070a) (w 0x2143284695915a 0x58c0c5818f0f56 0x171c2268695075a 0x22ec45882870afe)))) (q (q (q (w 0x216441e87cd1a26 0xc9c01985a70b4a 0x37d4034842d0642 0x1a60198d470002) (w 0x1a4216cde90065 0x19462cc86dc80d3 0x293a34ac59911ad 0x2fea387c645086a)) (q (w 0x15dc1d68c9506e6 0x63c1488bbd177e 0x293e0c583ac8e47 0x81c70e4c0586e6) (w 0x31863918c730e36 0x18e26b9ca971ba1 0x22ec3d588a91c1e 0x28846b985710b4e))) (q (q (w 0xd440b18723010a 0xea41b78bfb0806 0x32543a583af180a 0x2ecc5064c6198c2) (w 0x81c2bf8b7f19a2 0xc8464a8bfb06e2 0x3014630832b064e 0x153c674834a980b)) (q (w 0xdbc1678b090a86 0x2fec344897d098a 0xa341438a1515ca 0x57463d4c61980a) (w 0x13ea6b9c68b19d3 0x46c2588d730e0a 0x4dc1e78cbb0082 0xd2c0908bd509de))))) (q (q (q (q (w 0x181416d82cf02c6 0x352426b88231612 0x192432283ab139a 0xa1c04283750af6) (w 0x2b943918c05051a 0x46fa803300d2 0x33246478bfa85b7 0x11da411c36f0c0b)) (q (w 0x272400185e90dd2 0x13ec24086a31232 0x270437c8ac909a2 0x117c341891713ce) (w 0x36645e8812508ba 0x22ec3d587611152 0x169c44388ad1172 0x28846a3808518f6))) (q (q (w 0xb6c41183ab02c6 0x16ac2ad8ae518c2 0x1c8c602828d050e 0x40198df500d2) (w 0x2dcc6478a728007 0x181459682db9992 0xa1c0018321073e 0xcc6fa8c05051a)) (q (w 0x1812001c0690002 0x37a2034c36f06e2 0x2ef2001c0330006 0x35ec6df445f831e) (w 0x38443af4477992a 0xb2c23b82331992 0x59e0b387ae88ef 0xc5c3cf8477197d)))) (q (q (q (w 0x37a40008df50006 0x34d432244778066 0x1f12240c57b1be2 0x13f46328e050e86) (w 0x197c3758b131c0e 0x21434f86a10d6e 0x22ec6be87aa8d3f 0x216444388ad0f9a)) (q (w 0x1a7c12485a7032e 0x1cf468f4249810a 0x282446e87af06be 0x2884124885d0fa2) (w 0xa1c2404249810a 0x36a438786488903 0x9242408295046a 0x32fc17d82990376))) (q (q (w 0x2acc6fa8033020a 0x97c1d5818f02c6 0xc18b84770752 0x33446d442498002) (w 0x32fc1518605040e 0x92457280690752 0x400183171bea 0xe446208de880d3)) (q (w 0x78c0f483af0316 0xc5c6fa810505f6 0xcc03481ad035e 0xea2124c0010006) (w 0x1a418b824914d2 0x3ba124c0010006 0xefc4998bdb07a2 0x32b42b78bff0b92))))))) (q (q (q (q (q (q (w 0x143463983a90682 0xac40f181e903ce 0x41465f82fb0de2 0x2b9422f81b1035a) (w 0xc0348249062e 0x30ba000c0011bea 0x3572001c1b30bf6 0xd7c4ac406986e2)) (q (w 0x1edc43380ef9afa 0x242c40388e7113a 0x1fdc44580ee83cf 0x216c3d688cd117e) (w 0x1e4c0c2887e81df 0x5dc0b887808493 0x5dc0c28776852b 0x1dfc6da8776830b))) (q (q (w 0x32c223bc7870f12 0xeac142828b061e 0x1fe2240c18d075a 0x1a7e00a80110016) (w 0x5c43a682851a0d 0x2a843dd46a182ea 0x32d417b46a39196 0x64466d834b13b6)) (q (w 0x1dd2374c3a90756 0x1e6a378c17102d6 0x1bc6378877702f6 0xeac1d482910321) (w 0x126e474849a8e1f 0x1c8e3c384b91171 0x344c1c382631985 0x22c454b84e31a9e)))) (q (q (q (w 0x37a46ea85a50b4e 0xc3c1c1870e8e7b 0x3222411cde90e7a 0x4411491983d2) (w 0x6346ae48238476 0x1a7e460869e92b3 0x1d32534c4b910d5 0x1c8c22b87710972)) (q (w 0x358a584c4fb09fa 0x216458488a9127a 0x2b8466284d70ec2 0x22bc4448b4f09c6) (w 0x37a46ea873d1162 0x42d285a71a9e 0x1cf641183890476 0xeb418783150d41))) (q (q (w 0x439e81630756 0x31ec41183890476 0x2e2a39ec23b13fe 0x29cc69248238626) (w 0x300a4ffc9cd1996 0x8c427b4b138ece 0x25643a844f79766 0x25644094bb3983e)) (q (w 0x13ec22b8df709ba 0x137445d4bbd89fe 0x245c37c84fb17b7 0x21646898959156e) (w 0x12e44874c058b4e 0x12e46834c618f32 0xc6418789590902 0x31962d387228903))))) (q (q (q (q (w 0xc3c11d8001180a 0x38347094c058632 0x358c0374c898f8a 0x1eac3e688bb0fe6) (w 0x2ce456685a70772 0x1c1434584771912 0x288411d800109f6 0x29a6534877e80df)) (q (w 0x319611d800118c9 0xc64602806f80de 0x1a7c4ac8762980b 0x3016602842e991f) (w 0x13ec58acb150e09 0x8ec0008c3f1442 0x60c5d9879a996b 0xeb4350877702f6))) (q (q (w 0x41878c0502c6 0x2adc42c4bb38476 0x3016382868b0b4e 0x13fc27d84dd1885) (w 0x2c226aecc051887 0x35746308c0509ba 0x36fa6aec23b0002 0x285414380f3059e)) (q (w 0x37a4079cb2f1696 0x30146b1cc430962 0x115c3b14c059aba 0x3cc4634d7b9152) (w 0x35ec27f859b0962 0x634602842e9b23 0x2ecc1d483ab02c6 0x1f6c6e48c68980b)))) (q (q (q (w 0x3ba6cac7e10f9a 0x1c3c6f440ef9442 0x8ec0008bb3180a 0x30166e784fe9767) (w 0xc541d4828d1bd1 0x30fa5d9cbb31c0b 0x35ec27f84b101e6 0x30146c88c3e81e7)) (q (w 0x3ce11d800101e6 0xeac0c68a2109f5 0x30fc6a586e89b23 0x3cc0c68d910962) (w 0xeac5d9823b0002 0x137463040f38752 0x310c6b18d919612 0x23a26b1c23b0002))) (q (q (w 0x30ec37488af18d2 0x3cc6b1818d0522 0xeac5d9823b0002 0x35ec27f40f38752) (w 0x358e148849a8dd3 0x358a647c09d191d 0x323c5104d63850a 0x461f84fb0dd2)) (q (w 0x3cc18c830f0476 0x323e6c88c428dd3 0x30ec26e8bbd1175 0x10c6ff4bbd89f6) (w 0x8c411c8bd5179a 0x32542e38bfb1b8a 0x24846b1844d0d9e 0x1c8c61d8c6909fa)))))) (q (q (q (q (q (w 0x1ba46478bbd0902 0xc3c5d9823b0002 0x37a2021c0f30632 0x35ca079c3a90522) (w 0x344a11ccb370242 0x37a414384818b4e 0x3cc04281910472 0xea41d5823b0002)) (q (w 0x8e65aa8d4e81e7 0x120411c812119d1 0x1c14079830f0d16 0x1ba60428bb30086) (w 0x3cc18789590901 0x1ba45d980430e0a 0x57404688a88dd3 0x1a7c11c81210f9e))) (q (q (w 0x1c14079830f0d16 0x1eaa11ccbb30086 0x15aa4accbd10b4e 0x353c6f482070afe) (w 0x1eac09284d3081e 0x31ec61d8959011a 0x1a2c37482390902 0x3cc18786f9132e)) (q (w 0x38145d980430e0a 0x60c14287508087 0xc543508777183e 0x58c1d583ad061e) (w 0x10e11d80010086 0xb6417b84a5165d 0x372456e40f38596 0x2c5407787e11b2a)))) (q (q (q (w 0x10c11b8233070a 0x22c061865681df 0x35f45b186db010e 0x1eac5b384b512ba) (w 0x1e1c3f9888710b2 0x31a422d88bb115a 0xfb42e38d9503ce 0x427d84fd089a)) (q (w 0x299a061cc3b0476 0x134c0fd840f1446 0x265c6448b39067a 0x1c1437c868b0cc2) (w 0x8dc0778c3b0186 0x3cc6df83850466 0x30e0218351142a 0x32d461d8c6509f5))) (q (q (w 0x32244918c7a81df 0x3bc3828cb50d16 0xe0416582f701e2 0x1bc65a40ef8086) (w 0x3bc037c481070a 0x23aa061c0430186 0x2b4c27384b91312 0x332428f87b117e2)) (q (w 0xdc46df88131a0e 0x4061836f06e6 0x30e02183510476 0x1b6432d84dd0d3d) (w 0x341c6648cb112d2 0xc6403783711026 0x406182ff061e 0x1be02183510476))))) (q (q (q (q (w 0x2bbc1c281711a0d 0x403786f10702 0x662037c0430476 0x63462840c3851a) (w 0x113406140ef8516 0x2312079c4ff180a 0x2db40fc81fb17fe 0x176c42d888d0672)) (q (w 0xa645a586271746 0x3c417d82f703d2 0x6c40d7835102be 0x3bc0428373062a) (w 0x1f2c3548de88333 0x1c1434586610332 0xc540d881ad01e6 0x3ce03780ef0086))) (q (q (w 0x22a40ccc599118d 0x12c45a5855103cf 0x189a079c06f01e6 0x8e618a8b2f1232) (w 0x1a2c4e08d9d1c0d 0x2d2a22dc7050df6 0x116c62184b11bb6 0x21407982390bce)) (q (w 0x1bc1a8823b01de 0xeba079c04306e6 0x10ba22dc28b031a 0x10c1b980f31aba) (w 0x3ce037831508b6 0xbdc67d82b10c19 0x231c49f80f105f6 0x22a4510888d0d52)))) (q (q (q (w 0xe4420183150362 0x1bc0d681af01e6 0x251448244818086 0x2d9c4f387bd1176) (w 0x1eaa25acc3b0d06 0x57c0ad808d024a 0xd0c6378667096a 0xbec17a80f10682)) (q (w 0x2e6c5a580c303d2 0x13ec27e84b1089a 0xe44201831506a2 0x30ec02181ad035e) (w 0x1bc240823901e6 0x12d60468bd08187 0x18dc32dc7bd1176 0x1c1437d868b1382))) (q (q (w 0x30ec11c85e70186 0xe4420183510902 0x1bc0d681af01e6 0x113459d40c38086) (w 0x1be427d84fd18c2 0x8e634189171382 0x3c43518aa101e9 0x2abc0f482fb16ae)) (q (w 0xc5431b86390ae2 0x288427d86fb1382 0xe44201842f0cb6 0xa3411c81ad035e) (w 0x30c0798a2100de 0x8ec000804306a2 0x1c8c25a8c3c81eb 0xa3411c80f5187e)))))))) (q (q (q (q (q (q (q (w 0x100c1a8823b0002 0x1bc0d681af0722 0x3cc51080c30086 0x1c8c22a89208087) (w 0x37a2061c4fb09fa 0x60c3bb40438086 0x5c43a640f382ea 0x116c079c0f30ea2)) (q (w 0x1bc18a80430de2 0x2632021c23b0002 0x10c4fe406f862a 0x2fc43af40438e7a) (w 0x60e0c683dc81eb 0x10a11cc3711a79 0x30fc6ec4403872a 0x2c246478df7119a))) (q (q (w 0x116e70388cc885f 0x120643681311199 0x275225ac43b09d9 0x4240d1465b831a) (w 0xe0463c4667820e 0x1a8e1c287448d43 0x1aa642c8ab71151 0x2a2a374c2a31979)) (q (w 0x333239ec75f0016 0x1d1600881b90016 0x1a5a3a6cb9f185d 0x1b7a250c5f30942) (w 0x17cc5d446df870e 0xbec0f18cca9233 0xdd44e68c7305ee 0x1cf618a873c927f)))) (q (q (q (w 0xa344acc5471849 0x35d4601498d835a 0x1d3e0ba874f0ece 0x1d7a07ec0fd1549) (w 0x2bfc1538cc9090a 0x2b0c49187ac890b 0x27560848bde8ecf 0x7bc29649fd85ea)) (q (w 0x1be42174a67838a 0x27b61c289ec9517 0x263a054c0230151 0xdfc228498f826a) (w 0x2a961898ca688a3 0x9255bc0cf1975 0x263c11e4025835e 0x263e64a8a0c847b))) (q (q (w 0x2cfa506c1b31985 0x14543474aff8a2a 0x1a3e28f8d6a8a2b 0x35f2131c2631a9d) (w 0x6d42c54b1582d6 0x183650a860c8b17 0x125259dc1b51b05 0x14242ef4495992a)) (q (w 0x2d2e64a8d92967f 0x2a822c5c2890b15 0x5ac6cc4aa182d6 0x2cee1c68b3a96ab) (w 0x29ca236c3d108d9 0xc3c69c4b638462 0x273439e893e9737 0x198419d473d86ea))))) (q (q (q (q (w 0x2e8e1e085de973f 0x2ea61b8836f1961 0x27fa5d9c2371959 0xdd466f83ad0456) (w 0x4a446149ff9736 0x6f44ef4bbd8f66 0x30160e58c9c9807 0x244447b85a31169)) (q (w 0x83466a8c1891ef 0x72c5008b689223 0x155e2ab898e9877 0x263e46985a31155) (w 0x10261ec5a31175 0x59c3e84405880a 0x34aa0b3cbd30eca 0x1bc0198281151a))) (q (q (w 0x26ee1c289ba98a3 0x3196432859d10c5 0x31be461859d1189 0x158a63cc1650f5d) (w 0x230a2b1c5e90a0a 0xd6c0fe4c7b89ba 0x2b445d3435b867e 0x2e9e35a89970676)) (q (w 0xea2644c1af1b6d 0x34da653c38504e6 0x166445d4cb58b2e 0x166c46b4cbb9216) (w 0xc5413c8b688b37 0x2f0e1878bc2997b 0x22c2655c4e11955 0x23d2458c59d0b3e)))) (q (q (q (w 0x22c645888b30b46 0x178247acc3d11f9 0x1914664851d0ebe 0x165c4694c3d8dbe) (w 0x305a666c8d71987 0x9e41d74ce9862a 0x2ce468e87ce9a57 0x33cc18a89fe9a73)) (q (w 0x2e6c1ba83ad0756 0xbd4125834899e7 0x35760ff8a729a7b 0x21926b1cccb1a79) (w 0x6f40304d6b92da 0x35ee1598ce09ae7 0x1de26b6c0911ad9 0x1f1a6bec7ed061a))) (q (q (w 0x1b5a0c2c295030a 0x37b26c1c6dd0b2e 0x36466ab81a312d2 0x20c626e88311b39) (w 0x37740de825316ad 0xd3c1bc837d00be 0x94e158820b19be 0x5ac3d2813312cd)) (q (w 0xabc0cf49678f8e 0x4526c9c34d0696 0x1f1a6cac0e10312 0xf400849439286) (w 0x36de23c85e29b33 0xd3a6e2c1890299 0x16ca6e4c20d055e 0x1c1437e86cd1252)))))) (q (q (q (q (q (w 0x16d42d8892a8b67 0x1e6a2d8c5b309fe 0x250c2d9c18102ee 0x21cc0bb87cc9257) (w 0x21ec0bb87d69287 0x46439081149bb3 0x376e0bb86d48e43 0x259e49589670266)) (q (w 0x2c26edcddb0fd9 0x24449b40b1807e 0x1b5c2ce87069bbb 0x202e40583da9bef) (w 0x1226b9c27d1ae5 0x6f412a4dff86b2 0x2f22703c27d1c0b 0x2eb46c94bc98afe))) (q (q (w 0x218c2d18858975b 0x24ee167893a9b27 0x2a2a707c25f16f5 0x168c4594a8b922e) (w 0x5dc6104e118b3a 0x24ac09a89669c27 0x385640784ec92cf 0x9943d2817f0eb5)) (q (w 0x1f540bb887882ff 0x22e42d188fa84cb 0x1adc1ac8da49c2f 0xe644a5833a9c37) (w 0x35724a5c6cb0d76 0x357612d825d03d6 0x426dbc5f91b6d 0x28da4dcccaf1372)))) (q (q (q (w 0x14742e042b38566 0xffc1f34e1d8a36 0x387e330833c87ff 0xda61b485e90091) (w 0x17826c2c1bb1b09 0x2a0e3148a9f1506 0xf0c1e0801717c1 0x388e2bd80989c43)) (q (w 0x389666b86ad14c5 0x389e43e859f10e5 0x2192714c3591abd 0x1c1a715c8590b3e) (w 0x166447f4e2d8b3e 0x28e419e48ff9b9a 0x38be63b85c69473 0x242a718c5990f6d))) (q (q (w 0x167c45d4e338b32 0x16644334e35920a 0x1fe271cc8591c6f 0x1b5438387f5154e) (w 0x22ca553c0f10212 0x1ed271dc8ff1b9a 0x38fe3d58e3d8b3e 0x3906457859f11c9)) (q (w 0x1dca721c13109a1 0x167c42c4e458106 0x392623684b49c8f 0x1f42725c59f1189) (w 0x23543c58d231722 0x2d243b54b919082 0x1c14345859f0fb2 0x2d267258b911612))))) (q (q (q (q (w 0x3cc3c58d330fa1 0x250e4a188aa81e7 0x348e46a817710f9 0x348a699c17710e9) (w 0x61c3b04e4d8b3e 0x1f3a727c8ab10e6 0x348c3ec4d339a66 0x366e1c08d9a9ca3)) (q (w 0x2352729c6cd16f5 0x16644574e558b3e 0x3966041896e9caf 0x21c2376c6ed0739) (w 0x1bbc5864e5b82de 0x3dc48d4e5d92ba 0x323628c8c8c9cbf 0x13b2730c9af1581))) (q (q (w 0x2312731c3cf07a2 0x270453d48c59a4e 0x13f438286fb0d9a 0x21d43b1835908ae) (w 0x2de253dc8a9117a 0x399670d8d278d8a 0x2c9a733c8ab07e6 0x23543b58e1b0d06)) (q (w 0x38ba734c1310b3e 0x386c0e586c51c1e 0x2cc473488ab1cce 0x29ec6e388b11c4e) (w 0x258470e8d4f0066 0x383e19b84d71c92 0x13b2735c1cb1c5d 0x171c2f1843b091e)))) (q (q (q (w 0xa0c14c85e70ae2 0xcc19d86370c72 0x265c0fd86610e7e 0x10542378d5f0dea) (w 0x7ee26b8d230262 0x150c4e5858b1849 0x386c1838d269abf 0x167c46a88491206)) (q (w 0x7e451c4d279cce 0x2da40e582ff04aa 0x353c01988b11a4e 0x250a51cc13106b2) (w 0xd646e38a3903f6 0x353c01982831c4e 0xcc1418d5f118a 0x7ee7078d4f1162))) (q (q (w 0x2b8c28484411c29 0x97c35e86fa9a4f 0x1d4422b898b09fa 0x1af61ac87d10f9a) (w 0x125c33089af0bc5 0x18e42768749091e 0x262e26b85710882 0x1b0c36286b51cc1)) (q (w 0x262c2e3825f16f6 0x135c72486bd0262 0x264459346bd86b2 0xa2434f49af88ae) (w 0x10ec3d44d5f851e 0x262c37d8adc8f53 0x4c426b83591c36 0x21cc2d1887a9317))))))) (q (q (q (q (q (q (w 0x1af4141898a95bb 0x168c46146bd82ee 0x2b7435e898b9152 0x27e46e8898f0066) (w 0x390a0fdc1fb1a4e 0x22aa35ec1311712 0x2dec73486c51c36 0xcc51c825f0506)) (q (w 0x39344a14a399a9e 0x28e66e38e271472 0x12d659889cb0969 0x2e261408d4d0065) (w 0x353621d844114f1 0x5244078c8513c5 0x2f243d48c5109da 0x13c420180330502))) (q (q (w 0x383e1488a8c990b 0x62c7248e6b1449 0x33244f68ca70cb6 0x125c40785e31afe) (w 0x1ea425a84ed091e 0xcc4c68281192a 0x38562788d4f1162 0x386e00480cf1c05)) (q (w 0x386c15b8b2f1909 0x123c24b85e31afe 0xcc14087a909da 0x38546938dd1131e) (w 0x7ee19b81fb1cc6 0x38d469385a311f9 0x7ee0fd8c859176 0x38ea70ace4313f5)))) (q (q (q (w 0x349c47b4e4d83f6 0x399e23e82b69cc3 0x7ee0fd8e611c99 0x2a123a9c0cf0ea5) (w 0x387c3a44a859a96 0x369635b8da49c3f 0x110c5634e4d8d06 0x148c2ef44438876)) (q (w 0xc8c7334ac78c4a 0x2cbc31485df0bc2 0x117c6ba88129cc3 0x39a653c88f69ccf) (w 0x39ae220843b07ae 0x1f62736c5991211 0x395445547d996be 0x258451c8a7a96bf))) (q (q (w 0x135c71d8b4b0506 0x132c0008a0b1226 0x7ec249849f1cc6 0x29ee1938d2a9473) (w 0x62c6ba89bb1992 0x28e46938e689a57 0x132c58780011a56 0x127c505891309e2)) (q (w 0x124c27684411cc6 0x18742ef4a3983f6 0x282c59885c10a16 0x124c27684411c76) (w 0x28e424f8a0b1226 0x4c43e34e5583f6 0x19845bd833f10ea 0x61427d87050d9a))))) (q (q (q (q (w 0x18742f18299131e 0x135c5a585c104be 0x7e450589130962 0x28e426288f70ad6) (w 0x282c5158e551a4e 0x13b42208e63093e 0x1f4230ec1fb0926 0xca51cc8bd1b6a)) (q (w 0x2d2c1408db59ba2 0x3954693861d11ee 0x7ec24f8a0b1226 0x5dc5658b0c83f7) (w 0x7ee0fd8c848c3b 0x22ac4548d890f55 0x1ebc0b487d09597 0x1f62642c92b10ee))) (q (q (w 0x121c53647d99c86 0x1d9c27e84fb017a 0x19f432f86eb0282 0x157c209833d0d76) (w 0x121e59c8e1509a6 0x347c19e825f1769 0x1b3434586610736 0x22cc1ab84870dea)) (q (w 0xcc59c88ad0f56 0x2da442444879a9e 0x1b0c1cc82ff060e 0x1ea41ed8497174e) (w 0x1dac1ab828308ce 0x167c4d787b51206 0x371c0198b5f090e 0x173426b8e271a9e)))) (q (q (q (w 0x121e0fd8df11672 0x35844b98d3f0c89 0x301466482fd0bb6 0x6940828d0b0396) (w 0x121c71d41a58002 0x26cc0ad44879162 0x19a404f808e8cfb 0x141ce895d09fa)) (q (w 0x114366868b0df2 0x390c3fa86f5132e 0x3ec257847108fa 0x73433e80f101f2) (w 0xfcc41e8d4f0066 0x1f3409887f3110e 0x1629889f50376 0xf8400285451c75))) (q (q (w 0x22844588df51156 0x7ec26b88af10e6 0xa0c2334005890e 0x23943b588a1011f) (w 0x167c0198131135e 0x7ec71d8d4f1b8e 0x135c5af8005090e 0x129c29540059162)) (q (w 0x27e28c851b1416 0x614000808f1c75 0x1752233c96116be 0x3845c346698506) (w 0x228423388b09367 0x32140fd8b5f04ca 0x1752002c8c5000a 0x1a9c27744678af6)))))) (q (q (q (q (q (w 0x2e1e57185090882 0x1a525dac1fb131e 0x22844c788ab0586 0x140fd88d1176a) (w 0xf3e1e789d0976b 0x1f6a4e8ce6b09dd 0x1c1269fc7cd08aa 0x13f41a88299173e)) (q (w 0x13bc2268c5f1b6e 0x135c2bd8d4d14f2 0x2e1c59c88f7079e 0x2e1c6f8898b03f6) (w 0x390c0f34b9f83f6 0x46c06186f9132e 0x11c4254875f059a 0x17840f48c270816))) (q (q (w 0x18ec4cc8931167e 0x28416183e10b06 0xf6c26b8ae30a12 0x2e7c2758c8d09d2) (w 0x2860fd8005176a 0x9f466485fb16d5 0x2646e880331792 0x102e47b857b08ce)) (q (w 0xf6a4ccc5fb1991 0x13ac64684e90816 0x7ec0028bb5173e 0x2446ed40a18142) (w 0x19a62bd86688817 0x18ec3318b930d19 0x23dc5718509034a 0x614000803f0cd2)))) (q (q (q (w 0x13a464683db176a 0x58c4b08c8509d6 0x7ec19b80050142 0xd5c5d38a2e800b) (w 0x22f443b87af1672 0x1d4c4c040a1990a 0x95400047538952 0xe3c197823312e6)) (q (w 0x12bc2478bef05a2 0x2dae33185250a46 0x21d2563cac7095d 0x265c1cc8acb0fb2) (w 0x13f438286f90d9a 0xe3c11984431b9e 0x123c2778bef06a2 0xc7c0c98ac708e2))) (q (q (w 0x150c0508b6b006a 0x17cc54f862509ae 0xcdc34b875305fe 0x8cc3d440a1990a) (w 0x13bc5f782c90ebe 0x142c54286a70bc2 0x352c34b83cf0142 0x1c72050c5f3153e)) (q (w 0xe344b9874d04aa 0x198c17582c90ebe 0x153c2a4850b0bc2 0x352c19b80a11142) (w 0x17cc3128697153e 0x202050c1fb000a 0x3524511843503b2 0x2a142bd8c4718b2))))) (q (q (q (q (w 0x352c34b83cf170e 0x23da040c5f3153e 0x204450854f0a92 0x352c31287530142) (w 0xcdc00285f30d2e 0x267419f400583f6 0x6c428f8c3c8143 0x31dc2e141d9836e)) (q (w 0x33c25785230a52 0x203c6db8d7f056e 0x37d414087a909de 0x386c2f240cf866e) (w 0xcdc067850b17c2 0x45a440cf879e 0xa445c4828102ce 0x33c24784ef0f52))) (q (q (w 0x33e0fd800509ae 0x36dc1c18e1b056d 0x29e42778c5f091e 0x33c5c3857b1a9a) (w 0x7ec6f88005066e 0x2e1c47b40cf879e 0x7ec067831f9c76 0x11c44cb8e14819f)) (q (w 0x2e4458485e30df2 0x6340c585fb1afe 0xeb46358c1702c6 0xa044f18c951676) (w 0x14067838909ae 0x23146fa833703f6 0x58c6a980f28887 0x110c71d40c38186)))) (q (q (q (w 0xa3414389988887 0x15ec23380990c8a 0x14242388ad88e3b 0x371c47b8e4315c6) (w 0x350c06186f9132e 0x198a3ecc1fb09ae 0x34ac55980990c76 0x228438e83370fb2)) (q (w 0x7ec2758389191a 0x3234450871d085a 0x79c0fd84eb0712 0x110c64688a10e3a) (w 0x7ec06784eb0712 0x317c71740cf800a 0x72c6ac875f18ce 0x203c6db850b197a))) (q (q (w 0xa0460e87a909de 0x29e2221c3cf1be2 0x100c50e466398be 0x7ec19b84430066) (w 0x1f7c28087d08887 0x197c375876708ee 0x2ce419d4477866e 0x140420188bc8a03)) (q (w 0x3c401984770d76 0x7a40b182fb18b6 0x3104037845f062a 0xa441a88d590532) (w 0x11342368c5f1b6e 0x15ec53c84ef0132 0x135c2218b871a9a 0xc7c1e781fb1be2))))))))) (q (q (q (q (q (q (q (q (w 0xc7e067800503f6 0x307464a8b3b182d 0x110e1c48a650502 0x110c131c2630065) (w 0x1418f8389019e 0x1c74450431f83f6 0x110e1c484eb191a 0x354a23bc31f1c75)) (q (w 0x32f4602471d831a 0x11dc21688f70a12 0x33e18f8005019e 0xf6c2478753095d) (w 0x142c22085490a46 0x33246ac86df188e 0x189454f8e610646 0x33c2f986971a96))) (q (q (w 0x160fd8337000a 0x3532067c5a110e5 0x2a0218fc3cf170e 0x255443f442d991a) (w 0x168631088f688ef 0x166447447538996 0x2e1c18f88f68fb3 0x127c50581fb090e)) (q (w 0x14642849309de 0x22f45cf8e4a890f 0x121e64284871152 0x2d7c58d86211999) (w 0x25565d7839c8c43 0x78c66482a71c4e 0x177c2f1850b0a62 0x170412f863b046a)))) (q (q (q (w 0x38ec50589131696 0x13ec38286cd080e 0x24cc31084b1030a 0x282c24388a109d6) (w 0x7ec00284a3093e 0x2c6c3a9440789ae 0x24cc4508493080e 0x282c0fd848709d6)) (q (w 0x2203c005093e 0x13bc26587a90502 0x101c0028493079e 0xf7407944879c76) (w 0xa0453f8b888c43 0x273445089131432 0x121c0fd84070712 0x2742243ce3b000a))) (q (q (w 0x124c0fd8b87079e 0x22823a9c487000a 0xe2421681d90b42 0x7ec243875309d6) (w 0x178a0ecc407000a 0xcec14c8407893e 0x4a423786f50cc2 0x17cc45588d50f5e)) (q (w 0x33c22a8248885b 0x1342067c4fb09f2 0x198459c850115a2 0x92637c89970e0a) (w 0x92428587e5019d 0x1314258849f0bbe 0x10b427784410876 0x17cc2498bef06a2))))) (q (q (q (q (w 0x135c0fd800503b2 0x121e0948ba6885b 0x13e628584a1190d 0x1d7c285854b13e1) (w 0xe1c24f89810bbe 0xf5c21684e31bde 0x17cc2498bef09de 0x10b600281d903f6)) (q (w 0x97c277843b1695 0x12c43d6817b1532 0x2fbc1a888bd09ae 0x1e240fd85f30926) (w 0x21d400281d9098a 0xcc5b484f88b43 0x20fc2d088c704ce 0x1b3427a82ff060a))) (q (q (w 0x2a6427d825f0e0a 0xd4425884d710ea 0x7ec2f9849317de 0x13143c487ad02f6) (w 0x140ec842d117a 0x5ec271819882f7 0x7ec0ec842d1152 0x21e46b286f482f7)) (q (w 0x10541a88389099e 0x1e344e6847105fe 0x22bc5058a1511ca 0x5ec45088d11182) (w 0x130426281fb09ae 0x1aea0bdc00503b2 0xb2c19e85e30e76 0x15ac511861f03f2)))) (q (q (q (w 0xd442f989790aa2 0x14e41fc41998252 0x43c36d845307be 0x235c1cd839913de) (w 0x50406d80dd0332 0x5e45d386c30cf2 0x1ebc46988770252 0x223c3fd88ab0f16)) (q (w 0x13142f984b1119e 0xb2c20340db86a2 0x15442b28a231992 0x33a06ec5f312f2) (w 0x12c406d80dd0492 0x33e1a884c50be6 0x279c2808ad11c85 0x59451c86830d6e))) (q (q (w 0x1ebc45580330fa2 0x1ec07b816081b7 0x1dec3e8884103f2 0x246406d8c5b0ad6) (w 0x4a41948af70aaa 0x138c3c587af0c3e 0x13ea06dc5f30dbe 0xe0c06d86f10492)) (q (w 0x13142f984b1019e 0x110421a898b06a2 0x13bc5f784210876 0x17cc24984d7170e) (w 0x5ec00281d903f6 0x13ac64688a0819f 0x764260817b019e 0x13ba002c1fb000a)))))) (q (q (q (q (q (w 0x13b2067c3cb079a 0x187206dc3cb079a 0x376c55384af0962 0xef41e0800d10e2) (w 0x22443e580170026 0x2224446889b082a 0x30c1408daa81bb 0x2d4c19f803303f2)) (q (w 0x37433086f90806 0x226c23786f5132e 0x18fc2f988910aca 0x4c406780db0c76) (w 0x17942ef82990f96 0xefc44688891c42 0x141e183c11126 0x22ea002c4d7066e))) (q (q (w 0xf5c59840c38d22 0x398c24984cb09da 0xaac0ff875e819f 0x5246eb834d01bb) (w 0x526715810f828a 0x392470e8ab90a8e 0x5e60d6895882cb 0x5941418c950292)) (q (w 0x5ee5918b748293 0x52627880050291 0x37d20cccd4b0969 0x1471541498292) (w 0x10bc3918a4883b3 0x97c37641fb9172 0x8c238825b09a2 0x7340818117095e)))) (q (q (q (w 0x4cc0a387f507ca 0x92626b8121026a 0x3761a680dd0695 0x92406e837b06c5) (w 0x4fc29a854703f6 0xe74120815e83f7 0x1b3434586b305ce 0x10bc3c3870501ee)) (q (w 0xfcc0fd8ab88483 0x7ee72084f11c92 0xe740af82691b45 0x1a2c4e082c504da) (w 0x4bc38286fb0d9a 0x115c04189af09fa 0x240c3b58849060e 0x167c704880311c6))) (q (q (w 0xe742e2861a8493 0x1c1437e86cd1252 0x12c44998c430882 0xfcc41e81fb0482) (w 0x2d7c72082491172 0x76426b8e271b8e 0x33fa0a4ce490292 0x25a46c88a7d0416)) (q (w 0xbf45ab8107020a 0x7ee15881cb16b6 0x7640fd81491c69 0x52470e8b308293) (w 0x73441641499c92 0x4cc0cf8ae683f7 0x314c0cf4241826a 0x7045e580610682))))) (q (q (q (q (w 0x99e2cf8d088493 0x4fc38c824906c6 0x9040bd837b06ee 0x5ec1bd859118ea) (w 0x52414181fb0482 0x187a0a4c4f103b2 0x1c641248c1704ca 0xddc1bd859118ea)) (q (w 0xa0c0fd824102f6 0x13c40ec814912c2 0x1fc20a4cdf5118a 0x424549424992c6) (w 0x4cc0cf41cf839e 0x9a666f870100ca 0x1314276843b019d 0x22c2067c1990926))) (q (q (w 0x5944dd41498292 0x35fc4c68d110cb6 0x124c2f1850b1396 0x13b42478497101e) (w 0x141408c950f52 0x1efc1558d1082cb 0x5143808a248333 0x66414389ed0e96)) (q (w 0xdcc4c68001013e 0x5240b281d91162 0x33c458409f89e2 0x12a4549409f813e) (w 0x374a067cd5b038a 0x73429941498382 0x67c1a4416587ca 0x2c8c0bd89630266)))) (q (q (q (w 0x34040e282f482f7 0x4cc3fa41998562 0x73c13443df826a 0x101e105819e87f3) (w 0x38ea20ac1450759 0x349c6c9409f813e 0x3062216c005013e 0x114e1cc825f06a2)) (q (w 0x12d6220843513c1 0x2f1c0488e490b91 0x95412c81bf033a 0x23dc5e4875f04fa) (w 0x356c2f182ab056a 0x13b4646848f092e 0x27c1068d27096a 0x27c6938db5085a))) (q (q (w 0xf5c1ec84ec885b 0x123c24b8d5a87b3 0x3324611822e899f 0x178c54f82b5021e) (w 0x126424b880f0eaa 0x12d42768b6d091e 0x3412087c3d9041a 0x123c24b8755153e)) (q (w 0x13c40878db4845f 0x27c2168d271b26 0x27c69388f7000a 0x218418f8e36813f) (w 0x43e002809f10b2 0xb2c322857b1c6d 0x36dc2498e1b056e 0x43c277848f092e))))))) (q (q (q (q (q (q (w 0x216404f83cf170e 0x2087c00503b2 0x115c53487590cd2 0x1b2c37584fd09f6) (w 0x2174233825f073a 0xb8c6c28536856f 0x9bc1b682bf058e 0x24a41ce839904d6)) (q (w 0x1c1437e86cd0d66 0x5dc15b886718d2 0x43c09f88a10f8a 0x18bc26b8853060e) (w 0x21643f48861013e 0x21ac41a81d910be 0x364a087c00510ba 0x764135c09f170e))) (q (q (w 0x110c71b426f800a 0x27c087826f84de 0x43e0ec800510b2 0x7640878d9f1b25) (w 0x36ba087c09f000a 0x1b1c15e872b1252 0x12dc1ce8d13078e 0x9dc13e85350966)) (q (w 0x1ea42e08a3104be 0x22b4210843b0882 0x104c53642b7910e 0x134c27e84fb01f2) (w 0x265c375815b09a2 0xafe36186cb122e 0x271c2a38ceb12c5 0x191460c8b630416)))) (q (q (q (w 0xe741cc825f06a2 0x36dc15582b5057e 0x13bc23f8497101e 0x4946a7881f056e) (w 0x1eac45983f30f9a 0x22b445488731172 0x390431785cd1156 0x43c04f8c8509ae)) (q (w 0x258c1058ddc856f 0x7ec3d484ef1b6e 0x4944d7876b0506 0x2d7c2cf882b0f6a) (w 0x27c26b8d4f1b8e 0xafe15b810f190a 0xaf422b8d5f0ec5 0x24a43758daf09fa))) (q (q (w 0x1b4c36386cb0e5a 0x14d425b84b3073a 0x1ea42e08a3104be 0x135c210843b0882) (w 0x258a163c8bf1116 0x41f28d5f00c2 0x115c61f84af0ec6 0x13f427d81bb01e2)) (q (w 0x4ec375896505ca 0xc1c45e86c30d96 0xdb615582991196 0x12dc494853f1b5d) (w 0x17bc27e89390dfa 0x1724388872f089a 0x1a7c0eb85470cb2 0xd441b283610e82))))) (q (q (q (q (w 0xdb41ce839904be 0x125c6db84930556 0xb1c277847f091e 0x232c43a88bd060e) (w 0xafc45f87f70f5a 0x135c2d58c85056e 0x43c04f862f0b9a 0x22c45d58e3b0a42)) (q (w 0xafe5c3809e856f 0x11b420f82831ad9 0xb1e2bd8a7913c2 0x107c02e8063015d) (w 0x31042b5819303ea 0x378430283410002 0xde41be8db7058e 0x29e462f84ef08da))) (q (q (w 0x37c41e7857b063e 0x114c1ce4193813e 0x43c0c988f6858f 0x235a0c9c2b7057e) (w 0x1f7a0c0c7b70302 0x1f0a15bc8db02ee 0x208218fc84102ee 0xc00581ff18ce)) (q (w 0x59467585450a9a 0xdfc4e6817b039a 0x22844588df506c3 0x64c087837f139a) (w 0x5746734365813e 0x1b0c36589170dd6 0x1ec25884c312aa 0xfd44b0825d081a)))) (q (q (q (w 0x9ec0f181ef03da 0x97c09082ab0ebe 0xd341a483e30af6 0x8340bd89e11832) (w 0x153416d436d86fe 0xf8428489310e12 0x107c1b6826287b3 0x135c1b28b2d047a)) (q (w 0xdfc4e688a109d6 0x98e04f8193021e 0x2cb411e83d915b9 0x273445082631c4e) (w 0x27c087819306fe 0xdd43f78d248327 0xd9623e85dd04c7 0x1b3c055825b1be9))) (q (q (w 0xaac3af854703ca 0xe943d484ef1b6e 0x1c3c51289cd0322 0xa045a040ab86ea) (w 0x289405583ad151e 0x64c71d83750e1e 0x2ae458809f021e 0xa041b6cc1b0e35)) (q (w 0x2fea1d2c37513c6 0x31ca1ecc27304f2 0xe9400183d906da 0xdd44e680ab0002) (w 0xe04f810f0326 0xc45083611161 0x43c0c98375139a 0x198a001cdf5013e)))))) (q (q (q (q (q (w 0xf62055c9cd0af6 0x8346928c190556 0x380a1b0c375139a 0x132c5ea847d156e) (w 0xdd46db834b04c6 0xa2c1428bfa86db 0x110423480b2850b 0x4dc02c856b00be)) (q (w 0xf3c1ba8abb19a2 0x176c2b08d288167 0x10d422085648517 0x2ca1d2c6a709de) (w 0x30f41428c7303e2 0x2a3c2ed828b0322 0x27341b682ab056a 0x41d283cf06ea))) (q (q (w 0xf3c15f80ab06c2 0x27c087819306ea 0x9e43af40ab8006 0x8346928c190556) (w 0x3162059c375139a 0x2a3c0f8c7090ac2 0xdd46928dd70756 0x10340f48030850b)) (q (w 0x18ec2ef849f0952 0xfd404b828b0132 0xec0a2818d1576 0x258c3af8a8f07c6) (w 0x228427582850556 0xdd45968443139a 0xc055823d0166 0x404f810f0326)))) (q (q (q (w 0xc055823d0166 0xe0c9810f013e 0x37d201dc493045d 0x128c2ef850b0292) (w 0xdf45fd8a9f093e 0x17cc01d8bef06f2 0x8d460c403b9be2 0x2fec1be81ff188e)) (q (w 0x13146878001153e 0x17cc0878df10076 0x260201dc09f0006 0x2fec1a08a9f093e) (w 0xde41be84350ad6 0x17cc5f784ef0c82 0x2fec1be8740812f 0x124c3aa8a9f150a))) (q (q (w 0x14641e78097091e 0x43c01d82bf0ada 0xee04f80030be6 0x123c5638bd50215) (w 0x2f341e78bef150a 0xc8c1958b631576 0x11045b68697153e 0x138c1ba8d29139a)) (q (w 0xc2f9810f0076 0x3064000403b813e 0x1d342c7850b1506 0x2db431285490a9e) (w 0x25e2f9837f139a 0x160c2b08c2d1991 0x362c54e80970ada 0x273445085f309d6))))) (q (q (q (q (w 0x105455d409786fe 0xc8c61e8b630e9a 0x2a74312854f012e 0x27344508b6d1b16) (w 0x13ac274837f029e 0x43c00185f30076 0x19466f4003813e 0x31645fd403b8e02)) (q (w 0x6a204bc27719f2 0x2fec6ef83351af6 0x151c04b8001198a 0x1ea440585c1039e) (w 0x110421d84cf0562 0x12b4333894c812f 0x2ae0e582531526 0x276c6ef863f019d))) (q (q (w 0xac457a40b38562 0x33c0838136819f 0x2ac66280b30492 0xf3c6f881cf034a) (w 0x2ae26784ef0882 0x1c64380803b026d 0x2ac28582b315a6 0x37c41e784ef012e)) (q (w 0xc0ec84cf013e 0x8540008a7c812f 0x337c01d8b5b19c6 0xac404b837f04d2) (w 0x25e001809f03b2 0x38da055c00504d6 0x364c00288590586 0x1443080ab1142)))) (q (q (q (w 0x2612055c097013e 0x70c4a340b386a2 0x8445fd86671526 0x10d425a856b198a) (w 0xe945c384ef0882 0xc08084cf1be2 0x7c419a40cf813e 0x338c549812b0386)) (q (w 0x32341348cdf0212 0x2ac06784eb06fe 0x25e001809f012e 0x2164723826f10c9) (w 0x2ae04b809f000a 0x142c29484cb095d 0x41c1598b83062e 0xf3c131836519da))) (q (q (w 0xdd426782b117de 0x33cc03789fe8217 0x27c04b810b1bae 0x1be00180ab0562) (w 0x9a45cd81090e79 0x8340678dd707f2 0xdd4692806f0472 0x27c04b80ab0562)) (q (w 0xd460a406f8006 0x66c4508b6d153a 0xd643085f309d6 0x25b448986670101) (w 0x1bc00182830e16 0x20604f857b074a 0x11344008d010909 0x2040198e0d16aa)))))))) (q (q (q (q (q (q (w 0x216c430857b1a8a 0x2e1c42e83a50f46 0x27c001806f006a 0xe3a040c0050f8a) (w 0x127c5f78a231616 0x20454284931456 0x16cc09289af0eb2 0x21741e78b870f8a)) (q (w 0x214c0ec80350f46 0x135c430885b10b2 0x1bc2f98003000a 0x6646644035813e) (w 0x68c01d837906fa 0x356c23e8127039e 0x201434b403b8be6 0xec28581011a02))) (q (q (w 0x17cc09382b11ab6 0x199c4b6850a8077 0x321c65e82790942 0xe0c1c38033182a) (w 0x21742208c470806 0xc642718b2f16da 0x17cc01d8861006a 0x1404f800300de)) (q (w 0x160788e0a8007 0xefc2cf85651135 0x36c2ef863b0786 0xc1e183c11112) (w 0xd653788b88007 0xee45c859f1205 0x1be6558a3f0e85 0x20619d8a3f1065)))) (q (q (q (w 0x25e224844515f1 0x1be40ae844709f9 0x134c37a89970d16 0x2d6c64f4097812e) (w 0x16243e0409f85fa 0x2ae63a8ca30a86 0x370c6658c2d05ed 0x6f461882fa819f)) (q (w 0x9c12e40cf819e 0x36e15782f10342 0x2e8a080c2590065 0x36a42e3410b8786) (w 0xa40ea410f8afe 0xca41918c16824f 0x9546c382588257 0x56c4918d30829f))) (q (q (w 0x666041815e8327 0x18a20cdc5611861 0x33820d2c3130956 0x70e0ce81a9854a) (w 0x73e22784db09f9 0x328a0eac1eb1911 0x1b420ecc3130956 0x2f3a05fc489017e)) (q (w 0x17fc58341f18b12 0x1f9411a8ab0845f 0x8f62bf8c748473 0x13a445085b90161) (w 0xc9c19086d88163 0x244c05c4249875e 0x169c45b4253822e 0x9a62cc88b684c7))))) (q (q (q (q (w 0x326a135c43d0ad5 0x834530426f801e 0xabc066834e850b 0xace1578cee8517) (w 0x332c12a8dbb04b9 0x1fb215ac20b05e2 0x72c29942bf8212 0xca602188768647)) (q (w 0x1f7a195c2d10c8d 0x9f4019433581b2 0xd9637784d486c3 0x2f9a1b6c435083d) (w 0x2dfa1c7c0110016 0xa6c43343a5985a 0xf8e2a186e687b3 0x294a1fac2d50955))) (q (q (w 0x252444d43f98536 0x104e2c48b70881b 0x27a457e88290a1d 0xd944ae44158aa2) (w 0x135c32443658262 0x289c36586eb09fa 0x22ac7278277103e 0x372c63a844d0ec2)) (q (w 0x344c2c482390b16 0x150c373822f10e6 0xbfc5838601082a 0x1e743d7422f847e) (w 0x216a20ac87710ba 0x317a0c9c7670326 0x262210c57b1292 0x207a216c5650866)))) (q (q (q (w 0x10d64588dd118c6 0x2bc2220c2771835 0x22c42bd850d0006 0xdb452a4443845e) (w 0x3102222c57b0aca 0x1804689855104fa 0x10d4525820f088a 0x22c46e8881f0886)) (q (w 0x5bc4d6422f845e 0x4145f2443581ee 0xc740de8c5a8887 0x113e10682c6888b) (w 0x7f2229c3f310e5 0x109420dc41b0dc2 0x390c26a821f00aa 0x1984379833f0676))) (q (q (w 0x4c42eb87290e4e 0x1096657825a843f 0x11a616c82cb0bc5 0xea2236c3150d7d) (w 0x1216667846d1ac6 0x28440de80610129 0x6dc1b784848913 0x12860928b8e891f)) (q (w 0x31f2255c3730e39 0xe405b44b58b7e 0x211465c44cb8126 0x13c626e84fa899f) (w 0x2e227ac027022d 0xd32232c07508ca 0xb445d244f986e6 0xdc41398c188a03)))))) (q (q (q (q (q (w 0x2ba4278450b83fe 0x14e66e584408a6f 0x8dc61a82351221 0x96409382548a7f) (w 0x118623084fc824f 0x30ba2a6c4df09a5 0x2d122a7c1b30c02 0x131c31641dd83ba)) (q (w 0x15b610681268aab 0x170412f85351259 0x2e8411f458b8b8e 0x2924604458f9946) (w 0x168619089e28b23 0x16ce1bd8377182d 0xeb41d581eb12e1 0x1536094854c8b7f))) (q (q (w 0x2dca2e2c57b13c1 0x72c47b45dd8a12 0x14342b3895a8bdf 0x4cc09a86dc8c0b) (w 0x18962f782fa8c3b 0x95461882330935 0x82c2f7863b85a2 0x17c5d6463f8c4a)) (q (w 0x18fc003889f04ba 0x33a231fc5ef0416 0xabc6098c5b0a16 0x227c47485ef0546) (w 0x2c9c090834c8c83 0x97c1ce86c3122e 0x22d417f82550c76 0x24c3b687db02e6)))) (q (q (q (w 0x189415185ef1aba 0x18fc15786dd11d2 0x38ea31fc64110fe 0x17bc17e863f041a) (w 0x18fe0f5806085fb 0x126c31f809f1861 0xbf417682ef113e 0x97404882968c7f)) (q (w 0x1966105864180c2 0x6ac105805f068d 0xbbc44f8027170a 0xd1e16882fd05da) (w 0x97232cc1af0cb1 0xc3c1a38659013e 0xbb4177889f0c7e 0x246c1cc434785fa))) (q (q (w 0x7fc31d83488c7f 0xbf417782ed068e 0xe6a1a3c2f505df 0xdbc43f81691236) (w 0x297c573838f04be 0x1f6c1a888e9113e 0x187402f87b70242 0xd1c0de81c90dba)) (q (w 0xbf414580f1069e 0x1f6c0b98984868f 0x97c609876d10fe 0x95406d807b0122) (w 0xd1c15182f104ba 0x3c4474889f06a2 0x36a145c2fd0516 0x36e178825d00be))))) (w 0x227c1458349069a 0x33b436e425d85fa 0x227c10589fc8517 0xbf612e82fd05de)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(1,1990877),(2,115462009200663),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,57128423450335020332531856),(23,842259452384034912),(25,1425454),(26,1135043461780512846),(27,1188999232510689289),(29,16644915320),(33,100611824025647),(36,37783211921949166198521888),(41,136905372278937),(48,96768768655499),(52,869297544030847121),(53,61057026490673648194666635),(55,37783396492986988307562525),(64,309521584070553912365539541018),(66,9664061455),(71,1085494517279613073),(75,29319845736435318991872026),(76,129758144512204),(79,58639654561377445085495434),(80,1292565532004139034),(84,114910240563337),(85,616567288468577138173910843565),(86,53199119357155448965939336),(88,344405802942299363384357241212484979900556),(89,57124143269711187126960142),(95,16617236399593237087901235419493253126),(97,1134992873239355453),(99,282270278373146871828672757766),(100,8117414157133615882380),(103,68915671624572380950904982),(108,1139547611097038878),(109,480377259277109102104450130071),(110,73450656103665879947215002),(119,1121502421430018193),(121,10201727009),(122,6789212565475876470904),(126,828762948898070675),(128,96768432914478),(133,16376553667),(135,1085496716772851885),(147,8486322025807343861928),(149,75264044855604722401665196),(156,12483526811),(157,3383607),(164,1121523314097250473),(167,8597218666330316988586),(172,299598114081900267279946555406),(176,18136064199188363872485390),(178,127008761045127),(179,10470162465),(188,9298244509318174343337),(189,73449401725068867697614982),(191,864776900026572833),(192,1080949679992610849),(193,1085473625686122641),(194,105563317608481),(201,10552375365456609140758),(204,10551893412126692392977),(205,8744815161657745858729),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,1121515066753458342),(211,873791246241448070),(212,101167352160403),(213,873797843311214726),(220,107214464712872),(225,58639691477386888907669638),(231,12986944727088460570656),(232,819750800968704134),(233,1035923583082487942),(234,8929061901823307538601),(236,9187564043223428407462),(238,2271889873848535090615370587144226),(243,1966170),(248,1139543210836074669),(253,1040428282691068039),(254,10994736874783114616842),(256,4929100957977402469016370397888576),(260,1121502422369714342),(265,837765199746654346),(266,1053937981860438154),(267,1053944578930204810),(268,1053944579064422538),(271,19109802617489906538005272892369387551),(275,1121529913650503881),(279,9335174030109896605774),(284,1121528813870252205),(286,9187564045425672847533),(287,1121528813870317752),(288,58639802126322834567553158),(289,127008761127081),(292,73147133322625620112515186),(297,310374242490502703344517289643383903584392),(302,8855279429127962443888),(305,16241279023),(306,125906967076897),(307,1053941280395296847),(308,16241279089),(309,1058460825156141226),(310,11806208971389213605905),(311,873795096478441611),(312,2271877479334687806636249575604240),(322,1058448728514699406),(325,72542449087924263866908784),(329,9335169527061367193779),(330,864774697848676383),(335,12987052816778924777545),(336,11289920815357093109778),(342,684613670324084766),(345,842274297670353043),(346,4766930814040091064588401508540555),(347,136347495440417),(348,1085496716571312273),(349,1089973376486105234),(351,7084373966059203543104),(353,1094507216374653129),(354,114859759342597481028821024),(355,792340264944765192415425789984),(365,1058444880022667402),(375,8855279430228010983536),(377,824250001340702771),(380,869295345141883040),(382,8855279429127962411120),(389,8154420235271450837128),(397,126456924520550),(399,100059920646177),(401,1040455772025577647),(404,105565397712943),(405,1139544860908789941),(410,1139543208419590174),(429,52178243255081562833451510740224786442),(432,132503030800430),(433,6973711527561803710492),(434,27506087995559712257204238),(436,309521584070553915114117136413),(438,14832722058),(455,68915929865478614002499726),(459,9150404801458388541468),(466,8929070911222122463402),(472,623996742166823858302160109778),(483,14794739153262386675778),(487,14832705692),(492,8855274888140710928435),(494,1085473625686147217),(495,842259452384034894),(497,136905372786883),(499,126457260597382),(500,14564114486),(501,9187577560622870315190),(505,1116992768381034553),(506,134702456807590),(508,34758831188952601950732314),(509,1085495067035623600),(510,72846525446946367144100034),(511,128108541304966),(512,136903225057464),(513,106115153797167),(514,8892123369431062618246),(515,7158178969948368552070),(517,475421870977296535680889659425),(518,15839289450),(521,1139543211641249949),(522,96721149956649937485103136),(523,5050916748228279694518374927654944),(525,262466865186225998015146319882),(527,13691871370),(528,76473450479740094089068732),(530,8412584591307429953678),(534,129758144512209),(535,106394770402076797124223008),(538,2398324453952576544793),(539,139104127639582),(540,133605831155925),(543,435806883542358030672054009992),(544,8892204445222357557421),(545,1040432681274695833),(546,9187352347652193116329),(551,792352656692724705340707766304),(552,1139514620849135674),(553,1116998272918601785),(556,79172421288017),(557,10552672619530864033806),(559,106114214731921),(560,12987016787981905428497),(561,118478862757740625932124176),(562,72845344589573134576918664),(563,1139543212648112304),(564,133604757184693),(566,869298094457872553),(567,12765628834750780792858),(571,8855301932278463569979),(576,1135009369000501275),(577,8276139231400080858977336694308914),(578,68915893008025861477556399),(579,1022612225890252600466699935773),(580,58337423097466588402679942),(582,1558361475721682970),(583,7121285486749557366959),(584,9298276039463032750258),(586,623997044324478254521815269548),(589,1080962878159519856),(592,10551947467966604615705),(597,869297544165040273),(602,72846377854976078946623658),(605,297135835857880420980431011864),(611,9187505488733100589209),(612,1121502421899804825),(613,62870636662092568835793031),(614,9335137974920840192145),(615,564558995558641340972977619097),(625,139104932995265),(632,12987070831177367224352),(633,133604756594739),(634,65287897906425678936473735),(635,1094503917571096749),(636,869297543829495962),(640,136904768463029),(643,4125806661722910743014263376384913609589063714),(645,873804443132747949),(646,16242229475),(647,16242262243),(648,136355079839911),(650,277331515939561726010775109666),(651,1139543212648267893),(667,309520072655047512639608127520),(668,75264524642092373230608557),(669,2535600816102142132265419658395682),(670,309517654212968340240143351840),(671,72544293992038858606633133),(672,13282196222757367775272),(678,12765583798203610259485),(679,9335174029561348718773),(682,616567892599432052358900023449),(683,623996742093032377854448730280),(684,1117024664621220008),(689,309521584070625995801053593650),(694,71032878246906568096735400),(698,4464548965583463874585),(699,1085473625619144864),(700,13429734148749316948012),(706,1562802403186180128),(709,596758433233301089616807788576),(710,139101979648157),(711,76171514204273961841655988),(712,309521583664748076135027572765),(713,1135039063399170220),(717,16106913839),(720,8892199941622327533721),(724,14905473672996545216558),(728,36574175444400737622622240),(729,68915745429563624255717533),(732,8892357580805304238225),(734,138544975421470),(735,8412584595705812050080),(738,9335137998013403193519),(744,1139544862049927341),(746,132506990485680),(750,1094503917570834570),(757,13872496542212319518776),(758,86441553675610017862246425),(759,131953677688999),(760,7121285487298574753916),(770,1090003067058569386),(771,1135043461982863572),(772,9150688575525389566132),(773,1117027414004367540),(774,623997044361407791257462661287),(775,1135043461982617780),(782,8855279414832968810608),(783,98967590600800),(784,8892199941620918059041),(785,1425438),(786,1080965077921030294),(792,1135035756072149085),(799,19647258430245742634549270),(800,594269253753459172555980325003),(805,1139516820946280621),(806,14351864145614343323654),(807,1116998270905163831),(808,1080944184179867727),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(813,106114483200145),(814,3481969),(815,3514655),(816,3547451),(819,124806851911818),(821,3481873),(822,3547409),(826,3514649),(827,3547417),(829,3416349),(830,16926990787607296603275286),(831,3547421),(832,3121439),(835,2744607),(836,136905573728409),(837,3547423),(838,9003105606937009897652),(839,626471715551038917278556504230),(841,14499591248083033849922),(842,16106913871),(843,1139547611231617208),(844,2150183021712667094620374800023562),(846,3350827),(847,98967590600794),(848,869295345544593565),(849,8412584596254762442891),(850,3186995),(852,10552375358862626512928),(853,2892087),(854,2580791),(855,3449143),(857,3547447),(858,3383611),(859,3416379),(862,27808651527886044909617183),(864,80273610948675),(870,3547457),(873,14942313105852063088706),(874,80273610948638),(875,1035908187906162790),(876,1089970077414260850),(878,1080944184179867760),(881,3383631),(882,1139543210634641553),(883,15571148995),(884,8633945524040772264110),(885,3514721),(888,85772108308513),(889,3514715),(891,702641815480746012),(897,1116972981198831736),(899,1053922586415644778),(900,1139544311555645621),(901,1139543212648169648),(905,1058449279075868826),(906,14905473674646081077292),(911,1090000867430719627),(912,455612715245090992391564951686),(913,1116976276981882958),(914,3449203),(920,3579064710499651502097),(922,75264635363083714307678375),(923,3383667),(930,1026919682631073959),(935,477896845173195353846318374943),(943,1026919683100868776),(956,684627416971264024),(957,128104850071694),(974,11806208973589243494429),(975,1085473625417654417),(980,132505983885488),(1001,1139544862318485692),(1004,16108003407),(1009,8670987639222433071242),(1010,1121528814205984976),(1011,819735405792378934),(1013,837749804301860922),(1014,864771402066083904),(1018,80273610948686),(1020,80273610948698),(1022,58337312380965099768905774),(1028,1562766664964194318),(1033,1135006073687965820),(1034,1058449279075868699),(1035,1085473625417687185),(1041,1139547609419407541),(1042,819754099772031030),(1048,37783211944481459865616416),(1049,14020088512500852293692),(1057,29319808829436374502596625),(1062,72846377854976078946623630),(1104,9335079443521531822237),(1107,1134987379708313724),(1112,1917158),(1122,1917018),(1146,16913318012),(1147,1966310),(1151,16108044367),(1152,16242262130),(1160,76171182131326297667141807),(1161,1026942225639678146),(1162,16108011694),(1163,3383583),(1166,73752592536779443454320793),(1167,1292568831210160160),(1168,1117024659184681049),(1169,10551947470165694996502),(1170,1589806406348177440),(1171,1292568830941724704),(1172,3449209),(1173,105563586043937),(1175,1085463729074946190),(1176,1094503917638443206),(1177,1026940025743884441),(1178,36574286124867380446691360),(1179,1085463728873414798),(1181,139102986346675),(1182,2892063),(1183,76471679376112044857458838),(1184,36574286156372784414244886),(1185,12885540897),(1186,104576031436796394391986205),(1188,15839617219),(1189,1059731987518848873676346228762),(1190,74962256293719262832951494),(1191,1058448728514674830),(1192,828762948495417479),(1193,1080949679992873053),(1195,9298280542513306992820),(1197,16108044518),(1198,10551947470165694996494),(1199,86441775180659589822799886),(1200,12886081569),(1201,8965991420966902775942),(1202,11437526296992653131814),(1203,7084391982655930638369),(1205,1062978716085379211),(1206,1062978716488294539),(1207,10551974489564368805902),(1208,1026919682966642856),(1210,2629947),(1211,309514328670813196232205615135),(1212,1139543212648366288),(1213,1044962122311065775),(1214,136904768422041),(1215,1121528813870055577),(1217,1139543212648317130),(1219,106115489988641),(1220,309521584070576447957808676896),(1221,1884250),(1222,9298244509318174482601),(1223,1884256),(1224,1292586425543950368),(1225,11843372711803125203004),(1226,309521584070549411513952895005),(1227,3383643),(1229,2842939),(1231,707150362641645626),(1232,76171477315281164491440278),(1233,80273610948704),(1234,1040432131049119914),(1235,9187573052624927580329),(1236,309521584070535900715876286496),(1237,2629943),(1239,29319845682366284873023505),(1240,1292563332980850710),(1241,7969714102104837218440),(1242,16980418780),(1243,2547999),(1244,68915892971990466314748043),(1245,869290946961080477),(1246,1139516820342284448),(1247,1040432131183337622),(1248,3416445),(1249,1116998272918749241),(1250,69823878667341090608521391),(1252,14315123807345938333762),(1254,16980418748),(1255,262466865186225991416331452422),(1257,1966110),(1258,873798945037541514),(1259,16107700288),(1260,869297544769192109),(1261,103366643826827),(1262,6899852479376994861102),(1263,1058448728581857446),(1264,1062978718233223343),(1265,1085473625686343855),(1266,1094504467595583658),(1267,3416411),(1269,1085494517078286505),(1270,1085473624679514269),(1273,16108011715),(1274,1044962120432017583),(1275,1040432130981970062),(1276,1884190),(1277,1916958),(1280,15503745190),(1281,19647110820264355939139598),(1282,16712015902),(1283,783706608773414958),(1284,85768349671451),(1286,9335169527061702738093),(1287,1049464069583937707),(1289,869297544702107818),(1290,16711983288),(1291,6862891410292029530143),(1293,5050916748228279694518374927663136),(1295,15704899680),(1296,16912711773),(1297,129206173802669),(1298,1116994424628682904),(1300,1116998273120780461),(1302,102816753819802),(1303,1855518784631537696),(1305,13872496542762679066649),(1306,1135043453391888414),(1307,133605830836371),(1309,19647258443765338347929626),(1310,10551803340134145040398),(1311,3121467),(1312,129207784136843),(1313,1085497266260017296),(1314,129207784038539),(1315,11806461178466844147744),(1316,1589837195895308344),(1317,1139543212648317098),(1318,96216797241383),(1319,869298093987963033),(1320,1058448728581857422),(1322,1139544862318485724),(1323,864757652734271518),(1324,1116999922856960055),(1325,309519768837001462063827255318),(1326,139104060407989),(1327,103915594293390),(1329,11585073225236054728730),(1330,1085473625686335657),(1331,1040455771018895529),(1332,9150422813660022513722),(1333,131947905556497),(1336,1139544860908855483),(1337,1026919682631098536),(1338,8412710712439907877058),(1339,8855301946026721869968),(1341,869290946692645017),(1342,1116998273120706712),(1344,76473450479740094625972418),(1347,1693488158186733624),(1348,1058442130840731787),(1349,86749725833339073035247648),(1350,106115020226720),(1352,9298280542513307254996),(1354,1094477526070542490),(1355,1085497268072095913),(1356,29319845722916825407553568),(1357,810743601982406702),(1359,136905573990569),(1360,3579078226246335963158),(1361,1094498968359362743),(1362,1121523862846480534),(1364,1085497268072161446),(1365,16926990841650492131688462),(1366,11806479192865420607517),(1367,1085497268139204777),(1368,1121528813870252208),(1369,869298094524833945),(1370,710650428004830577800832614425),(1371,103366643605651),(1373,1139516821147566234),(1374,134702725243050),(1375,29319698112917294823981070),(1376,1032515441575152628765896966170),(1377,10551803340134145040406),(1378,299615645461932312132019552281),(1380,12765709902292852490266),(1382,29319845736440270149648410),(1383,35063091961364546388115530),(1385,1099011914909311159),(1386,1044962120431968425),(1387,1139543208688459806),(1389,102815746965565),(1390,15436611648),(1391,12987052816778052313120),(1392,5132046388157954950503711359869073),(1394,869297544769020057),(1395,7158129430352400441490),(1397,1044962122311000233),(1398,1121530463808585897),(1399,869298643206905886),(1401,1089975025887764626),(1405,1121523865061089449),(1407,277331515939597768003812868140),(1408,1040455771153162409),(1409,1085473625149415454),(1410,8929066404872709161106),(1411,1121530463808970968),(1412,106394622395774242019573792),(1414,12765561280205473407007),(1415,9298276039463033012434),(1416,36574286156395326617550880),(1417,810742502202146832),(1418,2535548817783202240660741470543901),(1419,1085497266528428203),(1420,29319845686869884500394006),(1422,1697892797673570336),(1423,869297544366366874),(1424,9335169527061703000269),(1425,846779546028187787),(1426,106114683740217),(1427,10551893412126692425745),(1428,101167352135815),(1429,1418702609883824188),(1430,1058449279075721355),(1431,1121530462130938039),(1433,1121523865060974745),(1434,132506655146185),(1435,842273747780214938),(1436,85768014356507),(1437,9335137975471669878941),(1438,1121502422503882782),(1439,1099011915513651410),(1441,76171182131347189529133243),(1443,269902967976462551764787347462),(1445,8892326058356624605360),(1446,12765709898993713274909),(1447,1139543212648267957),(1448,626472622208523650349258932396),(1450,3579078221848289452046),(1452,1062978719844114637),(1453,100617260753031),(1454,1121502422705299632),(1455,1917024),(1456,37782916796576829731733536),(1457,1067478468093370536),(1458,8929061901822569136274),(1459,710652844971044110869247524896),(1460,8523269561548874842287),(1462,1121521666105114818),(1463,623997044361412295409798979800),(1465,129207784259722),(1467,9298280541963685331113),(1468,11806479192865622130720),(1469,11806479192865622065184),(1470,1139547609687875765),(1471,8929070911221921120426),(1472,1139539913106366621),(1477,1139547609419415733),(1478,1139547609687883957),(1479,10551785325185745502233),(1481,65288783476248604570755208),(1482,16926990841650492131713038),(1483,1139544312226742453),(1484,596757225045801650684908077250),(1485,1139516820879220896),(1486,76473598022154291630325941),(1488,1135041812513890484),(1492,9150454359204419666040),(1496,1058448728716075162),(1497,76171182140359338062487722),(1499,37781330205425513064038426),(1500,29319808829428677921341469),(1501,102816485294234),(1502,1035913683047768091),(1503,869297544567718041),(1504,1099011912359174291),(1505,869295345544462493),(1506,139102986313901),(1508,9150670557278186627245),(1509,1040428282691272873),(1510,103366643761299),(1511,1085497266528559277),(1512,10551947455322220896270),(1513,85771571437601),(1515,1121528813869793431),(1516,8929066404873044705419),(1517,1134960438653182030),(1518,9298023808193931870364),(1519,873796744135131270),(1520,8966135548799832473746),(1521,1582191371073917348503010435743750),(1522,1040432681274695830),(1524,8523413684433464967302),(1525,6272586602631016144947),(1526,1103488024195801264),(1528,15369437304),(1529,11437499272096421175334),(1530,1040455770549117063),(1531,15532721526545035624504),(1532,1121528813870399654),(1533,8412557569709464420508),(1534,1121528814205796553),(1535,129207784546474),(1536,138548935098401),(1537,8670811988390934077609),(1538,74962256293718160435437736),(1539,1080966175620202523),(1541,1085496717980573866),(1542,62871226962395530910769183),(1543,8929021365024385925136),(1544,8412584591307564245127),(1546,837768498281513018),(1547,8412526042313250930856),(1548,7158183480145401471146),(1549,7158183480145401471149),(1550,1139516820879220912),(1551,98967590600734),(1552,864790096045736000),(1554,9298244509318241452204),(1556,1094503917571063974),(1557,1094503917638443174),(1558,102816753819818),(1560,101716571013289),(1561,76473487157030168680571050),(1562,1139539913509134509),(1563,1139539913509036205),(1564,842269349196808334),(1565,1040432681274704047),(1567,1116976276981891161),(1568,1139543212648366256),(1570,138548934877277),(1571,1139547611231781052),(1572,792729753027223687),(1573,1058470169796796554),(1574,1058470170803527855),(1575,1058448729185837225),(1576,8892199938872944361518),(1578,788210208870621214),(1579,96768768532615),(1580,139104060121269),(1581,7158165463547868733606),(1582,1085466478122491934),(1583,76473265980763713637466300),(1584,9298275989428407902297),(1585,1085496717980590253),(1586,128658297012282),(1590,1085466478122246174),(1591,15705358426),(1592,65289410570967669760229521),(1594,1121528814205984944),(1595,8744810635517526139046),(1596,702614320642777113),(1597,1035896640617848925),(1598,8597223194668955984042),(1599,129205301256267),(1600,1139547610761617589),(1601,564558995521729838427049132200),(1602,12886179873),(1604,8929061902373466005673),(1605,14027415690),(1607,871585959133813122041635364896),(1608,1925349),(1609,7121276478999942758446),(1610,16175112368),(1611,614091105974070521880817033383),(1612,101167351849095),(1614,9150666051479267508390),(1616,8707921672960638042284),(1617,1121530463808970936),(1618,828762948898177171),(1619,869295894897729693),(1620,7121271967153038532638),(1622,9298240006267967209642),(1624,1116991675178483832),(1625,72846451592393534550802496),(1626,1035926881885814897),(1627,1058442681200779430),(1628,68915893012529460567990440),(1629,16913399932),(1631,101167352135833),(1632,8892389116999019921579),(1633,15435964512),(1635,76171477310752275358351477),(1636,124806650757288),(1637,8412557571359201657000),(1638,16108011616),(1639,869297544769167533),(1640,914334090999971996),(1641,8670843516337842946223),(1642,1135039063264878779),(1643,11437499272096421175318),(1644,8670811983992216232071),(1645,68915893003520062491336849),(1646,101167352037511),(1650,9335169527061367193780),(1653,1053969871388590215),(1656,8670987630975357599883),(1658,1058470169125691562),(1659,9298240006267967250602),(1660,1040432681274720431),(1661,69823878640316744065187990),(1662,1040437628540108969),(1663,8375664084311025746090),(1665,1139513522210095258),(1667,810742502202212376),(1668,1053941280395296874),(1669,824254950418882710),(1670,846779546028318867),(1671,1139547609419391129),(1673,98967590600782),(1674,1292596872448065586),(1675,1053937980115337350),(1676,15705358383),(1677,15705358510),(1678,85765866643483),(1679,10552240204141474078734),(1680,75264524642109965081100456),(1681,1053947873034772511),(1684,1139544861982597307),(1685,1022423230030520473),(1686,96768768655403),(1687,96768767647783),(1689,105559626563617),(1690,1103507265045233832),(1691,1035926881885814886),(1692,10469466139),(1693,10551803352778528759833),(1694,56826413432934087280435375),(1695,131947905556510),(1696,873792346222944394),(1697,1966176),(1699,786479),(1700,8707921674059747000488),(1703,1916975),(1704,837769598330101899),(1706,56826413437437686773571754),(1707,138555110088899),(1708,1139535513248047272),(1712,1067480117562171565),(1715,6863017558368784269427),(1716,846779546430816403),(1717,71333486338788292274503738),(1718,1058442681200550027),(1719,1058470169058599051),(1720,106390084321065885076029457),(1721,1085468127255666827),(1722,106115020071065),(1723,1121529912375124149),(1724,117570471175457090184601610),(1726,58034047809302028981575737),(1727,1085473625216540847),(1728,9335137998015349260457),(1729,1080990364205138054),(1732,12765583798204147130397),(1734,11843327642267988451354),(1735,13023919262985399754778),(1737,15436562490),(1738,55616380669045303061651592),(1739,15975290227836303171598),(1740,68915413320603656676008073),(1741,1121502422235349149),(1742,14020088509750865256508),(1743,9335174031210683621558),(1744,8523413681683813367961),(1746,1032515439619671655611281924127),(1747,1062978718233125037),(1748,129206173704365),(1750,8633913992795529773222),(1752,103916131229862),(1753,1085497264984948905),(1754,1884334),(1755,139104530112690),(1756,11621858626440848990222),(1758,1135043453593067613),(1759,8412544060560386654376),(1760,828762948562706567),(1762,56825306493165181198278796),(1763,1990686),(1764,8670811988390866796691),(1765,1121528813870096557),(1766,1966187),(1767,131951059804241),(1768,1884207),(1770,16980484143),(1771,995398333932773533),(1772,1035933474257379361),(1773,7084207325725359611937),(1777,9335119933581074186256),(1778,1139541010738053167),(1779,139104126099486),(1780,1966127),(1781,9150404794861318774800),(1782,7158165463545855164550),(1783,9335151511563211907253),(1784,16980418716),(1785,133605830926517),(1787,1053968766440915078),(1788,1425487),(1789,9298239962829606625341),(1790,85772310036623),(1791,37783211921949166131413024),(1792,1080949679992332315),(1794,824255500577489065),(1795,1085468127255675049),(1797,115462009700441),(1799,1085473625216385169),(1800,1917031),(1801,58035080944080237218766879),(1803,16644882552),(1804,37782289463144991374442527),(1805,8486475166888049926291),(1807,1715904447336759322),(1808,133603750527158),(1809,1139543212648317132),(1810,34758831188952601950634006),(1811,15705047104),(1812,309512818472836928721450778650),(1813,15704997946),(1814,1053922586415644751),(1816,131951864963100),(1817,138554572243023),(1818,16913350780),(1820,16107651130),(1821,1966314),(1822,128653330079772),(1823,15704752156),(1825,12765561280206010277919),(1826,9297807599670978142223),(1830,710651029405472784137509625887),(1831,105562780581921),(1832,128655746220065),(1833,15975443353523980730400),(1835,1876081),(1836,86441775126610894857117713),(1837,878307482668359705),(1838,27808651491856696322809870),(1839,11843057410895304146969),(1841,16913244361),(1842,4928935048016985983930494599036959),(1843,76169447853639547732762748),(1846,136355548954703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968179 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c17e81c90515 0x1ed20e4c25d05de 0x214a12ec90509c2 0x1ed2145c86b060e) (w 0x5a43dd42ef824a 0x4c443342fd9106 0xa5443b4347918e 0xbfc1d489c2852b)) (q (w 0x196613e8bca8c77 0x123a331ccb91905 0xdc46aa448f861e 0x19a6667827303fe) (w 0x1e233cca81045d 0x624638469180ae 0x1c2c0f789788d4f 0xc1407b8a028d7f))) (q (q (w 0x191c55e8b7e8d9f 0x1b6e37584fc8da3 0x2445e5850d1895 0x1b7e142820d04f6) (w 0x2aca370c0d11bf9 0x5bc5ca45f18be2 0x102453a46ed860a 0x462204c1150232)) (q (w 0x322a053c11b014e 0x4cc0a646ef80c6 0x1c3e183883e8e03 0x1552388c93d02b5) (w 0xc9464086010b02 0x1c660c780b88aab 0x1d7a38dc9131695 0x381c12a871d84ee)))) (q (q (q (w 0x15ec206472b8546 0x1b5c4f98df70b3a 0x1694626881c881b 0xefc0d185211bee) (w 0x1674500831a8b3b 0xabe15781a105e2 0x1e3a18dc7250ba5 0x16763eb88d302e2)) (q (w 0x1e2c3e8816f0529 0x10cc1354295830a 0xabe08482ae84d7 0x346c219c20b0e55) (w 0xbc415782ed142a 0xbc4158850f17f2 0x1074540823e8e5b 0x292c2bd856b0a1a))) (q (q (w 0x4c158872d0422 0x10761768a15055e 0x1d7c1028c0b1a31 0xcc28689570aa2) (w 0xac4151841d0b1e 0xabc1768a150866 0x107671d820585e2 0x33c425681490a19)) (q (w 0xabc17882b1056a 0xcc20e82ed142a 0xad62568532855f 0x8161028de9055d) (w 0xabe43f8dfb0735 0x2342176c5bd0fa1 0x116446b42f184ca 0x2bc4b0441d9b9e))))) (q (q (q (q (w 0x15444ab443382c6 0x33ec3064459863a 0x1d7c18e845905f6 0x116610282a30562) (w 0x163e01984031a8d 0xf344ea460d8cd2 0x299c48a472d8c16 0x29c40a28abb0ac2)) (q (w 0xa4c5a88b2d0e5a 0x24fc66d82050322 0x299400083ab0752 0x27343af846d062a) (w 0x183415182b106ea 0x816201859a828b 0x1464602859711c1 0xcc24282790392))) (q (q (w 0x2a6a149c3a9040a 0x2994140861f0806 0x183415183a90526 0x381c64a8cb88527) (w 0x12161a0858f0502 0x238468485730ac5 0x332407a8c05195a 0xa643af88130db2)) (q (w 0x3d413c8e0481eb 0x3d615182b10392 0x121407a82050065 0x183414983510682) (w 0x8342b340f5828a 0x174c28288e5040b 0x324c30c87330e6e 0x14b420184b911c2)))) (q (q (q (w 0x331c683851b0a3a 0x1b64664861f1962 0xbac18b83150ebe 0xac414c80f505fe) (w 0x3d60a2860d0546 0x184418c8bf108b1 0x3d6306814501ea 0x51624781bd1b7d)) (q (w 0x2adc0d583e319a9 0x284c1b786e90422 0x2fc40a28dbf03a6 0x2bea0e9c3190c22) (w 0x2ca40e981e9094a 0x3d410489d905ee 0x100c50341d38632 0xdd44ed8ab71346))) (q (q (w 0xbdc594814503a6 0xc641048bf113b2 0x163a0e9c0f50c22 0x3d417a89d9028a) (w 0x92c2ab895a828b 0x6c406682b31b92 0x23a46b88b128413 0xa0413f88c102d6)) (q (w 0x82c1a7826f0faa 0x1d1c3758209033a 0xdcc3d884e71066 0x2ca417b82f506a2) (w 0x146456986d91126 0x23cc0d889d9036e 0x33e428f851d1a52 0x6c64778403104e)))))) (q (q (q (q (q (w 0x209c0d88d3d0751 0x3d40a288d10806 0xa0464a414583a6 0x6c42cb88e88363) (w 0x100c649897b11c2 0x14640da851b11a2 0xe7c1a441d3828a 0xc3c334866314e6)) (q (w 0x100c6494209862a 0x84618a830f0c3e 0xd241038403143d 0x74c104821106e2) (w 0x824019814501ea 0x3d607a814503a6 0x33e44f1824b0c09 0x316460e82cf05ea))) (q (q (w 0x18220a2c6450bf6 0x191432481450006 0x6f418a8c5a828b 0x252410b41d384f2) (w 0xc54030825518b6 0x36fa104c279037a 0x37c4108cc17073e 0xe1c1c483830412)) (q (w 0x316a0a2c0f5028a 0x6f418a8c890216 0x18f41c1821104f2 0x360a108c51d070e) (w 0x3324140819d193a 0x5460b80110372 0xc3c66e42938016 0x1a2c0af89d28547)))) (q (q (q (w 0x1ec6e784fd0e0a 0x58c1518ded1512 0x3c46528c1d04fe 0xb3c6f78b9b05f6) (w 0x3d40a2821113c6 0xc3c17a893b09ae 0x4c500840c8547 0xc3c65282a3001a)) (q (w 0xa8c4f185ee8547 0x14742368293061e 0xa4e0a280f50422 0x35842c1858912b5) (w 0x22e20a2c1450526 0x26ec65842938b32 0x22e2151cbc305f2 0x1dc43ef8131135e))) (q (q (w 0x13741518163031a 0x243c07a886b1196 0x25c45c42a3828a 0x4a448784dd0fbe) (w 0xace07a886b0f76 0x1eec159816b0fbd 0xa8e0a288cb0546 0xc5c1d7827f17a5)) (q (w 0x32d2159c6f102c6 0x3144664849b180a 0xacc175cbc31376 0xd06019816305f2) (w 0xbae01982f905d5 0x307c09889af1a25 0x355c62d42f99626 0x9e40de83151912))))) (q (q (q (q (w 0x344c0d887d8862b 0x137417c827f182e 0x6c618a8c151026 0x41417ccd7f0c49) (w 0xbda1a7c30f197e 0x248c07882f985f2 0x13ec382868b061e 0x27e46bf8cf886eb)) (q (w 0xdd61ba830f13a6 0x1ddc09880970e45 0xd3c15183750972 0xcc0a283410362) (w 0x1cc445d437581ea 0x31843f087730262 0x28841758d75031a 0xd040d8837509ba))) (q (q (w 0xbae07a8033028a 0xc3c1c089e31c71 0x5141a082eb0362 0x64a1bac0f50066) (w 0x3d415382f701e2 0x11bc28a4193861e 0x21640ef84270a76 0x24d430a863306d6)) (q (w 0x21a42f4898908e6 0x2d3409284d30326 0x6c415e83750f46 0x1c1434587e910aa) (w 0x1bec4e086f9132e 0x137427d86fd1252 0xa8c1a082eb10da 0x1f1407a8033028a)))) (q (q (q (w 0x29a20c9c0f505d6 0x6c41758193069e 0x3d401981450682 0x2542cf8d6a8327) (w 0xea40c7823714be 0x216418b8951075e 0x6c607a827314d2 0x297c4a28d6b0129)) (q (w 0xea43d1818f046e 0xc5c4a88ca7075e 0x77e3e2885904e6 0x25142698c7f10c9) (w 0x329c1d487a3024a 0xbae3e2885904e6 0x80c2b5857f1c71 0x25142698865081e))) (q (q (w 0x2b144334317824a 0x9540e588631792 0x115c2cf88650406 0xc5c3d1865b0eb2) (w 0x77c3bf82eb05fe 0x265c13988590f8a 0x13740d884fb0df2 0x514151834110da)) (q (w 0x6c607a80330326 0x8c41018c9712b5 0x6cc21282590396 0x38ea0efc273036a) (w 0x9cc2f782550406 0xc5e0e58cb685d7 0x22c21b5c9f913f6 0x113408785c71ac2))))))) (q (q (q (q (q (q (w 0x1be458684fd081e 0x2574341891713ce 0x9cc175807b06d6 0x62c545410f83be) (w 0x1374510845b0cb6 0x1ec0a280f5021e 0x311408741df83be 0x64c0d881df1376)) (q (w 0x43e01981450682 0x72c12a82031189 0x2f24637419384e6 0x64c4618597118e) (w 0x58c4dd82b28327 0x8ec08781928363 0x22ec22a890a8327 0x179c510863709fa))) (q (q (w 0x288427e41df8e6a 0x77c11b85c7089a 0x245c37c86831382 0x192c0d88351194e) (w 0x2d7411682550632 0x34fa0efc19304e6 0x27e2159c44d0b8e 0xbae52f807b147a)) (q (w 0xbac3e28bd110b5 0x1e6a175ca5f00f6 0x1ec17587a31a3e 0x9540e58ca714be) (w 0xc645ae822d0362 0x64c0ef827301ea 0x263c18b8b5e8327 0x187a0c9c19304e6)))) (q (q (q (w 0x64c1408d730d42 0x4240c889a31a86 0x30120d8c107020a 0x69454482a70a1e) (w 0x77e18781cb19f2 0x96404881a90355 0x1a0c35b833d03f2 0x1ebc1a881231586)) (q (w 0x9fc0c68dc10752 0x21740b187d10362 0x74c30f830f01ea 0x48e07881931122) (w 0xeac46b89c51985 0x234411d8c51075e 0x22440e9861f061e 0x35fc666418d8326))) (q (q (w 0x63409182f717ca 0x22440e9861f061e 0xc3c17c41238326 0x6a614088f6831b) (w 0x23344648c3f1311 0x11a459782a3021e 0x12a425281051442 0xea41a8838105b2)) (q (w 0x48c11d81a9183a 0x6c60b1818d061e 0x17c731805702a9 0x6ac0a2855903be) (w 0x129408489f5034a 0xb341a78191095a 0x2714652828104fe 0x72c5008b6919f2))))) (q (q (q (q (w 0x6bc091818d0362 0x6a202bc30f036e 0x15c1d783ab138a 0x122202bc1b7061e) (w 0x8441c88dc101de 0x36fc23682790412 0x426308831917e2 0x51408783150d3d)) (q (w 0x64c11d80f50212 0x15e2c780570246 0x3d60b18e0f01e5 0x4260f28a2d14e5) (w 0xea2087c3e3113d 0x96465c81ff0256 0x390c2e78d9c8247 0x1adc4f389c10676))) (q (q (w 0x13744ae81310d06 0x1ec2268b54828b 0x6363d585c702ab 0x1b120c9c2310b8d) (w 0xf0455141a59582 0x30ca0d4c19f0346 0x154c59941b18366 0x77e28e8b6283a7)) (q (w 0x302a104c4e3045d 0xc4407e4211840e 0x8be009826e81fb 0x17c2137c00d0819) (w 0x5bc36742a386e6 0xbae29f820482df 0x1c6a17cc3e30a71 0x273462f430f992a)))) (q (q (q (w 0xc5e0ba89ae862b 0x1a6218cc1b9071d 0x35470d4197832e 0x77628981dc81ab) (w 0x19e206dc34501b5 0x6dc2aa434189c6 0x2c60c480b0868b 0x80c2bf896b125d)) (q (w 0x9be009826e869f 0x2aa175c21105d5 0x247c0ae40ab8366 0xc9c190800a86d7) (w 0xdf41bc8cc886eb 0xe460ca811e871f 0x16fa1cfca570f85 0x24d2201cd750316))) (q (q (w 0x4a43d7440d8612 0xb6c6488010884b 0x116672287e088ab 0x116e3788c790f15) (w 0x231404b859f05dd 0x11b6092809685df 0xf6c22a820317fd 0x43c1138509134e)) (q (w 0x89e2fa85f71922 0x1d7c237ca450509 0x1c4c2ed837b1896 0x89c3d98d931762) (w 0xcc2d185990bee 0x2bb2242cc910b4e 0xdec1f5875f19fe 0x2ec43898a950596)))))) (q (q (q (q (q (w 0x23dc3d98d93041a 0x12262d380330b46 0x1424253832307d5 0xcc2428489167e) (w 0x1d7a1f5cc910b4e 0x8d467b84859276 0x29144f2825907fa 0x14cc0d081c1041e)) (q (w 0x11e42f081651262 0x2cfc284847d094e 0x6860858c910006 0x37646c98131012d) (w 0x168c6e38d7f0556 0x122647b85a70066 0x1672237c46f1895 0x234c0b18dd914f6))) (q (q (w 0x25944d5844e891f 0x211c56e81bb060e 0xac427c82550532 0x1ecc6c9820d1762) (w 0x25c23681210262 0xcc6e3827d091e 0x168c46988f70b4e 0x4c45d88d928563)) (q (w 0xc841d744e78242 0x37642ce84f98502 0x1224273809702c6 0x23f426e82b11a6e) (w 0x230c4698a551792 0x42c0d088fb11ee 0xcc2d18dc70006 0xb641ee410b8b4e)))) (q (q (q (w 0x34dc0b18dd90ed2 0x371c1588097062e 0x168c44b88d311ee 0xac62b8e0a8a0b) (w 0x1dec04a85d91622 0x113421685b90a6a 0x1afc2478c4112da 0x15ec2fc845504fa)) (q (w 0x179c6488003169e 0x139a289c89711a6 0xac42828d37059e 0x2f2428988fd09ba) (w 0x23dc46188d3112e 0xcc2d18dc711f6 0x32b2158c10b0b4e 0x24c410789e507fa))) (q (q (w 0x355c23e84a70356 0x6cc2fe85fb0762 0xec628481651922 0x318c22a854715d5) (w 0x5c41848b948a0b 0x32c05382990f26 0x129c36e80950bca 0x1ec42584ad0946)) (q (w 0x1dec62d853300c2 0x2bac0e0824303de 0x169c01981651b8e 0x1242289c599113e) (w 0xbac61b85dd1aa2 0x141422a8c050406 0x144c46b42eb8a12 0xec4282890905d6))))) (q (q (q (q (w 0x166408582b10a12 0x682085c5a70066 0x2a7c22a4227844e 0xac62ef8c63093e) (w 0x1544313819b0b85 0x322c2b5419b84fa 0x80c1a782770b8e 0x66c22a42eb8afe)) (q (w 0x37620cdc2eb0562 0x139c24f80971aee 0x13740cd84890bc6 0x371c0018a5511fa) (w 0x89c46988c311ee 0x16642d380330216 0x4c41f5419b8b46 0x137404b846d0242))) (q (q (w 0x17cc22a88fd091e 0x234c175819b0bee 0x42c11388f71186 0xcc2d185991b8e) (w 0x26ec3da410b8b4e 0x66e0b18d2302d6 0x4c4432837b1835 0x226c462809705de)) (q (w 0x169c01982770b3e 0x2cec3da42279c76 0x66c113863109be 0x38ec2d3803304ee) (w 0x2d7c2cf889b118a 0x258c6db83da8337 0xf9463b80610b0e 0x7042e1817907c2)))) (q (q (q (w 0x5e62a3827d13d6 0x348c113c4df08d9 0x191c1c583830f6a 0x372158c59f0bf6) (w 0x484098886506ee 0x169c019809705de 0xbbe2cf88e5118a 0x348c07ac4f901e9)) (q (w 0xac431882ef02c6 0x2d7c0cd81791a12 0x22c446288e51136 0x167c019810b1c76) (w 0x42e6e380030b4e 0x3d60b180f51285 0x11c42928d2d0d79 0xdbc2348df310b2))) (q (q (w 0x13c2158c28106a2 0x1c8c17f82ef9492 0xec15885a10752 0xa0461285350a86) (w 0x353c01988b11c76 0x1342158ce3509ba 0x28b4090834f9012 0x18412d821700f6)) (q (w 0x1784238852504aa 0x85e16a82c90bc6 0x484092836301b9 0x2a1c2f140dd915e) (w 0xd3c34284711252 0x28dc0ce43e182ba 0x96c1058525039a 0x3741f0807b04b2)))))))) (q (q (q (q (q (q (q (w 0x3d44548dc70556 0x222445781791a26 0x14d40858d4f0066 0x22c471d85430076) (w 0xfae6d286c487c3 0xfcc1f08e6510b1 0x30942a182171876 0xac44398e3509ba)) (q (w 0x22c40bc8d1301ea 0xcc71d8889115e 0x371c45488ab1a9e 0xfac5bd42178216) (w 0x6941cd43e186b2 0x265c24685e2834b 0xe742c586c30bce 0x150c2dd803b07e6))) (q (q (w 0x27c0b28ceb109a 0x276c0bd824b049a 0x6941a880c30692 0xf8442c82ab01ba) (w 0xac4439821704be 0x22a46e38e3509ba 0x5e468980f51156 0xcc44488af1162)) (q (w 0x30e0858e3b1a9e 0x137c24383f3145d 0x2164439869719f2 0xe0c168849f0f56) (w 0x178c1a8838b06f2 0x30c2fd893b0c8e 0x22a40018d1301ea 0x22bc45881791156)))) (q (q (q (w 0xcc71d810b1112 0x1ec5aa40c39a9e 0x171c0aa8a5e82f3 0x2cec2c487ab0c92) (w 0x9620aac2771112 0x13f403d844d0326 0x9dc34186fb12ba 0xcfc279863282f7)) (q (w 0x2c34238855f0aba 0x1adc4f389c11c86 0x5ee26e813102f6 0x9641bd82370319) (w 0x9dc44481ff1836 0x5ac4f687aa831b 0x21640bd81631286 0x30c0aa8e35031a))) (q (q (w 0x38ec6a788b30066 0x22ac4548dc70006 0x37cc2d040c38216 0x7a40ef85610f0e) (w 0x96c2e485c71a76 0x15c140883d04b2 0xb8417b883c82ab 0x554439839905fe)) (q (w 0x13f403d80f1089a 0x1a0c37d895d1246 0xd7c14c8da50d8a 0x1fcc4568887162a) (w 0x1dea0aac16b09be 0x1afc620844d02f2 0x22ec5a7845504fa 0x55617588a902aa))))) (q (q (q (q (w 0x7e47278db90679 0x15ac2dc83510712 0x29542bd85f90c92 0x5e609888af1112) (w 0x5ee1ac8e4d12bd 0x1be41a8898709f9 0x137434189171b4a 0x1e1c53d8454831b)) (q (w 0x25744b7816301ea 0xa0441e818d0327 0x22ec0bd887300ae 0x22a422686ef02f2) (w 0x5e603d82eb1156 0xbac45581931151 0x1d7a0c6c057107a 0xea42f181f31afe))) (q (q (w 0x18cc1a884710bce 0x279c4e08da51c86 0x171c2b8818d0d06 0x5ec43982810b92) (w 0x22bc45588a909ba 0x1afc22a417b85d6 0x5e40bd88bb169e 0x3520bcc2eb00f6)) (q (w 0x183c24883d10872 0x6fc3468495033a 0x15840de81c103ca 0x96c2e18c41041e) (w 0x115413e877b04b2 0x1eac0bc82eb1112 0x30c42c88ab02aa 0x3560018dc70216)))) (q (q (q (w 0x11c44398bed0bc5 0x390c1a883590532 0x19844cb8da5067e 0x4c438286f90df6) (w 0x35dc391417b89ba 0x18e20c6c4b11aea 0x63443983591c3e 0x13c422685c70ae2)) (q (w 0x9640fc817b09fa 0x21ca0bdc4dd0262 0x5ec12f828107c2 0x3545a780f51176) (w 0x21640aa87ab02f2 0x22ac4548dc70006 0x69206ac0c30216 0x11f44398ae704be))) (q (q (w 0x178c26e835106de 0x37445d8bb10692 0x2d3c07a82ab157a 0x22246e38003035e) (w 0xbac08588ab1152 0x37606180d5041a 0xdcc3a389430db5 0x2d5426e87ab0c72)) (q (w 0x31042b8844d1176 0x1ec1a885c30b92 0xa1432c8cd3029e 0x37422a827d1806) (w 0x371c17580d5041a 0x42c45588a91112 0x164c04c40d58186 0x11f44d38b0f07aa)))))) (q (q (q (q (q (w 0x17743fa820314e6 0x14240b2810b115e 0x37606180d511ee 0x3d65228cf704b1) (w 0x23dc28480dd041e 0x1e1a06ec0c301aa 0x58406580f70236 0x17945f0835103f2)) (q (w 0x19244f2807b107a 0x4c425684a3094e 0x1dec0fa81ef1876 0x90c42c85330d1e) (w 0x115423781c115d6 0x371c00180dd186e 0x142408588a91112 0x30c06a88f70342))) (q (q (w 0x32c2fb83b08197 0x30c06a88f70342 0xc244d0883c8197 0x1c8c58789350952) (w 0x17dc2fe82cf1172 0x43c381710bce 0x13746e885091b8e 0xcc6f48b4f1176)) (q (w 0x22a400180c30196 0x3282001c10b1156 0x11e4155893107fa 0xc59f85e1094e) (w 0x37a408588890366 0x32c0198dd10a12 0x10b458b40038186 0x151c1fe8bff1a26)))) (q (q (q (w 0x129c23c893107b6 0x142408588af1112 0x37a40618dd10586 0x35600180cb0066) (w 0x10b42e38a0f0b81 0x14da06ecbff0afa 0x22ec2fa84dd0e46 0x26471183db0ae2)) (q (w 0x3542ef85e701ba 0x5c428482c30006 0xcc3c38dd11bd2 0x22bc06180cb0002) (w 0x42c44488a91156 0x3dc41f40039b8e 0x1640ab40c38f12 0x10202cc13d0272))) (q (q (w 0x32e08d8119031e 0x2f2a06ac18b1375 0x2162085caeb03de 0x4e63e688a90262) (w 0x2dca0aac5d10c85 0x17c09e40f581ea 0x24007809482af 0x5e600080f282c3)) (q (w 0x342a0bdcd7d1145 0x32120c6c001020a 0x220a0c9c16302a6 0xe7c3ef419d856e) (w 0x69614588348343 0x212c43f83071211 0x37606e8e22837f 0x58c32d89bb02f1))))) (q (q (q (q (w 0x79613d8c4882f3 0x26ca0fac0ff1b29 0x15846d942179266 0xf0c0de8e0718b6) (w 0x128c31541bd84fa 0x3fc06b41498292 0x16602c815081af 0x1c72145cbdb1151)) (q (w 0x35d40b342ab84fa 0xd6429e42b181e6 0x15940ef856e856f 0x137452a888483bf) (w 0x25446f642c389ae 0x7da07ec31101fa 0x2e620fbc1c104fa 0x1d92170c4931226))) (q (q (w 0x5fc3d7887702fa 0x58c53d896082fb 0xd7e107864082ff 0xe7e3bb830d0fbd) (w 0x307a0bfc17f01e5 0x2b21d8c27504f6 0x1ba056c0930072 0xd643e2406f8536)) (q (w 0x291c48143e18f8e 0x45a1f5c87d1092 0xd22169c11d05a6 0x1e8a1fec34d0dc2) (w 0x347442d81251672 0x10e634880b6885b 0x11a63d5835710e5 0x40603d808d0201)))) (q (q (q (w 0x1adc66b8b2514c5 0x11c634286af0d06 0x99e689845504cd 0x159a195c2d50655) (w 0x11e62e185c7096a 0x10f663a843d1561 0x1fb223ec3f1017d 0xcf2243c0ff0206)) (q (w 0x2d6471144899656 0x5cc3ed448d8af6 0x25e2247c87f0eda 0x325c12d44918842) (w 0x12a609884d4893f 0x12d626b84dd1965 0x3522242c9b50909 0x1bda0dec213037a))) (q (q (w 0x1c4a0b4c7ed02d2 0x29da273cbb117ba 0x2ecc2b344f1835e 0x16bc2da8b6089e7) (w 0x1d146648bf889f3 0xe041c280148a0b 0xe8e1d18cb88a27 0x6b40ff82f9024d)) (q (w 0x28940c583fc85f3 0x333c1b8892f05f2 0x15c61281ff0aee 0x25402f834c85f3) (w 0xdc412a892f0052 0x168460b402983fe 0x22c21b8cc950746 0xa41b88519931a))))))) (q (q (q (q (q (q (w 0x133e26783ac8053 0xa63178c950052 0x96c0e68e2d07bd 0x4cc090815d00f6) (w 0x1be46478b5e8a6f 0x155c4fd8537122e 0x2c7c59181f3144a 0x15c01483331afe)) (q (w 0xbe41b989e303e6 0x12e417745378c5e 0xa429b819085df 0x7fc095402982c6) (w 0x150c1d1812713c6 0x325402b802916ee 0x305a014c62f05f2 0xebc546857703e6))) (q (q (w 0x2fdc46c4191992a 0x27745c78bc10d0a 0x21043c588db1412 0x14de11d87d10f5e) (w 0x1dd42c8859f0e45 0x14e601d82ef0f22 0x3dc12a81bb0cf9 0x21043c58a090a6e)) (q (w 0xb540fd85390fa2 0x15c0958c170aae 0x12ac0b18535192a 0xe8417f8029031e) (w 0x18bc17c81f30322 0x28942a1814e8743 0x63c02b83a103fe 0x18bc17c81910052)))) (q (q (q (w 0x278c28c83a28053 0x18bc17c81910052 0x150c4584029992a 0x135c5a78dbc831f) (w 0x13cc67b89108323 0x98c41742f9841a 0xa6140802884c7 0xb60168027129d)) (q (w 0x10f43f2824b04d5 0x1a7438b426b8afa 0x106a0fec1fd0af2 0x134c110804b00da) (w 0x1adc4f38143067a 0x83455e404b8cf6 0x886233842080db 0x303c3dc80d50491))) (q (q (w 0x5ac0ba87951102 0x98c0b1817102ee 0xcf626e88c88493 0x4c43dc85b310d1) (w 0xe8613188eb024a 0x9dc134c269120d 0x15fc23c43a384c6 0x168c101890711f2)) (q (w 0x98c45b89010b32 0xe821d1c3a30837 0x1c4c10688f91796 0x21a445b89010b46) (w 0x232409082630262 0x143c125852c8743 0x2402210c713069a 0x1ee443483770e26))))) (q (q (q (q (w 0x48413181250262 0x98c13e86d91192 0xe8613483a10746 0xe8e47c85a3116d) (w 0x15ec6c08b4f1a91 0x25c26b84dd121a 0xe8447582491192 0x241c20d89010746)) (q (w 0x92646c88b70b32 0x135c5a7833d1219 0xa0c3b783a1062e 0x98c13b827d0db2) (w 0x240445b88d90492 0xb244df424984d2 0x92612487dc84c7 0x29ea134c37f19a5))) (q (q (w 0x884385433d8316 0x6bc1b782968443 0x7bc56a43a18466 0x106e0e68cd88747) (w 0x88c02a842703f9 0x1b0c4cb82b709a6 0x30b4610405596f6 0x1cac32c827719f2)) (q (w 0x72c12a805710f2 0x7f602b820d13ae 0xa5c2dd84ad13e9 0x26fc02b856b1b52) (w 0x33e461881cb04aa 0x1fb44fb80630122 0x88e4df810700ae 0x21c4111820f013d)))) (q (q (q (w 0x88e5ad80570396 0x9545fa81f30401 0x8060e580571876 0x25c4610823513c9) (w 0x1424153820103de 0x72c02b88791856 0x16ec2b442018446 0xa940d5835f00c6)) (q (w 0x25ec0b28cf50ebe 0x72c02b887910e2 0x7f410081d50446 0x17a468a406393ee) (w 0x5b4441888502be 0x1e040ec87d30eb6 0x2f7c082835f0122 0x2d9464c87c701e2))) (q (q (w 0xa9416782cb0592 0x72c43c88710ebe 0x80412482230532 0x5b603d805703fa) (w 0x140c0b6827713ad 0x75402b89f700c6 0x2d92031c1fd0402 0x83c4b882a5057e)) (q (w 0x15c43c81d500c6 0x80411181fd0396 0x16640de887e80c7 0x1d7c58088730ac2) (w 0x95403082c90406 0x7f411180631876 0x15c40c81cb10f2 0x5b602b8e2700c7)))))) (q (q (q (q (q (w 0x1e4a0dec1290f49 0x34bc19c41fd8b32 0xa6c359866117e6 0x88e26e8e288403) (w 0xa9626c84db1391 0x3bc32d8d9b1a0d 0x1d5c041883c854f 0x1dc404188b8857f)) (q (w 0xf0c1df8c4c859f 0x12ae28f8d348673 0x922238c47102b5 0x175418a44d98006) (w 0x1b9c44b44f38b8e 0x147e5b68b8a8a33 0x172a29bc9b10331 0x25b41028c8b0a4a))) (q (q (w 0x166401d89091446 0xd34119823704aa 0x322c35f42059172 0x9c229cc5c5071e) (w 0x138415e8639044a 0x76c29c890f0726 0x270436182c70736 0xbac1a88683122e)) (q (w 0x1ec669815d1196 0xa4c48489370506 0x2034476888305fa 0x83404e823b1146) (w 0xa4e09087df0f76 0x334c5d480030dbd 0xe451829304fe 0x2eec70b82051961)))) (q (q (q (w 0x19647364205841a 0x83445c8e17040a 0x23bc3958e6c840b 0x1cc446d42939172) (w 0x1bb43cb811b0962 0x16644848d7f1106 0x213c5bf83a5059a 0x83445c8c290526)) (q (w 0x1dc43ef802d0532 0x24c01580231c2e 0x3446698703049e 0x484451807b0686) (w 0xdaa011c20500be 0x3044015c88302e6 0x584573825f0742 0x23bc03d87df012a))) (q (q (w 0x81402f81211146 0x834011834906a2 0xc625402d8ee2 0x24c38181330007) (w 0xb6102805f005a 0x24c14182410005 0xb4102805f1146 0x97c140802a8007)) (q (w 0xc3b8816115ce 0x484451807b005a 0x834011834906a2 0x3f2001c2050fbe) (w 0x2ec40194023841e 0x22a470c88588057 0x32a2016c5a71176 0x3bc1538171167a))))) (q (q (q (q (w 0x58c37880f302f2 0x9ec70983b081df 0x9dc65b411b84ea 0x115c4c881988267) (w 0x1ae048806a82e7 0x81601a828b1269 0x1f4a127c6ad067d 0xab43ef42938bce)) (q (w 0xab62e682ba854f 0x181a15dc5090491 0x173430542fd8b9a 0xdae2e6850e8687) (w 0x14321c9c5cd0e3d 0x173454843a18b9a 0x14262e68b6e8763 0x2f62286c5cd1641))) (q (q (w 0x1734506450f8b9a 0x14ee62382488a73 0x92229ec5cd19c9 0x17345d0453f8e12) (w 0x15566cf82488aa7 0x2bca27bc4f70491 0x388412445578b9a 0xd62e680348abb)) (q (w 0x752055c5cd0155 0x17341d241d58b9a 0x157e2e68b7e874b 0x1b422b1c5cd0dbd) (w 0x30ac12445698b9a 0x6a60d482488ae7 0x6c22bbc5cd1609 0x173421041b18b9a)))) (q (q (q (w 0x9265cb82488843 0x1d6a102c5cd0409 0x11dc43345799bd6 0xf9c1ff83fa88ef) (w 0xc1c1b443fb895e 0x63e0c78e3a86d3 0x21cc1f980350c2d 0x9ec13a801087ff)) (q (w 0x191c2c38b9c8b17 0x114a0dbc1b70c92 0x54a2c7c3950b3e 0x18d2064c0c9027a) (w 0x71c29841538ae2 0x5c43e141c787ca 0x21022c8c77d1082 0x164e3d087c302d6))) (q (q (w 0x117c0348bbf17f5 0x26ec53d882480d3 0x117e2c981631aea 0x422f831f106d) (w 0xaec17c431f8b22 0x231426f8e3e85f3 0x5c087826e8b23 0xdf429e426f8b56)) (q (w 0xe34642453d8366 0x14e426c4593870e 0x166e6ed88908b2f 0x32122c9c5930b2d) (w 0x165e2c9838d09c6 0x2ff4000832f0801 0x9bc59d83db04ee 0x6d40d681b30b1a))))))))) (q (q (q (q (q (q (q (q (w 0x162432285ff09c6 0x13bc14486e484df 0x19142ff826f02fa 0x138c2c482df0c92) (w 0x34820bec5970b26 0x9be0d68c7504ee 0xcbe1d0848d1161 0xe342c4853b0472)) (q (w 0xcbc29d44018826 0x322a197c38d0b12 0x2aa46d481d1000e 0x9bc450827706d6) (w 0x100419783e318ea 0x14ec0da81ad05be 0x1e209838d0b12 0x1364003838d0a71))) (q (q (w 0xcbe1e584ee800f 0xcbc1e783150b8d 0x16243248645092e 0xc560038387050e) (w 0x49e0d681ff024d 0xdf468c84410065 0xcbe4318897186a 0x9dc631812718c9)) (q (w 0xb7c19785a50066 0x318c45841278742 0x63a197c5a50066 0x141c47d85c30ab6) (w 0xc04181830704be 0x1c94361879d0736 0xd5c53186b90d6a 0x1ecc43d87ff11be)))) (q (q (q (w 0x86c317832f177a 0xc54003817d0b12 0x49e093829b0742 0x19220dec1bd10e9) (w 0x372c1b58491079e 0x16240da826f0a86 0x135c27e885c836b 0x1bac30b85e70c86)) (q (w 0xe6436386cb1252 0x14d443581a510a6 0x109445e421b8b86 0x1ad43758a6309fa) (w 0x363a137c6c30d96 0x21d43d284fd0252 0xcbe1378399082a 0xe5c18381291195))) (q (q (w 0x1c143308a63037a 0xb7c19789c309fa 0x7c4226821b09ae 0x14f429c83510466) (w 0xc540938007036a 0x4a616f858902fa 0x21cc0decb1d0c2d 0xc6a197c4531172)) (q (w 0x298c71186b90a06 0xa6c56b8d390336 0x8cc0f8844d0436 0xc5429e853906a2) (w 0x6d4286858902fa 0x179c16f8007024e 0x179c197812902aa 0x170c29a812902aa))))) (q (q (q (q (w 0x6d429c83510466 0x5f42c482df024e 0x6f2003c315000e 0x1c26c4127860e) (w 0x4a61588960800f 0x55600680130b35 0xfc0bec017042d 0x58c00b88a109d6)) (q (w 0x6d614a896105e2 0x6f614480730171 0x102419083270029 0x3344e681f1802e) (w 0x3cc03b80e1029a 0x138c1c48593099a 0x3c0b184eb036a 0x1f540b587b0819b))) (q (q (w 0xfc38c41b591a2 0x85e14885b907b6 0x85c07f80e503e1 0x3c00b807901cb) (w 0x161c21d85c683e3 0x7c422d421b8522 0x58c0b3821b036a 0x33464284e30b26)) (q (w 0x1f4407286f083e3 0x6d410d807903e2 0x32140b384e30b26 0x58c00b800f019a) (w 0xdd401c811e819b 0xc84193801081cb 0x47c1c18d988023 0x39436a8011074e)))) (q (q (q (w 0x10e2072c4930932 0x16e41ed8217007e 0x1f2c3e886f101ca 0x86c14881b5019a) (w 0x138c2c9816302ce 0x441d740e5990a 0x268c0b586f683e3 0xc2c013843e8513)) (q (w 0xa240068039042e 0x39422d81f100f2 0x138c148821b0b26 0x58c6428167036a) (w 0x5d400c4079819a 0xa341d340199346 0x3a400c83750016 0x4f41ee8077029a))) (q (q (w 0xe2427580cd02c6 0x164c31780790546 0x441d5401989c6 0x1e41c481630032) (w 0x1882008c4e30b26 0x660b180790712 0x130c35340118022 0x52c0388ddb004e)) (q (w 0x3340b18c0d016e 0x258414a803f00f2 0x1de2618294804f 0x1dc08f8de518b1) (w 0xa3c0198c2101d2 0x6f40bb80270506 0x1e44b08295007e 0x40c4d1402782c6)))))) (q (q (q (q (q (w 0x3960a58071022e 0x534081802f02ad 0x187c1c580e905a6 0x39460680b1051e) (w 0x58c14a803f037a 0xf6c4b085b9004e 0x13a427580cd02aa 0xf6c261801100f2)) (q (w 0x334008829502aa 0x4603c84eb09d2 0x1f2c275807707b5 0x9e008807909d2) (w 0x1c462a84f50135 0xbe05c80b70296 0xcc5c98de718b1 0x9c017828318da))) (q (q (w 0x258414a85b9007e 0x1f2c1ed80cd02c6 0x1e427484eb0022 0xbe6ba8b02804f) (w 0x7c41d383750da9 0xe2400c8593005e 0x58c008802709c6 0x2732008c079019a)) (q (w 0x4446882650712 0x29ec60f401180f2 0x9e37887d08033 0xbe1e485590a31) (w 0x13fa03bc32902d9 0xb5428240798d56 0x9f413b823f160e 0x106c0d18c4a8137)))) (q (q (q (w 0x2de18383988163 0xec205cc33919a5 0x22ba066c3d10a92 0x11aa072c0330b4e) (w 0xf4c2e08c950506 0x39428e851b07ae 0x39472b88e881cb 0x47e1b983ac81cb)) (q (w 0x4c4531899b09a9 0x52e07286a2827b 0x55e07280d5182d 0x24ca0dac0e507b5) (w 0x3944a641bd81ca 0x56072801483e3 0x1422005c0e50015 0x3945b6421781ca))) (q (q (w 0x99607284c68437 0x1d7a144c0e51141 0x39460b428d81ca 0xa460728cca851f) (w 0x32e2151c0e5192d 0x39457042b181ca 0xc2e0728d4885e3 0x26e218ac0e514e5)) (q (w 0x3942dc431b81ca 0x33e07280ce8643 0xc62129c0e504a5 0x394095431981ca) (w 0xc9e07285b28257 0x25c2194c0e50b7d 0x394204432f81ca 0xd06072834086af))))) (q (q (q (q (w 0x1d12091c0e50245 0x394084437581ca 0xdf607284028213 0xaaa170c0e505c1) (w 0x39406e42ab81ca 0xe1e07284ce81bb 0x144a1c6c0e50a09 0x39424f439781ca)) (q (w 0x8860728220874f 0x162a1d5c0e50a3d 0x39403443b181ca 0x5f6072817c80d3) (w 0x44a04dc0e50135 0x396215811108fa 0x62c06a8d750031 0x2af4616862c8033))) (q (q (w 0xf462cf8886879f 0x35d41408a7b02ad 0x5dc0b8886f0f06 0x35d40ab43d382c6) (w 0x329a0abc281067a 0xcf6140823d144a 0x115c72c86870895 0xf5e1db83b50106)) (q (w 0x2abc5e585610485 0x205c1c0828f0a8e 0xcf41eb875d0306 0xb7c14081570f06) (w 0xcf644383d11132 0x151c5e58cc115d5 0xf5e19380b88703 0x92426b8acf1115)))) (q (q (q (w 0x9f42f3830b0c92 0x1c11087d30af6 0x1e1dc83bb076e 0x20c22b86e30895) (w 0xa0c1cd875d0d86 0x9261db83b504be 0xee41db83651115 0x222c098822286cb)) (q (w 0x9241b2810103f2 0xf4c44383b706b2 0x1c452833d10de 0x222a124c3d11132) (w 0x4843ae831709ba 0x215405c87130506 0x226400388a50492 0x1152003c88707a2))) (q (q (w 0xbac10683770cb2 0x92409e88548493 0x22641dc83b709b2 0x223c003835107a2) (w 0x89c44540079116 0x221c00387a702d6 0x169c40d4007911e 0x2152003c887000e)) (q (w 0x4f61d9844f16f2 0x2dc12f83510441 0x49a113c307073a 0x14d41a882890a2e) (w 0x15ec2e1822108ce 0x9262d38886824f 0xcf61dc83b70951 0x221a003c0070f91))))))) (q (q (q (q (q (q (w 0x1c1b2c8950b46 0x42c1ba8c9c800f 0x8342aa853f186a 0x221a085c2bb05f2) (w 0x1e003889d0b32 0x222a15dc57f1b4d 0x151c1488855067a 0xf4444c81330f92)) (q (w 0x92440d83650396 0x1d72099c0071072 0x30ec07882830332 0x21bc3e4817717ca) (w 0x223c003883900ae 0x3104452419986ca 0xbfc164813d0556 0x166444e81330332))) (q (q (w 0x15c43787c902ee 0x206c44780071072 0x221c1e888990492 0x1c9c366868b0de6) (w 0xeec14c85d70e52 0x280a099c4d90772 0x1844fb825f00f6 0x2d6c08386c1041e)) (q (w 0x26fc67c80f105fe 0x21bc3e481770266 0x20e40e5888f00ae 0xd94124881b000e) (w 0x3712003c3d11132 0x136202dc06500b6 0x1a1435782e90536 0x1e0441b80f70bda)))) (q (q (q (w 0x1dc56e4065852a 0x196429887500ca 0x226044812f02b9 0x572083c3771ad1) (w 0x7244334133924e 0xe6c06d8ada827b 0xbfc36182f505f6 0x97c0ae8133122e)) (q (w 0x8344a7825500f6 0x72c500823b02da 0x14f41bc830a81b7 0x15ec6c0822118ea) (w 0x66630181b482db 0xc62124c30f07f5 0x8341428c391776 0x1f2c72d8784850b))) (q (q (w 0x37441b088f68557 0x61c492846085d3 0x101c083828c830f 0x41e1a5834d1872) (w 0x1eca17ac48d169d 0x237c3ff87d7162a 0xbe600388d311fa 0xbee6258a410a1d)) (q (w 0xe842d388b10066 0x37617a80dc867b 0x25c2ce81571bb1 0x137417c87d70262) (w 0x218c14d80dd11ea 0x22c447b833d0066 0x230c1d088470b4e 0xb944db815a85eb))))) (q (q (q (q (w 0x2b941be83a485f3 0xcf61b9805709b2 0x143c5dd837b05b5 0x106c30e8563069a) (w 0x157a16dc1c9041a 0x21fa1b0c37b040e 0x1a0431c436584fe 0x1f6c0c08dfb02ba)) (q (w 0x10c428a437b9216 0xece0a182c506fb 0x19ec6fd880706f6 0x2ab40ed86831382) (w 0x1b0c15787b71216 0xe543ed815d122e 0x1b0c157837b044a 0x1f6c1ca815d122e))) (q (q (w 0x8a432a8714844b 0x31400f842700a2 0x2d3426981430c72 0x265c33d89c102b6) (w 0x138436186c5122e 0x3145a34229800e 0x3162708b4d09a6 0x265c33f873f0765)) (q (w 0x31627080c50dea 0x134c05e8429139d 0x19fc4cb81430282 0x31431c87490e7e) (w 0xdf431c40bd89c2 0x19ec4e08143058a 0x21c05e815b0d06 0xcc130808d0116)))) (q (q (q (w 0xabc0ed825f14a2 0x89403d8229155a 0x201c4858dfb09c2 0x1edc3ed855b072a) (w 0x26fc0194087918e 0x23fc2d3802a8117 0x23dc6f4808a8057 0xd1c14d82f88117)) (q (w 0x1c32a408d90ce 0x3160038656817b 0x1b4a0a0c007078d 0x1c4e441db800e) (w 0x8a60038692844b 0x2bfa130c0070c99 0x1c58a42af800e 0xdee0038d78858b))) (q (q (w 0x2fa063c007018d 0x1c25d40bf800e 0xe560038be286fb 0x392152c0070549) (w 0x38040434007800e 0x5dc3ed40878fb6 0x15c03b40e590fe 0x9e22d802680ef)) (q (w 0x11b20b9c17502e5 0x6cc1b0416b82d6 0x22140bc8e6686c3 0x5dc60087730f32) (w 0x23743f0817502e2 0xece130822482eb 0xa7617285eb053a 0xc9431480cd0331)))))) (q (q (q (q (q (w 0xbcc19d40cd84ca 0x245c35b86c30732 0x1f6a0ccc15d0d06 0x219c1a9865306f6) (w 0x6d2132c80711ce 0x343c2ff849b03a6 0xe436e41d3913e 0x62408c811d01c2)) (q (w 0x3ac1a184d8823b 0xcac198803d022e 0x126a08ec189023a 0xdec074865303ae) (w 0x474007804500b2 0x3c440388e70312 0x3dc3c9864703a6 0x65a08ec7db1096))) (q (q (w 0x298c19f835306aa 0xa6c0ae86830d6e 0x70410782548313 0x62404188b4832f) (w 0xab467c884b068e 0x3c2ad88e710ce 0x6bc43f823b008a 0x1db40f587db03ae)) (q (w 0x7bc2b9827b091e 0x15da0c4c1c1032e 0x6244a781c900be 0x7040cb81ef0ae6) (w 0xe720c4c20f001e 0x24240df89651356 0x10d414c8793068a 0x33240dd85250692)))) (q (q (q (w 0x253c12f8da9071e 0x29043ed8181010e 0x4d4033805f045e 0x724425810b0aee) (w 0x21fc107800f113e 0x36341cd405f8312 0x11dc603818100cf 0xa5a043c86710fe)) (q (w 0xd1c531406b80d6 0x235a085c8670d6a 0x42c361839b02ee 0x212c12f887f0fb6) (w 0x3a46e2410b80be 0x9b413241358762 0x4d43b6848f0a6e 0xa6c022805d116a))) (q (q (w 0x219c1aa8351010e 0x21fc3ed84350f26 0x36a4035418184be 0x245c593406b841e) (w 0x22d4361876d091e 0x1740c08347026a 0x10d41a8879300d6 0x1f6c0c4887f0216)) (q (w 0x17c425825f010e 0xc1407b808c80bb 0x120c1118d4280bf 0x168c0448449018a) (w 0x3e40ae801f0536 0x201c10e88b502b6 0x2dc35c8725118e 0x1ad436183990602))))) (q (q (q (q (w 0x19c53186bb0cbe 0xdea035c34710ce 0x1ac329827100fa 0xe6412283030602) (w 0x197c361815d02b6 0x298c03386bb0d6a 0xd1c433880711ce 0x6c26d80be80d7)) (q (w 0x44427d84ff07e2 0x1ac433a86eb0226 0x2e5417282f9009a 0x1a026c0f702e2) (w 0x13ec27f801b025e 0x1bac089815b12de 0x3dc0b886750cbe 0x136c2e78acc800f))) (q (q (w 0x9840a082a1025e 0x37c33786710d4a 0xfdc00e80c10916 0xb040b881130222) (w 0xfbc14e80c68037 0x13fc097802109b6 0x1c140ad896f09f6 0x6c3398677122e)) (q (w 0x28cc30d82e70582 0x13400387390d62 0x1e25c817101ee 0x6e45c83090f0d) (w 0x33f454b856115d5 0xebc546833303e6 0xcc3c8878f0502 0x762d3859f0b46)))) (q (q (q (w 0xe5a010c28306c9 0x27e44fd81830702 0x9fc12d8c5513a6 0x60c0e08aee809b) (w 0x9c02689d313f2 0x5c4086829501e6 0x1fd2026c1710c46 0x24c20540878ca2)) (q (w 0x214c0bb87c4811b 0x1f840bb88848127 0x15bc2948254817f 0x18cc20882ae8183) (w 0x1bac39f8ac9053e 0xcfc35d86b50de6 0x6742f480c103f2 0xa6c15d8015064a))) (q (q (w 0x12bc26c8119007a 0x3fc25f847b02fa 0x3ac23f83d502c6 0xa0c728892b030a) (w 0xc7c26e896101ca 0xd643e380630262 0xa0c11080bf06ba 0x37640728e510066)) (q (w 0x168c2cc859f0b4e 0x3c20f8d3312c2 0x18e1a8809307aa 0x132c062c0711bb5) (w 0x24ac0c28163016a 0xe3205ac961011a 0x14e58380530c06 0x1222063ccc903bd)))))))) (q (q (q (q (q (q (w 0x35c26b812100c6 0x17a416a82c9093a 0x67c26c811908f6 0x2fc0fc820f1a82) (w 0x58c4c1856f02ca 0x6744a180eb079a 0x24c0c284bf00a6 0x24ac4b0828307ae)) (q (w 0x302029c2bb018e 0x11ec25785231982 0x96205fc4bf01fe 0xe416881ab00b6) (w 0x3ac1e681170232 0x35b40d5405b897e 0x2341e6805b0206 0x58c0638053017e))) (q (q (w 0x61449582bb0506 0x83c12b405392c2 0x5f40e3808d034e 0x14c01e81c10a8e) (w 0xf34495818502c6 0x14e4b0828307aa 0x23408180c5015d 0x3ac25f817d022e)) (q (w 0x24ac0c2803d08ca 0x16e0b1896104fa 0x25840aa83210169 0xf4232805b02fa) (w 0x9f44b081851256 0x8345f4405b82c6 0x3062ae819e815f 0x67c062c59f1111)))) (q (q (q (w 0x28fc19f40c78e0e 0x15c426e81310c66 0x15943fc89a30daa 0x260c45188a70bd2) (w 0xa6c063808707c6 0x1fac1df81a303f2 0x1f8c10c4087833e 0x68c043883b0646)) (q (w 0x21e0cf83bf077a 0xc8c10c84f70425 0xef40d180870182 0x345a043c19f077e) (w 0xef41918087040e 0x18fa060c1a3033e 0x335407883e302f6 0x340c17b8cbf06a2))) (q (q (w 0x4dc09281090696 0x1fb436a81690ff2 0x6e4043829100ae 0xc8c10a8533038a) (w 0x3040cf81a3077a 0xc4416e40c78dee 0xbbc44840d781d2 0x35c15587791afa)) (q (w 0x260c45182fd114e 0x15c1df83cd07c6 0x35e37385350346 0x1804189814705b9) (w 0x35c5a181f116fa 0x31c1bb834b133e 0x14cc0e282910372 0x6a419180c1042a))))) (q (q (q (q (w 0xefc1de83c90346 0x21c19b819f0796 0xf8c057854e8183 0x14ba063c379077a) (w 0x8344c181d10ab2 0x35c062870681af 0xefc06081af018e 0x68c0cf83c9077a)) (q (w 0x7a41ba40c5810e 0x2fa4373853303fe 0x21c0d180c7877a 0x31606280c1033e) (w 0xa60148123005d 0x17a449a80051281 0xef41e088a314b2 0x142ca810e800b))) (q (q (w 0x148426c802902aa 0x6bc38389a309ba 0x14d40dd82510496 0x31c5f486e70a66) (w 0x67c1de81a3015e 0x1fe406087e7010e 0x67a002c0c5114e 0x1b5c2d180299112)) (q (w 0xf644254005800a 0xa6c04f883c815f 0x12060c4d90532 0x27e04f8b5b002e) (w 0x31626b864905d9 0x2f940ec8105073d 0x169c01981cb18ba 0x1f1c1ce82ff13f2)))) (q (q (q (w 0x31e12f87cd00ae 0xc140d0897f0eed 0xa043e3839d05fe 0x1f0c4fc85a70066) (w 0x1c1436689d3018e 0x37e2063c25f0f9a 0x115c69f87510506 0x1f443e680c709fa)) (q (w 0x169c1758032818f 0x35e3e689fb13a6 0x37e11982350189 0x314084c43713f5) (w 0xca062c0c705da 0x7ac0f681ef03ee 0x307c4fc89d30b4e 0x1e6c06f80c50716))) (q (q (w 0x1f3c06382ed09be 0xeaa062c7d10f9a 0x31e1c58b8d09d6 0x3741108d811ab1) (w 0x1f1c4e989f913f6 0x1f1426b826e81bf 0x5b45a782b306a2 0x4241108227024e)) (q (w 0x1f443e589f913f6 0x42e26c8ad7066a 0x27ec0858d8108a9 0x37c3e18ad713f2) (w 0xa8c6d884f281bf 0x4246c080330616 0x37c4fc89fb0b4e 0x1f2c4e98ad701b2)))))) (q (q (q (w 0x27a06cc0c50f9a 0x72c61d820f0592 0x27e44fd80df934a 0x10f410d8b068213) (w 0x55c6ff87c68217 0x1bc49a879b054e 0x1f1408587df146a 0xbfc16882d50172)) (q (w 0x16f406287cf0f96 0x1f0c06c87e10fa2 0x1e7c3a8410d89b2 0x2dc27e87c708ae) (w 0x1d1c15386cd0dd6 0x1f7c6ce88310e92 0xea405c83e0821f 0x28d4087411186a2))) (q (q (w 0x281424a410f8fc2 0x4343e18111021e 0xcc1c08c1f0212 0x27ec4e985a701ae) (w 0x3642de87e113f2 0x1f3c3e687d1018a 0x1252062c4d90f96 0x2ae1f185430156)) (q (w 0x38e40dd835900c9 0x1b429888310752 0x128c2f3855305b2 0x18ac313897d0962) (w 0x136431780ab018a 0xcb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,9150643509288452087928),(2,94018043199622),(3,164713282907300581937537245383196120678425),(5,98967590600839),(8,139104395960353),(10,98967590600851),(12,869290945887281182),(13,1116976275706552375),(14,614091104387443353312941432856),(16,797233351043711040),(17,71031550063318312676581529),(18,57128423450335020332531856),(19,10470228001),(20,770195809891303502),(21,1080966726852755535),(22,9297996718417587208223),(23,1117024662070820966),(25,1425454),(26,1135043453391888462),(27,1188999232510689289),(29,16644915320),(33,100611824025647),(36,37783211921949166198521888),(37,4649849668905177246855952763819621033412083729),(38,6509830169),(41,4888642616121842006453414846537761),(42,1393949039022681677936019624959045249339228186),(43,1581239),(44,66497856892333821558685842),(45,8892195430875068637217),(46,2676409327633933510736964440118039949674938406),(47,4868238853331764740566916991803417),(48,96768768655499),(49,527420492037764377204205527073),(50,338960288231721903475706786762751143010336),(51,284745856294081232413839851546),(52,7121285473553605664913),(53,39880612686493818267402249432083988511),(54,1103511113872875695),(55,37783396492986988307603485),(59,15503646784),(60,1400672816332406816),(64,309521584070553912365539541018),(66,9664061455),(67,8523233525602546958470),(68,10551947481160811274251),(69,131953677713558),(70,58034896359533268515430433),(71,1085494517279613073),(73,864793389546553377),(75,29319845736435318991872026),(76,129758144512204),(77,9187564043225642967215),(79,6752310067930112245898),(80,1292565532004139034),(83,65288783350142316842197135),(84,114910240563337),(85,76171514199764861501964403),(86,435807790716356108556700885127),(87,8855274924974552252467),(88,71032915140390865211629706),(89,57124143269711187126960142),(90,62871226962414773035868193),(91,11806461178467179749408),(92,1058449279075877039),(94,1823976541990764550),(95,40047760311274361363108431797823938707),(96,480373632056869833305601040435),(97,819738701105192983),(98,262174),(99,9335174004269225779357),(100,66497856892333821558620298),(101,4381495708741934918596408827347078),(102,623997043955417272257856348275),(103,6899906538517992652950),(106,869290946961055897),(109,581901640830118012546023940122),(110,139104396075234),(111,8671010146774873931951),(114,1080969471202172961),(119,1121502420288675873),(121,10201727009),(122,9298240006267967234218),(126,7158160958848662446218),(128,792726998207422479),(131,3935252985086934549329900477726854),(133,9187577559523089989808),(141,58035080966602086868066337),(142,12706325272785150095301912050126911395960493063494460468723735),(143,869297544232173725),(147,42041724009302902393496153898562805792),(148,12147884065),(149,9187347845152077373612),(153,19647110820264355939172366),(156,12482887707),(157,3383607),(158,1080964527627829306),(162,2535585955985303143781221217329166),(164,9187523510826849132713),(165,869298643206905995),(167,8597218666330316988586),(169,1711498158918238268),(170,107215269806113),(171,1085473624813707417),(172,299598114081900267279946555406),(176,9866182799),(178,127008761045127),(179,10470162465),(181,3579082731498452017181),(182,76473450479741741879918707),(183,2398324453952106733582),(185,3579082724898160951313),(186,16912449569),(188,106114483200033),(190,7526992244335807979656),(191,96218610008097),(195,34155733486830477442940945),(198,12282306713),(199,16712024297),(200,74962293205195963123900509),(201,8117432186925086769185),(204,30409457654975815814022800758880288782),(205,128654470930463),(206,136352327729185),(208,1116998272918429726),(210,9150449853955188408377),(213,873797843311214726),(216,9334894774494520754291),(218,116561924391106),(219,76473450412170705508991157),(222,119310703411353),(223,9150666030035837517881),(225,58639691477386888907669638),(227,127558852354183),(231,12986944727088460570656),(234,6863013051470286495859),(237,1824012830304206920),(238,277330306866150144393750085666),(242,96218610016391),(243,1966170),(250,6789108968389117878408),(253,1040428282691068039),(254,131951596527640),(256,1072109273214080734491128037431),(258,5111781274953955726828090622935072),(260,1139547611097399374),(264,1085496717980688557),(267,76171514199764863985320051),(269,136903761952962),(271,19109802617489906538005272892369387551),(272,1139543212648005808),(274,1747451636638908488),(276,1769969634775760968),(279,96768768565387),(284,1121528813870252205),(286,9187564045425672847533),(287,1121528813870317752),(288,58639802126322834567553158),(289,127008761127081),(292,596756620324587876844733382790),(295,1400651923061030938),(297,36723858606824665919647665611294736520),(302,9298212941231439978587),(304,1751918947952836614),(305,8523229028602338467990),(307,12081004712),(308,76473228934141082649092253),(309,75264524660127113913163943),(312,2271877479334687806636249575604240),(322,1058448728514576526),(324,1139532215182966941),(325,138544975421518),(326,98968060395688),(327,810744701695393960),(328,842273747646120104),(329,1139543212648005749),(330,12886147105),(338,14315123814493904920648),(344,7121294495597609738408),(346,127008760971415),(347,37782916774043986778521632),(348,1085496716571312273),(351,819734300642762767),(353,604187585622731814663048880192),(354,309515236545769524621889232925),(355,792340264944765192415425789984),(359,1116971880478400527),(361,7969808679346279465096),(365,4868360206517230983721201292959856),(368,8892375600152152965314),(372,15436488873),(373,132506923163821),(376,626470506366937841476809498769),(378,8486321992267339669583),(380,16926990841650492131721238),(381,8670987630975827435635),(391,1085489020795371696),(394,98967590625448),(395,3579082724898160984081),(396,810744151738220686),(397,7121253956603356496011),(399,12214255649),(400,1085484072456175761),(403,6973711529761297465501),(404,869298094256513184),(405,139102986379445),(407,98967926169768),(412,129205704024239),(414,106115422724249),(416,76473745654670719161221198),(419,1080966172666748955),(423,27808651527870649867649038),(427,547231159739103878495264227476),(429,52178243255081562833451510740224786442),(431,594282250333222840224126910603),(432,8670811987840976789619),(433,6973711527561803710492),(436,309521584070553915114050027549),(437,15705333875),(438,14832722058),(440,4888538615858992838079762366996633),(442,98967590600871),(445,14351814606019314769930),(446,36271464338120168576712728),(448,8892389116445841547433),(451,7121285482350973812889),(454,9187564043223227007144),(455,1139535512979595432),(456,534848132199730245746365169800),(457,1062974317032202355),(458,193132550029904561722414415878),(464,15436898419),(465,127006882013353),(466,6936818046562150465651),(467,74962293209700666021634190),(473,247613398103517339262421909510),(487,9187523502580713300138),(491,8670811984542576214173),(495,842259452384034894),(497,136905372786883),(499,126457260597382),(500,14564114486),(501,792356587177400500631468638240),(505,1116992768381034553),(506,134702456807590),(508,34758831188952601950732314),(510,846779545692635279),(511,7626810007713313096615689295036494),(514,8892123369431062618246),(515,7158178969948368552070),(518,299616551934913580619228512281),(523,5050916748228279694518374927654944),(526,16107307089),(527,13691871370),(528,574474000631317234551666983027),(534,102265050619931),(535,106394770402076797124223008),(537,7084342435913606955041),(542,1121528813870227632),(545,1040432681274695833),(546,9187352347652193116329),(552,1139514620849135674),(553,1116998272918601785),(556,1134986279256711183),(559,7121262963801603883041),(561,118478862757740625932124176),(564,864776895597092923),(567,1058470169796796585),(568,3914940843157395123115444261830678),(572,72846488553457116522078378),(576,1135009369000501275),(578,1139531664017686696),(579,864775251229229120),(586,623997044324478254521815269548),(592,10551947467966604615705),(597,134702188298408),(602,596758130411820581134969561152),(612,1121502421899804825),(620,114),(627,623992811276126011666770133146),(632,1080969475833340048),(636,37783101264017565484982304),(640,136904768463029),(645,873804443132747949),(648,136355079839911),(652,15570853990),(672,13282196222757367775272),(678,12765583798203610259485),(683,851280397144834163),(687,6936818044912748806259),(692,76472675504797274000932979),(694,71032878246906568096735400),(698,4464548965583463874585),(700,9150449851753615007760),(706,1562802403186180128),(711,1116992770327191609),(712,128653330227293),(720,8892199941622327533721),(724,14905473672996545216558),(728,36574175444400737622622240),(758,86441553675610017862246425),(783,98967590600800),(792,1135035756072149085),(797,9150431837357253328953),(807,1116998270905163831),(814,3481969),(815,3514655),(816,3547451),(819,124806851911818),(821,3481873),(822,3547409),(830,16926990787607296603275286),(831,3547421),(836,136905573728409),(837,3547423),(842,16106913871),(847,98967590600794),(851,65289410557456870878118033),(852,10552375358862626512928),(855,3449143),(857,3547447),(858,3383611),(859,3416379),(862,27808651527886044909617183),(870,3547457),(874,80273610948638),(883,15571148995),(885,3514721),(886,2398324455051618361358),(889,3514715),(896,56826413324833400558870668),(901,1139543212648169648),(903,819721658675241017),(904,1589788262728417302),(905,1058449279075868826),(912,455612715245090992391564951686),(913,1116976276981882958),(920,3579064710499651502097),(923,3383667),(935,477896845173195353846318374943),(980,132505983885488),(1001,1139544862318485692),(1010,1121528814205984976),(1022,58337312380965099768905774),(1034,1058449279075868699),(1041,1139547609419407541),(1042,819754099772031030),(1048,37783211944481459865616416),(1049,14020088512500852293692),(1057,29319808829436374502596625),(1062,72846377854976078946623630),(1112,1917158),(1122,1917018),(1146,16913318012),(1147,1966310),(1163,3383583),(1166,73752592536779443454320793),(1168,1117024659184681049),(1169,10551947470165694996502),(1172,3449209),(1178,36574286124867380446691360),(1185,12885540897),(1189,1059731987518848873676346228762),(1191,1058448728514674830),(1193,1080949679992873053),(1198,10551947470165694996494),(1199,86441775180659589822799886),(1200,12886081569),(1202,11437526296992653131814),(1203,7084391982655930638369),(1206,1062978716488294539),(1210,2629947),(1211,309514328670813196232205615135),(1221,1884250),(1223,1884256),(1225,11843372711803125203004),(1226,309521584070549411513952895005),(1227,3383643),(1233,80273610948704),(1234,1040432131049119914),(1236,309521584070535900715876286496),(1237,2629943),(1243,2547999),(1246,1139516820342284448),(1247,1040432131183337622),(1248,3416445),(1249,1116998272918749241),(1255,262466865186225991416331452422),(1257,1966110),(1261,103366643826827),(1263,1058448728581857446),(1264,1062978718233223343),(1267,3416411),(1275,1040432130981970062),(1277,1916958),(1280,15503745190),(1291,6862891410292029530143),(1293,5050916748228279694518374927663136),(1296,16912711773),(1300,1116998273120780461),(1302,102816753819802),(1309,19647258443765338347929626),(1312,129207784136843),(1313,1085497266260017296),(1318,96216797241383),(1319,869298093987963033),(1320,1058448728581857422),(1325,309519768837001462063827255318),(1326,139104060407989),(1327,103915594293390),(1329,11585073225236054728730),(1332,9150422813660022513722),(1333,131947905556497),(1341,869290946692645017),(1342,1116998273120706712),(1349,86749725833339073035247648),(1350,106115020226720),(1356,29319845722916825407553568),(1360,3579078226246335963158),(1362,1121523862846480534),(1365,16926990841650492131688462),(1368,1121528813870252208),(1370,710650428004830577800832614425),(1375,29319698112917294823981070),(1390,15436611648),(1391,12987052816778052313120),(1397,1044962122311000233),(1411,1121530463808970968),(1412,106394622395774242019573792),(1414,12765561280205473407007),(1420,29319845686869884500394006),(1425,846779546028187787),(1427,10551893412126692425745),(1434,132506655146185),(1435,842273747780214938),(1437,9335137975471669878941),(1447,1139543212648267957),(1450,3579078221848289452046),(1453,100617260753031),(1455,1917024),(1459,710652844971044110869247524896),(1465,129207784259722),(1469,11806479192865622065184),(1472,1139539913106366621),(1477,1139547609419415733),(1478,1139547609687883957),(1482,16926990841650492131713038),(1499,37781330205425513064038426),(1500,29319808829428677921341469),(1501,102816485294234),(1503,869297544567718041),(1506,139102986313901),(1509,1040428282691272873),(1510,103366643761299),(1511,1085497266528559277),(1513,85771571437601),(1515,1121528813869793431),(1519,873796744135131270),(1522,1040432681274695830),(1525,6272586602631016144947),(1529,11437499272096421175334),(1532,1121528813870399654),(1538,74962256293718160435437736),(1548,7158183480145401471146),(1549,7158183480145401471149),(1558,102816753819818),(1563,1139539913509036205),(1565,1040432681274704047),(1567,1116976276981891161),(1568,1139543212648366256),(1573,1058470169796796554),(1575,1058448729185837225),(1580,139104060121269),(1581,7158165463547868733606),(1594,1121528814205984944),(1597,1035896640617848925),(1598,8597223194668955984042),(1602,12886179873),(1605,14027415690),(1614,9150666051479267508390),(1617,1121530463808970936),(1629,16913399932),(1631,101167352135833),(1640,914334090999971996),(1641,8670843516337842946223),(1659,9298240006267967250602),(1670,846779546028318867),(1671,1139547609419391129),(1673,98967590600782),(1678,85765866643483),(1680,75264524642109965081100456),(1685,1022423230030520473),(1687,96768767647783),(1689,105559626563617),(1692,10469466139),(1696,873792346222944394),(1703,1916975),(1715,6863017558368784269427),(1718,1058442681200550027),(1719,1058470169058599051),(1722,106115020071065),(1732,12765583798204147130397),(1737,15436562490),(1739,15975290227836303171598),(1744,8523413681683813367961),(1748,129206173704365),(1750,8633913992795529773222),(1752,103916131229862),(1754,1884334),(1760,828762948562706567),(1762,56825306493165181198278796),(1766,1966187),(1767,131951059804241),(1768,1884207),(1770,16980484143),(1771,995398333932773533),(1773,7084207325725359611937),(1777,9335119933581074186256),(1780,1966127),(1788,1425487),(1800,1917031),(1803,16644882552),(1810,34758831188952601950634006),(1811,15705047104),(1813,15704997946),(1816,131951864963100),(1817,138554572243023),(1818,16913350780),(1820,16107651130),(1821,1966314),(1822,128653330079772),(1825,12765561280206010277919),(1832,128655746220065),(1833,15975443353523980730400),(1838,27808651491856696322809870),(1839,11843057410895304146969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968179 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd64098809710e5 0xea405c8e3901af 0x37a40198e3b06a2 0xbec29289de81b3) (w 0x80c07180148213 0x1e1c43984c50196 0x734107800500ce 0x96c12c84f90bda)) (q (w 0x1ec07888b5107a 0x4c40a28923012e 0x3645b381091c72 0x30ec032854b0a92) (w 0x2ac71d8de90066 0x1631780c509b2 0x11cc21183ed06f9 0x2c3472184fd09f6))) (q (q (w 0x197c37986eb0bda 0x7e414d833f0d76 0x22b4098814f107a 0x316c6e081c280cb) (w 0x12542a8806504ce 0x364c09880971112 0xcc1758d6f1896 0x22c41d08dd111ee)) (q (w 0x184406284d9000a 0x2ac46140058c5e 0x22a42cc85a3118e 0x1626c862f000a) (w 0xf8c21e821b047d 0x1edc134834680cb 0x16640b580971216 0x38e413487aa80cf)))) (q (q (q (w 0x1a2c3c385ed0942 0x13141f484fb0e0a 0xcc71d80c50962 0x30da055c1e71bd2) (w 0x152c689820318fa 0x22ec0558b8b0c56 0x38ec00280c500ce 0x79c6f480331876)) (q (w 0x21c5b940ab80ca 0x3400980170672 0x37a401980ab0786 0x23da006c0651c76) (w 0x22c41d088f501ba 0x1626c8005001a 0x25dc2e786bd1315 0x7e46c983590092))) (q (q (w 0x4ac5b98c4b15ba 0xcc47a82eb1ade 0xe846e888f701ba 0x37e2006c2ff1162) (w 0x31041c688bb0702 0xdd2043c543047a 0x38d45fc82430b12 0x2704319808706d6)) (q (w 0x179c16a84fd0df6 0x31d4085844d0ae2 0x1400683e31562 0x1bb2043c4d9018a) (w 0x20f443987870182 0x96c71c806700f6 0x70462783c3041e 0xc74121832d1796))))) (q (q (q (q (w 0x13640628005001a 0x37a401981e71c76 0x3dc17c4067810e 0x20f43c3829b0157) (w 0x38e4098809701b3 0xc4c16883250172 0x37a40198e3b05fe 0x4ac03382668213)) (q (w 0x79c0848de90066 0x13640628005010e 0x6c472e8e3880cf 0x32ec2c1856b081e) (w 0x80c4d2825900f6 0x314002800d00ce 0xcc0f38e3b09b2 0xd1a033c0871bd2))) (q (q (w 0x5ac04b87b707ae 0x494099410d8b32 0xd443d5887309f2 0x1ec66983610a16) (w 0x2fca087c20304b2 0x43c71c895d136e 0xf0c08688b5107a 0x96407a81bb00f6)) (q (w 0x6b41018255134a 0x37a401981e71c76 0x35c0a240f58c5e 0x313c12d8e3900f6) (w 0x3d409582670382 0x79c019810900ce 0x340438e3b1bd2 0x31426c800505fe)))) (q (q (q (w 0x2bc2cc80c0800b 0x257434186b7067e 0x83c12d844500f6 0x2f2c0e086e703f2) (w 0x38ec47b84d90a96 0x3140f38e390262 0x19e19580c6801b 0x135c444828b0f56)) (q (w 0x242c0338952810f 0x135c0438599113e 0x19e0f384df09ba 0x99c5e5820d0019) (w 0x1447b8e3b00ce 0xe041d0846e801b 0xdac57588b08183 0x23d42d18c7a818f))) (q (q (w 0xe0462080d78516 0x42a07ac551018e 0x19603283e305aa 0x4264588b4f01ad) (w 0x3407a826700ca 0x3600284d709b2 0x2224145843d0681 0x169c6a78de91ba2)) (q (w 0x146459d828a81eb 0x63c70885910336 0x42e07a803305d6 0x79c26e8e330515) (w 0x2e0471887aa821f 0x38ec0f384df021e 0x3d4019800d0216 0x16062800509ae)))))) (q (q (q (q (q (w 0x360f581ef0291 0x19c0878bc504cd 0x37a4019800d09ae 0x205471c406791ee) (w 0x1be44cb8b0d09a6 0x36a46e7840f09fa 0xcc71d823304ea 0x3dc38840f59bd2)) (q (w 0x12c41f4878709f6 0xa443148689012e 0x1c4c1a48c2d0242 0x99c71d806d041a) (w 0x3140f3806701ea 0x23dc6f48033001a 0x7842a0410b800a 0x109c21485b7014a))) (q (q (w 0x273c535870d078a 0x14423a839504c2 0x56c58684d1003e 0x19b44cb865d02ba) (w 0x1c1437c86ff0d16 0x2963f988b50262 0x208c68782ff01b1 0x21cc15b88bb1716)) (q (w 0x10742d684b104fe 0x22d405284fd09f6 0x97c3088131012e 0xcc47b85211b9a) (w 0x2a6443940a59bd2 0x18a409084b1012e 0x30b45dd835106de 0x38e4036820d0216)))) (q (q (q (w 0x19c07a8267014a 0x37a40f38033001a 0x31426c88f71c76 0xbda006c00504be) (w 0xe7418283e90522 0x13ec3c387050d9a 0x19e25884a5098a 0x26c314806d1161)) (q (w 0x9dc133825f00ce 0x34140887304fa 0x397c3c34067800a 0xc4c192839d107a) (w 0x99c439806705fe 0x31413b827d0502 0x296006800504be 0x13ec2b084b1079d))) (q (q (w 0x245c22686f90b82 0x20f407b815b1632 0x353c1338aa51a42 0x3660198dd10a86) (w 0x7ac1d184a3047d 0xd341c98c8a8217 0x8d46d482110472 0x42c06c822b0466)) (q (w 0x353c6e8878717ae 0x25c05280330002 0x3400280c509b2 0x8ac119834c814b) (w 0xba450d88ba81b3 0xdcc1b1837f10e6 0x14c2085c7ab06a2 0x7bc174823f0946))))) (q (q (q (q (w 0x36d2088c1eb03c6 0xd2c25580671946 0x4441338a2d0216 0x19e00280d9001a) (w 0x63c45883770841 0x169c019820d1c7a 0x36413380671776 0x13640528121024a)) (q (w 0x140068111018a 0x86c135853080cf 0xcc04d80a58946 0x4c409c8e2b0b4e) (w 0x22ea085c54307c6 0xb842808417171a 0x26c13388730982 0x1408882770502))) (q (q (w 0x44e006854307c6 0x1f9434583210d51 0x86c27d857d0e0a 0x48e1f184b1097a) (w 0xb4133828710e5 0x8fc583820905aa 0x44c0198d4f0246 0x314085809710b2)) (q (w 0x19c002800d0222 0x21cc02a8bb68217 0x4c447a8281012e 0x364c2ad80dd0066) (w 0x42c45883a11ba2 0x97c06284d900ce 0x15600685ab000a 0x230c04d85430149)))) (q (q (q (w 0x22a42d385a30066 0xdaa033c88d118a 0x86c298852b04d6 0xf8c26c809b0946) (w 0x2e04133409b8a86 0x353c14580870f56 0x99a043c4d70b4e 0xcc13b809b0212)) (q (w 0x15426b84df010e 0x14006811100ce 0x1941c0861e800b 0x235c01982eb0136) (w 0x22ac4c785990b4e 0x1ca2002c00516be 0x15842e981011b2e 0x1abc5f9400d8a06))) (q (q (w 0xcfc16c86b90c76 0x2dcc07381f9093a 0x6d425381bb1346 0x14ac2968d6f02ca) (w 0x22442e1800d166a 0x1446d88dd0bd2 0xa6c06288bd0262 0x2d3c51083d710ba)) (q (w 0x37c42084d909ae 0x235c175838104ce 0x169c019898f0b32 0x1e2a02acb5f1156) (w 0x25403d80a702b2 0x12746b7825b05aa 0x129c291852707ca 0x37c42080c5095a))))))) (q (q (q (q (q (q (w 0x11c432782f880cb 0x11ec25780f101fe 0x136414d8005018a 0x7ec0068a4280cf) (w 0x3606284d902ca 0x6ac03085251add 0x3b40328067001a 0x224402a8545036a)) (q (w 0x1446d88dd0bd2 0xa6c06288bd0262 0x2d3c51083d710ba 0x37c42084d909ae) (w 0x235c175838104ce 0x169c019898f0b32 0x282006cb5f1156 0x1d9423c8b2703f2))) (q (q (w 0x2aa02ac2b90afa 0x6f43c580618612 0x4c414d8055001a 0x2d3c51083d710ba) (w 0x224406284d909ae 0x210445e800511b6 0xbac1c0826701be 0xcc4c7859911ae)) (q (w 0x365af88ab0b4e 0x1ebc1ac815710ed 0x19614d806f0102 0x213416b8d41014d) (w 0x316423c896d1486 0x37462082210e16 0x6f403288dd0af6 0xa6c02a80610f16)))) (q (q (q (w 0x224406284d90262 0x37c42088bd1156 0x1ebc1b4887680ab 0x5b41eb82b111ba) (w 0x3402a885d0172 0xe0413380df1082 0x263c00288db09b2 0x2d7c2d3803305d6)) (q (w 0x36455859911ae 0x48409980db1385 0x15643b820d1776 0xc344e184430f15) (w 0x2174098813305fe 0x21dc3b2808300aa 0x9f4140828304ce 0xcc175800d04be))) (q (q (w 0x263c2cc85a711ae 0x2d7c46d88ab117a 0x56a006c005018a 0x31407881051516) (w 0x2f9202ac00d000a 0x394c382406584c6 0x41402a842f0902 0x36c41fa87d300ca)) (q (w 0x1406280770396 0x13fa02ac337001a 0x1bac4b280a3006e 0x1b2c332813b0cd6) (w 0xe741bd86c30d92 0xc1c0b7829b1556 0x1d8c41f84570106 0x4b43fb88cb10ea))))) (q (q (q (q (w 0xde19b81310272 0xa6c4b28a4d067d 0x57403d82cf057e 0x19e48b813b0d6a) (w 0x2d3c037c30710a1 0x15e418b84d70322 0x1b0c5bd839d07e6 0x12d404b408780ce)) (q (w 0xdc043887310ea 0x2dec1ac8992806f 0x2b7406e80d711ea 0xdc02a83a11c2e) (w 0x3400280c509b2 0x72c15a8064806f 0xe742c783ea80ab 0x4c402a80670d86))) (q (q (w 0xdac46288b11c4e 0xa041418267006e 0x31426c827704fa 0x1cc201bc25f000a) (w 0x254c6f18d751242 0x153202ac599012e 0x35d43d584df0b0a 0x20f45f580610f0e)) (q (w 0x13c46e780551172 0x21e0f381311b9a 0x20f41ce89ab17e5 0x1742cc887308a6) (w 0x2904207808704fe 0x33dc5b9856f0ace 0x136464e81bb0496 0x6bc71d88f704be)))) (q (q (q (w 0xcfc027839480bb 0xbe435a847501f6 0x4cc14d86c3043e 0x21cc229883d073a) (w 0x472027c1310fe6 0x1e4c1aa8581037a 0x17c03582f914ba 0x6fc26b810f0716)) (q (w 0x254c42580af0042 0x9fc0278599012e 0x97c19b84d9013a 0x4c471d8dcd0476) (w 0xbc15e81b303ce 0x140c47b8521035e 0x14006803700ba 0x15452e4021818a))) (q (q (w 0x373404b84d7021e 0x1a6c1ad402f83ce 0x1bec05e86610096 0x13f403f807d0e0a) (w 0x35d43d584df16aa 0x18410f878708ea 0x22e43b0883d0536 0x13c46e7802f0fe6)) (q (w 0x136402e85030042 0x373411d800d000a 0x31401b81e70262 0x9e413982668043) (w 0x19c361839c805f 0x4ca025c87308a6 0x1db443f81bf0106 0x99a025c04b0b32)))))) (q (q (q (q (q (w 0xbc025827b04ea 0x97c00284d90042 0x31401b81e70262 0x27dc03d81328043) (w 0x97c6b3832f05fe 0x199a025c1cb03aa 0x12c0d9806506be 0x7540e58c0500ee)) (q (w 0x79c098802100ae 0x136401b88f71c76 0x8619b8005018a 0x21417883511475) (w 0x375409987ab048e 0x37a4016830d1772 0x169c09c88891ba2 0xa6c0304037866e))) (q (q (w 0xdc03b883d0097 0x1c8c45488b90272 0x42d38dd10f0e 0x136412f80210066) (w 0xcdc0068005018a 0x9142268abe8043 0x10c01680370e16 0x22e409c804b107a)) (q (w 0x37a43c387231152 0xcc00085a71a9e 0x2ad2016c33709b2 0xde55f895f089a) (w 0xe9c0e5857b1161 0x22d401b807b04b6 0x1c8c18685b1040a 0x15c43988b90f0e)))) (q (q (q (w 0xc5401188b0806f 0xe9c12c81cb0462 0x80c146402384b6 0x38ec04589a500ca) (w 0x194458404391ee 0x22ec59d822104ce 0x252c1a8835908d2 0x8c03d895f0cbe)) (q (w 0xdc082818d0086 0x136444488a910e6 0x140068021005a 0x36b2011c057018a) (w 0xde458819b0396 0x135c26e8b4f11e9 0x99c06f88c3012e 0x4140c6804305d6))) (q (q (w 0xb401180370b46 0xcdc0108005001a 0x35c04b404f818a 0xe8447b88c301ba) (w 0x210c13840558b46 0x239c403835306aa 0x66409981e71242 0x7cc1c081c717be)) (q (w 0xc5404f807b03ae 0x29f4107825b1402 0x72c03b80df05fe 0x13c02a8c3b134a) (w 0x13640118599006e 0x84016823b066e 0x15c0628005001a 0x37c1c083148047))))) (q (q (q (q (w 0x168c17588c3134a 0x4c409c88c503ce 0x8401683370046 0x8e0628005001a) (w 0x2e54172844700f1 0x30c3c48c3f0612 0x89201bc83f1196 0xdec25b84b309ca)) (q (w 0xd6452d89a90092 0xc1c09384810bd2 0x1a7c01b8d7510ea 0xbd4175829b0702) (w 0x79c465883f0b46 0x223446288bf0fee 0x4c468e8139025a 0x25d405b404f866e))) (q (q (w 0x884466405594c6 0x17602a835106b2 0xe0c3d682c51199 0x17443a85a102ae) (w 0xe0414d869f006e 0x79c465883f05d6 0xbd446288bf0fee 0x35d444240378b46)) (q (w 0x99c5a787bd0f32 0x293a02ec2eb0702 0x1e4c08789530712 0x55c3c8405f90fe) (w 0x17c02e8e270f6a 0x6dc133405d89ae 0x38d444d8b350382 0xdac71d819b1b5a)))) (q (q (q (w 0xa9202fc59f09b2 0x22456f806786f6 0x2044478865f0dd6 0x34bc19f406b89ba) (w 0x1de35886bb12ca 0x884473880700cd 0x1bac035808915be 0xd4402f80770cbe)) (q (w 0x174183805505f2 0x166419b829b0096 0x135c2d182f50b3e 0xdc04b84df09ba) (w 0x840168023009e 0x3426c80c5000a 0xe045a7882480ab 0x212c428884905d6))) (q (q (w 0xbac1c0826680bb 0x15401d89090322 0x25c26b84dd00ba 0x167c2d182f5006e) (w 0xb4011804f0b32 0x314002800d0042 0x93c5f9403789b2 0x96c12c81bb03f2)) (q (w 0x1dc32f815d00f6 0xa6c45c845310e6 0x12dc1d9403b907a 0x108c028805588e6) (w 0x362402ec4fb09fa 0x1bcc375815d161a 0xb8a02fc4df0cbe 0xea412a82ff0376)))))))) (q (q (q (q (q (q (q (w 0x298c19f835103f2 0x19e14d86b10d76 0x35d447b8da10631 0x55c0c58d2b01aa) (w 0x17c0ae87ab00f6 0x3ec07c80670cbe 0x12c3c3803b08e2 0x22b43f988b9107a)) (q (w 0x8c02780371152 0x31426c8021005a 0xd2a010c00d000a 0x8e1b187ab07be) (w 0x137c269805d09a1 0x99c01482a90046 0x7040ff820b02ca 0x96c12c836b1162))) (q (q (w 0x1ec07d80f914a2 0x1bcc375815d02b6 0x3406284d90cbe 0x22e43f988ad1152) (w 0xa60108859000a 0x812016c3710329 0xb54258830f0c8e 0x1c8408b802508a6)) (q (w 0x2224202802d070e 0x144425740259172 0x11341a585c901a6 0x13ec27e83510962) (w 0x265c33f86f90286 0x11c02884d30dea 0x38c012809d072a 0x56c25080f10f0e)))) (q (q (q (w 0x1406284d902ba 0x4fc16f823b0fe6 0x2ec00688a909be 0x8442c82670552) (w 0x108c20c8054804b 0x134c26884fb09fa 0x1a0c48b89e70df2 0x1fcc45684d9004a)) (q (w 0x22a426f80051172 0x32a012c0bb001a 0xbfc2298d4101c6 0x2a8433e84b10e46) (w 0x82c203802501f6 0x22240068005018a 0xb7c01088591152 0x389a012c1bb04ce))) (q (q (w 0xb61a882b1016e 0x108c25b822908c5 0x279c37c84d309f6 0x274341891708e6) (w 0x2540ae8b55069e 0x82c012825b00f6 0x16ac59a802d1832 0x59417d8e3b1166)) (q (w 0x22b444480c509b2 0x8442c80051172 0x137c01486cb05be 0x21ca012c00d1152) (w 0x2e41a882b1016e 0x22e426c802506d6 0x1b2c0108859000a 0x151c06340258052))))) (q (q (q (q (w 0xb65e5820d1c76 0x142c22982c710e5 0x22c201bc88903fe 0x1b2c01b80250ada) (w 0x8442c82df0052 0x30447b4025800a 0x8a016c02d1162 0x22c40b284070552)) (q (w 0xd8c05c8c1906d6 0x1b2c01b8267004a 0xb444480050052 0xb7c26c802110b2) (w 0x99c1548406804b 0x306c60c834b02ca 0xf5c193836b1162 0x222409081250f56))) (q (q (w 0xa626c802d1152 0x7fc1058291013d 0x312a01bc9a50396 0xee45883a11ade) (w 0xa4012883d006e 0x216406284d9005a 0xea443940258042 0x20c417f830d06a2)) (q (w 0x5b445d8035040a 0x37a46e887870e46 0x9401980011a9e 0x136445488b910b2) (w 0x96010800d000a 0x43409082eb09cd 0x2e415883d7012e 0x2332014c5a70066)))) (q (q (q (w 0x20fc3d6887506d2 0xac41c78a210052 0x294400183d705f6 0x169c019802d0172) (w 0x9740b587b48007 0xa62cf837706f2 0x4841208591012d 0x306420382a90696)) (q (w 0x226c0b282670052 0xc1b588c50336 0x3400280c5006e 0x169c019802d0b3e) (w 0x136401d84d9004a 0xe01285a70066 0x21ac534840d0efd 0x111c1bd815e806b))) (q (q (w 0x1bac0e784fd044a 0x77430b40378cbe 0xdc3658739073a 0x12dc259804906ce) (w 0x694093893510da 0x166401a8d7510a6 0x215c42f87e90b46 0x4bc41a82bd10d6)) (q (w 0x11443e94035812e 0xd42f385e90902 0xd6435885b012e 0x135c26e8b4f10d9) (w 0x25c01a842c806f 0xe0413380df006e 0x216c6c98e2b05d6 0x169c01980031c72)))))) (q (q (q (q (q (w 0x1406284d9004a 0xe72001c021001a 0x1c1403286cd034a 0x115c0b984fd01e2) (w 0x99c4298759006e 0x9dc13e82810506 0x364c71585a70066 0x97c71c885b10b2)) (q (w 0xa40b28106804b 0x9341b5889b1c7a 0x9f41338bbb041a 0xcc0b5859f09b2) (w 0x25c09080d90b4e 0x140068021004a 0x155a01ac003018a 0xa1438982db02c2))) (q (q (w 0xd471d87b70056 0xc01284d905ea 0x168c2cc80050042 0x4842d3803302d6) (w 0xae00680c5012e 0xd41338b370f65 0x364015813d04fa 0x25c0b580330242)) (q (w 0x942cc85a70b46 0x1400680210006 0x92c04f402b818a 0x22ec1bc834913b6) (w 0xa445ad8023132a 0x136413b827d04ce 0x84001802504be 0x1445c80c5001a)))) (q (q (q (w 0x81201ac05710e6 0xc3449a83510526 0x353c3c387230aea 0x136401a80330002) (w 0x21cc00288b9001a 0x2ca01ac02b00ae 0x33c03d871301e2 0x36c106894f0242)) (q (w 0x37a407a80330396 0x21cc01a88f71c76 0xc012825f00ae 0x314002800d0042) (w 0xe3c45d40358056 0x1d844e0827b1066 0xfcc05b81870d8a 0xd4441e88b904be))) (q (q (w 0x21cc1b7802e806f 0xcc17d88b5006e 0x16da017ce3b1bd2 0x197417185d30c26) (w 0x1be437f86b30e6e 0x13f40dd85710e0a 0x33446e7894f13c2 0x97c19e827f07fa)) (q (w 0x1e1c17d8503116a 0x8341a4829900c2 0x136401787130242 0x9471d8de90066) (w 0x20f400680210006 0x31400288b9006a 0x1141ca40378056 0xbe405880f9003e))))) (q (q (q (q (w 0x21cc27881870266 0x48414c803708a6 0x1c4c1a4855f179a 0x22d4019820d005e) (w 0x136447b8e3b1bd2 0x84001802504be 0x1fcc0628005001a 0x7e0158035107a)) (q (w 0xbec2d485210741 0xe42017c23b0ab6 0x30b41a483df059a 0x19241ff40379776) (w 0x14d42dd81951bae 0x14b415480e3022e 0x92c10584071a82 0x22e444484d9006e))) (q (q (w 0x59459a80410502 0x22ea01bc27d0506 0xdc1a883791066 0x76c017836b1162) (w 0x12c425b84b308ba 0x1bac27d84fd1612 0x1b1c36589c11252 0x114c439839d0d8a)) (q (w 0xa0c14082670ec2 0x97c26c827704fa 0x340108003004a 0xac45c88ad018a) (w 0x7c2d58035000a 0x3dc5508006803f 0x43c387230036 0x22e401a883d003e)))) (q (q (q (w 0x31401588ad0fe6 0x1e010800d000a 0x1d8c5dd8121062d 0x9f4141820d0d3e) (w 0x79c2d3803304ee 0x9400388c51152 0x1400680210006 0x1c3c0994007818a)) (q (w 0x2eec041812101b6 0x83434f876310ea 0x9dc13e82830502 0x169c2d180331186) (w 0x231445481e71196 0x1bc099401b84be 0x23d422c812101b6 0x1b45a78bbb0586))) (q (q (w 0x137426b820d0322 0x6da00fc5a70066 0x226c0148631166a 0x99c00f836b1162) (w 0x9dc13e82830502 0x1c26b825f09b2 0x3401080250036 0x167c06280050006)) (q (w 0x15a200fc5a70066 0x254c09e820d06fe 0xcc00f8e3b021e 0x9426c85990b4e) (w 0x1400680210006 0x7e00384d7018a 0x1c4c2b4812101b5 0xcc47b8e3b041a))))))) (q (q (q (q (q (q (w 0x8a014c6491baa 0x12141b588b102ca 0xcc014827d0af6 0xdfc32482351baa) (w 0x137c00f828b0f56 0x9400384d70036 0x1400680210006 0x37e2001c0c509b2)) (q (w 0x3892002c8ab04fe 0xd4442e82ff0262 0x141d6811f075e 0x3cc02b831f01ee) (w 0x58c14a80270f16 0x26f451040058fa2 0x4c414d808102f2 0xd4446d861f0ffa))) (q (q (w 0xeb42648a8d10ba 0x1f440b1838714f6 0x1e000823b117a 0x187c0de82d10231) (w 0xae41c080e101fe 0x7ec46b89a305d6 0x2d7c4c785991ada 0x4455889102c6)) (q (w 0x140038961190a 0x3645e800309b2 0x67404c85e902a5 0x107c0ba80cd017e) (w 0xe041108015036a 0x1cfc4d1808f0572 0x1ad46b681fb11ae 0x298c5af898f0b32)))) (q (q (q (w 0x258400088ab1122 0xc26c8005000e 0x343e888bd0262 0x166411088d68037) (w 0xd6446e88ab16be 0x166417588d6803f 0x3400f801b16be 0x1c43b80011156)) (q (w 0x136400188bd000a 0x22446698b5e801b 0x136445e80050002 0x6c01683268037) (w 0x1c642800d10ba 0xc45e80050002 0xbac30f400789b2 0x2d7c4c7804301be))) (q (q (w 0x140c681050002 0x210426c8003117a 0x9cc4b04007800e 0x9ec0bf400d84ea) (w 0x4a414186948037 0x1c006801b0c3e 0x22ac45e80050002 0xd2a002c00309b2)) (q (w 0x58c5df82a912ce 0x1d40be40078012 0x258401e80e10e02 0x1c1948315190a) (w 0xc0b18bcd1a1a 0x2a003c001000a 0x376c08d81e5015a 0x40b18c8512c2))))) (q (q (q (q (w 0x15c194855e8017 0x10ca00dc1630016 0x6f401880750496 0x45416983a50946) (w 0x3a4081803901fa 0x2346428ddb02aa 0x136400d8129177e 0x4002800302c6)) (q (w 0x1a40b34007800e 0x58c0038b23190a 0x62003c0010006 0x9fc0068bd30e9e) (w 0x58c53d83ad001b 0x40c01c82d28033 0x7e2cc80e48037 0x25844a180218506))) (q (q (w 0xc00280010032 0xcac0de81188047 0x1374064817500ea 0x34cc003816309ae) (w 0x21c464280e912c2 0x140008019090e 0x24740da40258006 0x6f408c86a705aa)) (q (w 0x54403a802781a6 0x1c0b180c900b2 0x21c464280e912c2 0x140008019090e) (w 0x1ea400f40298006 0x20403181b50057 0xc94144819d02ea 0x6c08c86a71bb6)))) (q (q (q (w 0x8c4b0894302c6 0x34cc0988c8501d2 0x3f418f829b090e 0x6404984d910e2) (w 0xa401280070002 0x96001800502ee 0xa4012830f003d 0x644a1817710e2)) (q (w 0x8c00180050002 0x92402989fa804b 0x13b436a847b01fe 0x4418787a90036) (w 0x1f2c011896102c6 0x140008019004a 0x944e9836d0006 0x1d407f80268023))) (q (q (w 0x44064805902a2 0x58c07480250f96 0x644b08c85000e 0x4600180050002) (w 0x1d4147803d02f9 0x2584642816300e6 0x64008800b0046 0x6e00180050002)) (q (w 0x3944df82171451 0xd5c257859907ce 0x244a184d9037a 0x546e280d101a6) (w 0x94c01f8289007a 0x2584070802301fe 0x58c003801b0192 0x3214008800b002e)))))) (q (q (q (q (w 0xc00280010032 0x58c00d80c90056 0x400c8c851286 0x8c0018007000a) (w 0xfc07581b4800f 0x10cc0a681930876 0x1c4048822f016a 0x8c0038013001e)) (q (w 0x58c00c8c8512c2 0x1e00080050006 0x250c6b6859f1ca1 0x84000800312c2) (w 0x14001894312c2 0x29ec0a540098002 0x244546831a801f 0x29ec007816704fe))) (q (q (w 0x400181630012 0x285c3e24009800e 0x3c69c83f8801f 0xe1411682550376) (w 0x2a341d7828f05fe 0x58c53d8351070e 0x29ec006805708be 0x2006c00102c6)) (q (w 0x344b089430042 0xc26c8005000e 0x4c40d08200801f 0xa6c41980810e92) (w 0x24c18f819d09ba 0xddc65f868902ea 0x416582d90716 0x346428d3306a2)))) (q (q (q (w 0xc26c8005000e 0x2f3c00f4011801e 0xa3c52f82370152 0x4400581f5007a) (w 0x32144a180090002 0x14003800d12c2 0x26007800309b2 0x394402d82eb051d)) (q (w 0x250c2cc859f01ca 0x34007800905a2 0xc26c8001000e 0x740fe4001800a) (w 0x3bc0b181710f0e 0x414a8057000a 0x1343bb40078006 0xc0028001000e))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h95 h107 h111 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968179 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,(R u98 Z1836 98),Z3004⟩,⟨⟨Z308,Z4076,Z308,Z308⟩,Z1217,(R u34 Z2119 34),Z3460⟩,⟨⟨Z546,Z4159,Z546,Z546⟩,Z1395,(R Z2461 u64 64),Z3762⟩,⟨Z793,Z1538,Z2787,Z3925⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1082 18),Z1905,Z3113⟩,⟨⟨Z377,Z4098,Z377,Z377⟩,Z1260,(R u107 Z2200 107),Z3542⟩,⟨Z618,Z1432,Z2594,Z3833⟩,⟨(R u82 (R u65 Z864 65) 82),Z1644,(R u63 (R u55 Z2821 55) 63),Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4041 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1135,(R u98 Z1948 98),Z3223⟩,⟨⟨(R u1 Z414 1),(R Z4126 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1297 18),(R u107 Z2257 107),Z3613⟩,⟨Z694,Z1478,Z2671,Z3874⟩,⟨Z950,(R u98 (R u65 Z1694 65) 98),(R (R Z2906 u119 119) u128 128),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1184,Z2031,Z3339⟩,⟨⟨Z486,Z4142,Z486,Z486⟩,Z1344,Z2339,Z3670⟩,⟨(R (R Z750 u31 31) u47 47),Z1512,Z2733,(R Z3906 u103 103)⟩,⟨(R u18 Z986 18),(R u107 Z1780 107),(R (R Z2960 u123 123) u125 125),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,(R u98 Z1840 98),Z3013⟩,⟨⟨Z315,(R Z4080 u103 103),Z315,Z315⟩,Z1224,(R u34 Z2135 34),Z3465⟩,⟨⟨(R u107 Z558 107),Z4163,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1404,Z2525,Z3773⟩,⟨Z814,Z1542,Z2794,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),(R u34 Z1912 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z386,(R (R Z4104 u103 103) u109 109),Z386,Z386⟩,Z1267,(R u111 (R u107 Z2209 107) 111),Z3560⟩,⟨Z628,Z1438,Z2636,Z3841⟩,⟨(R u82 Z902 82),(R (R Z1654 u95 95) u128 128),(R u55 Z2829 55),Z3948⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4045,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1150 u31 31),(R u55 Z1974 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4130 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2269,Z3617⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),Z2681,Z3879⟩,⟨Z960,(R u98 Z1730 98),(R (R Z2910 u119 119) u128 128),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1196,(R (R Z2058 u103 103) u112 112),Z3385⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R (R Z1367 u31 31) u59 59),Z2374,Z3697⟩,⟨Z780,Z1516,(R Z2749 u119 119),Z3912⟩,⟨(R u82 Z1000 82),Z1799,Z2966,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,Z1854,Z3071⟩,⟨⟨Z329,(R Z4086 u112 112),Z329,Z329⟩,Z1228,(R u98 Z2151 98),Z3491⟩,⟨Z588,Z1423,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R (R Z825 u79 79) u112 112),Z1551,Z2804,Z3935⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,(R u82 Z1109 82),(R u34 Z1924 34),Z3196⟩,⟨⟨Z401,(R Z4108 u103 103),Z401,Z401⟩,Z1274,Z2223,Z3578⟩,⟨Z634,Z1442,(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨(R u82 Z909 82),(R Z1658 u128 128),(R u55 Z2865 55),Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1167,Z2016,Z3320⟩,⟨⟨(R u65 Z449 65),(R Z4134 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z720,Z1500,Z2691,(R Z3897 u79 79)⟩,⟨Z964,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z275,Z4066,Z275,Z275⟩,Z1205,Z2064,Z3417⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,Z1381,(R (R Z2378 u109 109) u112 112),Z3737⟩,⟨Z784,Z1528,Z2753,Z3916⟩,⟨(R u82 Z1010 82),(R u34 Z1812 34),Z2991,Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4019,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1075,Z1872,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4093,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1235,(R u98 Z2161 98),Z3521⟩,⟨Z614,Z1427,(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2814 55) 63),Z3939⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R u82 Z1121 82),(R u98 Z1938 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z405,(R Z4112 u103 103),Z405,Z405⟩,Z1285,Z2242,Z3593⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1469 u31 31) u61 61),Z2653,Z3863⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1668 1) 34),Z2897,Z3958⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4053 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1179 u95 95) u119 119),Z2021,Z3328⟩,⟨⟨Z460,(R Z4138 u112 112),Z460,Z460⟩,(R u82 Z1332 82),Z2330,Z3639⟩,⟨(R Z745 u31 31),Z1504,Z2699,Z3902⟩,⟨(R u18 Z973 18),(R u98 Z1742 98),Z2946,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4072,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1213,(R u107 Z2093 107),Z3451⟩,⟨⟨Z524,Z4155,Z524,Z524⟩,(R Z1391 u123 123),(R (R Z2456 u47 47) u64 64),Z3758⟩,⟨Z789,Z1533,Z2776,Z3921⟩,⟨Z1023,Z1824,Z2997,(R Z3998 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4007,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1053,(R u98 Z1837 98),Z3007⟩,⟨⟨Z309,Z4077,Z309,Z309⟩,Z1218,(R u34 Z2125 34),Z3462⟩,⟨⟨(R u107 Z547 107),Z4160,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1399,Z2488,Z3763⟩,⟨Z795,Z1539,Z2788,Z3926⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4025 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),(R u34 Z1906 34),Z3117⟩,⟨⟨Z378,Z4100,Z378,Z378⟩,Z1262,(R u111 (R u107 Z2201 107) 111),Z3546⟩,⟨Z621,Z1433,Z2623,Z3835⟩,⟨(R u82 (R u65 Z866 65) 82),Z1646,(R u63 (R u55 Z2823 55) 63),Z3945⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4042,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u55 Z1136 55),(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4127 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),(R u107 Z2258 107),Z3614⟩,⟨Z695,Z1479,Z2678,Z3875⟩,⟨Z951,(R u98 (R u65 Z1695 65) 98),(R (R Z2907 u119 119) u128 128),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1187,Z2034,Z3341⟩,⟨⟨Z488,Z4143,Z488,Z488⟩,(R (R Z1363 u31 31) u59 59),Z2341,Z3680⟩,⟨Z777,Z1513,Z2736,(R Z3908 u109 109)⟩,⟨(R u82 Z997 82),(R u107 Z1781 107),(R (R Z2961 u123 123) u125 125),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,(R u98 Z1841 98),Z3015⟩,⟨⟨Z317,(R Z4083 u109 109),Z317,Z317⟩,Z1225,(R u34 Z2137 34),Z3467⟩,⟨⟨(R Z559 u79 79),Z4164,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1407,Z2537,Z3774⟩,⟨Z815,Z1545,Z2795,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z388,(R (R Z4105 u103 103) u112 112),Z388,Z388⟩,Z1268,(R u107 Z2211 107),Z3572⟩,⟨Z631,Z1439,(R (R Z2641 u119 119) u123 123),Z3847⟩,⟨(R u82 Z903 82),(R (R Z1655 u95 95) u128 128),Z2859,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4046,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1156,(R Z1980 u47 47),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4131 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),(R Z2275 u112 112),Z3618⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),Z2682,Z3881⟩,⟨Z961,(R u98 Z1731 98),(R Z2911 u128 128),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z244,Z4063,Z244,Z244⟩,Z1197,(R (R Z2059 u103 103) u112 112),Z3395⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,Z1369,Z2375,Z3726⟩,⟨Z781,Z1520,(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u82 Z1007 82),(R u34 Z1803 34),Z2968,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4016,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1070,Z1860,Z3086⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,Z1229,(R u98 Z2154 98),Z3493⟩,⟨Z590,Z1424,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R (R Z826 u79 79) u112 112),Z1552,Z2805,Z3936⟩⟩,⟨⟨⟨Z146,Z4033,Z146,Z146⟩,(R u82 Z1113 82),(R u98 Z1932 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z402,(R Z4109 u103 103),Z402,Z402⟩,Z1277,Z2235,Z3579⟩,⟨Z650,Z1444,(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R u82 Z910 82),Z1659,(R u55 Z2866 55),Z3955⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4050,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),Z2017,Z3321⟩,⟨⟨(R u65 Z450 65),(R Z4135 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨Z721,Z1501,Z2693,Z3899⟩,⟨Z966,(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z4067 u103 103),Z287,Z287⟩,Z1210,Z2070,Z3432⟩,⟨⟨Z513,Z4152,Z513,Z513⟩,(R Z1388 u95 95),(R (R Z2379 u109 109) u112 112),Z3739⟩,⟨Z785,Z1529,Z2755,Z3917⟩,⟨(R u82 Z1011 82),(R u34 Z1813 34),Z2992,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4020,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z1875,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4094,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1248,(R u98 Z2163 98),Z3524⟩,⟨Z615,Z1428,(R u98 (R u82 Z2583 82) 98),Z3824⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z177,Z4037,Z177,Z177⟩,Z1129,(R u98 Z1942 98),Z3220⟩,⟨⟨Z406,(R Z4113 u103 103),Z406,Z406⟩,Z1286,(R Z2247 u43 43),Z3595⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1470 u31 31) u61 61),Z2664,Z3866⟩,⟨Z917,(R u34 (R u1 Z1669 1) 34),Z2898,Z3959⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4055 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1180 u95 95) u119 119),Z2025,Z3333⟩,⟨⟨Z471,(R Z4139 u112 112),Z471,Z471⟩,(R u82 Z1334 82),Z2331,Z3641⟩,⟨(R (R Z747 u31 31) u47 47),Z1508,Z2700,Z3903⟩,⟨(R u18 Z981 18),(R u98 (R Z1745 u66 66) 98),Z2947,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z300,Z4073,Z300,Z300⟩,Z1214,(R u107 Z2094 107),Z3452⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3759⟩,⟨Z790,Z1534,Z2781,Z3922⟩,⟨Z1038,(R u98 Z1826 98),Z2998,(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,(R u98 Z1838 98),Z3010⟩,⟨⟨Z310,Z4078,Z310,Z310⟩,Z1222,(R u34 Z2131 34),Z3463⟩,⟨⟨(R u107 Z548 107),Z4161,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1400,Z2499,Z3764⟩,⟨Z796,Z1540,Z2789,Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),(R u34 Z1910 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z379,Z4101,Z379,Z379⟩,Z1264,(R u111 (R u107 Z2203 107) 111),Z3553⟩,⟨Z622,Z1436,Z2624,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),Z1649,(R u63 (R u55 Z2824 55) 63),Z3946⟩⟩,⟨⟨⟨Z194,Z4043,Z194,Z194⟩,(R u55 Z1139 55),(R u55 Z1961 55),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4128 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),(R u107 Z2259 107),Z3615⟩,⟨Z701,Z1490,Z2679,Z3876⟩,⟨Z952,(R u34 Z1719 34),(R Z2908 u119 119),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4060,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,Z2053,Z3351⟩,⟨⟨Z489,Z4144,Z489,Z489⟩,(R (R Z1364 u31 31) u59 59),Z2343,Z3684⟩,⟨Z778,Z1514,(R (R Z2747 u119 119) u125 125),(R Z3909 u112 112)⟩,⟨(R u82 Z998 82),(R u107 Z1792 107),(R (R Z2964 u123 123) u125 125),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1064,Z1850,Z3016⟩,⟨⟨Z320,(R Z4084 u109 109),Z320,Z320⟩,Z1226,(R u98 Z2145 98),Z3488⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,Z1413,Z2538,Z3793⟩,⟨Z817,Z1546,Z2799,Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),(R u34 Z1917 34),(R Z3123 u128 128)⟩,⟨⟨Z399,(R Z4106 u103 103),Z399,Z399⟩,Z1271,(R u111 (R u107 Z2214 107) 111),Z3574⟩,⟨Z632,Z1440,(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R u82 Z906 82),(R (R Z1656 u95 95) u128 128),(R u55 Z2862 55),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1158,Z2011,Z3317⟩,⟨⟨(R u65 Z443 65),(R Z4132 u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2294,Z3619⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),Z2683,Z3895⟩,⟨Z962,(R u98 Z1732 98),Z2912,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z262,Z4064,Z262,Z262⟩,Z1199,(R (R Z2061 u103 103) u112 112),Z3399⟩,⟨⟨Z504,Z4149,Z504,Z504⟩,Z1370,(R (R Z2376 u109 109) u112 112),Z3733⟩,⟨Z782,Z1525,(R Z2751 u125 125),Z3914⟩,⟨(R u82 Z1008 82),(R u34 Z1810 34),Z2971,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,Z1866,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4091,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1231,(R u98 Z2157 98),Z3495⟩,⟨Z612,Z1425,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R (R Z827 u79 79) u112 112),Z1606,(R u63 (R u55 Z2808 55) 63),Z3937⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,(R u82 Z1115 82),(R u98 Z1936 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z403,(R Z4110 u103 103),Z403,Z403⟩,Z1280,Z2236,Z3589⟩,⟨Z652,Z1446,Z2647,Z3860⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1663 1) 34),(R u55 Z2869 55),Z3956⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),Z2019,Z3325⟩,⟨⟨(R u65 Z452 65),(R Z4136 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z722,Z1502,Z2696,Z3900⟩,⟨Z967,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z288,(R Z4069 u109 109),Z288,Z288⟩,Z1211,Z2083,Z3437⟩,⟨⟨Z517,Z4153,Z517,Z517⟩,(R (R Z1389 u95 95) u123 123),Z2448,Z3741⟩,⟨Z786,Z1530,Z2767,Z3918⟩,⟨(R u82 Z1012 82),(R u34 Z1814 34),Z2994,(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),Z1888,Z3111⟩,⟨⟨Z353,Z4095,Z353,Z353⟩,Z1251,Z2166,Z3525⟩,⟨Z616,Z1429,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2817 55) 63),Z3942⟩⟩,⟨⟨⟨Z184,(R Z4038 u103 103),Z184,Z184⟩,Z1132,(R u98 Z1943 98),Z3221⟩,⟨⟨(R u1 Z408 1),(R (R Z4124 u109 109) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R u107 Z2252 107),Z3596⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1471 u31 31) u61 61),Z2665,Z3868⟩,⟨Z948,(R u98 (R u65 Z1689 65) 98),Z2901,Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4056 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1181 u95 95) u119 119),Z2026,Z3335⟩,⟨⟨Z472,(R Z4140 u112 112),Z472,Z472⟩,Z1337,Z2332,Z3652⟩,⟨(R (R Z748 u31 31) u47 47),Z1509,(R u55 Z2703 55),Z3904⟩,⟨(R u18 Z983 18),Z1746,Z2948,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z302,Z4074,Z302,Z302⟩,Z1215,(R u107 Z2106 107),Z3456⟩,⟨⟨Z541,Z4157,Z541,Z541⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3760⟩,⟨Z791,Z1535,Z2782,Z3923⟩,⟨Z1046,(R u98 Z1827 98),Z3001,(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4009,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,(R u98 Z1839 98),Z3012⟩,⟨⟨Z314,(R Z4079 u103 103),Z314,Z314⟩,Z1223,(R u34 Z2132 34),Z3464⟩,⟨⟨(R u107 Z554 107),Z4162,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1401,Z2511,Z3765⟩,⟨Z797,Z1541,Z2793,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z384,Z4102,Z384,Z384⟩,Z1265,(R u111 (R u107 Z2207 107) 111),Z3559⟩,⟨Z625,Z1437,Z2630,Z3840⟩,⟨(R u82 Z901 82),(R Z1653 u95 95),(R u63 (R u55 Z2826 55) 63),Z3947⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1145 55),(R u55 Z1968 55),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4129 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),Z2265,Z3616⟩,⟨Z704,(R Z1494 u95 95),Z2680,Z3878⟩,⟨Z953,(R u34 (R Z1729 u2 2) 34),(R (R Z2909 u119 119) u128 128),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4061,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,Z2056,Z3375⟩,⟨⟨Z495,Z4145,Z495,Z495⟩,(R (R Z1366 u31 31) u59 59),Z2345,Z3690⟩,⟨Z779,Z1515,(R (R Z2748 u119 119) u125 125),Z3911⟩,⟨(R u82 Z999 82),(R Z1795 u103 103),Z2965,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,Z1852,Z3017⟩,⟨⟨Z323,(R Z4085 u112 112),Z323,Z323⟩,Z1227,(R u98 Z2148 98),Z3489⟩,⟨⟨Z579,Z4167,Z579,Z579⟩,Z1421,Z2539,Z3794⟩,⟨Z820,Z1547,Z2802,Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1108 82),(R u34 Z1918 34),Z3177⟩,⟨⟨Z400,(R Z4107 u103 103),Z400,Z400⟩,Z1273,(R (R u107 Z2220 107) u123 123),Z3575⟩,⟨Z633,Z1441,(R Z2643 u119 119),Z3849⟩,⟨(R u82 Z907 82),(R (R Z1657 u95 95) u128 128),(R u55 Z2863 55),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1161,Z2013,Z3318⟩,⟨⟨(R u65 Z446 65),(R Z4133 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),Z2690,Z3896⟩,⟨Z963,(R u98 Z1735 98),Z2922,(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4065,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1200,(R (R Z2062 u103 103) u112 112),Z3412⟩,⟨⟨(R Z510 u66 66),Z4150,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1375,(R (R Z2377 u109 109) u112 112),Z3735⟩,⟨Z783,Z1527,(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨(R u82 Z1009 82),(R u34 Z1811 34),Z2990,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1074,Z1867,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4092,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1234,(R u98 Z2160 98),Z3496⟩,⟨Z613,Z1426,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),Z1617,(R u63 (R u55 Z2811 55) 63),Z3938⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4035,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1120 82),(R u98 Z1937 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z404,(R Z4111 u103 103),Z404,Z404⟩,Z1282,Z2240,Z3591⟩,⟨(R (R Z666 u79 79) u109 109),Z1447,Z2652,Z3861⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1666 1) 34),(R Z2885 u64 64),Z3957⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1178 u119 119),Z2020,Z3327⟩,⟨⟨Z455,(R Z4137 u112 112),Z455,Z455⟩,(R u82 Z1331 82),Z2329,Z3637⟩,⟨Z723,Z1503,Z2697,Z3901⟩,⟨Z970,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4070 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1212,(R Z2088 u43 43),Z3439⟩,⟨⟨Z518,Z4154,Z518,Z518⟩,(R (R Z1390 u95 95) u123 123),Z2453,Z3756⟩,⟨Z787,Z1532,Z2768,(R Z3919 u79 79)⟩,⟨Z1021,(R u34 Z1815 34),Z2995,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4022 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R (R Z1900 u103 103) u109 109),Z3112⟩,⟨⟨Z363,Z4096,Z363,Z363⟩,Z1256,(R u111 (R u107 Z2197 107) 111),Z3538⟩,⟨Z617,Z1430,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),Z1643,(R u63 (R u55 Z2820 55) 63),Z3943⟩⟩,⟨⟨⟨Z185,(R Z4040 u109 109),Z185,Z185⟩,(R u55 Z1133 55),(R u98 Z1944 98),Z3222⟩,⟨⟨(R u1 Z411 1),(R Z4125 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1293 18),(R u107 Z2253 107),Z3602⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),Z2670,Z3873⟩,⟨Z949,(R u98 (R u65 Z1692 65) 98),Z2904,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,Z2029,Z3337⟩,⟨⟨(R Z484 u2 2),Z4141,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1341,Z2333,Z3661⟩,⟨(R (R Z749 u31 31) u47 47),Z1510,(R u55 Z2716 55),Z3905⟩,⟨(R u18 Z985 18),Z1752,(R (R Z2959 u123 123) u125 125),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z305,Z4075,Z305,Z305⟩,Z1216,Z2117,Z3458⟩,⟨⟨(R u107 Z542 107),Z4158,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1394,(R (R Z2460 u47 47) u64 64),Z3761⟩,⟨Z792,Z1536,Z2783,Z3924⟩,⟨Z1051,(R u98 Z1828 98),Z3003,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
