import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86871887822876) (lf 155655) (lf 155655)) (lf 1417379) (lf 15638012103) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 16107552880) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 132505178595529) (lf 1693419987324829752)) (node (node (lf 118207768879251) (lf 128657222615126) (lf 118207768879251) (lf 118207768879251)) (lf 12416639143) (lf 53332287348821) (lf 3162407)) (node (lf 12684894365) (lf 106115557073053) (lf 193520556703776) (lf 3457383))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 129207314784459) (lf 62129454063665)) (node (node (lf 114909770817679) (lf 136351656640566) (lf 114909770817679) (lf 114909770817679)) (lf 106114751766673) (lf 50033618231379) (lf 876635)) (node (node (lf 84628054252200188107210760) (lf 136354475212896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 123709622509769) (lf 3359035)) (node (lf 10671546511) (lf 864793395251757214) (lf 1612345848116297798) (lf 3309941))) (node (node (node (lf 900803498022609030) (lf 138549069316126) (lf 900803498022609030) (lf 900803498022609030)) (lf 12416524425) (lf 1712333) (lf 7852679251)) (node (node (lf 12013707411) (lf 113262583201856) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 4094124083) (lf 1794139) (lf 3162443)) (node (lf 35736342732817) (lf 696397) (lf 66527500755017) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 16241279011) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 114363102445710) (lf 112434676543674628493180980)) (node (node (lf 954862087519248530) (lf 15704342595) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058227) (lf 48934106488855) (lf 3522841)) (node (lf 102814874558603) (lf 68723839311931) (lf 16980386005) (lf 3539287)) (node (lf 123708011454621) (lf 127008023060679) (lf 1925227) (lf 86871619387416)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 14027399305) (lf 132507057873069)) (node (node (lf 113811198697611) (lf 102266795671606) (lf 113811198697611) (lf 113811198697611)) (lf 1450033) (lf 132505178595473) (lf 136905574121688)) (node (node (lf 118207768879239) (lf 123159932829786) (lf 118207768879239) (lf 118207768879239)) (lf 1515577) (lf 66526963769431) (lf 3326247)) (node (lf 12684861581) (lf 7084401006900703232156) (lf 1859683) (lf 3342697))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 129206509461643) (lf 1657386792259289136)) (node (node (lf 7674638247921714299016) (lf 113262180548666) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 63227757748243) (lf 2072701)) (node (node (lf 119309428007063) (lf 16241279077) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184565) (lf 119311441666201) (lf 3408193)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 128108608643271) (lf 3424633))) (node (node (node (lf 2885787659) (lf 12215148598) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 1679501) (lf 134706483716307)) (node (node (lf 14161207443) (lf 12885729344) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 7852466261) (lf 3326211)) (node (node (lf 32437539397643) (lf 138555109113976) (lf 32437539397643) (lf 32437539397643)) (lf 12685107379) (lf 14698569883) (lf 3440975)) (node (lf 53328528744465) (lf 1745101) (lf 132506789404873) (lf 102264245534736))) (node (node (node (lf 17043571204107) (lf 16912769148) (lf 17043571204107) (lf 17043571204107)) (lf 15906218155) (lf 62127843434573) (lf 139104664576213)) (node (node (lf 17044108140551) (lf 16912449603) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 1540279456911376406) (lf 3359007)) (node (lf 120407194820747) (lf 35738221912093) (lf 16980385949) (lf 3408225)) (node (lf 7084274890716363292816) (lf 118211393151111) (lf 130307900334251) (lf 105563317338136)))) (node (node (node (node (lf 89070240874630) (lf 119857237147676) (lf 89070240874630) (lf 89070240874630)) (lf 56628540137479) (lf 8560262142083443769480) (lf 139104396091597)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446953) (lf 132506252353737) (lf 136904768684216)) (node (node (lf 118208171532423) (lf 131956025983066) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558569) (lf 66526963769429) (lf 3309875)) (node (lf 1288047087694594070) (lf 1581231) (lf 133056343859362) (lf 3342701))) (node (node (node (lf 13355901063) (lf 119857371365406) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 1053962173263995018) (lf 132506990739664)) (node (node (lf 1204243) (lf 12483076154) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 118211795902611) (lf 16980549869)) (node (node (lf 6789122479188201341064) (lf 131956831289446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 136903762026649) (lf 3522881)) (node (lf 35736342749209) (lf 12953526433) (lf 127558852821158) (lf 3187075))) (node (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 44535523106831) (lf 134156727894194)) (node (node (lf 15944596496403) (lf 133053792796736) (lf 15944596496403) (lf 15944596496403)) (lf 3557187605) (lf 1745107) (lf 3514795)) (node (lf 32437673615371) (lf 12550824091) (lf 15101288653) (lf 3162451)) (node (lf 123705863954585) (lf 56630687948871) (lf 128108608430249) (lf 117657408552976))) (node (node (node (lf 9961376916589078724614) (lf 1425475) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 15906349229) (lf 53331750412305) (lf 139104933028021)) (node (node (lf 47832447000599) (lf 128656685744206) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 119311441649815) (lf 3490079)) (node (lf 6862900449933387776138) (lf 139101174472891) (lf 1135030266031145116) (lf 3514795)) (node (lf 417827) (lf 1035941177416278150) (lf 129758144512170) (lf 119856968712216)))) (node (node (node (node (lf 2617368583) (lf 133051376877596) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 50033081278475) (lf 1135037413930401964)) (node (node (lf 82209907429036952849072140) (lf 126456051843126) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849709) (lf 8855446076609906966728) (lf 1024059)) (node (node (lf 7896026202252887867526) (lf 126458870415456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524816023605) (lf 66526963769369) (lf 3424567)) (node (lf 10805829783) (lf 1532063) (lf 893029) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 128653464518686) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 5436448781) (lf 132506722107568)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 32439284424723) (lf 120410953375891) (lf 139104597409980)) (node (node (lf 7969822190145161560200) (lf 133056611369066) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594008) (lf 136903761928345) (lf 3260741)) (node (lf 53330676293663) (lf 581699) (lf 1908841) (lf 3391869))) (node (node (node (lf 11476885643) (lf 14630469667) (lf 11476885643) (lf 11476885643)) (lf 8633913990596238000266) (lf 1504245711217672206) (lf 68727597867123)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 4094074901) (lf 16443449557) (lf 3293455)) (node (lf 87421711769739) (lf 1548349) (lf 14698586269) (lf 3359063)) (node (lf 106113677893785) (lf 98531217785703672605851654) (lf 136904835670185) (lf 133050571571216))) (node (node (node (lf 87420906365063) (lf 15033811040) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510351) (lf 123709085573325) (lf 2039929)) (node (node (lf 47830836371463) (lf 138552290541646) (lf 47830836371463) (lf 47830836371463)) (lf 1396146124410372118) (lf 118761685926038) (lf 3227941)) (node (lf 33537051025421) (lf 139100906021037) (lf 1843297) (lf 3309923)) (node (lf 1466531) (lf 7047094345) (lf 1941613) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678220316) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 13490512009) (lf 110016824868412175078228012)) (node (node (lf 113811198713999) (lf 16241770610) (lf 113811198713999) (lf 113811198713999)) (lf 11745452175) (lf 114912858284177) (lf 136905641238745)) (node (node (lf 87421443301511) (lf 133055269191766) (lf 87421443301511) (lf 87421443301511)) (lf 12416639127) (lf 66526426882133) (lf 3211559)) (node (lf 103914386137229) (lf 139101174472877) (lf 1585320401054597152) (lf 3506535))) (node (node (node (lf 10134560903) (lf 11678236702) (lf 10134560903) (lf 10134560903)) (lf 6715398561535624495238) (lf 129206375243915) (lf 1657386792527921232)) (node (node (lf 114910844559501) (lf 138550679928886) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607917) (lf 47834460741651) (lf 876603)) (node (node (lf 84122774184073) (lf 138553498501216) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297257) (lf 136904298930391) (lf 3277117)) (node (lf 720663361889681550) (lf 1581121) (lf 1612345848116297766) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 1425443) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 15906513101) (lf 7852679219)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 133602810945683) (lf 1744981) (lf 3260675)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 4094124059) (lf 6107586587) (lf 3244363)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 66528037642281) (lf 86871082516496))) (node (node (node (lf 112710479126669) (lf 16241680498) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 113813011087502) (lf 139104933028083)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 47834326425623) (lf 3244315)) (node (lf 120407060603019) (lf 68723570860061) (lf 15101239453) (lf 3539291)) (node (lf 123705863905425) (lf 118210990497927) (lf 7315742819) (lf 11678187544)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (lf 98967590600866) (lf 15638143177) (lf 139104127639757)) (node (node (lf 96217938911367) (lf 105565330604086) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605713) (lf 132506252353741) (lf 136905574121656)) (node (node (lf 118209782161559) (lf 14630559834) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558581) (lf 53332287348761) (lf 3309867)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 106994141370980030466244642) (lf 3178861))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 129207314768011) (lf 132507057856721)) (node (node (lf 7674638256168252850316) (lf 117660227125306) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 102158438020455122562727954) (lf 8389566573)) (node (node (lf 119309428007061) (lf 16643981413) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 136903762043033) (lf 3440961)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 1812062219) (lf 12482723875) (lf 1812062219) (lf 1812062219)) (lf 129205167038635) (lf 15906480269) (lf 134706483716275)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 5973385237) (lf 3350935)) (node (lf 50029725442059) (lf 12685107371) (lf 14698504347) (lf 3457359)) (node (lf 53330676293657) (lf 14228750536) (lf 132506789404841) (lf 105562780467216))) (node (node (node (lf 43432789811215) (lf 12215238710) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 53331750412361) (lf 139104664576181)) (node (node (lf 30238650343447) (lf 117661569302606) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 1540278906820018198) (lf 3408159)) (node (lf 120409073901723) (lf 68723839311917) (lf 16980287645) (lf 3440993)) (node (lf 8265006124671624773784) (lf 127007486173319) (lf 130307900137643) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 10846928731713944436742) (lf 1663051) (lf 139104396091565)) (node (node (lf 6420178585566483398790) (lf 119858981978166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446929) (lf 123709085524113) (lf 1024115)) (node (node (lf 118209782210711) (lf 133055537627226) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558553) (lf 53332287332377) (lf 3326259)) (node (lf 1288047087694594062) (lf 1581215) (lf 133056612294818) (lf 3285391))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 1679437) (lf 132506990739632)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 133605361361107) (lf 139104664527037)) (node (node (lf 7969714099905612644488) (lf 133056342933606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 136904298930377) (lf 3547567)) (node (lf 53328528793625) (lf 12953460897) (lf 1044962122311188646) (lf 3219847))) (node (node (node (lf 10403045515) (lf 1335363) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 1504246261309063238) (lf 134156727763122)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 7852171315) (lf 16443416787) (lf 3547567)) (node (lf 50031738740763) (lf 12550758555) (lf 16980386011) (lf 3277139)) (node (lf 123705863954577) (lf 47834057990151) (lf 136905372803273) (lf 119856431841296))) (node (node (node (lf 87420906365067) (lf 13825851470) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 62127843434513) (lf 1117027414004367540)) (node (node (lf 30238650327059) (lf 131955220676686) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828646) (lf 118211661586583) (lf 3522847)) (node (lf 8043492070650799079562) (lf 103916399665309) (lf 1135030266031079580) (lf 3539297)) (node (lf 811043) (lf 1035945575462789254) (lf 129758144315562) (lf 123155503644696)))) (node (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 99740291233316286277107722) (lf 1135039063399170220)) (node (node (lf 82209907429036952849072136) (lf 128655075131446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849705) (lf 8265082710607389065360) (lf 942187)) (node (node (lf 7896026205551422750854) (lf 128657893703776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023593) (lf 123709622509781) (lf 3473719)) (node (lf 10805829775) (lf 1499311) (lf 958565) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 131951999451166) (lf 110511187370119) (lf 110511187370119)) (lf 12416589993) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 63225878470707) (lf 133605092909203) (lf 3162371)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 9150593986187843240136) (lf 3293509)) (node (lf 18143888220177) (lf 614467) (lf 66528037642343) (lf 3416479))) (node (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 114912858300559) (lf 66528306159669)) (node (node (lf 99516071190675) (lf 14630469699) (lf 99516071190675) (lf 99516071190675)) (lf 7852236853) (lf 2007253) (lf 3522833)) (node (lf 120407194837147) (lf 35738222026805) (lf 16980336845) (lf 3424599)) (node (lf 123705863938201) (lf 118211393167559) (lf 1080992019110232232) (lf 136349106503696))) (node (node (node (lf 96216999387271) (lf 1425509) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 132505178595533) (lf 1693419988130267224)) (node (node (lf 47832447049751) (lf 119861129461846) (lf 47832447049751) (lf 47832447049751)) (lf 12416639155) (lf 118761685827734) (lf 3260709)) (node (lf 10478020867438799962132) (lf 139100906021021) (lf 53332287299617) (lf 3342691)) (node (lf 1859747) (lf 7047159881) (lf 68727060930667) (lf 133051108442136))))) (node (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 14564335817) (lf 139104396091627)) (node (node (lf 96217938911371) (lf 16644423800) (lf 96217938911371) (lf 96217938911371)) (lf 11745419407) (lf 132506252353743) (lf 136905641238713)) (node (node (lf 100615985504407) (lf 136353804124246) (lf 100615985504407) (lf 100615985504407)) (lf 12282388631) (lf 48934106603545) (lf 3227943)) (node (lf 10537312397) (lf 139100905971869) (lf 15101206689) (lf 3539303))) (node (node (node (lf 11208302727) (lf 100066161770526) (lf 11208302727) (lf 11208302727)) (lf 8486322021408760414342) (lf 129207314800843) (lf 1657386792527921200)) (node (node (lf 6493974569610265067656) (lf 105565599039546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 63228026216531) (lf 745531)) (node (node (lf 101715094462613) (lf 15704342629) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 123709622509721) (lf 3350935)) (node (lf 1318945) (lf 1441187618913452080) (lf 1612345848116068390) (lf 3252619))) (node (node (node (lf 1138699) (lf 1425571) (lf 1138699) (lf 1138699)) (lf 8560118009301034123400) (lf 14027432077) (lf 64329148424243)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 133603213631667) (lf 5973385299) (lf 3285391)) (node (node (lf 32437539397651) (lf 136355683172466) (lf 32437539397651) (lf 32437539397651)) (lf 3959840795) (lf 1558295504352788506) (lf 3342667)) (node (lf 53330676293661) (lf 1679561) (lf 108807456308923179341512744) (lf 11678122000))) (node (node (node (lf 918828892453707914) (lf 16643981347) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 1712209) (lf 136905641320661)) (node (node (lf 17044108140563) (lf 16241279043) (lf 17044108140563) (lf 17044108140563)) (lf 16443154611) (lf 1540279456911474758) (lf 3391773)) (node (lf 120409073885339) (lf 35738221977629) (lf 16980385997) (lf 3318163)) (node (lf 123708011454617) (lf 127007083520135) (lf 7315742795) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 14564270217) (lf 139104127639725)) (node (node (lf 113810124955783) (lf 12214362166) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446957) (lf 123709085556881) (lf 136905573990584)) (node (node (lf 118208171532435) (lf 126458467762266) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813337) (lf 66526426882121) (lf 3162419)) (node (lf 1302559) (lf 1581243) (lf 133606435250403) (lf 3244397))) (node (node (node (lf 13355835527) (lf 113260301500446) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 981897982156300426) (lf 132507057856689)) (node (node (lf 7674638256168252850312) (lf 119859250413626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 120410953392339) (lf 8389566525)) (node (node (lf 101715631349897) (lf 16912449637) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 136904298930389) (lf 3473729)) (node (lf 53328528793629) (lf 12953559217) (lf 127008828350631) (lf 3506553))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 1695823) (lf 133605898215603)) (node (node (lf 14161240211) (lf 128655746220096) (lf 14161240211) (lf 14161240211)) (lf 3825639475) (lf 7852433429) (lf 3449251)) (node (lf 50031738724379) (lf 103916399648939) (lf 120410617757850) (lf 3490127)) (node (lf 53330676293649) (lf 1630279) (lf 136904835915977) (lf 9664225296))) (node (node (node (lf 43432789794827) (lf 12483674170) (lf 43432789794827) (lf 43432789794827)) (lf 15906250925) (lf 62127843434569) (lf 134706483601589)) (node (node (lf 47830836387863) (lf 119860592590926) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 119311441748167) (lf 3440927)) (node (lf 120409073868947) (lf 68723839311901) (lf 16980222109) (lf 3473761)) (node (lf 319523) (lf 127008023044231) (lf 129207851638955) (lf 113259898847256)))) (node (node (node (node (lf 1006706695) (lf 126454307012636) (lf 1006706695) (lf 1006706695)) (lf 10847144904496058220550) (lf 50033081294923) (lf 132507057627309)) (node (node (lf 7600770206283894702214) (lf 123157516910646) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106114751783085) (lf 132505178546321) (lf 1024107)) (node (node (lf 118209782145159) (lf 136354072559706) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023607) (lf 66526963769417) (lf 3424565)) (node (lf 1288047087694561294) (lf 1532087) (lf 827491) (lf 3375473))) (node (node (node (lf 9740205152083120300038) (lf 10604027934) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653543) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 3422724115) (lf 128655343566906) (lf 3422724115) (lf 3422724115)) (lf 32439284441139) (lf 133604958691475) (lf 16980549821)) (node (node (lf 7969822186296669536392) (lf 136354877866086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084382990303170461848) (lf 123709622395033) (lf 3178821)) (node (lf 35736342749201) (lf 106115557171361) (lf 127558852591782) (lf 3244411))) (node (node (node (lf 11476787339) (lf 13825761358) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 1504246261309063182) (lf 133605831098546)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 3825639445) (lf 14295916693) (lf 3178761)) (node (lf 85232590957988797898440714) (lf 102816351084699) (lf 15101288605) (lf 3293523)) (node (lf 123708011454623) (lf 56630151012359) (lf 136905372803241) (lf 123154966773776))) (node (node (node (lf 96216999387275) (lf 14362722390) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 62128917192781) (lf 1135041812513849524)) (node (node (lf 47830836371475) (lf 133054732320846) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828630) (lf 118761685926086) (lf 3178789)) (node (lf 1286173) (lf 139100906021045) (lf 1135026967093543068) (lf 3162467)) (node (lf 1368227) (lf 1646665) (lf 1062978719843958954) (lf 126454038577176)))) (node (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 120410416455883) (lf 1974385)) (node (node (lf 114908697059465) (lf 131953610063926) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607919) (lf 8855446076609772716176) (lf 942171)) (node (node (lf 84626873552489231146975240) (lf 131956428636256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023577) (lf 136903762043093) (lf 3506487)) (node (lf 10671579287) (lf 1499295) (lf 1892455) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 133051511095326) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 1679563) (lf 1990771)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 133605361344659) (lf 3187075)) (node (node (lf 17044376608787) (lf 138554169589866) (lf 17044376608787) (lf 17044376608787)) (lf 1531963) (lf 8265118743802991411352) (lf 3342661)) (node (lf 35736342732825) (lf 680003) (lf 62129454243913) (lf 3383707))) (node (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 114363102478534) (lf 68727597867093)) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025198314593337364) (lf 1761367) (lf 3293461)) (node (lf 102814874558611) (lf 35738222026797) (lf 14698520733) (lf 3473751)) (node (lf 106113677893777) (lf 127007486189767) (lf 1117020816129196200) (lf 138548129792016))) (node (node (node (lf 113809185431687) (lf 15436464230) (lf 113809185431687) (lf 113809185431687)) (lf 97318524477583) (lf 114912858316945) (lf 1693419988130267192)) (node (node (lf 47832446984199) (lf 123159664394326) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957927) (lf 118211594469526) (lf 3309861)) (node (lf 10478020867438799962124) (lf 106115557138589) (lf 193520556769360) (lf 3359079)) (node (lf 434217) (lf 14027399367) (lf 62129722712109) (lf 136349643374616))))) (node (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 15638077641) (lf 132507057873101)) (node (node (lf 113810124955787) (lf 16912859260) (lf 113810124955787) (lf 113810124955787)) (lf 792729753094504590) (lf 123709085573265) (lf 136905641107641)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 12282290327) (lf 53332287348809) (lf 3309863)) (node (lf 12684861589) (lf 139100905906333) (lf 123709555343520) (lf 3211625))) (node (node (node (lf 13355786375) (lf 102265185058846) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 120410416439435) (lf 1657386792527724592)) (node (node (lf 7674566190327676371080) (lf 12482797626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 50033618214931) (lf 13946297028757492023354)) (node (node (lf 101715631349911) (lf 16107044965) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703129) (lf 136903762043081) (lf 3375425)) (node (lf 18144022470681) (lf 1441187618913452064) (lf 1612345298024710182) (lf 3375481))) (node (node (node (lf 1006739467) (lf 12214255651) (lf 1006739467) (lf 1006739467)) (lf 10994736873683535806474) (lf 1941709) (lf 7718199347)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 133602945163411) (lf 7852433491) (lf 3293443)) (node (node (lf 50029725442067) (lf 138554706460786) (lf 50029725442067) (lf 50029725442067)) (lf 11584825526706189451290) (lf 14698569931) (lf 3359055)) (node (lf 35736342700049) (lf 1745097) (lf 136905372803303) (lf 100065222246416))) (node (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 53331750412365) (lf 136905641320629)) (node (node (lf 47830433718291) (lf 16643981379) (lf 47830433718291) (lf 47830433718291)) (lf 12685090997) (lf 1540279456911474710) (lf 3522845)) (node (lf 120407194820755) (lf 68723839311925) (lf 15101173917) (lf 3375457)) (node (lf 123708011454609) (lf 127008023109831) (lf 130307900334283) (lf 102264782405656)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 15638012041) (lf 130307900154029)) (node (node (lf 113811198697607) (lf 113261912113206) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 132505178579089) (lf 1121530463204868280)) (node (node (lf 118209782145171) (lf 128657491050586) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 66526426882073) (lf 3277107)) (node (lf 17044242358287) (lf 1581239) (lf 128658297348258) (lf 3309933))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 1053955576194228362) (lf 132507057660081)) (node (node (lf 7674638256168252833928) (lf 123157785346106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 133605092925651) (lf 1711436585663037500)) (node (node (lf 119307817394313) (lf 128658296356966) (lf 119307817394313) (lf 119307817394313)) (lf 136902151184553) (lf 123709622493337) (lf 3506497)) (node (lf 18144022437905) (lf 12953526449) (lf 127558852821190) (lf 3539321))) (node (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 44535523139655) (lf 134156727894226)) (node (node (lf 14161436819) (lf 131954281152576) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 14564368595) (lf 3482023)) (node (lf 32437673615379) (lf 12550824107) (lf 15101288661) (lf 3539279)) (node (lf 88521357631641) (lf 56630151028807) (lf 136904835915945) (lf 113259361976336))) (node (node (node (lf 43432789794823) (lf 12886327360) (lf 43432789794823) (lf 43432789794823)) (lf 12684992653) (lf 62128917192783) (lf 139104933028053)) (node (node (lf 47830433718279) (lf 123159127523406) (lf 47830433718279) (lf 47830433718279)) (lf 1499191) (lf 119311441748119) (lf 3473695)) (node (lf 120409073868939) (lf 95509714816837451367415836) (lf 1008926177527169180) (lf 3490145)) (node (lf 352291) (lf 963883583378350214) (lf 129758144512202) (lf 117657945423896)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 43435877294091) (lf 1080994218401956012)) (node (node (lf 7600842271574514024582) (lf 12214640694) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524526737) (lf 132506252353681) (lf 1024091)) (node (node (lf 6715326495144419672198) (lf 138553095848026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136281) (lf 53332287234073) (lf 3359031)) (node (lf 1288046537603203086) (lf 1532079) (lf 860261) (lf 3441009))) (node (node (node (lf 9740205152083657170950) (lf 126454441230366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524455) (lf 7315497035) (lf 132506990543024)) (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 30240126951443) (lf 133605361377491) (lf 16980484285)) (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150449853405433594024) (lf 136904298930329) (lf 3227973)) (node (lf 53328528793617) (lf 869298094524989600) (lf 127008761233574) (lf 3342715))) (node (node (node (lf 13624270987) (lf 14362001443) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 1504246261309030414) (lf 2007157)) (node (node (lf 10182981059645553156114) (lf 13825065027) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852204085) (lf 1777877) (lf 3326217)) (node (lf 87421711769747) (lf 846779546229620890) (lf 16980336853) (lf 3342675)) (node (lf 88521223381137) (lf 56630687883271) (lf 132506789159081) (lf 131951059927056))) (node (node (node (lf 113809185431691) (lf 14631157850) (lf 113809185431691) (lf 113809185431691)) (lf 11879702699) (lf 62128917192721) (lf 1135043461982617780)) (node (node (lf 30238650327047) (lf 136353267253326) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501730326) (lf 972895731106496662) (lf 3195173)) (node (lf 33537051025429) (lf 103916399599773) (lf 1135030265628426396) (lf 3228003)) (node (lf 1400995) (lf 5973352521) (lf 129207784521898) (lf 128653061865496)))) (node (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 129206509478091) (lf 62129722695761)) (node (node (lf 97317584773263) (lf 133053121708086) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849681) (lf 1728595) (lf 942139)) (node (node (lf 84628054252200188107210772) (lf 133055940280416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 119311441764505) (lf 3522871)) (node (lf 10671579279) (lf 1433759) (lf 57731273252903) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 136350046027806) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 15906480331) (lf 7852679267)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 981902380739747986) (lf 3195139)) (node (node (lf 17044376608779) (lf 133057014022256) (lf 17044376608779) (lf 17044376608779)) (lf 33539064487963) (lf 9150593986187708924056) (lf 3342663)) (node (lf 53328528777241) (lf 811075) (lf 62129454243881) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 15704809578) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 114363102478478) (lf 68727597867061)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 48934106587159) (lf 3424537)) (node (lf 120407060603027) (lf 35738222026781) (lf 16980336797) (lf 3490135)) (node (lf 123705863938193) (lf 113812943986823) (lf 1117024664621220008) (lf 85772107743256))) (node (node (node (lf 96217938927759) (lf 15704899690) (lf 96217938927759) (lf 96217938927759)) (lf 11745452199) (lf 123709085573321) (lf 1693419988130136120)) (node (node (lf 87421443301523) (lf 14362124374) (lf 87421443301523) (lf 87421443301523)) (lf 101717107957911) (lf 1777753) (lf 3326245)) (node (lf 86322065875085) (lf 139101174472885) (lf 193520556769312) (lf 3424615)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 68727060930637) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180a4a5c4b709e9 0xa4c43745998b32 0x114a4a7c7c5129b 0x7cc2d1495188de) (w 0x10141e5495383da 0x118c1fe845e92ab 0x25664a7862892af 0x1ba24adc7bd0ef9)) (q (w 0x257e393895d8f7a 0x54c0c849618322 0x259623e845e92c7 0x1b4c39849678106) (w 0x1cba4b4c3ab0e63 0x25ae37883ab0da2 0x1cac4b6c7ab0f51 0x1e5a4b8c67d12df))) (q (q (w 0x14fa4b9c7a90f56 0x16342d74975880a 0x25e629483ca92ef 0x25ee3d487ab0ed5) (w 0x6e42c1497d8b06 0x26062dd867a92ff 0x6544c1c95d0ecd 0x261e3de87a6930b)) (q (w 0x1e9a4c4c7bd0ecd 0x26042d0898b92b6 0x1ef4390498d8b76 0x263e36787808e43) (w 0x177a4c3c9870e2d 0xa423049918472 0x265621d89549327 0x1ef43ca499788c2)))) (q (q (q (w 0x11f424183ca9333 0x1b4e36986f29337 0x180c39b87a50f19 0xf34231499d8786) (w 0x26861e68460933f 0x209a4d1c3cd09c9 0x13ea4d2c823049e 0x1a8c45649a78212)) (q (w 0x54c0c949a98d42 0x265e4cb84629357 0x1f524acc5bb12b1 0x424d6c1b9036a) (w 0x1c324d7c1f90592 0xc54179470d8f62 0x26ce17586769363 0x26d61fe840509f5))) (q (q (w 0x26de31189990ef9 0xff41f8847b0795 0x6cc07581949373 0x26f616f82ca9377) (w 0x26fe13382690d71 0x2706463855311a9 0x181431849c3918a 0x271e3318652938b)) (q (w 0x6524e4c6050bdd 0x82a4e5c3a912be 0x12142c349cd864e 0x27462e98688939f) (w 0x274e1c983911045 0x1cbc4eac7710edd 0xea44ecc58113af 0x1d2e3cd874a93b7))))) (q (q (q (q (w 0x1d324eec4910b0d 0x1b3438c474d8ee2 0x1c664c185808d9b 0x277e0af81630021) (w 0x278645686971179 0x277e42689df1159 0x58442dc85b0021 0x5764ef816502ba)) (q (w 0x424efc55f1245 0x214400849e390d2 0x217642e801090a3 0xf2a426c84d0021) (w 0x15942b089e588fe 0xf9c22e49e78b0e 0x27962a889e493d3 0x14bc4f5c5650795))) (q (q (w 0xf2a4f3c9e70a6a 0x27324f6c5650ac2 0x147c4bc49cd865a 0x27be18482f692f3) (w 0x1c5a23cc4790795 0x25bc33f49f18f7a 0x27d64f8872693e7 0x1bc417b86d10e39)) (q (w 0x1d6e3d5875a93ef 0x27ee27489f98dda 0x1e9c4fec7bd0eb1 0x1ba64cc86e893ff) (w 0x42500c6cd0dd9 0x1d6c3a448499092 0x224418a89049407 0x156c1e54a059186)))) (q (q (q (w 0x224428488a0940f 0x27f43b34a09912a 0x1ee63dd87b89417 0x225446383151241) (w 0x1b443b78580941b 0xaf4362870e8da3 0x1cd41e146c58df6 0x21a6434820a941f)) (q (w 0x1b2e0ff86cb0dfd 0xb561e182d50e7a 0xea237fc6630d19 0x2144394a1193ae) (w 0x198c3284085810e 0x28562c685f09427 0x1d9c50bc7bd0e8d 0x286e24889ec9433))) (q (q (w 0x1bba50ec6630d11 0x288622b8a1f8e96 0x652511c98f0eb9 0x289641188731442) (w 0x118422e80570125 0x28a64fd8194944f 0x26a445a86a5121d 0x208c5148874921f)) (q (w 0x28ae3d587489453 0x28b61b0835f1039 0x28be40c835f1171 0x28c6401836d110d) (w 0x42519c96b0329 0x21540084a35908a 0x26e64dc863890ab 0x12c628f84b109f1)))))) (q (q (q (q (q (w 0x28de11a82390c71 0x18dc31984070bb9 0x101420586389473 0x28f636787989477) (w 0x28fe43a85091109 0x290624085c90821 0x9c613382710be5 0x1a02521c4430c35)) (q (w 0xce2522c62312e6 0x118219cc33b040e 0x82419b433b87d2 0x90c2084a47840a) (w 0x44408680109493 0x29363d886ba9497 0x293e0ff80030dea 0x19fa528c5b90cf9))) (q (q (w 0xa2431b4a538a32 0x1af435d800294ab 0x1af61fe83f28d77 0x117a52bc03108c1) (w 0x15da35ec4630d7a 0xc543fe4a5989a2 0xc5443747fd8626 0xf2a52ec86b14b7)) (q (w 0xc5c5294a5f8902 0x298628c897d14a7 0x118a2c8c1fb0b21 0x15c2fb4a63884a) (w 0x16ec3404a6580aa 0x29a630285f094cf 0x1cb24ccc9990e8d 0x18a2367c7990d9e)))) (q (q (q (w 0xc544144a6b88ee 0x281e2ab8a0694db 0x29be1d389f505e9 0x29c64bc810109ed) (w 0x1182539c3db140d 0x17243184a758902 0x1d463d8875094ef 0x1d0253cc6570cfd)) (q (w 0x153c4f247418f62 0x2340488a3493cb 0x29ee212854c8123 0x21ba53ec31711a5) (w 0x146c1e54a7f873e 0x2a0627e84f907b6 0x2a0e29083db09f5 0x1dfa542c4b70a99))) (q (q (w 0xf9c2314a878f56 0x2a2e029845e9513 0x2022546c5510795 0xcc27e436386c6) (w 0x135c1e54a8f805e 0x11044da84f91523 0x2a561ed845c9527 0xfc454bc3ff09f1)) (q (w 0x18dc11f85dc9533 0x14841e545dd8c62 0x9ac1c44a9b8a36 0x2a7e1f484fc953b) (w 0xf2a550c5330795 0xbac33a4aa389a2 0x2a3233ac6890d22 0xb7c19a4aa58a9e))))) (q (q (q (q (w 0x1a3412185da954f 0x10ac2a64aa98d12 0x11e623f84789557 0xbd223fc48508b9) (w 0x1e5c3144aad8d9a 0xc52687348f2f 0xae45274a4d8786 0xbb433b42b9856a)) (q (w 0x134427c46b58d6a 0x2ac624883ca955f 0x1f8a559c4410b0d 0x15fa55ac86b0626) (w 0xf242b94a119422 0x11dc2c145718ae2 0x2ade3b8879c8ae7 0x269a55cc4b709f1))) (q (q (w 0x136c32749a792f2 0x21da55ec4b31577 0x1a6c34e887f1556 0x2afe212845c9557) (w 0x1a22560c50b0afd 0x12fc561c5d90a4e 0x1a32562c4d10796 0x13f2563c6890486)) (q (w 0x1b140ff4a97952e 0x2b2616986430d8b 0x1a9449f84b71221 0x11240544acb8d3e) (w 0xd2c35c4acd8882 0x2b3e4c1857e8697 0x2b46542813b0322 0x642569c43d0a99)))) (q (q (q (w 0x16b42c84ad581da 0x105420c8a4c8b5b 0x101c1fe85b495af 0x2b6e2c6864e95b3) (w 0x2b7617a8a010329 0xe9a56fc36d074d 0x195c33d49f393e6 0x28642be4ae18b72)) (q (w 0x2b962e3863895c7 0x2b9e2748a0b0b05 0x2ba625384a11499 0x14be29a852f0795) (w 0x1a0414485b90c71 0x2a82575c31d0756 0x122c5584aa18a5a 0x2bb64c185829563))) (q (q (w 0x5040c84aef8326 0x14644be868095e3 0xf9c27e497d8b76 0x16e02d8a8a95e7) (w 0x1dba545c60b0bdd 0x12dc43b4ab7956e 0x2bd634986971106 0x114a57bc2b30ca5)) (q (w 0x2bee2c18af99432 0x19fc17a865715ed 0x280650082f495ef 0x18144434afd8322) (w 0x2c06304820a95ff 0x1a345638aa905be 0x2bfe57f88809607 0x2c160c8854309cd))))))) (q (q (q (q (q (q (w 0x1ccc3de86f30eb2 0x1bce07d87730ece 0x2c1e27389f90329 0x188a584caed0321) (w 0x27ec0c84b0b88de 0x2bfa586c0fb13f7 0x1e0c2d086970b76 0x2c3e2e585b095ff)) (q (w 0x1682588c1ad1005 0x1f8a589c7790b16 0x1a944364b158366 0x2c66379857e962f) (w 0x188a58dc0a90f89 0x1a5c4434b1d956e 0xf0a590c669163f 0x2c440c8473d8e7a))) (q (q (w 0x2c3a591c13b02ca 0x86e105861b0436 0x1f8a587c395162d 0xb1458b4b258216) (w 0x2aa2594c653164f 0x2c061608ac71602 0x2c04595c9bd0d19 0x147432984f9018e)) (q (w 0x262c3404b018cca 0x21f444085bb0b42 0x2cb64c487169317 0x21ba597c2f50afe) (w 0x181458f4b3193a6 0xf3459ac98b1667 0x118a59bc31709fa 0x13c40088117010e)))) (q (q (q (w 0x147c3f18b37018e 0x194c435884509fe 0x13c6590864f0b12 0x21bc52e81b9165d) (w 0x2c5c1c68b3790d6 0x2cd259cc2b31046 0x2ce408387e3062e 0x38c27a83cd10d6)) (q (w 0x19c0ca4b3989f2 0x188c232857b08be 0x1df437887bd0f2a 0x16ec57f85a10ee2) (w 0x15ee43e85f91102 0x117c3b384650b01 0x2b7438b80670f7a 0x21bc52e81b905ea))) (q (q (w 0xab402146f190d6 0x15c40ec8139076e 0xb2c10382e305c2 0x182437889cd071a) (w 0x41c411857b0c0a 0x31c59c85190fc6 0x13d427c83cd01c6 0x193c2c4857909e2)) (q (w 0x221459086530566 0x21dc58788451602 0x221c0f289e68087 0x1c6c17a869714ba) (w 0x16ec2d087810f36 0x76643e886b1102 0x7940338a5d15b9 0x12142c3845f034a))))) (q (q (q (q (w 0x21ac411811703b2 0x26dc2d041d981c6 0x2204278c5bb05c7 0x21c22f8465090a) (w 0x31c1e6801103b2 0x21e454d8a8109ea 0x194c2c482b30086 0x2c044428b210c9e)) (q (w 0xf242fc8845161e 0x2c62021c87710fa 0x2c5a0ecc8230366 0x1f8c0ec85718732) (w 0x1a222bdc4ff0a62 0x15ec55486f18c56 0x15ee435866510ea 0x1c5e296847f1551))) (q (q (w 0x127431582fb0d15 0x15ec163801100ee 0x1994329871710f2 0x117423183c9108a) (w 0x1c6c17a457b87e6 0x1e6407d83090f36 0x27431188230262 0x12742dd80810142)) (q (w 0x276232887d1102 0x286437836110d9 0x1c5e41189d30732 0x15e42fc8b330139) (w 0x21408d409d8566 0x21642280c70022 0x160a4dbc9af162d 0x1dc3e281b70de6)))) (q (q (q (w 0x1bce2328823136e 0x10412283930671 0x18ac317809d0416 0x127406082c30c12) (w 0x1bcc04380810022 0x21144358227010a 0x15e44428875089a 0xf243298b27147e)) (q (w 0xfcc22e84631642 0xe3443640418af6 0xbd40a98a5d010b 0x19c41180fb032e) (w 0xacc43a857110d6 0x1c6c5908653164e 0x188c3cc879b0dde 0x21e423f88810b76))) (q (q (w 0x11942bd88850082 0x10c1f9846308ba 0x10643b887d0bf2 0x10e2dd846f1489) (w 0x10c04ecb331101 0x1f8c2fc886b062e 0x21e43298885164e 0x2a6c26c851f0a3a)) (q (w 0x21f41e484f509fe 0x1f8c2988aa8844f 0x2aa20ecc1d90af7 0x7660ec86f389fe) (w 0x1e6607881cb15cd 0x220423783d10af6 0x1bcc43e866510d6 0x7640c689d310de)))))) (q (q (q (q (q (w 0x2c9c599886b0cca 0x21e42968b028af7 0x211433286530af6 0x16ec23782e28a5b) (w 0x1bce3b8875e8af7 0x1d7e07d84e915fe 0xf444dbc57b0139 0x16244db49cd8bf2)) (q (w 0x17e41e88b210c9e 0x279e12989ae936f 0x26de44289b710e9 0x1d7c4e98a5d1669) (w 0x21ac590864f0b12 0x1d7e43e887307a2 0x1d7c5948b2110ed 0x89c43a852d110a))) (q (q (w 0x21dc020887307e2 0x29160f185868ebf 0x188c23284730f8a 0x16843be87bd0f2a) (w 0x162404e84ff0b76 0x143c3f18b210c9e 0x22141e885f90ebe 0x21d429689b710f2)) (q (w 0x10443983f1044e 0x21b2020c87d10ee 0x440b7809d8d32 0x221c32988450196) (w 0x1042a6855709b6 0x31c21480108083 0x89e27a84f907e2 0x21da296c3991045)))) (q (q (q (w 0x26de443875f8d2e 0x10602085e71575 0x16ec4c089730c45 0x2b7a4b9c87d1102) (w 0x1c7a540c7730e62 0xc427c471f8e66 0x119422e4aff89ea 0x117c016845c9603)) (q (w 0xfa401484629607 0xe3c0504b0f953e 0x45427e40a1872a 0x15ec18b83cd10d6) (w 0x21e43f188850086 0x2a6c28f851d10e6 0xf2457f8b0f09fe 0x21bc3cc87e28087))) (q (q (w 0x76455483930a62 0x13c444241d98c0a 0x1f423183cd03b2 0x17e45818465093a) (w 0x1814440887d0792 0x76444244f190f2 0x21cc1e889cd08de 0x220443e886b09e2)) (q (w 0x194c59388790c0a 0x193c2c4804310ea 0x10430288810cd2 0x2c5a0ecc5f910fa) (w 0x2aa451f44f18692 0x27b443c81d909fe 0x19a432785890086 0x17e402086051102))))) (q (q (q (q (w 0x21dc3af888710fa 0x179c590864e8083 0x272020c8770082 0x208a021c88706a2) (w 0x10c32941d981f6 0x1042a6855709b6 0x220423789728087 0x10c2f38abc86a3)) (q (w 0x2adc2be40418082 0x1c7c17c40438c46 0x1042c68aba92e7 0x2bfc1f884f48083) (w 0x1f140408822939b 0x117458183f29633 0x260e4c181929643 0x19f2593c38f10dd))) (q (q (w 0x111c1e54b2994ba 0x642020c0411667 0x78c3f14b3581f6 0x1dd43d887349673) (w 0x111c55147358786 0x16ec2d040418082 0x1dac3ad84e69677 0x2cfe17d868c967b)) (q (w 0x173c2d882370d21 0x2d0e17d86509683 0x2d162e782190b61 0xfba39bc7370785) (w 0x16bc5a3c5b10066 0x2d2e1f585b69693 0x26462d789910b6d 0x1f8a5a6c5c70d11)))) (q (q (q (w 0x21ac52e831703ca 0x17cc1298b16969f 0x2c5658a882296a3 0x21140088a4b0202) (w 0x6dc0e68b309497 0x17ca5aac7c516a7 0x13c43294b578826 0x1a5c44386630d72)) (q (w 0x2b7c4374b598082 0x17cc1a9809c96b7 0x2b4c2108a07110e 0xf2c0208b5910ee) (w 0x2d7601c80a696b3 0x21b25afc41f1641 0x154443b4b618732 0x2c4a5b2c69716c7))) (q (q (w 0x2ba436385bd0eca 0x106425380170006 0x254422b84e509d2 0x1ef43c187470eb2) (w 0x15f43b787670ee2 0x27220cc46f07a2 0x16242d045bd872a 0x282e505857c95d3)) (q (w 0x82433b4b1389d2 0x5b406582550ca6 0x21dc56980590022 0x107c58785f30d2e) (w 0x1aa41e58041108a 0x1cee39d83c296cf 0x1bf42d08765079e 0x8b432781ff0b12)))))))) (q (q (q (q (q (q (q (w 0x18a432b865d0cbe 0x1e0c3ce89810d02 0x18043b787710f5a 0x11bc2dd80430afa) (w 0x21cc4e684ff079f 0x210c438887916ce 0xf2c219887d10f6 0x197e5ac88851102)) (q (w 0x19da5b3c31d0fc5 0x2da6327865505ca 0x197e1e58b650cbd 0x21e44398a3f079d) (w 0x108422085511642 0x21c432f869710ee 0x10cc43e887b1086 0x2d6444288810796))) (q (q (w 0x195c1c68b28879f 0x2c5c4f38653072a 0x197e3be87bd0f4e 0x11f402a81070125) (w 0x13f422e84630a7e 0x197c2d083cd09ea 0x2c3c2f985ef0b12 0x22141e58041083e)) (q (w 0x2ca63b3857c8cbf 0x2d96237877d0f7a 0x1eac3cbc2630f2d 0xd443c587a90c06) (w 0x1dd432b87b10cf6 0x21c42c4858b0c9e 0x178431e887b1086 0x2204237887d0b76)))) (q (q (q (w 0x16ec5b285a086a3 0x2d42301c88110fa 0x42408080110846 0xd4430183cd09fa) (w 0x21cc4e684ff0a7e 0x10442288790cbe 0x22142dd83cb0866 0xf3c43e888116b2)) (q (w 0xc740de83a68a7f 0x221c4f6853e8cbf 0x1104590453f879e 0xd4430147a9883e) (w 0x28fc3d4887307a2 0x21d4442843310fa 0xd444f6887886a3 0x221c50388770a7e))) (q (q (w 0xd465ac83cb079e 0x145428882631339 0x1e5459486230c52 0xf3e2dd887b10e2) (w 0x15f429fc97b0cf5 0xe9a301c6b90cae 0x6b42bf47a994ba 0x2ca62478636933b)) (q (w 0x2d460d981cb1661 0x2c660dc81cd1631 0x146427c81010fc5 0x17541054b5989fe) (w 0x110417082710c62 0x198c32986b9087a 0x2dae22085dc96cb 0x211434b888716ca))))) (q (q (q (q (w 0x2d961a883cb0082 0x11545b6ca190b01 0x128456b4b6f80d6 0x13942e0801d094e) (w 0x1d642d085a708a6 0x1dc43de87830e8e 0x15f4589876f0ece 0x99431b401d87a2)) (q (w 0xd4c02c844104aa 0x10842f9884515a6 0xf2c1a88b6510ee 0xe5443543518082) (w 0x1f12253c86d0943 0x6e40db886f055a 0x13c627886b88b83 0x194c0208b1f0cca))) (q (q (w 0x15323a3c3510cca 0x44595875982de 0x1a340638303044e 0x89e28e84f915fe) (w 0x32c26b8b3f1655 0xc0e2f9854d069e 0x1a6407d852d10d9 0x1e043cd871b05ea)) (q (w 0xc2417d85a110d6 0x135c344868d0b72 0x109443983d10566 0x211411388750606) (w 0xd5404e422790fa 0x221a04ec5f30a9a 0x1d1c43b8557044e 0x193c2c486530082)))) (q (q (q (w 0x2542113c3510cca 0xe0c437430395c6 0x1c6e07d82f486ab 0xd423a3c4db06a1) (w 0x13c4443476f89ae 0x1d1c32980410d2e 0xb8c355898c89e3 0x21f444085bb08de)) (q (w 0x119457184528ee3 0x27420987710bba 0x21d443e888507a2 0x2762a78879147e) (w 0x9541ce82090595 0xd3c02c80cb02e2 0x10942ac85f30a9a 0x2742ab88868ee3))) (q (q (w 0x21dc3b88873139a 0x104422876f09e2 0x1624329822706a2 0x15fa04ec7470c9e) (w 0x17421642279502 0x22021a8c5f10bde 0x2c92278c87d1676 0x1d1e4378a5d063a)) (q (w 0x13c44a88a2b0efd 0x26243be476f9102 0x1df607d886a8ee3 0xc0a3bfc5b90c65) (w 0x109443983d108de 0x2542181c54d0826 0x2af4216478187a2 0x13d23cdc3c900ba)))))) (q (q (q (q (q (w 0x10943af47bd87ce 0x19a4443879b108b 0x16342f7864f142a 0xf2a3cdc09d0082) (w 0x16342f7879b087a 0x18c204ec041013a 0x1ac0c9479b8b8e 0x1ac51081929313)) (q (w 0x28ae4f689b69443 0x88a2c7c1fb0b1d 0x7ec2c9422383ea 0x9560fb82548b27) (w 0x95a12cc1f704b1 0x7d4112425783ee 0xb2e0fc82ca844b 0x2424dec1f91379))) (q (q (w 0x136c35a4091810e 0x7be0f782468d6b 0x1982123c5970b89 0xeec20d45c58b36) (w 0xaf60f882bc8837 0x12aa109c1ed0425 0x7b410a44ab877a 0xf661dc83d8842b)) (q (w 0x12c20f9c1f30b15 0xf7452044b18202 0x166e2cd8ac88b17 0x86a330c50b0f31) (w 0x142400e421b8012 0x1b1e3638002803b 0xa364c6c90005 0x1b0400146bf8d7e)))) (q (q (q (w 0xe36180028d83 0x7fa361c6f503fd 0x1be40ff46f58dee 0x1be637d81fe8def) (w 0xb720ffc6fd03fd 0x1ce41e142dd8e2a 0x1bee3da86a68787 0x1b92353c7b70d4d)) (q (w 0x1eac36f46e58f76 0xb763d582dc8dbf 0x1b8236dc7330db5 0x1ccc37346e18e66) (w 0x1bf63d887748dcf 0x1afa380c7b10e01 0x1ecc37a46bf8f66 0x1c563d287768deb))) (q (q (w 0x1b02382c7a50e09 0x1e9437b46c18f4a 0x1cce3d287368def 0x1be2001c7930005) (w 0x1e4c1e146f98f26 0x1b663b286d88787 0x1d5236ec7650db9 0x1d9436347378eca)) (q (w 0x1ce63b2873a8d8f 0x1c2236bc7250dad 0x1c9438947098e4a 0x1b2639286c88e27) (w 0x420fac1f50021 0x7ec00842038406 0x7de0fb801083f7 0x420fcc1f90021))))) (q (q (q (q (w 0x214c00842018402 0x1cee41080108e4b 0x423aac8630021 0x24105401190be) (w 0x36006820a8013 0x7ca007c00f0415 0x166a0f9c595077e 0x288c2d0420b83e2)) (q (w 0xf2c2598a2a8b37 0x10f42f74765813a 0x143428187388eeb 0x117c02a8a348eef) (w 0x1d942a88a2a8f27 0xbfe17f89bc8ecb 0x21da3ccc58f0c9d 0x1eae43f87a58d42))) (q (q (w 0x1ec6006800903f1 0x1d943d9c6a110fd 0x1ede1af83a68f6b 0x19423ddc09108c1) (w 0x18da410c4bf019e 0xc741d54853888e 0x218e30885dc90bf 0x21aa515c39d1045)) (q (w 0x3b40788823073a 0x28a60358a289483 0x139a540c6c70e21 0x2c824ffc67f13fe) (w 0x1a8c4364ac9883a 0x2b8e510882295af 0x2aea592c1431669 0x134c32a4abb89a2)))) (q (q (q (w 0x287c0c944d38ca2 0x21aa59fc4591657 0x64c4114b65871e 0x2dce02b843096e3) (w 0x1eaa5bac46108ba 0x9b430c47ab8a9e 0xf2a30cc6310c72 0xea23b2c7650f56)) (q (w 0x26423d5c94f1462 0x12bc3de4b77879a 0x2dee364877a96f3 0x1a024d1c49f1345) (w 0xa242dc83ab12de 0x28d24b7c6370c62 0x2df6006800f0012 0x2dfe159849f0ca5))) (q (q (w 0x16e45c0c20d0b69 0x2cae59584549707 0x1df2570cae10c61 0x29723bec9d3071e) (w 0x2e1e1d58b85872a 0x28d25c4c69510fd 0x28d208ac10f022a 0xe544364b8b87da)) (q (w 0x1d943da8b62971b 0x1ed61e684528ecb 0x153c5b1c69d10ed 0xf2c5c7c7651106) (w 0x27fe07889fe9723 0x21dc5c9c69d1105 0xca41978b7c972b 0x141f98460972f))))))) (q (q (q (q (q (q (w 0x2c8421883f380ae 0x2e6e4af83a69733 0x2666311899908a5 0x13d25cec1911045) (w 0x9a430d47b58f6a 0x13ea5d0c5f7173f 0x3c42734ba381c6 0x2e9e2fc8622974b)) (q (w 0x2c1a4ffc31713fd 0x2c1e28780ed035e 0x91a5d4c60506a1 0x28d23c3c6f50f0e) (w 0x19c4d04bab80ae 0x1a6c43f49a189d2 0x2bfc0628a34975b 0x191433f4baf89f2))) (q (q (w 0x1ac583464585ea 0x7940ea87e31046 0x129e07d84a6960f 0x28d25d8c6931105) (w 0x28d2538ca710212 0x221a5d9c16902ce 0x1b3c3144bb58d26 0xf442d04bb78756)) (q (w 0x253c42f87e29773 0x6940f081db10de 0xb427e41e183be 0x2eee2dc863090bf) (w 0x2ef61cc81971045 0x21bc5dfc1c51421 0xa241358b7d06fe 0x18c431b88030b96)))) (q (q (q (w 0x1ae4220856d06b2 0x16345b54bc18c22 0x94c5c5899096d7 0x12ec0208a150b1a) (w 0x1dd41a84b8b813a 0x8cc1234bc38082 0x16e452e86808467 0x15b41e54247855a)) (q (w 0x50c4018bc58ad6 0x2f265a8857e978f 0xe9a5e5c1cb0fc5 0x8b433e4bcd8396) (w 0x13022e1c5c30c52 0x2f3e27d84f50192 0xf845e8c5c90b5d 0x2f56085822297a7))) (q (q (w 0x13ea5ebc3e10b5d 0x16345e94bd987c2 0x10041fe863097a7 0x18dc203863297b7) (w 0x2f7e14483aa97bb 0x2da25f0c2ad0c71 0x5c22c4be38b1a 0xeaa1e9c3d309d2)) (q (w 0x2f9627e886f0e8e 0x25425f3c58d0bdd 0xd4420983c516ee 0x2dde226858d0bde) (w 0x2fa634082d70b89 0x2fae33484af0c9d 0x19425f4cbe90cf5 0x2fbe15f8bed8cd6))))) (q (q (q (q (w 0x114c02680170d91 0x268c4bb4bf188ae 0xf1c2e4861917c6 0x2dc25549a3878a) (w 0x2cc25f9c4e509d2 0x1d5a598c1ad038a 0x13a405b84ab17e2 0x17244bb4bf589ca)) (q (w 0xfd41e14bf78082 0x2fcc24f8753013a 0x220c438887b09ca 0xf2c259809c97e7) (w 0x2fee1f28a3497f3 0x8ce33d82330cfd 0x25da5b2cb6510dd 0x57c51a4bfd879a))) (q (q (w 0x181c21085ee97ff 0x114c026841a9803 0x42458a4c0388ae 0x2e72525ca4b0222) (w 0x200a58ac0e3020e 0x2fe25cec55f1662 0x17245f38c058842 0x1f12603c97717ee)) (q (w 0x6940278055014e 0x15f42bf8a3508e2 0x1dac20183fd07ca 0x2f9c2fb875b0082) (w 0x127c25e854709ca 0x2972027c3cd0b1a 0x58c2bb4a2b9456 0x17245034c09950a)))) (q (q (q (w 0x1ac43184c0b938a 0xe9c4eb857e981b 0x2f8c1e3809c981f 0x2a5c18385b49823) (w 0x13d2609c3e10b92 0x2741f089770816 0xf141e38c08982b 0x302625b809d0856)) (q (w 0x13ec2da823517a9 0xf842e48bdd134e 0x2f563028a070ab6 0x2f6c538ca7109ed) (w 0x10842158547140e 0x18145ea85910bde 0x305e1f08a0697ab 0x58c5424c1989ea))) (q (q (w 0xbd432384e69837 0x1dcc3b3871f13fa 0x6e44b784650b06 0x2974435882301f6) (w 0xe341ca839910de 0x21b434988870c0a 0x307634d887f0d3e 0x1a7c436816f1555)) (q (w 0x307e34f8b8c9557 0x190c2dc8b811361 0x21ac52e867f0d02 0xe344378c1f1703) (w 0x1dac4b687730e3e 0x1a7c4368c1f8afa 0x308660e888108de 0x1534503816d17f5)))))) (q (q (q (q (q (w 0x30841e689510826 0x15f43b38a171556 0x1a7c4368693110e 0x2fee60e888108de) (w 0x27541cc897f1045 0x21ba610c7ad12ff 0xe3444283951702 0x2e06441869f10da)) (q (w 0xf34505ca0b09c9 0x30844bf871d1702 0x22042378bfb093e 0x221443a8a3f183a) (w 0x1a7c436838d10de 0x19044c0497f9106 0x1dac4fe896d09ca 0x2204237857d0ece))) (q (q (w 0x25fc43e83d1183a 0x220c51f8875110a 0x25fe5f887448c83 0x11942378c0b1101) (w 0x9a41e2861a9703 0x16345f385f70082 0x302e1f285b697f7 0x302a610c5b912ed)) (q (w 0x16341638a350442 0x188c1e68c209817 0x1db44fe8a3d09ca 0x2fdc5fd4c238ece) (w 0x30442a3804f17ce 0x16c25fbca3f10ea 0x88a612c5b70802 0xb2c12a8007040a)))) (q (q (q (w 0x28542158c0b069e 0x193c17286b117ce 0x16345038c250caa 0x220423780429817) (w 0x25dc60385f90b72 0x302c2a3804f17ce 0x190451f887517ee 0x2fde5678b34809f)) (q (w 0x4ec0b58823035a 0x85415e82f8984f 0x8cc33f85c3061e 0x1c3c38384ab098e) (w 0xc36387570f12 0x13a409e84510d92 0x6440ca84e707a6 0x285c4fe8a3d12da))) (q (q (w 0x1db43b586d30e3e 0x3ec2bf87730ece 0x1141cc8823035a 0x309c2a68413085e) (w 0x210c438839510d6 0x28fc43a8885089a 0x19042ce863d0a82 0xfd42ad86a310da)) (q (w 0x221c2af8803140e 0xe027887f0d2a 0x3ec119cb3d0afd 0xe644378823038a) (w 0x127c1ca886b071a 0x21b42af88030006 0x21fc34a86a3110e 0xe51f8875009e))))) (q (q (q (q (w 0x16242f38bbb0b41 0x21fc04e83c716d2 0x2842027c8870d2a 0x208c43781ad06be) (w 0x2f741ce838f0512 0x131c4c0430f8c0a 0x27f44b68bf509ca 0x15f43b3876b142e)) (q (w 0x221a1e9c3d108de 0xc3c43f442f8b7a 0x157c4018b8d0d46 0x2bea187c42f140e) (w 0x208c0dc896f08ca 0xe341cc886f14ba 0x22145b485e708a3 0xf44209809d078e))) (q (q (w 0x21f41e98881061e 0x28fc2a0863d0006 0x21c4421888510ea 0xf1c2bb81650a9a) (w 0x1a5443f809d078a 0x1a6443685790c82 0xacc59b44c7910e 0xd7c5df45bd81f6)) (q (w 0x19ac1bf86b88b87 0x21bc15182a916fa 0x18145ee82890b86 0x1142383c6a310fe) (w 0xf4c44083d10c0a 0x114643688711086 0xe6432a85bd1045 0x11442c7886b071a)))) (q (q (q (w 0x21b4613854d0826 0x281c2af88030e0e 0x2204187886b098e 0x18f4001887d07a6) (w 0x21d451f85410c82 0xc3e4388843110a 0x5ac401899d1045 0x6e42bf43d382ca)) (q (w 0xe341cc886f1046 0x1a64436875b0ed6 0x1dac2bf8b9d110e 0xc3c24f84e50eb6) (w 0x21d4001887d07a2 0x6e44b74003947e 0x297400e882308ca 0xe3443e839910de))) (q (q (w 0xe541a885890b1a 0x210c438887b0c0a 0x193a00ec877089a 0xc3e2c68b770d62) (w 0x21f420c84150f01 0x15f43b38a17061e 0xf1400e888108de 0x210c438887b013a)) (q (w 0x21b451f8875110a 0x221c34e88830d4a 0x21dc350887f0d2e 0x10f41a8401d8006) (w 0x91a187c58d17ce 0x271431b87c50f4e 0x1394232847113fa 0xc3c43e83d11416))))))))) (q (q (q (q (q (q (q (q (w 0x21b42268605072a 0x221c34e88830d4a 0x21dc350887f0d2e 0xc3c2fc8c22848f) (w 0x15f450583d110fa 0x127c123888108de 0x21d4442844d003a 0x21fc34e8883147e)) (q (w 0xe00188770d42 0x13ea00ec7010425 0x2f6c27a424787da 0x1c1c30284ff0833) (w 0x1a8c43f8699110e 0x2fa2228c69f1106 0x1e443d185990782 0x98c11682d70d96))) (q (q (w 0x25b431489810d02 0x10c3b6876b147a 0x642263c5bb0afa 0x5040d685bd8e32) (w 0x1f8c07181071046 0x131c27f851909f2 0x200c228888108de 0x302c503855f10fa)) (q (w 0x220c443887f096e 0x21ec34f86990d46 0x2cc44b744519086 0xab427b886f0e8e) (w 0x11c44e287c50816 0x18145ed8bdd08ca 0x1c1e1c68be48c83 0x1c3e202840b1389)))) (q (q (q (w 0x1dcc3988b310e0d 0xa245ed86410afa 0x1a6c43f860517ba 0x19064418693110e) (w 0x17bc2c88b81183d 0x114443686410a8e 0x2f6c2af8803110a 0x1a4c4438a070c0a)) (q (w 0xc441869b10fe 0x1c3c5ea87e30a32 0x1a6c43f8003110a 0x220c3498887140e) (w 0xdc452d82128c83 0xf5436186030e02 0x168c13185f9045a 0x18a4311868109e2))) (q (q (w 0x26042dd863f0cb6 0x210c43d8c1f10fa 0x22042378693110e 0x21f431f89808c07) (w 0x180c1e683e109e2 0x1dac4ad8a3d12da 0x180e2be87670eda 0x28d231fc88108de)) (q (w 0x1f8c53883e316b2 0x2aac31f84ff0a32 0x11bc30188828c7f 0xacc17a46039102) (w 0x1dcc1ab87018e3e 0x7142f985810d6e 0x1d1c437825310d6 0xe3451a80e30216))))) (q (q (q (q (w 0x21ba383c9a709f6 0x1e460e28789871a 0x94c2dd8ba70be9 0xf8451a887d0b22) (w 0x1db451e870707c6 0x14643f187910b02 0x151c2a4860309fe 0x2204237863f0972)) (q (w 0x156c2af88030c82 0x1a6c443887f140e 0x114443688830d26 0x18c2301c8850006) (w 0x2f6c27a84050816 0x15dc0b28a850bce 0x2741e283c716d2 0x15e4443869510fe))) (q (q (w 0x1c3c20c463f896e 0xc5c17a44198c0a 0xacc162864190d6 0x1c1c60686528e0f) (w 0x2d442bf87730e3e 0x101420580e30fc6 0x1e4627a84fd0a52 0x163c32786b117b5)) (q (w 0x267625b841907c2 0x267427a84ff0f21 0x12dc442863f140e 0x1f8c18b897c8c7f) (w 0x13d427e85291496 0x2a14209876f079a 0x2da42bb858902ca 0x30241e283c710fa)))) (q (q (q (w 0x21ac43f809d182a 0x2214443842f0d2a 0x220423784b70af2 0x195c53084a0885f) (w 0x6fc38f87070ca6 0x38c2be87e30ee6 0x13d427e84ff0a52 0x178c3b7470788de)) (q (w 0x21ec26380430bca 0x21f42dd846f1086 0x178c43f45e59102 0x104c215876f1332) (w 0x2d6451a816f150a 0xf8443e85bb0bca 0x200c38383cd07c6 0x10bc3548a070abe))) (q (q (w 0x12dc31f888108de 0x114443686030c7a 0x1cd2217c003110a 0x15ec4cc81f3082a) (w 0xe9a228c46f0b76 0x2a1c3cb457b92e2 0x1942301c4f10b32 0x2df4335863f8582)) (q (w 0x25dc1a885d10c1a 0x17461e2858d07c2 0xe3443781b90b01 0xf2a383c79d13aa) (w 0x2745e184af16d6 0x192435c476f8c0a 0x15bc1a8837b0f23 0x1dbc1e283c70832)))))) (q (q (q (q (q (w 0x257458a476f8c0a 0x208c1e78143035a 0x200c27d87e3020e 0x10cc2b684ff0a32) (w 0x12bc43e83cb098e 0x210c43d809d1716 0x220c43f8887110a 0x1c1c5d343cf9102)) (q (w 0x5841ab864d06a2 0x269c4118a3504a6 0x13ec3f184bb020e 0x131c27f851909ea) (w 0x15bc43e837b0b76 0xf3c1e283c70ba2 0x21dc442884310f6 0x221c43f876f1102))) (q (q (w 0x180a1e7c5791106 0x1ce43bc878f03e6 0x1454288843308a2 0x21f42f283cb0b76) (w 0x21ec04e8b8b095e 0x21b434b888510e2 0x220c350887f0d4a 0x180e440846f0d3a)) (q (w 0xd5c35c864b06a1 0x5861bd825302c2 0x58451a84bb16b1 0x179428884510bf2) (w 0x17441f1856f10fa 0x180c1e283c707ea 0x220423783cf079a 0x1134438887b0ede)))) (q (q (q (w 0x1a944368579110a 0x1a8443f8697110e 0x10bc43b869d1106 0x40451a40038006) (w 0x1e441a841618212 0x10b400584be879f 0xc5c18e8b64885f 0xf9451b822288a3)) (q (w 0x17962c68c07184a 0x197a301c7ab10dd 0x1e24326c8031462 0x21bc0e086028cbf) (w 0xe34301c7c51006 0x180c3268b388e0f 0x25dc43e476f90de 0x7860f0876e8f23))) (q (q (w 0x13a43b087310cbd 0x13fc29a87e301e2 0x1d9424885870aaa 0x12aa32fc39510d6) (w 0x1bc36485030eae 0x4fc09e84e909d6 0x14b459a80fb032a 0x2b7c393895d13fa)) (q (w 0x210c43885551006 0x22145a781a510d6 0xc43c8877072a 0x3ec2878a288edf) (w 0x79c41187e30f8a 0x1dbc43781d503ca 0x21f41e8865f034a 0x12441ca886b0bca))))) (q (q (q (q (w 0x1a5443f8875110a 0x1a5c43b869910da 0x221c34988830eca 0x2f8a2f2c00310f2) (w 0x193232fcbfb0a8e 0x1a043f187af0e62 0x2562326c4ff0a6a 0x119424986030d9e)) (q (w 0x14d45b3864c8edf 0x21f42dd876f0b0e 0xf1c44285550cbe 0x21dc43788810eca) (w 0x220c34a887f0d2e 0xc43c88870d26 0x1a64436838d0bca 0x17fc311464d910e))) (q (q (w 0x19744c0476f88d2 0x1de43b7877717e6 0xf442dd84f103e6 0x25b451e865f10fa) (w 0x1cac39689fd12b6 0x21c443d81e10e4e 0x1a5c43b8875110a 0x1d941e3869510fe)) (q (w 0x21e444386931106 0x19342f288810006 0xf44608887c8cbf 0x11cc5838a25093e) (w 0x1f8c3e280ed00d6 0x7540f281e71046 0x220432681a50cbe 0x1a54441887f0bca)))) (q (q (q (w 0x221422688750d26 0x756443800310f2 0x17961e383fd179d 0x13d2326cbb1110d) (w 0x1d9429083fd15ea 0x1d9429088870b0e 0xc43c81d50c9a 0x1dde0b78bae8cbf)) (q (w 0x13c34c8a8510da 0x2b7c43e872712b6 0x200c1e683e10e8e 0x12dc2aa84f509f2) (w 0x14844378887110a 0x6940ea864d0eca 0xc43c865f0b0a 0xf142e48618809f))) (q (q (w 0x221c027875e8e8f 0xf341f084f0809f 0x12dc5b484f50b12 0x256c3af83c7110a) (w 0x13c44081e10e4e 0x19343b285210cbe 0x21e40ea8887110a 0x1a64042404f8006)) (q (w 0x2772027c887009e 0x154c5b140858e1e 0x220c0018879009e 0x21dc04287b283ab) (w 0x21e40ea87650aa6 0x2e1a0f0c04f0006 0x253c0e0879f0e62 0xe343e2886f12b2))))))) (q (q (q (q (q (q (w 0x124c1fe897710fa 0x15a44018465080e 0x84a32fc8810eca 0x1c2414880f101de) (w 0x1dec1d584e90b4a 0x7cc39889fd12b6 0x1a044c587af0f4e 0x21f42dd81bd063a)) (q (w 0x21f41e887891102 0x102c43a87e312ee 0x13fc290853507fe 0x21b443f865f0b0e) (w 0x18f444286a50d42 0x154c43b85691006 0xc43c81d50eca 0x12fa077c1e1009e))) (q (q (w 0x1ac432786510592 0x2df20f0c30f0b1a 0x3084314465f86f2 0xf341e88a3d10fa) (w 0x11cc4c48a210dde 0x253c40187c50286 0x21e40f281db03c6 0x3bc0d281d50006)) (q (w 0x1e5e302896e8e13 0x13c2a9857110ed 0xeaa2b8c00310f2 0xe543938289169e) (w 0x2624302895d0c6e 0x1c2443787c51102 0x69444281e503c6 0x1a8443f80ef0b0a)))) (q (q (q (w 0x208c0a186a510da 0x21dc2b488030ae2 0x13c00188790aa6 0xf440f0887c8e13) (w 0x2b54376875b09d2 0x1c243f1850f01da 0xf1c442844d09ba 0x3bc0d281d50eca)) (q (w 0x1a9443686a110fe 0x200c2b888230286 0x21e42a988770ad2 0xaba0f0c04f0006) (w 0x175c1e7863706f2 0xf1430289c50832 0x220423989588e13 0x26243778a3d0e12))) (q (q (w 0x6940f281e30f8a 0x11343b285d110fa 0xf3c1ba865e8e13 0x18144e284190bae) (w 0x1b2c3d147ab878a 0xb3c26485c504be 0x1a041d383ab041e 0x1c9c17b82f50cfa)) (q (w 0x1bb44ae86cd12da 0x25c618e80eb0322 0x394074806d149d 0x64c12f83650522) (w 0x1b4c1d383ab0322 0x98c2cc40e98e62 0x1ce431486230f1e 0x15142788415089e))))) (q (q (q (q (w 0x194c328849f0b12 0x19f434086570992 0x1d8c3c2879f0f5e 0x25c443582c501d2) (w 0x210c438887b063a 0x6941fa863d0d52 0x200c0a187090fc6 0x16ec2b888230ad2)) (q (w 0x3bc2c287ab1102 0x78443a85d110fa 0x21b43b286a110fe 0x21e42a988770d4a) (w 0x113402781d50006 0x1a944368789110a 0x21e4027855310ee 0x15641e540038006))) (q (q (w 0x173433a404f8aba 0x3a64018559009e 0x3be4e9886f038a 0x17bc2fb8447173d) (w 0x446088824683ab 0x7866018741141d 0x11bc44085d31389 0xcc111441588ca)) (q (w 0x2d82227c5b10b5e 0x151644188230d3e 0x2d043488301089d 0xc2434545718b62) (w 0x3d427545858756 0x181c2f744a98952 0x1c262e983ca8ba3 0x1d8e293851d0795)))) (q (q (q (w 0x2f5a3c7c5cd0b5d 0x12e427a47ab8b9a 0x10ac1e58a3507c2 0xffc5a449718842) (w 0x14c41e5498b8b5e 0x11044aa49998a72 0x6b4074495589ae 0x104c2a387b481d3)) (q (w 0x267611d8b7c8f6b 0xfb42e6802f0b69 0x10844b883cb048e 0x25c630583ca848f) (w 0x21ba512c3310d21 0x8ec1d58b7d0546 0x28a61848bdd0512 0x1a2a52dc361074d))) (q (q (w 0x2a2a530c671063e 0x1c0c10a4a718842 0xbdc37a806f1517 0xa441468365032a) (w 0x21ac1d583a701f6 0x21ec1c6839510de 0x1b4c184859d1086 0x1cc451488810e3e)) (q (w 0x6b420a85810ee6 0xc503855f1006 0xbc0b081169453 0x16d425c839504a6) (w 0xf8460c85f309f6 0x1ac45148875048e 0x1734348868905d6 0xc0c68557140e)))))) (q (q (q (q (q (w 0x1f8c330886a848f 0x2e5c199832310de 0x1ac05287c48cc3 0x188c4404a2980ce) (w 0x2df2555c5b90ba6 0x1ac42fa824b0cc2 0x2aac34486910ce2 0x1b243a28c03086e)) (q (w 0x12a4209806d00de 0x21c41e8845308ae 0x285c123887d1086 0x1db451e876713fa) (w 0x157c40181ad0b02 0x21fc43b8a07082a 0x19458d44a98006 0x92c129806700d6))) (q (q (w 0x38c2fa8289032a 0x220427d85f90c52 0x100420784071556 0x198600185b90ba6) (w 0x7ac4358a291375 0xc8c11d82410fc6 0x2df45cb80650666 0x1ac42fa824b04a6)) (q (w 0x198434486910ce2 0x28f425488750f6a 0x1d9c3b686d3142e 0x200c0d685810ee6) (w 0x281c2ad855f082a 0x21e443b82470b22 0x1a7c4368545031a 0x1a4c443869b10fe)))) (q (q (q (w 0x2b9a123c0031106 0x1282254c1b301da 0x21f42da820d05f2 0x27f427383d10c8e) (w 0x1d9c07684a90e3e 0x15f43f188750ee6 0xffc29c840b0a4e 0x91c27f8a07082a)) (q (w 0x1a6c443886d10fe 0x21e42a286930d3e 0x91e43b88830006 0x12861e384070ce9) (w 0x221a2a2c6c90e89 0x91c44186930aa6 0xc7c346424790ee 0x18cc11d86908cc3))) (q (q (w 0x2df24ddc6050baa 0x2f2c4374a298ce2 0x2c561e38b8e960f 0x1f8c58dc0f110d5) (w 0x2e442ec8b7c9663 0x2cc259bc60b0c1a 0x2712598c3230666 0x11943684b399562)) (q (w 0xe141c38b7c8da3 0x2d665e38822967b 0x119423789c51101 0x220c34e824696c3) (w 0x262c276809c848f 0x2d8e4bb858d07fe 0x2745b2c40109e9 0x1986333866096cf))))) (q (q (q (q (w 0x2d9a5b5cb41089d 0x30145fd4b67896e 0x12f432a4b778b9a 0x15c62c685709703) (w 0x2e1e2e68041061d 0x1d1a31dc2a50c75 0x2adc2c04747880a 0xe0c0e2886e9717)) (q (w 0xb9c59e8b7d1006 0x2e360758190967b 0x208a5c7c40b140d 0x11041e54b91835a) (w 0x12dc5b28a06973b 0x149c04e8b8896cb 0x1a5c43b8003096e 0x16242f74b9f848e))) (q (q (w 0x13943ae898f0b42 0x10845f3887d07a2 0x2740208bf9093e 0x102c5c48bbb90ee) (w 0x91c34b84ff0b72 0xc0a5dfcb9f10ea 0x1f8c254882302d6 0x12a627f809d0a72)) (q (w 0x21b4254849f1415 0x13fc43c846f0d32 0x21f41e8869710ee 0x91c0018bbf16c6) (w 0x12a65cf8875089a 0x290629c8a410fc5 0x1394274849f013a 0xb043294bc389fe)))) (q (q (q (w 0x13fc2be4bc78cce 0x199c0e585849797 0x14e44378b7d0fc6 0x18241448be10556) (w 0x18c431c87c50082 0x1dac5e5846508e2 0x2f0c3b0875b0e62 0x21f41e884a91102)) (q (w 0x21e4001844d16c6 0x2efc5cf8875048e 0x2ad2254c8871712 0x21bc1d38585872a) (w 0x1cc4352886d06e2 0x200c0df857f0ee6 0x1ae443b856d06b2 0x14ac3058a070fc6))) (q (q (w 0x13fc43c87630a4e 0x91c25480030cc6 0x16244c785a0973f 0x33c27286510eba) (w 0x127c26784bf07a2 0x102c5c3809d10fa 0x198c27f844d0b72 0xb1458d4bbf90ea)) (q (w 0x27432985390fc6 0x282c4368b13093e 0x21f41e884ff0d4a 0x11345df8b6316c2) (w 0x12a4001866310f2 0x15045cf8875048e 0x1d141e08c029417 0x285c4fe8bf117ea)))))))) (q (q (q (q (q (q (q (w 0x15f4589876701ce 0x1f8c5b1887d07a2 0x281c29c840b082a 0x2e7c43a8a0b10ee) (w 0x113442188710bc2 0xc27f88790c7a 0x1ecc073c2470952 0x282e2ad8762882b)) (q (w 0x21ac17a80fb0a59 0x2c6e18482b3058a 0x127c2738a41140d 0x1c7c4fe8b1b0ca6) (w 0x198c27f87730ece 0x2df2520ca0b10ea 0x184c1558b618656 0x2d4431886390fc6))) (q (q (w 0x11bc23888810f8a 0x29042be857f08ca 0x2e3c34586a310da 0x12a433184ff10f2) (w 0x39c43f8003048e 0x139a073c41510ee 0x27c44fe82f516fe 0x2c1a20ac3a70e4e)) (q (w 0x12a65be8b970656 0x1e461e683d10f21 0x300c27284a312fd 0x17fc50b89fd17e6) (w 0x15f458980430ece 0x11bc43f884310e2 0x7340dc80709483 0x16942c086d90032)))) (q (q (q (w 0x7cc4ad89d50ef2 0x1dbc17187950f3a 0x115c02681e10bfe 0x11bc438887b0f02) (w 0xf4452085010a0e 0xb8e39a81f280e3 0x2a1c3ca85a10ede 0x1e2236cc749142e)) (q (w 0x141c28086d900e2 0x2ddc43e83d11482 0x18f4438887b0c3a 0x2d9c43a85b9110e) (w 0x1a32038c87f10ee 0x19243f1824b16c2 0x3004210850b0be6 0x2fe45dd809d0082))) (q (q (w 0x21d42dc85d50ba6 0x220236cc87716ce 0x1a5443f86d900e2 0x1c6443869910da) (w 0x22042378b6d12a1 0x195420985e717b6 0x26bc1e68a4b150a 0x27427a84f9175e)) (q (w 0x21e425b8c0915fe 0x128c2a2841a8db3 0x139402680170782 0x27f44a8845717ea) (w 0x15f45898767142e 0x184052401788de 0x2df4518803f03ae 0xcc4199886f129e))))) (q (q (q (q (w 0x199c35786910512 0x1ee431386890cae 0x221c3b68769147a 0x1cd60dc852c8a8b) (w 0x1cd45fc85450b01 0x78403384330bfe 0x141c237887b08ae 0x1f8c512886f0a02)) (q (w 0x18f43c880170a16 0x1b6443a88711086 0x1a5443f869910da 0x2c7c0388877110e) (w 0xc12380e710f2 0x1db439a85808a8b 0x289443785450e96 0x11bc00b850b0fc6))) (q (q (w 0x1e4431e884310e2 0x1a6443686d910ea 0x221c34a887f10ee 0x21e40738b1f00e2) (w 0x2d5a00bc2470006 0x2df422986090496 0x2c4c3b38b31142e 0x18244ce45458afa)) (q (w 0x2b8a3b4c6310c72 0x1f141cc813b039a 0x192c13582a506ae 0x182412585f10c66) (w 0x2894199886f16fa 0x11942a2850b0fc6 0x1a2434886670ed2 0x21d43c880171102)))) (q (q (q (w 0x1a5443f88770db2 0x1c4443869910da 0x91c43c80e7163e 0xc2434840178006) (w 0x1ae41bd856e80e3 0x12a45c545458cc6 0x15142fc860d0c46 0x2e1c55483c5078e)) (q (w 0x1a84352887f10da 0x1a34563887910ee 0x187433186890b72 0xe9c1aa8b7c8db3) (w 0x1ae41ac8b3d05ce 0x10c3b985f90e62 0xe9a1aac3090afa 0xc241ac8b3d13b2))) (q (q (w 0x188c0e28b8a8f03 0x1ae42af85f91006 0x1f8c198886f0f02 0x2d9443a83550a16) (w 0x21e4226846f0db2 0x1a242dc868d158e 0x5c12380e70cc6 0x184c35c43558006)) (q (w 0x197e173865e8db3 0x21fc43686050d72 0x21da3c0c6a10d4a 0x1a345638781140e) (w 0x39c33186890ba6 0x5e0018017048e 0x2202073ca070f49 0x193a00bc355002e)))))) (q (q (q (q (q (w 0x16842c483559042 0xb7c5be478187a2 0x16242fa86510496 0x256c22985a10826) (w 0x28f45d3479d942e 0x2b7c393872d0f3a 0x1a34184838d10de 0x5c12387650a66)) (q (w 0x17d23cec1a50006 0x114c2d084130b12 0x2ad2410ca1712b6 0x21bc3018adf03c6) (w 0x6944438727071a 0x1cc4301499d9006 0x2aac1c680a90f3e 0x17e4136827300ce))) (q (q (w 0x267450b882108ae 0x199c5be824b072a 0x103c2dc88870f3a 0x21d41e885870bb2) (w 0x200c2e6887d16ce 0x1d9429984070aaa 0x92e00b8003048e 0x4f400c85051499)) (q (w 0x65427485a50096 0x25744fe895b15aa 0x161456f460381da 0x208c3f186030e4e) (w 0x79c0e981e310de 0x92c23484730f8a 0x6942aa83d11006 0x21b45b3858710ea)))) (q (q (q (w 0x1a5434c887710fe 0x1734203887d0d2e 0x210c438887b0b72 0x91c3b2853307ea) (w 0x92e4438003002e 0x2a122c2c58d0f55 0x1c9c50b87b50eee 0xe340d2886f15be)) (q (w 0x15541fe88030b0e 0x1d9429984b71296 0xadc16e47778612 0x1bdc10986c901aa) (w 0x16842d385bf0032 0x1d1438a870503e6 0x180460181e10e86 0x1cac3dc86af0bfe))) (q (q (w 0x21bc5188adf0e52 0x6942aa8803071a 0x210c438887b0b0e 0x1a2432b83f50c7a) (w 0x256c2b8887d0612 0x285c2298457009a 0x21b43bb88750f22 0x1a4434b88770d32)) (q (w 0xc00b87650a66 0x92c443869510fe 0x1ac29640d5848e 0x115c06a84930f8a) (w 0x1ddc43a8791142e 0x1a5c43b869910da 0x5c3b285330d22 0x221c34a887f0006))))) (q (q (q (q (w 0x2d6a06ac2470496 0x6942aa8803071a 0x1c1a109c3090b0e 0x1c9c10984930aaa) (w 0x14cc125869101aa 0x21b400182470eca 0x221c34b88770d32 0x4f45bd40d5802e)) (q (w 0x64400c81f30096 0x38c2d285a1032a 0x12dc4a584f9079a 0x1e4430142138c7a) (w 0x1abc30f821310ea 0x1ca44ae895b0f72 0x21bc5188adf0e4e 0x79c40188230fc6))) (q (q (w 0x6942aa81d303c6 0x11a423985870f8a 0x15c443e80d508ca 0x1a5c34a887710fe) (w 0x1a2434886570612 0x210c438887b0496 0x91c3b2853307ea 0x3564438003002e)) (q (w 0x1a4433387690c31 0x220455885d30d12 0x14cc1e28b1501aa 0xc00b82470eca) (w 0x13ec002811681ab 0xe6406684bf02e6 0xcac32985e906ae 0x2cdc33082df0ca2)))) (q (q (q (w 0x1a94436865f0d72 0x1004563868d162a 0x1a242a988770ad2 0x91c3b285330cc6) (w 0x1ecc06a80170006 0x5c06a855310ee 0x171c2d481d48007 0x5e2128b2108ba)) (q (w 0x2dc206ac55d1621 0x127c2a6813b033e 0x1d9c36989fd09ca 0x84e033857f0ee6) (w 0x14c44e980d50795 0x2d4458c87e310de 0x117c1e683ff0426 0x13fc001887308ba))) (q (q (w 0xf9c2d740d590ea 0x11741ff8b20848f 0x19c0488b708497 0x21cc21280d4856f) (w 0x25544418bad0006 0x21e45c988771416 0x2ecc5b840d58c9a 0x139424f854d0276)) (q (w 0x117c58183cd00ce 0x9a412a42dd88ba 0xfa44c984fa8a5b 0xf1c3378aa88b4f) (w 0x1f403b8a348b7f 0x18062858bc88bff 0x2cf4301c60d0d71 0x2c64437461f8952))))))) (q (w 0x6dc4c285808c9b 0x17fc0d087c51046 0x1174231846500ce 0x38c0018873084a) (w 0x12e427d8bad0cc3 0x220c43a87bd07ce 0x357c00310e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425487),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(11,5111783785292774137715399851630792),(14,1751929944545746950),(32,1094505017351143598),(33,4169450606599229603920),(39,14698479773),(45,114363102093451),(56,136904768684089),(66,9335137998014946812064),(72,113810124980367),(78,1094503916161794222),(80,100616991907901),(106,1121529363156377774),(115,139101644111979),(116,41875732786448961823259060618733559839),(119,41875732786448961823259060618733559838),(136,1040450275608092807),(138,968374536876777610),(174,707150362641645626),(176,968369587665166474),(234,1135039063265132746),(236,783713202419982359),(240,454634856505781752285016908601761049657410),(247,1342130966025822218),(249,194621209395299),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14905419600110310195234),(256,95117554827398),(257,99515601338502),(261,4316799350066922192914),(265,4442347883569136475414505514909728),(266,1324114368224616454),(269,623993417178057513059625566343),(273,819750800968704134),(274,1035927981128999046),(275,37782510927659966457446429),(281,3579064714901120614422),(291,1044962122311327951),(293,8486479672687237652682),(298,837765199746654346),(299,1053937981860438154),(300,1053944578930204810),(312,129206173802669),(347,86445833838199110853984282),(348,16616688732438838669006218255830958086),(350,11289920815357093109778),(357,837769598330101906),(362,16617053857906804222971012032785301525),(366,56830298131232406931857391167654780960),(369,282282369181081207639739269186),(383,837771247530205330),(385,39050514743872513937491266762292527191),(391,8966180598543021719758),(412,1116998273120780440),(413,968388282986643591),(421,1139544861982548139),(424,8707921672962785788108),(426,9003105606939157643476),(433,7084252354570109820987),(481,14794739153262386675778),(487,5132051339918259620950751416254652),(489,106393552642260450390319192),(492,12027736546106405347334),(505,69521130771167260804972683),(522,40546382714877364928629657437309501462),(524,9335137998014275797193),(525,12175328519691929477130),(535,65894353330339971014951115),(551,8560329705972183711912),(552,95665632256025),(572,123709286916303),(575,1085491219147604166),(592,9298280542512233455817),(595,783674167810842647),(596,75262458350038843097096225),(597,12470512453668838203410),(600,118211795427475),(611,168800160878696226035915099120209876353058),(617,133605831123122),(632,108207716328588271648784454),(662,1067455377946534026),(663,123709622419609),(671,1589837196700745816),(674,5132066197314388150353245138157755),(696,75264598447103960252350638),(697,12987016787981636993041),(701,36574286156377732552261664),(706,9187573052624927908041),(709,8892371093803075444872),(711,15705358563),(712,16242229475),(713,16242262243),(716,13429788191944845393964),(717,1544791853705740358),(723,972895730972352647),(726,133056142303399),(734,3579028655864109285398),(735,9335174029561080512725),(736,8892127876326069903391),(737,3579064702804949336093),(738,13724936101522781667380),(744,1085496717980836042),(750,9150670557827942711496),(754,8929206035155875668169),(767,932340790176391311),(768,1585362732856303641),(769,1139544861915447469),(780,9298244509318241714380),(783,5132066197616582536104177335803937),(797,8892393620597372199057),(799,1099011914909311157),(800,93698466418669450288111638),(802,7626953570371634206016490371997718),(806,7637816833311318482977),(815,9334903784443359903912),(816,71032472468072142663204961),(826,9298280542513307254996),(851,15053101673180065120314),(855,73148535468854196210245718),(858,16645005501),(861,14351864145614343323654),(862,8486466158039661658246),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,3023169),(872,235859270705184),(873,3547423),(875,3350793),(876,1139544862318100653),(877,3547409),(878,3318037),(879,3449113),(880,3547417),(882,3416349),(883,3547421),(884,3023135),(888,9187577559523492823249),(889,3514711),(890,14499591230488700059682),(891,14647165183078376472610),(892,14794739135668052885538),(893,14610379815411035881530),(894,3187043),(895,1139547611231617208),(896,1950157048700657686),(900,1121528814004502732),(902,3186995),(903,1139543212648243401),(905,3350835),(907,95665900724254),(908,157786428801056),(909,11437373169657520209951),(911,3547447),(912,3383611),(914,80273610948675),(920,3547457),(921,14647165200672710262850),(922,842268794339991585),(923,3318099),(924,14942313105852063088706),(925,711649014735487006),(926,15052993570294320398402),(928,3187019),(931,9298244509318174679241),(933,3481935),(934,3514703),(936,3187027),(938,1089951383434608754),(940,986403780672577675),(941,3449175),(943,14631157885),(945,136903762043084),(946,133605763907758),(948,72846451646445526441164974),(951,13577366650333038239821),(952,2941281),(954,129758144512205),(958,106114549735447),(959,132506990280809),(960,59487902321023029766053903818063274063),(963,2271889873848535090615370251567138),(964,12550783040),(967,1121523315976511686),(969,62871780481830026556358790),(971,5132046387854874463429220926685216),(972,1099011915446534354),(973,1121528814205984976),(978,14631157867),(980,792339660297383413826080702496),(984,810746350761476242),(985,15704899675),(987,11806208973589243494429),(989,936862535235395730),(990,1040450275608510671),(1022,1116976274834137143),(1058,1058459725510066301),(1060,819735405792378934),(1062,837749804301860922),(1064,864771402066083904),(1065,132505111470256),(1066,927821796849270862),(1069,981864992377716826),(1070,1008886590141939808),(1071,968389378673074311),(1073,76473708761179823231574216),(1076,1135006073687965820),(1159,15705260218),(1189,1094495120471548102),(1190,864786793550454801),(1191,864786795631353905),(1192,12322934001327489499206),(1193,196819561537571),(1194,1777873),(1195,113813011112078),(1196,911181903773496907051444265040),(1197,3383655),(1198,3383583),(1199,2629919),(1200,1445673074652561430),(1201,10551947470165694996502),(1202,932357836364718222),(1203,932357836364963985),(1204,1950094376537817120),(1205,1292568830941724704),(1206,3449209),(1207,596758433233301074223644999712),(1208,1139541013624946888),(1209,1950088878576943126),(1210,9150593986187708997784),(1211,1094503917638443206),(1212,119311441690777),(1213,3088737),(1214,299615645461932312132019552281),(1215,6775144348107096136484854834585618),(1216,13872496542763753201752),(1217,1589788262728417294),(1218,1589788262728384526),(1219,3088695),(1220,10551893412126692425745),(1221,8560329705974532849870),(1222,36574286196931022469922886),(1223,3481959),(1224,9150666051479267770566),(1226,119311240405195),(1227,977397681265098894),(1228,136903761952921),(1229,116562259992721),(1231,113813010628679),(1232,103370832354878964826816527),(1233,56829608601116984409045881011263176791),(1234,1058439931279917086),(1235,968386083359498375),(1236,14631256171),(1237,10551947470165694996494),(1238,1008885485730537503),(1239,1094477525801844870),(1240,11437526296992653131814),(1241,1135043461982617785),(1242,118211527385238),(1243,16913219758),(1244,72846340956976084891861126),(1245,9335174030111171870889),(1246,837771247731761298),(1247,139104596893867),(1248,986393879832690752),(1249,864759304619245632),(1250,1139543212648366288),(1251,1139547611231568050),(1252,1139543212648317130),(1253,19647258394216945615552526),(1254,8486475169637500305608),(1255,1085491219751624864),(1256,1121530463808848073),(1257,1581086),(1258,3514721),(1259,2892097),(1260,176478126473248),(1261,3579028674007997480992),(1262,1085491219751575712),(1263,1008926723591340128),(1264,138553096355898),(1265,1134987379708313724),(1266,123709756678351),(1267,8966176068551625236614),(1268,1040449725382910154),(1269,139103322144968),(1270,16980385992),(1271,1396217593001721878),(1272,3383607),(1273,36574286084320138514333728),(1274,2629943),(1275,1292563883072208918),(1276,2810143),(1277,26599578080260235488083990),(1278,3383639),(1279,36574286084332234618626073),(1280,1292563883072307222),(1281,2810191),(1282,9150548936445525671993),(1283,16980336840),(1284,9150593984536427307062),(1285,1139547609621012695),(1286,9150593972441799458873),(1287,14315123807345938333762),(1288,3579064702805016444960),(1289,1139547611231699122),(1290,1094504467595583658),(1291,3383631),(1292,2892111),(1293,139104395993297),(1294,1139547611231748312),(1295,2744607),(1296,24181431293125797785845777),(1297,2941271),(1298,1121523865061171353),(1299,62871780463815627174445190),(1300,9335174032306101125288),(1301,864786794087391262),(1302,1134992872366907451),(1303,8929061886975671803965),(1305,19647110820264355939139598),(1306,95667310641286),(1307,132505111175335),(1308,9150670557827942449320),(1309,132505715417264),(1310,3481969),(1311,1117010367009792089),(1313,1135039063399211180),(1314,1013428677374058641),(1315,1116998273120780461),(1316,65289669010057027776749704),(1317,7932883661052659376161),(1318,2028448957264014187361744988487686),(1319,2028404384168011861222355525255174),(1320,1693481561117065272),(1321,13872496542762679066649),(1322,132506990542897),(1323,936862532081139847),(1324,1135030265561317532),(1325,11806479192865622130720),(1326,864791195691196473),(1327,1085484072456282316),(1328,1139547610493149365),(1329,1058466322848465038),(1330,129207784038539),(1331,13872496541113814548536),(1332,1139543212648317098),(1333,13577312602189237452817),(1334,7084261359569871495198),(1335,19647258430258388293386262),(1336,1139539913509396685),(1337,1139531116678078663),(1338,1085481323140268174),(1339,1085497268072218825),(1340,1693488158186602552),(1341,1058466323049865370),(1342,9150449786876590481433),(1343,12886204480),(1344,11326598117525976858630),(1345,1013428127551529110),(1346,1094495120404332698),(1347,3449191),(1348,1040449725315760270),(1349,1765467131706925062),(1350,123709756702920),(1351,118211594215559),(1352,14564294856),(1353,118211594559638),(1354,968388282987135177),(1355,118211594494102),(1356,69521167673662057454157958),(1357,123709622509772),(1358,7084401006900703273116),(1359,968389382498336903),(1360,136904298930380),(1361,14161641672),(1362,15101288648),(1363,7084382990303103352984),(1364,9187577558973267247304),(1365,111230362932543817203417168),(1366,1896046233139953686),(1367,118761685950614),(1368,132506252378321),(1369,123709555318944),(1371,3023201),(1372,1094495120471548054),(1373,16309305557),(1374,133605831172309),(1375,1058466322915647686),(1376,1585320400987095065),(1377,1121530462063894697),(1378,75264635264019367321739410),(1379,136905573990569),(1380,69521315265630145689002184),(1381,1080982122229792827),(1382,923334690366144648),(1383,157786428866592),(1384,4929167816411778635369229192519702),(1385,120410617782426),(1386,10551929440923711389721),(1387,12483674219),(1388,127007620407462),(1389,1099011915513651410),(1390,16926990841650492131688462),(1391,11806479192865420607517),(1392,113648067033868526630674520),(1394,1121528813870252208),(1395,29319698144468883111936022),(1396,1612413468148555846),(1397,7626978365443625745080110658355225),(1398,1292586425275514912),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1401,1040449725517127830),(1402,118211661381757),(1403,7626953607247376734258221497638934),(1404,1589814654229102662),(1405,29319698112943136233275424),(1406,16926990841650492131721238),(1407,118761685926023),(1408,113813011087441),(1409,114363102478471),(1410,846837428425006340030243004438),(1412,29319698112917294823981078),(1413,13577312604388730871887),(1414,26599578080272879938953242),(1415,968389382498762887),(1416,783712103579263007),(1417,3579064714900986707990),(1418,15101239470),(1419,12483674203),(1420,7637735751472508313633),(1421,93700716980028431039578199),(1422,1589832798117363792),(1423,16912859227),(1424,8486466158589753508040),(1425,708167898059727413310809956374),(1426,86441553801710807428620317),(1427,12282347584),(1428,1085497266327126161),(1429,24181431311140196295327758),(1430,2892087),(1431,29319698004843549425926166),(1433,15906537672),(1434,10551929453568162258970),(1436,9335137998015416770772),(1437,13208413754460270772294),(1438,76471531793146757360918561),(1439,23879015370781403396653070),(1440,1121523315976634537),(1441,1099011914909294775),(1442,1121523315976364201),(1443,70126220951341723301773511),(1444,8560329705974331457736),(1445,1040455772629418119),(1446,1121530463808970968),(1447,8301854583969796792377),(1448,95664021446681),(1449,95664021446673),(1450,95667176087585),(1452,9334953316890622779419),(1454,62870046267194771252543623),(1455,71032878368518053767520456),(1459,73450914560762490050502830),(1460,9298276039463033012434),(1461,75264192600716640590938286),(1463,29319402960531605655117841),(1465,1053962173263995023),(1466,8634058125577939419334),(1468,8966158070098450620623),(1470,98967724851368),(1472,1094498968963268755),(1473,127006881423399),(1474,864793944470265913),(1476,15704899709),(1477,202866405539872),(1478,10551785325735635533849),(1480,783713203090890781),(1481,16241770587),(1482,16242131118),(1484,579425459663930110651060027592),(1485,1292568831210225696),(1486,14228791496),(1488,76171182140359338062610634),(1489,118761685827607),(1490,12617969311018801094681),(1492,76473450479738995181469900),(1493,914326391666892934),(1494,15704899699),(1496,16241770621),(1498,16912859251),(1499,34155991687204313848217632),(1500,13208337187768711700559),(1502,10552379878951438434318),(1504,626471413245769999232159981656),(1506,16980181149),(1507,1121529911972421813),(1510,11806353092076122865689),(1512,1085494518957547718),(1513,8966203116541158547657),(1516,1040450275608436886),(1517,132506990485703),(1518,132506990485680),(1519,1441249191900151840),(1520,1085495067505336465),(1521,76171477315286115515269330),(1523,1094504467595583690),(1524,931043344219167655751412547668),(1525,1139544311555875029),(1526,1139544311555596466),(1527,1139544311555612853),(1528,8296332496021207130562548075782162),(1529,56829263616899603087169029896732770374),(1530,3813882065134267505692918882532686877061300258),(1531,29319698144455136666443802),(1532,8966176086145489240238),(1533,76171292834334579537559726),(1534,1094503917638443079),(1535,8080457616942011859078),(1536,1085496717980950733),(1537,827043686533867342118183862342),(1540,623995230714351888642495332491),(1542,1139545412074275024),(1543,3579064702805016510496),(1544,76171477315286115515252910),(1545,8892371093253520957623),(1546,8966176092743297286318),(1547,1139537714016346311),(1549,8966104026352293486731),(1550,72844200643717842040717399),(1554,127008761258150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c34484db0ce9 0x109422e83dd140e 0x1a4407d89ee802f 0x17344358823041a) (w 0x281c1ca839915b2 0x1a4c34f888710da 0x142c5d247059106 0x13ac033899e8e0f)) (q (w 0x3a607480ee8e2b 0x5c3b9871f0e09 0xc43986af09ba 0x3545c9887710f2) (w 0x8dc180822281df 0x173423186910056 0x1602180c3dd15b2 0xc0450380ef01d2))) (q (q (w 0x21cc212801708ca 0x21dc35784dd0006 0x2eb443c80d51726 0xd4c2a640179106) (w 0x15451a82550972 0xf2a074c5a708be 0x128437880ef89b6 0x1a22180c4431486)) (q (w 0x281c3588353880e 0x9a407483018602 0x2eb421285ef0bee 0x21dc001887310ea) (w 0x1ac433a40e99106 0x11741e384010d12 0x164421285ef1642 0x17bc2fb82690602)))) (q (q (q (w 0x13745d68591084a 0x21dc00b859101d2 0x220c00188731726 0x2eac230401781aa) (w 0x3561f389e90b4e 0x189a074c1951045 0x32427d4301956e 0x3563de83e701aa)) (q (w 0x1b4c4368153032d 0x208c3b0877d071a 0x2c6404084e510de 0x117422f83cd00ce) (w 0x38c0d080e88943 0x292c27d40e980ce 0x19d602a845e8343 0x1982357c4290bee))) (q (q (w 0xf9c3de84fb0972 0x117225cc00310e6 0x1982382c42514e6 0xf6c4da84f50192) (w 0x221c3828955140e 0x198600188731762 0x2c42382c3dd08b9 0x2c6443789d3009e)) (q (w 0x117c1e683dd0426 0x21d4001887308ba 0x6540cf88228eef 0x19c24f84e30a9a) (w 0xc7418d8036833f 0x1cfc1d5809b0dae 0x1df41ec886f129a 0x84c0cf84e7003e))))) (q (q (q (q (w 0x118c3e2806716a6 0x281c1fa83dd0906 0x1cc436986db13fa 0x11942be87730ece) (w 0x21d4440859d0eee 0x109451f8bb1110e 0x5c442800310e6 0x2e44109401f90f2)) (q (w 0x117c3e283cd0102 0x200c232847708ba 0x17bc2fc855f0086 0x7c43e85910b76) (w 0x21d451f8bb1110e 0x221443c88810cc2 0x21cc5ca8425002e 0x25e44ba401f8006))) (q (q (w 0x27a425c847b09ae 0xc439842510f2 0x17bc3028bb4806f 0x220c00b80370b22) (w 0xc4398b95084a 0x28fc60e4037803e 0x21e400f803710ea 0x5e4418017110a)) (q (w 0x146427d81610fc5 0x107c2e8401f89fe 0x1abc2d38a34806f 0x5862508b548137) (w 0xac58c8b270445 0x16dc2d784610472 0x220c00b8bac833f 0x84e4bd857e802f)))) (q (q (q (w 0x107421389790341 0x6865a887e308ba 0xf661c1837f16f9 0x1b2a250c3c70add) (w 0x65225cc28d0522 0x5bc51a44e381f6 0x2bd45428b0f02da 0x1a5c43b869910da)) (q (w 0xc0c32486888ba3 0xf1c203857702ca 0x754220895517f2 0x21f4440887905ba) (w 0xc439842517f6 0x192639a87888607 0x10942e888750606 0x1a6434b886d10ee))) (q (q (w 0x1dcc3b386d313fa 0xc439888710f2 0xf6c04e4303802e 0x198625a83ca8ba3) (w 0xf7451a86d7813a 0x1b5c2ff473f87d6 0x1cfc4bb84610b9a 0x16345fd86af083e)) (q (w 0x3642ff84608daf 0x6b409c84011006 0x6944e98331144a 0x1f8c3bbc03f0a72) (w 0x2d44542886f1642 0x21dc1e98735084a 0x1b5c34c869710da 0x15f423284770f8a)))))) (q (q (q (q (q (w 0xc43983030afe 0x221c440801710f2 0x35429587e28607 0xc0c5c440d596a2) (w 0x2f9a181c885110e 0x2fac02083cb083e 0x1a2236bc58d0b0a 0x1e263318a0b16ce)) (q (w 0x1042938aab0d11 0x12ec56247918bf2 0x17cc5be8653083e 0xd2c1ba83790692) (w 0xd263c486630d72 0x119427d80e908c1 0x1043c8852707b6 0x21bc41181b90692))) (q (q (w 0x1a94436838d0732 0x21cc331878910ee 0x6e458243498006 0x21bc435882301f6) (w 0x21b41c683950732 0x25541a9434b8d4a 0x117a1a9c42505ba 0x1f8c24187770c9a)) (q (w 0xd4c5a98b510f8a 0xd2c43b8a07084a 0x27f451e834910ea 0x1dcc3b3876d0da6) (w 0xd2600188730cc6 0xd4e3468ac70c3d 0x21dc24f841f02c1 0x21d4503809d0796)))) (q (q (q (w 0xd4c29585390a62 0x15f45a884650fc6 0xc43983490afe 0x3a44cb41618cc6) (w 0xf9c3de8af30a3a 0x14ac5bc83ca8693 0x1f143f1847d0906 0xd4e5a98b5101aa)) (q (w 0xd2428ec4b70f49 0x1dcc369887906a6 0x163c28e864e8693 0x198c00188730692) (w 0x2214181816110fe 0x29a1a4c879002e 0x12ec35c85ff04e6 0x193c2548b3d081e))) (q (q (w 0x1a343448ac71552 0x3543e2852b0b1e 0x2d4423284770fc6 0xd242bf857d034a) (w 0x198c440800310e6 0x5c442830302c2 0x265c34640d590f2 0x19c32985571636)) (q (w 0x13a40ca849f079a 0x21ac41180fb09ce 0x21dc43683950732 0x21fc33186a10d46) (w 0x1dcc38f86d302c2 0xc439876713fa 0x1a8c324886c8693 0x58443f834906a7))))) (q (q (q (q (w 0x12a621e8a908693 0x21d41a483530afd 0xc0c0b0887f01aa 0x35600b8879110a) (w 0x109c4118b5115a1 0x42c08a81130fc6 0x42e071800310e6 0x44e0d084650af9)) (q (w 0x21dc5c4842517f5 0x221c0018873163e 0x2ffc2bb4115802e 0x15341e283c71812) (w 0x12dc212809d161e 0x1a5c43b8b8902c3 0x5c443800310e6 0x11741e68bf28607))) (q (q (w 0x1974021846508ea 0x27f44b689810d56 0x10942dd87670ed6 0x12f42ff404390ee) (w 0x153422f87c50693 0x15f41e9846508ee 0x109434c886d0086 0x220431e800310e6)) (q (w 0x1a5c5c4887710fa 0x221c08a830310ea 0x10e06a801710f2 0x12ec203840b0135) (w 0x163460a89771322 0x297457b409b87ce 0x25b4351886d071a 0x21ac3b9876b0e3e)))) (q (q (q (w 0x454089857e822b 0x12dc57980e30216 0x26c43f86a110ee 0x35433c887907ce) (w 0x42e0018873002e 0x1d9c36989fd0695 0xf4e43a81138ee6 0x1cfc020841f0bdd)) (q (w 0x1194357819f07ba 0x16341e9857f0afa 0x67e3d9800310e6 0xf744bb840708b9) (w 0x16342128a7117f2 0x21ac0ec811487a7 0x21cc4d782c5011a 0x297433f41158006))) (q (q (w 0x76632983950cae 0xe343b5896d022a 0x29aa28ec6a310da 0x1f144a785b50b72) (w 0x12f451a85ff0056 0xb7423084270a3a 0x28f44fe87730da6 0xe3443787350eda)) (q (w 0x21fc3b386a310da 0xb76001887307a6 0x29744d88b830d01 0x21bc15982c510d6) (w 0x28440bc88028a3b 0x1f144a7855f0132 0x118c03385ff056e 0xeaa04cc86f0e6a))))))) (q (q (q (q (q (q (w 0x120c110894f14ba 0x109c1e58a3515b2 0x12f425980990876 0xb74232851d03b2) (w 0x1c7c36d86d30e62 0x1cd43b5896d0ee6 0x1a8c436838d10de 0xc43983d310fe)) (q (w 0x5e61ee8a068133 0x26600188730132 0x208c0d6855f1005 0x5e423040818102) (w 0x119423b87c50102 0x21dc04c857f0afa 0x21cc0858875033e 0x35444088790006))) (q (q (w 0x2e1204cc0170086 0x1a94340886d071a 0x2c5a085c76b12da 0x42c0bcc57f0c92) (w 0x42e440887d0b76 0x10941e68b01098d 0x16242c784f10bc2 0x25b44c086570c9e)) (q (w 0x21ec3b3876b12b6 0x21f4440863d1086 0x119453981a0833f 0x1aa40cf857f0afa) (w 0x21cc0858877096e 0x44c0bc410b8006 0x72089c10b10ea 0x8b42d186c305e2)))) (q (q (q (w 0x188c31485e30bfa 0x16ec421887b098e 0x11842ff87c4803b 0xf5c00e846508ee) (w 0x139c27282d7079a 0x127c25e89810d02 0x27f44ad8a3d12da 0x1d9c3b6876b033e)) (q (w 0x16ec31e800310e6 0x21fa00ec88110fa 0x21b421281798d46 0x1f14040864908be) (w 0x15fc2be846508ee 0x22040018873003a 0x21dc08588750d52 0x35402180990226))) (q (q (w 0x1c5200ec01710f2 0x1cd42a68195093e 0x208c43780fb1646 0xe541cc838d10d6) (w 0x266200845c8087 0x584212804310e9 0x1a5c43f886d10ee 0x1b4c4fe86950d32)) (q (w 0xc43987730ece 0x10e43c8017110e 0x28d406ac42908bd 0x169c3e2810b8bfe) (w 0x193a089c46508ee 0x174427a41618cca 0x11841ef810a833f 0x4ca0d0c5ff0906))))) (q (q (q (q (w 0x11f45fc41d981fe 0x10942ff81a108be 0x12f40b6854c8443 0x11dc5a9858085af) (w 0x109416b82210f8a 0x1a6434b886d10ee 0x5c44380431102 0x2e24001887310f2)) (q (w 0x13441aa4043910e 0x163436b83d315b6 0x18fc5be42218cc6 0x21b42a2860d0bce) (w 0x117421288770d4a 0x2aa41e28401080e 0xc43982210b7e 0x10c3318689158e))) (q (q (w 0x221400e84ff002e 0x1a242e680e68443 0x10c331801d09fe 0x88443f8885002e) (w 0x21dc2a3845c81cf 0x1004203864f0d42 0x21fc0738aa90b1e 0x10c33186890442)) (q (w 0x5c0018873110a 0x1eca073c01d09fe 0xf9c4a588770136 0x21cc27f8679147e) (w 0x107c4b2409b8006 0x8860d085ff0796 0x1f144ac81cd1715 0x21b41c6886f0442)))) (q (q (q (w 0x12ec43b81130d4a 0x21cc0cf84af096e 0x29cc4a541138006 0x44c16ec87f0f4a) (w 0x28fc04d887d0086 0x7427f80e70cf2 0x21e400188731102 0x13b422e401d802e)) (q (w 0x11ec5c4841f013a 0xc43987630a4e 0x26e267809c8087 0x25dc01b83dd0796) (w 0x1a5443f80e78b1a 0x5c00188730b8e 0x1172089c887003a 0x11ec52f42f1883e))) (q (q (w 0x109426b824b07a7 0x1a5434b887f10ee 0x7400b80430226 0x10e443800310e6) (w 0x17cc23d85a70f25 0x12ec25780410796 0x120454a4113833e 0x221c57a819e87af)) (q (w 0xc43980171712 0x15c223ec043110e 0xf145af44838b8e 0x1a443338768898f) (w 0x2fe43af44f18d12 0x131c27885d30a63 0x120429844838906 0xc439848308f6)))))) (q (q (q (q (q (w 0x5c021847d1712 0x44a021c887003a 0x13c451a85d30852 0xf4c0cf84bb0b4e) (w 0x221223ec19f095e 0x284443740438086 0x1ae41448359075a 0x11ec3088b510c6e)) (q (w 0x13fc29587630fc6 0x2b242c78354875b 0xf141e48bc1098e 0x13c63878a908907) (w 0x21bc2a2c9690ee5 0xc241d78b510c02 0x14e434582890fc6 0x18e22e8c5d31476))) (q (q (w 0x120c54845e38476 0x255433183ad09fe 0x198c1d688750ba2 0xb721d6c00310e6) (w 0xc43982dd88fa 0x1746268809c88fb 0xfcc2e88a070861 0x198c2418b210796)) (q (w 0x17f62c78aba87e7 0x2d3423d83cb0ba2 0x180633186890ba6 0x174c5a6847d07e5) (w 0xeb430086630d12 0x1ae21f9c00310e6 0x2df4309863704d6 0x21d428587e30656)))) (q (q (q (w 0x2b1c30083f305ba 0x10c33183ad0d1a 0x7400b8879110a 0x16da021c00310e6) (w 0x118216eca350056 0xeb61f389e916e6 0xfce1e584af0139 0x2a2a23ec0fb12c5)) (q (w 0x26c41d586bf0456 0x21ac52e804501fa 0x210c4388395135e 0x14ea07ec86f0566) (w 0x7400b84d71346 0x10c33c830310ea 0x21e42bf876713fa 0x2114439460189fe))) (q (q (w 0x92c5c488870006 0x221c00188730c02 0x102c29d46018606 0x39e60880e7099e) (w 0x39c26b87470a75 0x26e04d853a81cf 0x2c644378be116a9 0x187e1ff840b08c2)) (q (w 0x26c26c84cf0f31 0x1804073861f0a76 0x5c43c800310e6 0xc0c0218679003a) (w 0x14761c6851c81cf 0x39c240809b1711 0x21cc00e80170606 0x221c02186790006))))) (q (q (q (q (w 0x44c20f83f28137 0x11845d5845c81cf 0x39c24083db0b4e 0x21cc5c4819f0976) (w 0x1182073c8870006 0xf2c39f84b505ba 0x2742c680370d5e 0x44e020809d8bba)) (q (w 0x21cc089847b0a61 0xb2a089c6790006 0x44c5c4419f85c2 0x13c4014113910e) (w 0x21b423e8af110ee 0x21ac1c689d30efa 0x29e432942dd871e 0xc0e1ca851d14ba))) (q (q (w 0x1ea228ec6570ca5 0x21bc4118717073a 0x1df44d081948a63 0x54c253453b93a6) (w 0x10940c9819510ee 0x129e230845d00ce 0xa2443580a10751 0xf7c27489b901f6)) (q (w 0xc43983cd0802 0x129c5c440a1878e 0x14ec43785310142 0x21cc24088871346) (w 0x1dcc36987310006 0x19e42bf876713fa 0x44c33c8a3f10ea 0x211422e40a181ce)))) (q (q (q (w 0x208c06d81d881cf 0x18242e082ab16fa 0x39c2008bdb1372 0x12041e381a1000e) (w 0x1f8c01f858b034a 0x36e5a987c516a2 0x2da4230834916e9 0x36c30c858f0802)) (q (w 0x1f143f1803f0b16 0xf144438b5316a2 0x44c0508481078e 0x7400b88790136) (w 0x10c33c800310e6 0x2445ac82b68137 0x13f425b84bb10ee 0x15fc3b986d301d2))) (q (q (w 0x118422e8057003e 0xf2a050c00310e6 0x104308858f17d6 0x21cc05083e70bba) (w 0x1f8a020c6790006 0x25e407183050c82 0x163c15987bd15e6 0x12bc5f5871f0ca6)) (q (w 0xf2c1f987730cd2 0x104232847b0b02 0x272020c00310e6 0x2b84241409d8c0a) (w 0x28fc00188730c22 0x281c5ba40a18cf2 0x170c2b5880281b7 0x18e407e828910da)))))))) (q (q (q (q (q (q (q (w 0x163c2d4859d07d6 0x127c05b864f0ca6 0x36c1e684e509d2 0x27405083cb0cd2) (w 0xc439853b10de 0x1c7c369873110ea 0x25b43b389fd0ee6 0x10451f857f0ed6)) (q (w 0xc0c56b40a18cf2 0x12cc1a5887681b7 0x1b4c43a82dd01b6 0x1d9c4fe87730e3e) (w 0x28fc2bf876b12da 0x174443f86790082 0x21cc050847b0796 0x3f456b40db8006))) (q (q (w 0x13a424f80b70ca6 0x36c1e683eb09ca 0x21fc2fe859d05ba 0x11ec1e586690ba2) (w 0x1b4c38f89fd0142 0x15fc3b987670e62 0x19e40208875147e 0x5e2020c00310e6)) (q (w 0x21b43e28489013a 0x19e4020864916a6 0x2dd2020c00310e6 0x13ec54b84f1096e) (w 0x15fc3b986d301d2 0x118422e8057003e 0x10424083c507b6 0x28aa00fc00310e6)))) (q (q (q (w 0xc4398797094e 0xb0c329409d90de 0xac5be8a350cd6 0x18c42da8613146e) (w 0x45456b40a18b92 0x15c050858f0caa 0x21cc240846108ba 0x2b5a050c87f0006)) (q (w 0x3ec43580b7872a 0x12f427380911046 0x21fc5ba80a1093e 0x14ec1e28461013a) (w 0x1dcc369876713fa 0x28fc02084810afe 0x21cc00f88750cf2 0x2dc52e409d8006))) (q (q (w 0x26e443f82890756 0xf7420083df138a 0x27f429d886f013a 0x1dcc3b387310da6) (w 0x7c43a8a3f0afe 0x10424083c70cf2 0x2f7200fc00310e6 0x2dd4156809d8c0a)) (q (w 0x118458c808110de 0x21fa040c481078a 0x20420089c506a6 0x120400f8b530f8a) (w 0x74021809b0082 0x5c43c800310e6 0x7621e8aa2802f 0x160a00fc7390f41))))) (q (q (q (q (w 0x118a020c623156e 0x10945c4404387d6 0x13ec06487bc8103 0x314579409b87ce) (w 0x17fc19d40a1819a 0x102c4c840b78216 0x14fc2c140db8b5e 0x3a61ee878e81cf)) (q (w 0x18a207ec4430795 0x1294273410b956e 0x45632c89f28227 0x5e61ed84bb09e9) (w 0x1eec1ed85a7144d 0x11720d0c3db02f2 0x2c5423c83ff0102 0x1d94443800310e6))) (q (q (w 0x26dc00b8bb51106 0x127c3ad84ea8103 0x3ec271854d0dda 0x19c411805b10ea) (w 0x24451a83cd07b6 0x2c0c22e845f10d6 0x21b4212839505ae 0x69434a869910fe)) (q (w 0x11e44db80810b0e 0x221c0018873162a 0x5c5da88830eca 0x12dc1ed84f48103) (w 0xffc3878b748123 0x1ac434441d9878a 0x14cc2288884855b 0xade3b285350fc6)))) (q (q (q (w 0x3c427385431779 0x1a94436839510d6 0x1ebc3d386d313fa 0x21f42dd82b70d02) (w 0x11845ba806712ee 0xc4398b1508f2 0x13fc44083c510ee 0x21d444283ff0816)) (q (w 0x14d43f185330a42 0xade00b8b950eca 0x2de0bc80b70341 0x197c22e85e70d71) (w 0x1a2456383550802 0x68605b86630d1a 0x1b0c058870d0579 0x253c14883650442))) (q (q (w 0xbd41d583a704be 0x1bb44ae86cd0e4e 0x21bc4118b2501f6 0x210c43d838d0732) (w 0x22145a7886d162a 0x21b41ca886b0342 0x21dc05b88750d4a 0x22045ca87650c7a)) (q (w 0x15a44018587034a 0x21cc58a8479056e 0x1ecc04080170006 0x192c1ab40b790ee) (w 0x21b435c85f102e6 0x1a941358265000e 0xecc0cd82af144e 0x11fc230809f0852)))))) (q (q (q (q (q (w 0x18142eb84010c6e 0x15a42c388771672 0x2e543b280b703b2 0xc4398b1508f2) (w 0xd5204fc081002e 0xf745ed858f0d62 0x2dc04f8b7507b6 0x11e45ca8765078a)) (q (w 0x2040018873162a 0x5c0408553002e 0x5e338868c8007 0xf2c1ec84470d71) (w 0x135c20585d50d06 0x27e4aa86888103 0x2de2c3853313d9 0x18c20d0c66b0d71))) (q (q (w 0x1a42110c3cb088e 0xc042b942b7865e 0x16344c842d788ee 0xbc06481f485bb) (w 0xc0e350889a8603 0xb52182c2510be5 0x8b413084390996 0x2122116c17d02f6)) (q (w 0x149427d426182ae 0xcee2fd889a85ab 0x17da1a4c31d1141 0x564130434b8b1a) (w 0xd4e34c888884c3 0xece28c831d181d 0xf660a781510d91 0xfce2b385630795)))) (q (q (q (w 0x2122228c41f12cd 0x16d223fc00f001a 0x2423f448384f6 0x1364267864e88ff) (w 0x129e1cf886a894b 0x118a26cc58d0949 0x133c25f45318112 0x14fe25388248a77)) (q (w 0x2a322b9c63d0b59 0xe4c412458b89ae 0x10ec21845ad9116 0x7e00f8be88863) (w 0xdf61c0837d08fd 0x2e822e0c2390449 0xf2a2e8cbe70b1a 0x13644c585d78816))) (q (q (w 0x26bc5c045fb8b1a 0x199c32845fd9092 0x16c42446018582 0xcb423f4619818a) (w 0x1a642e2461f864e 0xb4c38887a1057a 0x114c21b86228c7f 0x1e543c1874d08d2)) (q (w 0x1f4230443792b6 0x110c357407d87d2 0x13d418084fa8c83 0x81414c8a388c93) (w 0x193606381f88c97 0x19762a684d11739 0x195432782e50595 0x10c621884608cbf))))) (q (q (q (q (w 0x13f2355c3ff07e1 0x12dc32a46bf9532 0x193c17286548daf 0xb2c32a46db896e) (w 0x2a42386c4b70db6 0x8e4111471195a6 0x1fc238ac5af0b6e 0xf8438a47178396)) (q (w 0x17dc29685ee8e6b 0x13e454b87108a5b 0x1d1e1f385b68e7f 0x19723afc4030265) (w 0x1976231845f07fa 0x15ba3b2c3e10795 0x12723b4c6b9088e 0xaec179449d8882))) (q (q (w 0x133c27689968eef 0x1df61f385b4899f 0x1e26205840109f5 0x2b1c17383b50669) (w 0xb435543b58d1a 0x16da355c4fd09f2 0x1c423c7c02b005a 0x1c4627e84f907c2)) (q (w 0x466002800b0231 0x16c21efc3df14e9 0xf744f647918b8e 0x51c068817a8f27) (w 0x51e2e9863081a3 0xd3c2f8860d0f61 0x1a3456389bd05be 0x151c3b183548f2f)))) (q (q (q (w 0x193c328834f0bee 0x175c34547998cc6 0x1e5c3cc85d7937a 0x198c328864f019e) (w 0x17d41a682ca8f2f 0x182c35c843d05c2 0x18341bc86b8869b 0x2b1c4de82df0f62)) (q (w 0x12943cb47998d1a 0x193c067834d0f32 0x186a1a6c6630ca2 0xcd4102823b0c72) (w 0xf2c4ca840b0d16 0xe342f885f71332 0xd342eb834f0c02 0x1294328864f019e))) (q (q (w 0x17c421f85f68baf 0x22dc34c89428c03 0x1e6634c88f88f2f 0x209c3cec4731441) (w 0x23523d0c8a90f92 0x16dc2ed47a58d32 0x13b413b827f0c6e 0x108c21d835504aa)) (q (w 0x1a2c22385ef0842 0xb2c4de82070412 0x175c1e28601069e 0x1294328864f019e) (w 0x129623986288847 0x139a020c46f0081 0x6dc3e544ed81f6 0x17c22ebc8c71052))))))) (q (q (q (q (q (q (w 0x3ec56e46298c12 0x1eae1cb80028f53 0x194432780cf137a 0x1152211c4230d1a) (w 0x1740ea47b388de 0x1ee6363870a8f6b 0x1d5600680090ea9 0x3c00680091099)) (q (w 0x24006873a8f77 0x3c42847c5801e 0x19fa3f1c009001a 0xbf419b48038426) (w 0xfba410c23705be 0x16342db4843984a 0x232c1e888c2908b 0x21de2c685b090db))) (q (q (w 0x19ca43cc4d1097d 0xec099467389b6 0x192e309864a8077 0x21ee124860d0be1) (w 0x21f6238847711e5 0x21fe48a85190fe1 0x25f2440cab10c71 0x194a442c1c908ee)) (q (w 0x18ca343c4f90d0e 0x12ec35f48878c0a 0x253633186b88d7f 0x294056844500c9) (w 0x185e2238616929f 0x15d24acc50b1625 0x1ae22bac3c5078e 0x72416b46178c2e)))) (q (q (q (w 0x124c1e542d78a32 0x18ac24c4965891a 0x1f124b4c443080e 0x281c2b7497584d2) (w 0x136c5e2844113da 0x262e124862892f7 0x16024c8c23b0c65 0xaac3e2499388de)) (q (w 0xfc0994995854a 0x25ee4bd86b8933b 0x20f24cfc5c70c65 0x110424d49a18d3e) (w 0x268e2ab83d28937 0x1ae24d8c6a51061 0x20e24dbc67106ea 0x281c4e9c8310d42))) (q (q (w 0x26dc30286390ba6 0x27e315809e93df 0x20a40e585450afd 0x266418483290fc2) (w 0x19c4344868b09fe 0x27b429986889417 0xa243168a0b1066 0x26dc223809f13de)) (q (w 0x1ac44c8409f8ce2 0x26462ea8ac70d22 0x25542f1c5d50bc5 0x27bc606868a93df) (w 0x1f142ea899112aa 0x268204fc09f1323 0x2b1c04f88270cc6 0x28863378ac693df))))) (q (q (q (q (w 0x26c2513c6710d11 0x1ae2515c5d3140e 0x28ac5134a318c0a 0x27c41389ef0f8a) (w 0x20a452a85c293df 0xf2c30886b906fe 0x2f144aa84d71002 0x1a0c3e289ed1066)) (q (w 0x27c41385d50ba6 0x282a04fc9ef09fe 0x2a8441986390512 0x255431889550c22) (w 0x27e04f89ef1322 0x14ea4c8c4950795 0x33c17d868d0ec6 0x179c21f84230ca2))) (q (q (w 0x16345a1842293df 0x102c1ff89769417 0xb2c005852c944f 0x1f14515c219042e) (w 0x193c32a866713ce 0x1ed439d4a358b1a 0x85c41147b5819e 0x19443338a3f8f8a)) (q (w 0x16343008a350f6a 0x107c5f3860b0c1e 0x1942520c4d90796 0x16c23dac64f0f6a) (w 0x182c3da86831482 0xf2c01b841f17ce 0xf741f5858d09b2 0x1ed65a087c48d07)))) (q (q (q (w 0x1902520c58d0cce 0x19062148be70b1a 0xd3415f8b450f89 0x1cec21486410ba2) (w 0x29043288b4d019e 0x19061f5858d0d06 0x2f9c39d841f0cc1 0xfac3208269049a)) (q (w 0x12d439d464187ba 0x17dc30084290796 0xf741f5858d0c82 0x1f142e785b08c83) (w 0x107c5f3860f146a 0x199433383cb0c02 0xfac2c686410c9e 0x1a5c418460f87ba))) (q (q (w 0x1cea330c4bd0c83 0x21045b486610d5e 0x107c5f384430c16 0x208a330c58d0792) (w 0x1abe2fb868384a2 0x1f142e58a2b0b61 0x17dc2e8826913ce 0x21022e5c58d17ce)) (q (w 0x29064188a2b8d2e 0x183c3308abb0795 0x183e2c683eb07ba 0xfbc35287111061) (w 0x1f1412a8217184a 0x209c02e860f0b1a 0xfbc388830e8cc3 0x814124844f0802)))))) (q (q (q (q (q (w 0xb1c06580c70cc2 0x163400380cf0586 0x952163c5eb0c1e 0xc3a330c2050736) (w 0x208a521c60f0bd6 0x1984525c7c50492 0x12cc327866d0596 0xf9452184210796)) (q (w 0x1742c682c70e76 0x1c25f42c7869e 0x12ec39d434f87de 0x10841a7466187da) (w 0x12f439d4a438796 0x290c1e283e506a2 0xb1c32a84d30cc2 0x183c2c685eb00ba))) (q (q (w 0x12f4215873a858f 0x28fa217c42f14ab 0x19545b482e50c1a 0xf94612842f0c9e) (w 0x17c430783c707c2 0x28fe2c682c70c02 0x32c063871107dd 0x18a42ef4711800e)) (q (w 0xfb410d8b49040a 0x19b433487110e76 0x183c21584b30c9e 0x28fc1e584d30be2) (w 0x1c462c682c70c02 0x141f78beb1455 0xf2c3888831085a 0x16341638601147e)))) (q (q (q (w 0x19b42e542c78c1e 0x134c2578beb0c9e 0x1aba2e5c58d0792 0x2da2357c58d058e) (w 0xfb433085cb12e2 0x172e1638be70b1a 0xf2c1a7860b16d1 0x1a64413434f8b1a)) (q (w 0x210410d82c10e23 0xf242fb8be704d2 0x7a4b8c58d09a6 0x1e9c311846d08d2) (w 0x13943ae89fd147a 0x135409a87e10a1e 0x177c3278243093e 0x1aa430286691076))) (q (q (w 0xd3c26184d912e2 0xfbc2dc80270062 0x1abc2e5882f1692 0x163431e88351056) (w 0x20fc307882d079a 0x7e1638be70bf2 0x193c33686690435 0x1cca10dc3c90966)) (q (w 0x13943a185030a1a 0x1e5450b89fd1806 0x2a43e184730c46 0x177c5b4823f093e) (w 0x112c221860b1076 0x86c1e584331802 0xfbc2dc878f004e 0x20d4415882f1692))))) (q (q (q (q (w 0x183c41683cd0bc2 0x2f9c13485f9107e 0x15042c682c70bee 0x1642e5421b803e) (w 0x17dc00f821b150a 0x2da200fc58d058e 0x86e25e864f0d62 0x4d43f0850f13fd)) (q (w 0x195424f83010186 0x85c412852d0592 0x19ac3e282370432 0x16342fb8be704d2) (w 0xe54296423f8cae 0x143c4ff8825043a 0xc0406181350fc2 0x8fc5b489b3093e))) (q (q (w 0x1cec10d83550cae 0x100c612882f0d5e 0xf1c1ff83e107ca 0x20fc1638be7003e) (w 0x9a43da401f8b1a 0xf942178be70bee 0x183c2c683c507fe 0x86e00f86670cca)) (q (w 0x18045f385cf12e9 0x86c1e58a431692 0x1994307858d0cc2 0x28d210dc01f0cce) (w 0x1f142e785b10066 0x7c2c68be704d2 0x8fc2108640847f 0x199c33283cb0c02)))) (q (q (q (w 0x1c4211fc58d003e 0x195411f83e5135e 0x86e420858d0436 0x163432882bf0845) (w 0x14b426c8a42847f 0xb2c17d839b0d1a 0x16343278651019e 0xb1c1628422858f)) (q (w 0x33c39d83e5047e 0x86c32786510cc2 0x86e00f860f0b1a 0x1f1430689bf1429) (w 0xd3432882bf168a 0x193a11fc58d0cc6 0x17c42fb842b13de 0x7c11f821b049a))) (q (q (w 0x87441142c78b1a 0xb1c33283cb184a 0x2d143e2824d0c02 0x7c11f821b057e) (w 0xe5c5b542c78b1a 0xf2c1ff85cd0603 0x199c16589e70c02 0x2c002858d0cca)) (q (w 0xb1c00f823f0436 0x7c2c682c70846 0xf2c1f0842e858f 0x1430785f70c02) (w 0x195400f823f0436 0x1a0c2c682c709a6 0x7e00f823f0436 0x86e30385c90795))))))))) (q (q (q (q (q (q (q (q (w 0x86c2ef83c50ba1 0x194426986670cd6 0x2f9c38a87c5057e 0x1402e8251049a) (w 0x25dc2c685b70472 0x87c12a423f803e 0x194406782c10e76 0x1a644d2424d8c9e)) (q (w 0x824126866b1082 0x8fc00f858d0b6e 0x16342db82391496 0x26c211fc01f12ee) (w 0x209c411821f14aa 0x19ac32786510582 0x16dc11c860d0f8a 0x17c42fb801f12ee))) (q (q (w 0xb2a126c58d047e 0x208c104821d072e 0xf1c33b8651043b 0x25dc2db82390bbe) (w 0x180430d8209003e 0x163411f85f1049a 0xf2c10e84d2857f 0x25dc30d82bf0b9a)) (q (w 0x18042f8801f0b6e 0x876126858d047e 0x25dc10e8abb0435 0x163411f85f1003e) (w 0x1f1416184d2843b 0x16dc11c86290436 0x8fc2f8801f12ee 0xb72126c21d0b1a)))) (q (q (q (w 0xf2a15fc3c70cca 0x183415f8b690b9a 0x33c161864f0f8a 0x7c4bb85b70472) (w 0x163411f86010be2 0x19da10ec24d043a 0x186a15fc7c50c1a 0x173415f82090cd6)) (q (w 0x87432884d30796 0x8fc2f88601049a 0x7c4bb85b70472 0xc1c27d401f8b1a) (w 0x8fe212845e843b 0x93641386991081 0xafe45d850f0fcd 0x23aa160c4070bbd))) (q (q (w 0x2732161c7ed0a16 0x234a163c4f50802 0x14bc4ee42dd8a12 0x7c41e4307878a) (w 0xd3e0d38b8c803f 0xfbe27a84010d21 0x26b43e181cd1065 0x10be02880648847)) (q (w 0x11a615082a708fd 0x4e2236ca9b0b0d 0xe4443544c381ba 0xd7c0e289da8a07) (w 0xb9c0ce818a8a1b 0x67606e84c30266 0x21222c5c5210b15 0x140a2e5c0ff0206))))) (q (q (q (q (w 0x20c2ff45cf871e 0xc86190861e8bff 0x172a2ebc4230bad 0x3c3d84105820a) (w 0x183e321863e8b97 0x179230fc481028d 0x10140ec45e5880a 0xfbe29383ee83b3)) (q (w 0xeca0cec1cf0339 0x6b440e41cf8396 0x19dc32843b39246 0xa442f462989a6) (w 0x1400381708c7f 0x190e14f88808c83 0x19864bb858d168d 0x1702336c4250cb9))) (q (q (w 0x1f72019c0330b56 0x9622d5c8f908e2 0x17062f5805d04d2 0x24da33bc43b0859) (w 0x952341c8f907a2 0x1abe2f885ef00ba 0x23ba388c2ed0d15 0x186a399c7d508e6)) (q (w 0x25123a1c5f10c02 0x16da3c7c9330b76 0x84c34047b19086 0x5ce06281728427) (w 0x1b62225c44b00c9 0x3c0fd46738ce6 0x1c8a3dac009001a 0x101c04c46f98df2)))) (q (q (q (w 0x16ec33e40998bb6 0x10e04780428e47 0x2bfa3e2c4b70c9d 0x4f43644823896e) (w 0x10ac3ac4843827e 0x13f41ff8a908eb3 0x104c2a6485f89f2 0x25d61e88bf492e3)) (q (w 0xbd24d2c4251641 0xc8c3da49ad8576 0x17454249af863e 0x2400849b380b2) (w 0x7da4edc00f001a 0x21524eec00f0012 0x2156007800d0012 0x1ace34586b30c65))) (q (q (w 0x279e34889550c71 0x18da4f7c2a90baa 0x19bc1e5861112f6 0x27fc040868c93ff) (w 0x2061c889e70ba6 0x279e35c862d0d15 0x26ac4ffc1411021 0x279c04049ab8326)) (q (w 0xa8c4f783911452 0xe445be40818102 0x2041bf838313cf 0x28a6331868a93df) (w 0x1aca4ffc15313fd 0x2044f782a90baa 0xca430989e68103 0x1ae2154c081065e)))))) (q (q (q (q (q (w 0xca44f3437186e2 0x2bfa359c081065e 0x1a1436c49e79546 0xe0c15180810c66) (w 0x22d2040c2a90d66 0x1fba154c69f0d36 0x2172319c0fb01d6 0x1a16006800f0012)) (q (w 0x1ace0e181bf0f7d 0x5360a681531001 0x22aa4f7c143100d 0x28ae3f3882701da) (w 0x18cc3f280ed1121 0x6bc0d987d4946b 0x1d560078754947f 0x1cfa521c4890c71))) (q (q (w 0x102c4a5473f896e 0x10144a54a4b8802 0x109c1634a5587fa 0x194c2d480c703f2) (w 0x136c55d88231296 0x2a1452583cb0952 0x16a625b8ad30e7e 0xe9a52ec0fb05ed)) (q (w 0x45a52fc3130362 0x2c002832b063e 0xac611d82b094d7 0x29ce195833310a9) (w 0x2f3253ac3d108ad 0x12e43d14a798e62 0x17da546c5c51517 0x87c5a54a918856)))) (q (q (q (w 0x2a6602f818a952b 0x2a8e03b842708bd 0x5c2555c1510d75 0x107c2f94ab580b2) (w 0x10842f94ac58c0e 0x158c4b24ac98c0e 0x14bc56bc58715a3 0x1f444078add8ace)) (q (w 0x2b8634c88aa8fa3 0x6d40d587d111f9 0x6c43f781a50372 0x129614984a48fa3) (w 0x2b8e32a84d3097d 0x1a3257ac20d05f1 0x161a57bc6670652 0x3dc35d4b0192ca))) (q (q (w 0x184c5ee8bc4960b 0x2c3e23b8580960f 0x2402528c65714a1 0x1a9447d49018d46) (w 0x22ac589c55f1623 0x64258bcae1120e 0x2ab258cc95d068a 0x2ab60c886ed0682)) (q (w 0x2c4258dcb1905e9 0x10e45264b1f8aa6 0x3cc07b80470996 0x5f40bd85810afe) (w 0x1b944ea8af10326 0x1c9c394872f12ba 0x14e434640478282 0x11c1d38309140a))))) (q (q (q (q (w 0x23f45888a0707ea 0x224442b88ff11b2 0x2c7c461835f105e 0x236402388fc8873) (w 0xfec58f885711fe 0xe9c395896d0cfa 0x198c4828a0513e6 0x241c44884390cae)) (q (w 0x203c1af882f15c2 0x11e46188ab162e 0xfee0a0895d069d 0xd7c1fd872714bd) (w 0x230c417880f0fde 0x22444558b17008e 0xfee34f8902808f 0x83417944399156))) (q (q (w 0xaec023890285e7 0x1ee2023c8911156 0x2bc40f780f301ee 0x5f4351825d0092) (w 0x257439086e5068e 0x1260a087270e52 0x1a344cc855b1621 0xc2450283fb0cc6)) (q (w 0x22020bec8c3074e 0x1240be425d8ba6 0x215c46c8b13101e 0x203a024c82f1122) (w 0x230c024835f1626 0x203c1af8a6e8093 0x1fbc51a83131626 0x224445580470092)))) (q (q (q (w 0x20bc4618ae1120e 0xe7c461882f0fa2 0x255c24e845e808f 0x11e1c880468093) (w 0x5f631b8a3b1665 0x2c121fdc14f1555 0x159c550449d81e6 0x11c43a44cb8b0e)) (q (w 0x1ca62c6834c808f 0x20ba3dcc6050c6d 0x135c0be47ef946a 0x203e24e86c282fb) (w 0x215e32784bd0595 0x224643a839b008d 0x17dc53280590cb9 0x99413685f291fb))) (q (q (w 0x18e430a870891ff 0x123c4c846158c6e 0x1ae2384c615091f 0x2f12482c2eb05ce) (w 0x241e37f8a290816 0x2fba4c8c40b0d19 0x125453b4a058b1a 0x1a0426485c4949b)) (q (w 0x125431c45c58cfa 0x29345e24aab8b92 0x20bc1cf887495c3 0xc5440247d18fa2) (w 0x21d654082bc905f 0x11fa540c4e31115 0x4d21b9c37306ee 0x1b8c0aa40c18182))))))) (q (q (q (q (q (q (w 0xef427541358d82 0x2e443a41558772 0xa3c1d5437783e2 0x3ec5008b348dc7) (w 0xdbe37c836e90eb 0x1f5a37cc9fd09d9 0x1f5e43e87cf08de 0x14f243ec6951145)) (q (w 0x1a3434584d70816 0x280615586388a7b 0xd263fe83490fc9 0x1ff63fe8a7d0fd1) (w 0x137451a80f10fc1 0x277600689dc94fb 0x2c16338832b0d19 0x1a12588cacf1649))) (q (q (w 0x172a1bac37906ea 0x23d2342c2a50556 0x1f1a589c8f10d36 0x2c2a58bc7db062a) (w 0x264a55bc993156e 0x1b2a085c46f0216 0x2c7e1d3873d06ca 0x245a105c0bd0415)) (q (w 0x171c3484b218d32 0x23ec07d88929647 0x2c9617285ca91f7 0x1a32593c1531111) (w 0x1a7c47a4b318cde 0x2cf606e8130966f 0x2532590c6a51641 0x2cfa5a1c60d070e)))) (q (q (q (w 0x2f7a5a2c3b90776 0x264c44e4b478e4e 0x7140e687c09697 0x285c4fe8974969f) (w 0xc54284868092eb 0x20be417881a96a3 0x2d4e447831511ed 0x1eea5aac0df0271)) (q (w 0x20325abc387070a 0x199c3454b59838a 0x2d7e0d6880896b7 0x22925b0c69f1149) (w 0x1a8c49c4b638d32 0x23c249cc2a91172 0x22ea478c8a90d46 0x1c8e45988b70e46))) (q (q (w 0x2d961c1837f0f69 0x24ee45d86a31275 0x2d9e41c86a3104d 0x2b8a5b5c6a11219) (w 0x1a6445a4b6d8b96 0x1a8c34a88bc96e3 0xece1d988408d2b 0x2dce44486a31135)) (q (w 0x209a4f0cb2113c1 0x1a6443449b19362 0x1a644a34b778f76 0x1a4c45c4b7b8d3e) (w 0x2c425becb7b117a 0x72c4674b11835a 0x1a9445c47f98ff2 0x6cc3f44b7f8d3a))))) (q (q (q (q (w 0x1a7c4894b818372 0x1f825bfcb7f115a 0x1f9a5c1c1b90396 0x22225c2c7f10d4a) (w 0x2db25c3c8930d4a 0x216a5b6c00f0f6a 0x2e26007800d0012 0x2e2e0d981ad0fbd)) (q (w 0x2e2c3f081bf1001 0x2e361e889309717 0x1f025c7c5191175 0x1ace35987df0392) (w 0x1f825c7cb8f0fcd 0x1efa5c8c1b70392 0x2e465c887c30366 0x7760ee82a1076d))) (q (q (w 0x14b25b8c69516e1 0x172c5094b93884a 0x1abe30286ae972b 0x2e5e08989f912c5) (w 0x24f634a8b711279 0x2e7645986a3125d 0x13ea0eec38103b9 0x2404455438187ce)) (q (w 0x180e1c186029203 0x2e7e45486a511d9 0x22b2565cacb116d 0x2e964038ba18286) (w 0x2e9e57889631021 0x2eae3f3850b1155 0x112a5d6c1690e7d 0x1aa45b8427384e6)))) (q (q (q (w 0x29f61778a7c8897 0x19ca1bdc37b16ad 0xf1c12e46738412 0x2b760eb8adc84bb) (w 0x1c220f8c1f10571 0x71411342b9854a 0x1c262388454844f 0x22a25abc26913b9)) (q (w 0x1f225b8c8b307a2 0x1f9a5d7c7d90d3e 0x1f9a5d8c7fb0d3e 0x1f4a5d9c7f70d46) (w 0x2bc25dac7c90d4a 0x69c40e4bbb81da 0x69c5784bbd9082 0x2f062978586977f))) (q (q (w 0x23625e1c47314e9 0x14244574bc982aa 0x84c45748ab9156 0x9e422f42139176) (w 0x2a6c4e642798be6 0x2aba5e5c4b70aa2 0x123624689651536 0x2abe45986a51219)) (q (w 0x180c3da85cb0ca1 0x1ba63748988979f 0x1d524d0c9a1104d 0x247a3ddc7bb0d3e) (w 0x22da5eac8af0d3e 0x22ea5ebc93f0d3e 0x22ac45d4bdf8d3e 0x2fa6351891a97cb)))))) (q (q (q (q (q (w 0x3140fb4bef915e 0x2fd61e68b3a97e7 0x20a23a1c1f70e85 0x1f2a5c1cb811706) (w 0x72c3f341c98392 0xe6c0014bf9914a 0x2ffe35088c497f7 0x8ca54cc1d71531)) (q (w 0x352602c54d093e 0x2cdc45440d580ee 0x7260e487e8966f 0x301e42686a510b5) (w 0x2a425afcb5f1051 0x75c0c54a9184a2 0x229435288c49813 0x7140dc88009817))) (q (q (w 0x20b25afcb5f181b 0x1cea608c8c10372 0x302a60ac8510372 0x1a944884c198372) (w 0x17433a4c1d916e 0x19d601e80a880bb 0xf2a18dc31b0dc5 0x99c33946e390c6)) (q (w 0x18a2339c6af14d2 0x7dc10181f914d2 0x10fc2ee420383f6 0x18a65ba845d078a) (w 0x19d63ec86750ff5 0x2dc2431c86d1181 0xa341c6830d32 0x33432a486d873e)))) (q (q (q (w 0x72c3df40cd8196 0x30644d84b71839a 0x1b8c3c489c49833 0x20240e187ca983f) (w 0x122455141c3969e 0x43e087873e9547 0x4ca610c1b10fd9 0x7ec3a344d589aa)) (q (w 0x26e1f3809b0c92 0xa611c4ad08f1 0x29f43f74c278722 0x9ec01282228fdf) (w 0x18e42da8411146e 0x10f41d64a7d8b92 0x17412a4c2993d2 0x49c37f85749857))) (q (q (w 0x52435d412783b6 0x8043a14145828a 0x8061f184f68293 0x8fa0a4c1fb0291) (w 0x1d944a5419b8336 0x2b1c55386508aeb 0x129445b47438d1a 0x13d2616c7c91152)) (q (w 0x1b3c1d24c2f87fa 0x94e12981f68d9f 0x4cc09b82e901c1 0x30c63fe888a81c3) (w 0x30ce016802909f5 0x1f060da81ab0f81 0x2e443f98a3f1065 0x2e4660888ee947f))))) (q (q (q (q (w 0x246e48d81b91199 0x2312608c1b91189 0x20c261ac7d3039a 0x246c41c4c119822) (w 0x20c40d588109073 0x1fa40d388289237 0x6c43ef4c379012 0x1c5e38b88c48fbf)) (q (w 0x258261ccc2711a9 0x2d324b0ca5f01d6 0x71c3ea4c3b8cce 0x26225b8cb710fe6) (w 0x224a38cc4710e32 0xa945c44c3d8736 0x11044294c3f8556 0x110422385dc90a7))) (q (q (w 0x10f447f88529883 0x311624985869887 0x224a17fc0c705fd 0x30cc5ae4c4797f6) (w 0x1f7e0d587de96bb 0x3126476846f1221 0x269a522c4931489 0x110431849a787c6)) (q (w 0x204c0d588329897 0x1952626cb5f118e 0x313e27c865f018e 0x642628c33d121d) (w 0xa7c55549f793ee 0x364080813298a7 0xf2c1ce873498ab 0x4442238beb073e)))) (q (q (q (w 0x1712088c30f0b1a 0x2fac2b747358f46 0x1e8e187858d088e 0x29144ae89891769) (w 0x25841d38b850e4e 0x27fc623833d062a 0x20441af886d1062 0x231448489ed0ad2)) (q (w 0x2c8435288ed122a 0x12861e284a098af 0x275460f89931221 0xe9c3f8872f020e) (w 0x224c1af8315039e 0x23b448a88c51022 0x15bc220839d0d4a 0x1e8c25089cd09a2))) (q (q (w 0x315c2bc8b2118a2 0x19c01c8acc98b3 0x1b4c27d89ab07e2 0x16f43b9828901c6) (w 0x11bc4c985bb0216 0x2ed43f886e31222 0xd7c4ff8719039e 0x2314408890d1062)) (q (w 0x316435288ed122a 0x2734268856f0882 0x2c8419e87a30942 0xfc662b857918a2) (w 0x61452382b1015d 0x25cc4494719826e 0x83410e877301c6 0x30944c982b309f6)))))))) (q (q (q (q (q (q (q (w 0x2f14488865107c2 0x1a9430286b111da 0x876590830f0b1a 0x25ce416846f1075) (w 0x30fc4e5806b1769 0x13ec1ac838501c6 0x2745ed83cf0512 0x2b3647686050832)) (q (w 0xe9c18cc3190d85 0x38c2de834307f6 0x2cec1e683d509f6 0x188c2fc83510b12) (w 0x256c51e8291051a 0x1d9c3b6810b0e62 0x11bc4c985bb0ee6 0x24344188acd1222))) (q (q (w 0x21644768915118a 0x2f1435288db1216 0x874590856d067a 0x314462b83f110da) (w 0xfc61038388843b 0x20444b281c10fa5 0x24242b085690b0e 0x8740d286a5118a)) (q (w 0x21b45af43fb9642 0x722311c3fb043a 0x8f4155813916e2 0x61c1c387b50476) (w 0x106404e83cf070a 0x69430283510796 0x61e2b5856d0af2 0x20842e5803f0985)))) (q (q (q (w 0x175c5c189770472 0x16dc30686b10ca2 0xc3c2c6811107c2 0x4ca088c579034a) (w 0xe7c1ce89b50e32 0x30d46088107007e 0x61c5e286a50e2e 0x314459083fb0c46)) (q (w 0x26f20c3c21d034a 0x198c50541c997f6 0xd7c5cd8af0843b 0x23144088831047b) (w 0x38c0d281990d4a 0x27b42038789016e 0x1bfc18486630d12 0xb9c13883888557))) (q (q (w 0xaac2508769003a 0x134437f8663067a 0xfee35289088557 0x1dcc3988343074d) (w 0x20c423789930b7a 0x1a9447688c51222 0x130e071830907f6 0xc941a68b430f69)) (q (w 0x130c1fd8b830656 0x2f142e9878910da 0x87416382ab0ad2 0x1a2456386ff18a2) (w 0x309c59081870cc6 0x79e0f38c44830f 0x18141e784190795 0xf3e29089ec8557))))) (q (q (q (q (w 0x2314449831512dd 0xe6c62686a5122a 0x111c4aa84ff073e 0x23021fdc4d70ade) (w 0x1e8c62044c396b2 0xfec00145218942 0xfee5908187079e 0xfec2b684f1121d)) (q (w 0xfee0c38b21067a 0x1cc41d383151879 0xd7c2bf87730006 0x23144848811038a) (w 0x2c841e786a5122a 0x243a311c18709fe 0xc744be890d144e 0x25e423787170fe2))) (q (q (w 0x23144848911178a 0x15b435288ed122a 0xcf41fd86230ad2 0xeaa18ec1871642) (w 0x309c18e43fb8692 0x188e23787f8863b 0x1c5e2bf857d0986 0xa242b7844102f9)) (q (w 0x13fc40881bf1422 0x135c3b483591212 0x1fc42918b210cc6 0x23140c3831d0a56) (w 0x2f341898c468e33 0x1c6438b87730e62 0x1fc41ac84ff118a 0x1da435289090a56)))) (q (q (q (w 0x148c590866309ae 0x5ea38bc187063a 0x300c06983d5028a 0x1e2c3c687410dee) (w 0x2c2c08582630b32 0x1b9c50b8a3d0b72 0x1dcc3b3876d1452 0x11bc4c98229065e)) (q (w 0x180c1bf89111712 0x24340df87170102 0x23b448487f11022 0x1a9446d890b10b2) (w 0x15bc3b4843306b2 0x148c26b86a90f46 0xc742958b210cc6 0x2f1462885e1030e))) (q (q (w 0x2c840c3831d0a4e 0x1f840de8800828b 0x23520c3cc370fbe 0x2dba18ec81d0356) (w 0x87c2db437f88e2 0x95c1ab43d587da 0xd5e0db837e84af 0xdfe001839713c1)) (q (w 0x16de26884d71399 0x22b2301c4db1551 0x27da38bc8b50d42 0x309427d820d01c6) (w 0x1f2238cc58d07c2 0xa7c07189cb00d6 0x27460f83590512 0x209c4548ab10556)))))) (q (q (q (q (q (w 0x1b2c39a4741873e 0xda41b2896d041e 0x258439ac6ed13ee 0x6ac18a834f01d6) (w 0x1f243748c2c8edb 0x16ec3b687e7148a 0x1c644598741116e 0xe7c41381430356)) (q (w 0x22b442586a90c7a 0x22ec18a88b11152 0x229440388890006 0x2a44ae8b468dd3) (w 0x30cc0a1834f04e6 0x7a4413894d14d6 0x6641da8335022e 0x12ec0d281270fce))) (q (q (w 0x103c20382c7016e 0x2b0c34483090f12 0x1ba433185850dfe 0x159444488ad114a) (w 0x201c1e789ed0ac2 0x5141bf87170ad2 0xc4c53c4199984e 0x1da43f3877306b2)) (q (w 0x13fc26b852b0afe 0x7a64578807038a 0x144428a8731163d 0x84c3b9828d0522) (w 0x22dc2dd89930216 0x22a442584330a42 0x71445d88a71162 0x1e8c45988af100e)))) (q (q (q (w 0x15ba109c14506fe 0x12843d182130b6e 0xc54487819906fe 0x51445d8889114a) (w 0x22dc2dc8ab68427 0x2f4c2fc811112ee 0x22a41878a2707c2 0x4461bf8145178a)) (q (w 0x2741d0829b06f5 0xb6c1b742738556 0x1cc44b683a70e46 0x1dcc3b5828d0522) (w 0x22dc2dd89930216 0x1aa441381b904e6 0xc5445888a91096 0x5d445d8889114a))) (q (q (w 0x2f142b5886d1166 0x84c088837f0ada 0x5140cc88af121e 0x1b443dc4111984e) (w 0xe241d3826b0e5e 0x18144a6890506b2 0x71437f8aa90612 0x22bc250880703d2)) (q (w 0x22da0f4c8a50cc6 0x174c2fc8bf9156e 0x1a24482832b0b72 0x1d8c56187b50dfe) (w 0x7a42b68bc51686 0xd3433188af1112 0x34c0bd41e98e52 0x1e3435d86f70296))))) (q (q (q (q (w 0x98c2cc82110f16 0x16e408580410b46 0x344114832f1452 0x2d940df86e712b6) (w 0x10cc3b9876706b2 0x1d8c2be87690fce 0x2aa427f84d70a56 0x212c35484a1100e)) (q (w 0x198c45388b1115a 0x22dc23788b30b12 0x2f3a068c8af0102 0x2f1456189070652) (w 0xd3439481e901a2 0x243c2f081110cc6 0x51445488890332 0x161a068c7ab06fe))) (q (q (w 0x28ca069c49303a6 0x21ca085c06b0526 0xe5c4354111872e 0x20040e087c2828b) (w 0x5ee26188ee8297 0x66644a81b91049 0x7a63fb86a10fe1 0x2e52109c3031125)) (q (w 0x2fec06842298f6a 0x52e3e0814a81a3 0xa24033820d050d 0x1c7c1d5819505ee) (w 0xada131c7310da6 0xe4444142738baa 0x209215bc8d10557 0x1392181ca350fde)))) (q (q (q (w 0xa8c30a436f8b36 0x199c11d8b6c86f7 0x174c13686890d22 0x18da1bfc25d028e) (w 0xa1e7c60911fe 0x2a9c32944938532 0x148633284d10d1a 0x13aa0e9c1d30fb9)) (q (w 0x2a841bf456d93f2 0x15942a98ab113da 0x174c4f6437f8ac2 0x198c1bf85230d12) (w 0x223c3d4882c86ff 0x18ac1a8452391d6 0x258c4f743518916 0xe3c023448b8322))) (q (q (w 0x166e03581948b33 0x20f220ec41d13d1 0xe7c44145a3873e 0x145c39e4615907a) (w 0xbac19a45138a26 0x145e5fd889e85d7 0xeaa368ca1f0f65 0x5040c946e793b2)) (q (w 0x1bde3378b4c8dd3 0x9b63cd826d15c9 0x39408f80b30321 0x1c5e0dc86148167) (w 0xada38cc9550271 0x255405742b78e2e 0x6ac30a47178266 0xadc48f8add1032))))))) (q (q (w 0x185215bc2ab11a2 0x234415b87d9036a 0x6c42d142b78556 0xaac46882b70ff6) (w 0x1b4c0ca42b79106 0x160c50c84568b47 0xffc55f461588de 0x44c4624741880a)) (w 0xedb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(11,1139547609419415733),(14,14161633480),(15,1058472916629209118),(25,128106460790951),(27,1085496717980852429),(29,65289410570967669760229511),(32,34156139369260888915304480),(33,1040445326933483655),(35,117660227911766),(36,8855446075510126411918),(39,14698479773),(45,114363102093451),(46,114363102224523),(56,136904768684089),(62,968388282986668167),(64,139104932995265),(66,9335137998014946812064),(72,8966104026902922125513),(76,8855486620551492485288),(77,8523368657784717525126),(78,1139543212648112304),(79,9335174030106943537182),(80,1040449725315375251),(89,708186330525489717430808944659),(91,1139547610023592096),(96,65288783467237556555505800),(102,133605830647955),(104,133605294268622),(105,1013428676904345745),(106,1058460275534078091),(109,9150666051479267909830),(112,534854175943384603354314457224),(115,36574286156395326617550880),(116,1121523315976560841),(119,16443343048),(126,130306356682952),(130,716156463526002742),(133,279798327561762279809043578897),(135,8966104026351018393747),(136,13825957966),(137,12618090910408166268950),(138,309521584070535900715876286496),(140,963870386017198219),(147,5050921698178479737003526222717079),(154,1825580289944514897476308764278790),(162,12550848566),(163,1121528814205796553),(164,9298240006262598221958),(165,711654512695713825),(166,711654509138894875),(170,188022327369750),(174,707150362641645626),(176,1121529913046376658),(185,8043492070650799120522),(188,8966090515553747280019),(189,8265069192108703334433),(190,132505715474608),(195,864778000343957537),(204,8264961087019841667105),(205,8670956117324985540767),(206,65288672696703320975310984),(207,851282596369686674),(208,1139544312226742453),(225,864776900026572833),(228,102266997989522),(231,544988885588344857),(233,9298172411587129737232),(234,1135039063265132746),(236,9335137988668561154249),(238,869295894763380881),(240,454634856505781752285016908601761049657410),(243,1013428676904624273),(244,128657491427352),(247,1342130966025822218),(248,2028404386284037923462673126735878),(249,194621209395299),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,14905419600110310195234),(256,7969961829224621981831),(257,74962367019223544285446278),(261,4316911943906366947368),(265,128657491673142),(266,1324114368224616454),(269,8892398125847945208020),(270,9335174031210683621561),(272,1085495067773894856),(273,819750800968704134),(274,1035927981128999046),(275,4612122915974116999197),(276,9335174031206992150696),(278,25942769221037435847080815516898551768567796441114),(281,3579064714901120614422),(286,19647221536757595215470614),(287,1058466322915647630),(291,1044962122311327951),(293,8486479672687237652682),(294,138550948642846),(297,1058448728246075526),(298,837765199746654346),(299,579412764798963876194101182602),(300,1053944578930204810),(302,1121528813467541680),(304,6715331001493094449206),(305,8782716688776668839248514517295126),(310,1121528813870252205),(312,129206173802669),(313,1121528812863496361),(316,71335294263840300300902575),(340,15704998003),(341,16241926258),(342,1139547610829095128),(344,8855301948225745174700),(347,16241279009),(348,1121528812594897041),(350,11289920815357093109778),(351,9150422813659485626426),(352,1117024664621293736),(353,7896134288640320413774),(355,8597218685024632193230),(357,837769598330101906),(362,1013428126947156118),(363,36574175493945280184918033),(366,9150449805020680085568),(369,282282369181081207639739269186),(373,9039769388963176186008),(376,1058460275534569670),(377,1396207697464320050),(383,102266997989527),(384,75264192600716640590979254),(385,963870386419859479),(386,1062978718233125003),(387,1085491218744606873),(391,8966180598543021719758),(396,960678044181140015910979174434),(397,11806461178465904492561),(398,9298023790048297885727),(400,869296444452053046),(412,1116998273120780440),(413,8633895950355312517174),(420,1116992773347090489),(421,1094503917571096746),(422,9335174031210683580598),(423,10551785325185745502233),(424,596758131924656327539518218446),(425,102266796220470),(426,9003105606939157643476),(427,436892599530545169),(433,7084252354570109820987),(439,31435871780660690543067206),(440,1139544861982597307),(441,6973711533059362496566),(442,9335061411529963667552),(443,282270278373146871828672757766),(445,9187564032779745763501),(446,7121294492848293650486),(447,1139547611231822049),(448,1040450275608486038),(470,70730683825120790760251596),(473,9298167906338033598497),(474,75264635255000071962632344),(481,14794739153262386675778),(487,1085496716772851885),(489,132505379938511),(490,1040455773166362759),(491,1085485721589465289),(492,123615100291544634567647238),(495,1085481323139809415),(503,1121514518809747640),(504,7084401006900166336668),(505,15101132957),(509,96723215973969593341706272),(522,40546382714877364928629657437309501462),(524,9335137998014275797193),(525,12175328519691929477130),(526,8523382168583667310797),(529,1008893187613794337),(535,918845935957803149),(536,70730204160228680669446282),(539,13245271208861257801798),(540,133055269781590),(549,15704998013),(551,8560329705972183711912),(552,1058459725644292241),(564,7121262966551994310710),(566,1013428127618662560),(572,123709286916303),(574,86441553801713007995387935),(575,819754099772031030),(577,1044962120431968431),(581,86445058993852977741291542),(582,1013428127685329041),(583,132505379938449),(585,16174686381),(589,1008921229322158224),(590,117570471175457090184601610),(592,123159933690012),(594,13577312602188029632529),(595,12215115830),(596,14564286664),(597,12470512453668838203410),(600,118211795427475),(604,123616834470152191827386402),(609,7600923335265207566369),(611,8671005660219488985293),(613,1121520016233332893),(615,977399330801049742),(617,133605831123122),(618,65289853522512868277403784),(620,1094503917571219669),(625,10551929453568162258958),(630,12617969311018801094687),(632,1139543212648243404),(641,12953501750),(646,3579028674007930372125),(649,123314123386405014953541657),(651,16241279030),(654,133604757094517),(656,616567589777613777750614933656),(657,4340945741489597362302450498011150),(662,8670987639222433071242),(663,123709622419609),(664,932356186829086859),(669,981904030141407378),(670,9187577550176100221080),(671,12214255646),(674,1589806406348177440),(694,1292580927314640918),(696,75264598447103960252350638),(697,124807925784691),(698,73450766923757856256327884),(701,36574286156377732552261664),(706,9187573052624927908041),(709,123709756743895),(711,15705358563),(712,16242229475),(713,16242262243),(716,117660697706582),(717,10551893412126692392977),(721,1950076232918024206),(723,972895730972352647),(724,1094502817254269082),(725,9298086833846011830353),(726,100059853537310),(731,1035946126091075784),(734,3579028655864109285398),(735,9335174029561080512725),(736,130305752514731),(737,3579064702804949336093),(738,931043344219167655751412285492),(741,98968060395688),(743,1581110),(744,76171292834334579537576138),(747,1008911880251637793),(750,9150670557827942711496),(753,1121528812326559913),(754,1089990971021205705),(765,73450914551754191149842636),(766,601707171482019217629267410998),(767,113809252556943),(768,129207784546474),(769,9187559539076260077768),(775,1819518576525467666),(778,34155733468823776454246414),(779,9335151511563211866284),(780,62871780391747587306209334),(783,1121528814205788361),(785,72542633411202530060918817),(788,614091105900292572028834799814),(793,963853886832238615),(797,8892393620597372199057),(799,118211594018951),(800,837756402579759239),(801,8892375602350840471697),(802,7626953570371634206016490371997718),(804,972895730300936330),(805,9335169526511208620205),(806,98416425255046),(814,986402131404865678),(815,8966135548799832473746),(816,73450914556265487358607560),(822,1058466322848104590),(825,626472622208528154501192302766),(826,4908858160339018662918310913572880),(827,981899631557959818),(833,9298194954326089850951),(834,1085466478256726161),(835,75264598357019869989716118),(842,16912957547),(851,15053101673180065120314),(853,8486470663288824971407),(855,76473450479738993033724076),(857,702645114417979425),(858,16645005501),(861,14351864145614343323654),(862,8486466158039661658246),(863,73450730012249808406995078),(864,14647012050793696149510),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,1661864000654606384),(872,10588940058398791647246),(873,3547423),(875,1094498968963571890),(876,1139544862318100653),(877,1094498968963571893),(878,3318037),(879,3449113),(880,3547417),(881,76473708761179823500034248),(882,3416349),(883,3579028674007729045536),(884,10551803340134145040398),(888,9187577559523492823249),(889,3514711),(890,14499591230488700059682),(891,9335174030110903435477),(892,15237406969485557424159),(893,14610379815411035881530),(894,3187043),(895,1139547611231617208),(896,1950157048700657686),(898,1040445877025063113),(899,12618009843415447429145),(900,12322861933837510909966),(902,73450582456316567458594962),(903,1139543212648243401),(904,1121523863249158325),(905,3350835),(906,8523413684433464967302),(907,435803256506617749804300730504),(908,7711567773113227837576),(909,11437373169657520209951),(911,3547447),(912,3383611),(913,931005871798895159290219675704),(914,80273610948675),(916,9335174031210683621558),(920,3547457),(921,8265069165717538734161),(922,118071179614531193319503968690908673177191760875039581545097805846),(923,3318099),(924,14942313105852063088706),(925,711649014735487006),(926,15052993570294320398402),(927,1094495120403939478),(928,1058466323519627465),(929,616567893005251421378190950552),(931,1040455773166624934),(933,3481935),(934,3514703),(936,3187027),(938,1089970077414260850),(940,1058466323049701515),(941,3449175),(943,65289410746611903719719060),(945,136903762043084),(946,1040449725651321031),(948,76473561110659443088392348),(950,846816880412436791966988501014),(951,13577366650333038239821),(952,2941281),(954,129758144512205),(955,11437499272096421175334),(958,1044962121573064870),(959,132506990280809),(960,59487902321023029766053903818063274063),(963,2271889873848535090615370251567138),(967,9150675058121249792105),(968,1121528813870399654),(969,1139537714418933959),(971,138554572750960),(972,138552290164795),(973,1121528814205984976),(974,34155069304946488477171729),(976,4178636939804741314811721683304474),(978,138551350526011),(980,26296202859679909463449614),(981,187),(984,8523413693231168536710),(985,12322934001327489499150),(986,124806650757288),(987,11806208973589243494429),(988,1139543212648169648),(989,1089973376486047912),(990,1040450275608510671),(994,1099011914909573335),(1000,117653516066849),(1003,1080977169931051089),(1009,864790096045736000),(1022,1116998270905163831),(1025,4464634536726706454560),(1031,16616688722534411402086030355577626634),(1041,1094495120471548039),(1047,9150404801458388541468),(1052,8634085138376321482785),(1057,123615100178952994481725446),(1058,1094503917571063974),(1060,819735405792378934),(1062,837749804301860922),(1064,864771402066083904),(1065,16174915760),(1066,927840490828922958),(1067,604188189753721874775044161715),(1069,981864992377716826),(1070,1008886590141939808),(1071,118211594518678),(1073,8486466157489234174016),(1076,1135006073687965820),(1078,159),(1082,26296202859679909463449626),(1083,1094503917638443174),(1084,119861130453138),(1085,1139539913509036205),(1086,138550679789622),(1087,9150566928848098377817),(1088,1085495068646342832),(1090,36574175471427282584936465),(1091,1139543212648366256),(1096,14362820694),(1109,8265105217604838694970),(1144,128656686399566),(1149,8043744286519219970071),(1150,8670987648569691422859),(1151,129206173704365),(1152,128657223270486),(1154,139104060121269),(1155,1139547611231355037),(1159,15705260218),(1165,8043492070646436339745),(1180,16242262202),(1181,136355146842232),(1182,16913350842),(1189,1094495120471548102),(1190,1139547611231781052),(1191,435806883542358030672054009992),(1192,12322934001327489499206),(1193,196819561537571),(1194,1777873),(1195,113813011112078),(1196,3579060207452397182998),(1197,3383655),(1198,3383583),(1199,2629919),(1200,19647258425742143007178777),(1202,123709286916241),(1203,932357836364963985),(1204,1067481219825541326),(1205,1292568830941724704),(1206,3449209),(1208,120410617364555),(1209,8855364983771751915550),(1210,562165413741641321675455296180960576946210),(1211,1094503917638443206),(1212,119311441690777),(1213,1139540462124204220),(1214,299615645461932312132019552281),(1215,6775144348107096136484854834585618),(1216,13872496542763753201752),(1217,1589788262728417294),(1218,1589788262728384526),(1219,3088695),(1220,10551893412126692425745),(1221,1085496717980590253),(1222,36574286196931022469922886),(1223,3481959),(1224,1121530463271854264),(1225,1585329197751590944),(1226,8892141388778314014750),(1227,977397681265098894),(1228,136903761952921),(1229,116562259992721),(1230,65289410570967669760229521),(1231,1121528814205984944),(1232,133053390503966),(1233,1139543211574436047),(1234,71032878391039350506381512),(1235,968386083560824967),(1236,14631256171),(1237,86446239585456102966550542),(1238,11437499272096421175318),(1239,1121521114201645228),(1240,119859250970654),(1241,1094495120404078731),(1243,1139547610761617589),(1244,72846340956976084891861126),(1245,9335174030111171870889),(1247,139104596893867),(1248,986393879832690752),(1249,864759304619245632),(1250,1139543212648366288),(1251,1139547611231568050),(1252,1139543212648317130),(1254,8486475169637500305608),(1255,1085491219751624864),(1256,1121530463808848073),(1257,128657491476510),(1258,3514721),(1259,2892097),(1260,176478126473248),(1261,1053941280395296874),(1262,98967590625448),(1263,1008926723591340128),(1264,16913219770),(1265,1134987379708313724),(1266,123709756678351),(1267,972895730703859847),(1268,1040449725382910154),(1269,139103322144968),(1270,16980385992),(1272,3383607),(1273,36574286084320138514333728),(1274,2629943),(1275,16926990787607296603275286),(1277,26599578080260235488083990),(1278,3383639),(1279,981870484633411611),(1280,1085495067505139857),(1281,2810191),(1282,9335147005214604058805),(1283,16980336840),(1284,9150593984536427307062),(1285,9187577560622870356153),(1286,9150593972441799458873),(1287,14315123807345938333762),(1289,1139547611231699122),(1290,1094504467595583658),(1291,3383631),(1292,2892111),(1293,139104395993297),(1294,1139547611231748312),(1296,1139547609419653289),(1297,2941271),(1298,1121523865061171353),(1299,1094503917571219657),(1300,1139547611231748280),(1301,7896044219949998620695),(1302,1134992872366907451),(1303,8929061886975671803965),(1304,1139544862318485692),(1307,132505111175335),(1308,9150670557827942449320),(1309,132505715417264),(1311,1008893188151312417),(1312,138553096126494),(1313,1085495067438088337),(1314,1013428676904296593),(1315,1116998273120780461),(1316,65289669010057027776749704),(1317,1094502817254269129),(1318,1085497268072161425),(1319,2028404384168011861222355525255174),(1320,1693488165703065656),(1321,13872496542762679066649),(1322,1094495120404390089),(1323,936862532081139847),(1324,1135030265561317532),(1325,11806479192865622130720),(1326,11437373169657520111647),(1327,11806208974138932191257),(1328,1139547610493149365),(1329,1058466322848465038),(1330,129207784038539),(1331,13872496541113814548536),(1332,1139543212648317098),(1333,9187311814154826997899),(1334,7084261359569871495198),(1335,19647258430258388293386262),(1336,1139539913509396685),(1337,9187406391946964574286),(1338,12322888959833724805134),(1339,1085497268072218825),(1341,1058466323049865370),(1342,72846304000435343800713398),(1343,12886204480),(1344,708159737625585710627062800398),(1345,1013428127551529110),(1346,1094495120404332698),(1347,3449191),(1348,1040449725315760270),(1349,112736502093620529255030818),(1350,20605407258874308076646580062158987298),(1351,118211594215559),(1352,1058470171944280203),(1353,118211594559638),(1354,1040455772629491847),(1355,118211594494102),(1356,56825306493165181198278795),(1357,123709622509772),(1358,7084401006900703273116),(1359,968389382498336903),(1360,136904298930380),(1361,1085487920612253835),(1362,15101288648),(1364,9187577558973267247304),(1365,1085494517279621265),(1366,151046518514938761147261861910),(1367,126458468450406),(1368,132506252378321),(1369,123709555318944),(1370,6862958997828122402962),(1371,4169450606599229530144),(1372,1094495120471548054),(1373,16309305557),(1374,133605831172309),(1375,1058466322915647686),(1376,1585320400987095065),(1378,1085496716705767594),(1379,136905573990569),(1380,1085496717511073962),(1381,1080982122230399088),(1383,157786428866592),(1384,123709085163665),(1385,120410617782426),(1386,10551929440923711389721),(1387,1013428674152865937),(1388,127007620407462),(1389,1099011915513651410),(1390,123705595469969),(1391,11806479192865420607517),(1392,9335137998565104918673),(1393,8966135553199758000274),(1394,1121528813870252208),(1395,29319698144468883111936022),(1396,1612413468148555846),(1397,7626978365443625745080110658355225),(1398,1292586425275514912),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1401,1040449725517127830),(1402,1396207697397170198),(1403,1121529912375124149),(1404,1589814654229102662),(1405,29319698112943136233275424),(1406,16926990841650492131721238),(1407,118761685926023),(1408,1013428677642551441),(1409,114363102478471),(1410,1139547609419391129),(1411,1139543208688459933),(1412,29319698112917294823981078),(1414,26599578080272879938953242),(1415,1585329197751205905),(1416,29319808829440772280672285),(1417,133056612122702),(1418,15101239470),(1419,9150404794861318774800),(1420,15237276345301798739990),(1421,1022632166377712273343293677590),(1422,1589832798117363792),(1425,1121528813870317752),(1426,134702188298408),(1427,6863008500583537827867),(1428,1085497266327126161),(1429,24181431311140196295327758),(1430,2892087),(1431,29319698004843549425926166),(1432,1139547609419653304),(1433,15906537672),(1434,10551929453568162258970),(1435,133054732910670),(1436,9335137998015416770772),(1437,13208413754460270772294),(1438,55617266144289887205113992),(1439,23879015370781403396653070),(1440,1121523315976634537),(1441,9335174031210683146397),(1442,2914887322415409610766),(1444,8560329705974331457736),(1445,106394327382951211756339232),(1446,1121530463808970968),(1447,702640713217089569),(1448,113643491624268673533354039),(1449,9150512902143969075257),(1450,65289853400915678606860424),(1451,130304208887976),(1453,1121529913448792245),(1454,534855084408654759800486330503),(1455,864778000343506977),(1456,105565599457344),(1457,105565599539264),(1459,128655343992862),(1460,9298276039463033012434),(1461,126458467803238),(1464,1008889889078911009),(1465,128655344189494),(1466,8634058125577939419334),(1467,1135009372759752872),(1468,8966158070098450620623),(1469,16913416251),(1470,16913416378),(1471,16242131130),(1472,864774697848676383),(1473,864778000075071521),(1474,119859250921496),(1475,119859251167286),(1477,711654513232846881),(1478,8855473044873370263623),(1479,9150422813660022513722),(1480,8265069192108837552161),(1481,71032730817082911062605962),(1483,284753715345052498618726211606),(1484,579425459663930110651060027592),(1485,1292568831210225696),(1486,128658297012326),(1487,119860593377358),(1488,8043618117555973234715),(1489,118761685827607),(1490,8043618171433854951451),(1491,86446239585456102966550550),(1492,76473450479738995181469900),(1493,7896044216647773003834),(1494,8966104026349407748235),(1495,133053390389264),(1496,133053390454808),(1497,128655343943704),(1498,119859250855952),(1499,34155991687204313848217632),(1500,13208337187768711700559),(1501,86441406101644783734988825),(1502,9297870667660967288857),(1503,10551803339584254976022),(1504,1013424279059169433),(1505,100949475365900790123339790),(1506,16980181149),(1507,1121529911972421813),(1508,188030850195478),(1509,73450730057292955868840136),(1512,1085494518957547718),(1513,8966203116541158547657),(1514,133055940870240),(1515,133057014612080),(1516,1040450275608436886),(1517,132506990485703),(1518,132506990485680),(1519,136351925076083),(1520,1085495067505336465),(1521,76171477315286115515269330),(1522,9150593984536695742522),(1523,1094504467595583690),(1524,128657893621819),(1525,1139544311555875029),(1526,1139544311555596466),(1527,128657894359136),(1528,8296332496021207130562548075782162),(1529,770200758566076550),(1530,13208765039629923311714),(1531,29319698144455136666443802),(1532,7084387477404552478753),(1533,183),(1534,1094503917638443079),(1535,119859653206080),(1536,1085496717980950733),(1537,827043686533867342118183862342),(1538,542278793642921171429886263318),(1539,981886983147176070),(1540,56825306493165181198278796),(1541,119859653853248),(1542,711654509541597217),(1543,3579064702805016510496),(1545,8892371093253520957623),(1546,58034269170230913495998497),(1547,1139537714016346311),(1548,8043645209531005018145),(1549,8966104026352293486731),(1550,131956026589296),(1552,7600743148397011410975),(1553,8302021239699354034383),(1554,127008761258150),(1555,193),(1556,8634116677871190278351),(1557,7674777882052298899627),(1559,972895731106586825),(1560,9150449851754151936057),(1561,118761685377159),(1564,16912449600),(1565,9187573055923462799541),(1569,132506923409581),(1572,8855419053355559501905),(1573,132506990739661),(1574,1008911880251736097),(1575,73450582442805770187129014),(1577,1085494517279613073),(1578,65289927079803932852248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11623c4c1af0fd1 0x10c4231478b9406 0x1e3650388d48863 0x11c42c08a190e11) (w 0x65e2b681968f47 0x2ba3e0c14110e9 0x10b23e9c26b04de 0x99c4ee47df887a)) (q (w 0x99e34682e7158e 0x27723c9c79316e9 0x2e623f7c3330656 0x2b9431c86110ba6) (w 0xab23fbc7b90c6e 0xab6503861f0ba6 0x222a1a4c3491861 0x124c5ee461f97f6))) (q (q (w 0x19be33786f08ff3 0x28745a089bb0b25 0xa6443948218baa 0x208442a8613133e) (w 0xf2a418cb4d0ce2 0x1e6c3da861101d2 0x19c441883d304da 0x3a65a686f71042)) (q (w 0x276c34dc69b0ea9 0x1a2430985e30ce2 0x28744e286310d22 0x18c6509869a8bc7) (w 0x18143da85cb13b6 0x1a6e2f185d50c26 0x277453486310021 0x3c00680090b96)))) (q (q (q (w 0x124c2f185d50f6a 0x18da008c69b0c6e 0x5cc12b46318926 0x1fdc42f839914d6) (w 0x18b43b484d1072e 0x2f144f686110c0a 0x178c2e989b7055a 0x1a3417382df0412)) (q (w 0x24e20b9c0110ce2 0x1a3448281730c0a 0x1da20b9c0110ce2 0x5cc2908bc513da) (w 0x1a34173831f140e 0x17540088671160a 0x302a008c5e30ba6 0x22ba0b9c7e306f2))) (q (q (w 0xdd412bc9090d4a 0xe9c39789d50b02 0x281c1ac85d702e6 0x1224242848108ca) (w 0x2cc41e941738022 0x5ce00881730612 0x231c45787b71025 0x25ec33783d2855b)) (q (w 0x18ac4a643758902 0x12045e24521943a 0x440b983748bc7 0x5cc51083d282e7) (w 0x122c45641738022 0x19c4173868c86eb 0xdd65d383748917 0x19c41ba86f1136d))))) (q (q (q (q (w 0x11942c087730da6 0x38c54983028c23 0x247c34e89088c57 0xcac18f862b0c22) (w 0x178c503868d09a2 0x27c1e9848b0a42 0x12040b982090ce2 0x4424484850bae)) (q (w 0x27e302897a8023 0x5ce3598b71118d 0x281a008c86d0021 0x22a2245c6890ba6) (w 0xe6c43945218222 0xde416545e38022 0x2c1453980cf0db2 0x198c3a1864f0ca2))) (q (q (w 0x33e00885e30dfe 0x1a7c454824f10e5 0x93e1a68a6911ea 0x122c3da8379173d) (w 0x1bfc331894d120a 0x181412785911376 0x93e07480110bc6 0x93c2c780cf1625)) (q (w 0x23c2067c0e90022 0x151c2fa40e98222 0x21545cf860d137e 0xd3418f8243058a) (w 0x2874331864f0ca2 0x1a7c29041118dfe 0x93e074811111ea 0x223c41682b30e35)))) (q (q (q (w 0xe6c1cf865311d6 0x2e7c2a389f11496 0xe941bc82710e4e 0x253448283590f6a) (w 0xb1612183090cc6 0x154c2af817b0755 0xe5c3cf8b9f0e62 0x230416285f90c4a)) (q (w 0x3012162c5b90612 0x6c447588ef0a16 0x292c2a985490c66 0x2e7c3f68653105a) (w 0x29cc16f888f073e 0x179c3da89af072e 0x90c2c886630c1a 0x194c1598522874b))) (q (q (w 0x292c033807f0736 0x154c0bd80a90a8e 0x2d0c1378271173e 0x253448287b506f2) (w 0xa2414987cf074a 0x103c2038873058a 0x198c18482431552 0x93c2c886ff143a)) (q (w 0x33c47988c101d2 0x4462c6811081d3 0x23d434f83971151 0xe5c47841118222) (w 0x3a607488730222 0x16ba088c1b112c1 0x2302121cb4907fa 0x6c456a424f96a6)))))) (q (q (q (q (q (w 0xe960d5880c858b 0x1662245c4890c6d 0x14863e888c3071a 0x160a291c30707e5) (w 0x1d9c34083ab0c42 0x1bb44ae896d0e4e 0x16be17387108b33 0x2d6a023c7ab008d)) (q (w 0xbac34845e38652 0x266437f42eb8d12 0x184629a8a448beb 0x11bc2c1462593da) (w 0x82433886168c57 0x8c611887868c2f 0x11720edc1db0a45 0x6544124523887a))) (q (q (w 0x18ce59d88ca8c5b 0x141e28085070e79 0x19be4508a671131 0x1a6e39387a715d5) (w 0xf04251897f1805 0x285c4fe897509ca 0x160c3b386a50d46 0xb6452744a387a2)) (q (w 0x47c117801504be 0x65409083ab0166 0x2ce2488aa4802b 0xe9c145828f0631) (w 0xffc25441218752 0x1682117c45f08c2 0x6ac3db428b83e6 0x5600a83a6851f)))) (q (q (q (w 0x229216cc91b1189 0x22da18cc8bb062a 0x24f20a9c91102a6 0x231a248c9e114f6) (w 0x184c51c469d9702 0x27d452d46b3840a 0x17ac12c46f1935a 0x966143805d04d2)) (q (w 0x13a427584c50955 0x2df42a98b7e8def 0x2afc232850c8e23 0x157c48f83dd1032) (w 0x22e45bf8711140e 0x157c35289128a1b 0x22e45178361128e 0x1e1e1ad81fe8e87))) (q (q (w 0x117c230803304b1 0xa7c0418a430916 0x120a019c4890736 0x18145ed809d0b92) (w 0x120e2af881884b3 0x281a244c09d140d 0x22e45bd888304b2 0x2dfa12cc93916fe)) (q (w 0x22e45bd89390912 0x99413b86ae8917 0x9642c88a690916 0x96649c88b916f6) (w 0x996036880f0321 0xd0c1ae835b0622 0x285c1d483ab08aa 0x1e7c3ca87310da6))))) (q (q (q (q (w 0x154c48f44558c4e 0x23d422a848b88de 0x227c20984250bf2 0x9dc1cd85f70be2) (w 0x239443082891106 0x21b44d082b71252 0x96449f82ab11a2 0x22e45bd893916fe)) (q (w 0x23d42458b7a8d5f 0xbdc2938ba28917 0x167c50383cd1206 0x24cc3c7845307a2) (w 0x1c9c2d889f1142e 0xadc5db83ab0b72 0x1a442ec87ba8b3f 0x25144cc8a07002e))) (q (q (w 0xc2418983150ff6 0x17c4124827f0b3e 0x239443084550bf2 0x29c412c893f1252) (w 0x227c5bd893916fe 0xaac46888830736 0x22e415b886d1342 0x167e036849c88ab)) (q (w 0xd6c18882650325 0xea41d5834306ba 0x189c3cf87310da6 0x115420985ef0bf2) (w 0x220c1cd889f0916 0xadc49488e510c2 0xaac468886d1342 0x24e45bf8259127e)))) (q (q (q (w 0x7aa132c8f51172 0x19405580a9007e 0xa0c2a9855f140e 0x1abc53882ab10da) (w 0x24e443d8b7f1522 0x2d22032c8b916f6 0x8941e585df0962 0xfc3aa801703ea)) (q (w 0x19d4097812d004a 0x19c14380ab0152 0x50408887fb1656 0xadc40c8a2f085e) (w 0x21ec54888f50d5e 0x122c03285f70826 0x2dec538839b113e 0x22e443689a116fe))) (q (q (w 0x220c49c82930fb2 0x234412c893f04ca 0x2dec5bf855f0556 0x3ec2de40259172) (w 0xff427a81411206 0x281c2a3891f1032 0xadc2a989550abe 0x2dfc01289a108ca)) (q (w 0x19645c8b7b10da 0x1a242c0878f1639 0x1ac448f896915b2 0x17e42a98955140e) (w 0x1942fb85ef04fe 0xadc43682ef0742 0x2dfc12c893f0556 0x119445c8b7b1272))))))) (q (q (q (q (q (q (w 0x23f2012c517004a 0x255c5034065884a 0x1942968283025b 0x2dec01284250bee) (w 0x9649c8b7f1172 0x20c3ec82930a19 0x234445c8b7b025a 0x164412c893f0556)) (q (w 0x2dfc49c8425004a 0x1c2c0f740259106 0x3cc0f886c7068e 0x64c0c8806d00de) (w 0x2342079c95d0e42 0x120a097c2ab0e86 0x3cc3b341ef8282 0x206423785810282))) (q (q (w 0x4bc2a9855f123e 0x1a8c49488e510c2 0xe6c44f8b7f16f6 0x23d44418291051a) (w 0x234412c893f004a 0xadc43689a10556 0x264c48f40f39172 0x2a5c50341f18c4a)) (q (w 0x26240f887d884cb 0x1cbc3fd895d13aa 0xadc1d481110e4e 0x1b4c071819083e3) (w 0x4bc0f781f08623 0x220c1cd889f01e6 0x96449f802511ea 0x26845bf82ab11a2)))) (q (q (q (w 0x9645c886d16f6 0x1262079c1d71339 0x10944ab412f8ac6 0x7be1e289a683af) (w 0x7c6001839716fd 0x25f212cc8871221 0x16ec12c42ab88de 0x15b427142598b72)) (q (w 0xb8c2d0434781f6 0x263c22b846b08ce 0x29642a642e38e96 0x11564aa817c885f) (w 0x1a7214cc2990b95 0x2e0c3f988330362 0x120e364850688d7 0x2472245c76d1185))) (q (q (w 0x210224cc7d70e66 0x143645e881d0dd2 0x145e4598699126d 0x2222124c2490005) (w 0x3c4274452d97f6 0x32c0fb456d8a16 0x118c21d84608b63 0x177e610882c8877)) (q (w 0x19d600183971271 0x18e234ec5090afd 0x191c27646af853e 0x1d8c00846478e36) (w 0x1c2e03d80028023 0x2332390c08f0005 0x2f92399c8a50d46 0x19e4448850917d2))))) (q (q (q (q (w 0x1d5656082ac8e87 0x243a3b6c55f1899 0x1e6e49e878f8aa6 0x2d9a3cfc86d16cd) (w 0x127c37c47cf8726 0x201c35188168df3 0x1ccc0d687ce8fa3 0x157c3e847cf838a)) (q (w 0x243c49e87cf0faf 0x2fba3cdc79b17de 0x6a43e547d98aa6 0x1fde0a588091052) (w 0x193a3cdc7ab0f35 0x204067464f8cc6 0x1fee0d38bba819f 0x8c22dbc3c70b6d))) (q (q (w 0x14dc09342318b2e 0x4be1e3812e824f 0xd42085c1b50215 0xf240974351890a) (w 0x13f41f6858e825f 0x11c07184b70dae 0x2fec33a8b350322 0x14ac41143c98f36)) (q (w 0x165e3d5893c8a6f 0x82e273820b0cfd 0x203619683270011 0x2332407c87d1135) (w 0x15fc5f7481997fe 0x8ca410c90f0aa6 0x1a8c45842338a12 0x1a8c4534831924a)))) (q (q (q (w 0x1424401483d91c2 0x127c11987d890ab 0x3ec48785970f36 0x2fec5b9886d16ce) (w 0x243c2a987428467 0x293a3a1c59709ba 0x12c00d81ed059e 0x13a412f822b0176)) (q (w 0x138c17b82f509da 0x1c7c4fe83ab166a 0x1ebc3d387310da6 0x195c3a189f30cfe) (w 0x19d418a82330ca6 0x1ccc41e88310f36 0x21b45b380fb184e 0x208200dcbfb16e6))) (q (q (w 0x3ec27389fd0ece 0x28742e68a0683db 0x163c24f81ed09fe 0x24ec50986630ca6) (w 0x2dcc4878b670036 0x165c3cd8bfb0cea 0x65200dc7ab10da 0x29b441241ed8da2)) (q (w 0x12c00c83768467 0x2cd452e871b06ca 0x1b4c38f83a709c6 0x1eac487425f8e62) (w 0x195c32984b70da3 0x6c02387a70cfe 0x243a3a1c67517f6 0x163c36b87d9872e)))))) (q (q (q (q (q (w 0x2fec00d80470b3a 0x1b5c5b548218cea 0x11c33a858f125e 0x13f2430cbfb0036) (w 0x21843ec84b7182e 0x64407180031042 0x165c3cd874312ba 0x19d45fd801b008e)) (q (w 0x5bc0b681fa8e87 0xf240c880e30e7e 0x27cc25b851c8793 0x1e6c19e835f121e) (w 0x19d45fd801b008e 0x1f661f681fa8a3b 0x1b5c4a58c170b1d 0x2fec00d80470b2e))) (q (q (w 0x410a48218cea 0x637a86c50e06 0x1d0c27f88210da1 0x20842948a06842b) (w 0x165c1a483150426 0x19e45fd801b008e 0xfb439d42138746 0x12dc39f84fd02de)) (q (w 0xbd411580008deb 0x20d440f871f05ee 0x1cfc0b686f48003 0xe64412800101c6) (w 0x1f62000c59d0c7a 0x2eb439f84fd02ce 0x2d436246f5896e 0xbd45d9822b023e)))) (q (q (q (w 0x1bd4071810705ee 0x2dcc4188b671096 0x1b8438f83ab0002 0x1ebc1b283690e62) (w 0x195c28e867f13e6 0x2084329858f09fe 0x1e6c31e84b70dae 0x19d45fd801b008e)) (q (w 0x274a000c213042a 0x854000890f0732 0x1a8440840018426 0xe644874215902e) (w 0x8ac1cc87d68457 0x1f5c2cb422b8b2e 0x20041e488048a3b 0x1ebc369851d0abe))) (q (q (w 0x194c27f86570cfe 0x1e6c25b86d71042 0x2fec00d80470b2e 0x411582130cea) (w 0xe3440c40018da2 0x200a109c001121e 0x156c4e189790692 0x165c354879b071a)) (q (w 0x13fc2a080010cf2 0x12dc32986571042 0x2fec00d80470426 0xc5c40142138cea) (w 0x84c61387328457 0x1eac49d40018002 0x6c02384b7138e 0x84e33a859717f6))))) (q (q (q (q (w 0x117a000c0010da2 0xe9a07ec95701fa 0xe3408f88c702ee 0x204c3f987310dc2) (w 0x19fc40187af17de 0x13fc2af82130f36 0x165c2a9873f01c6 0x409d8ad312f2)) (q (w 0x12dc32986571042 0x2fec00d80470da2 0xc5c5d941778cea 0x5dc1a4838d16e6) (w 0x84c56989c712f2 0x4ec36884b71042 0x165c00d80470002 0x2e82000c67517f6))) (q (q (w 0x1a64457401b93fe 0x1a0c2d041779246 0x2fe4457421392b6 0x1fc407588928793) (w 0x26ac5d281928a3b 0x12ec16486548b2f 0x1a86058865e8cf3 0x2222119c233107d)) (q (w 0xc544a043198632 0x296a37ac89d119e 0xa4c3734703862a 0xaae18b82aa8e77) (w 0x28b4403836d1179 0xa6614d8298862f 0x2afa1b6c3d109c9 0x2d5c2fb474393ca)))) (q (q (q (w 0x2e34479479b8bde 0x222434f889e8faf 0x2df42ad81f08fb3 0x191c1cf89a0902f) (w 0x1d9c38f89fd0006 0xf2431583130ee6 0x10e45ea88b71762 0x1d8c55084f11332)) (q (w 0x2df433a88a5102e 0x1f64012869f09fe 0x157c0f8464797f6 0x309c323481f96fa) (w 0x1d0440b83ca8c8f 0x7c43238b3709ae 0x1a7c5fc46478cea 0x2cdc5eb8ab7056e))) (q (q (w 0x2f542038401157e 0x16e45038a310bf2 0xb9c48283290aa6 0x7c458280170d12) (w 0x2df433886470cea 0x2df450381f0802f 0xca643d8002856f 0x17342ec85910f76)) (q (w 0x5c5be8675056e 0x19c60788958856f 0x19d400b82490f75 0x18944c98bd48493) (w 0x98c0858773175e 0x16d4324843901f6 0x2f52324c1ab16fa 0x1d3c5d789510c4a)))))))) (q (q (q (q (q (q (q (w 0x10e407d82630216 0x6ac32483cd07c2 0xe444d082eb114a 0x1a7c4038003073e) (w 0x2f5c40f8647004a 0x10ac2098a07056e 0x9242f98425166e 0x2df400b87bb0c1a)) (q (w 0x42e3ec81f10cea 0x1eec08585910651 0xc2433a8b7d002e 0x229434f88d0802f) (w 0x1a445fd80168217 0x1eca00bc2b70c8e 0x1d9c50b828700ce 0x109459b89930006))) (q (q (w 0x2f5433a85f30826 0x9260f88b7d0aa6 0x253a175c4770e75 0xe7c141825103d6) (w 0x2ebc40f86750006 0x2f545d881cb05d6 0x2df408581f10aa6 0x154c5ea81cb0492)) (q (w 0x42c5d88b7d03e2 0x2f5c32386890d62 0xccc11b8309056e 0x814120823b065e) (w 0xadc3488b7d002e 0x1c41d540178c8e 0x2d3c2c087730e62 0x1194247828917aa)))) (q (q (q (w 0x174c0a38bdd1672 0x18140858a07078e 0x191c40f80170102 0x5e0f8867516fa) (w 0x1cc41d5828908a9 0x24040e58ac10ee6 0x149c3998bef1766 0x287418484f10a72)) (q (w 0x5c514808106fe 0x2dda038c5d3078a 0x51c11d810b8c12 0x2a84059825d0d22) (w 0x24f44f085d3078a 0xd4c45140b380e2 0x8ec2498b76828f 0x2dc43d283c88483))) (q (q (w 0x9761cf824c8493 0xade03582838006 0x29d422b8bfd0a2d 0x16043b38a17056e) (w 0x5c2d588f9056f 0x1a42175c7dd127a 0x1d041e986390482 0x24f44f085d3078e)) (q (w 0x13d412089b88653 0x1d8c57f858507de 0xf1c1e28017096e 0xd4e49e89e10ba6) (w 0xae424a8a0116ed 0xada1bfc5d3078e 0x1a643e488a908e2 0xade49e801705d6))))) (q (q (q (q (w 0x904199810b17b9 0xadc12489990d22 0xf1419483531122 0xdfc0bb893d0ba6) (w 0x9064cc8a248217 0xf4c31c83af0d21 0x9262e983c70e82 0x313c139837b0f69)) (q (w 0x11c25b876314aa 0x90451f8249056e 0xdfc085838f0726 0xf1c1e280b302ee) (w 0x1c449e89e10ba6 0x21b423540b3802e 0x13944fe87670afe 0x22443298683093e))) (q (q (w 0x149c3a082df02ee 0x282c27f85390a66 0x199c2f186890d16 0x1c44f0893d0166) (w 0x882038c0170ba6 0x312a059c4d712aa 0x13c3328577088e 0x5c0598689154a)) (q (w 0x310c5bb40b393c2 0x5c33286670796 0x42e05985d5127a 0x1d9c1d58ac10fd1) (w 0x68c10981a50e4e 0x46402c80551122 0xabc1d08aa31366 0x26bc13b82550fde)))) (q (q (q (w 0x2b2414483af0b12 0x16e44298c431802 0x5dc2e385170baa 0x5c49e80b3154a) (w 0x156184807113c2 0x114c16183310985 0xa08cc5810afa 0x46423286370532)) (q (w 0x16843b387830e9a 0x10bc34182130826 0x32c304804714f6 0xbec0e485cb09f2) (w 0x194c2c482ff05be 0x1541e584b302c2 0x13c2ea85b90d1a 0x2a940bb85c70a2e))) (q (q (w 0x24f408589e10166 0xdba02ac071002e 0x127c44885170d06 0x1744d9805915a6) (w 0x2b242c4827704aa 0x25541e588ff1802 0x13fc26b84550952 0x2cc2dc85c700aa)) (q (w 0x1c400b89e1127a 0x2b1413c8c2a80ab 0x20400884a912aa 0x1154518826b0c0a) (w 0x33c3318a0701a2 0x281c068890f089a 0x4600b805500e2 0x7400581c9138d)))))) (q (q (q (q (q (w 0x99c22685f30fbe 0x28c430280cf0dfe 0x2c29d401d8cc6 0xb8413b865304aa) (w 0x2f142548a9d0be6 0x28c400e845504d6 0x204038890f0c0a 0x4400b80550cc6)) (q (w 0x460388055140e 0x16bc2ed8a050e51 0x309c1c4401d840e 0x281c487801d178a) (w 0x9c200ec0170022 0x26fc50a8aa90952 0x281c4878011003a 0x7635b80170cc6))) (q (q (w 0x135c2688adb0b7d 0x2f144f6801d0ed2 0x198c0088a07121e 0xb7c3da401d802e) (w 0x13aa02ac64f138e 0xf4407885a11446 0x2640688b9f1122 0x2e1c5c285890bce)) (q (w 0x4418f832b069a 0x742e68aaf0b72 0x243c3068055093e 0x1c65638229002e) (w 0x18345508a1d0dfe 0x5c331890f0942 0xc0a04cc01d078a 0x1e0c37984eb10da)))) (q (q (q (w 0x2ada059c3d10b42 0x232c48c8815038a 0xd342c480b31262 0x2bdc18f832b01d2) (w 0x224455f849f0452 0x1734203840100aa 0x1bfc56385b91496 0x2ce00b8663143a)) (q (w 0x223c3f680f11809 0x15f2067c17b11de 0xab2085c57f0c46 0x204c46387f3037a) (w 0x27f439887670216 0x3c43fa41198ec2 0x4641b684e71132 0x151c067c549019e))) (q (q (w 0x178c5308055093e 0x154c0088017040e 0x32c0e440558612 0x33a08cc9c70a9a) (w 0xd342f38119093e 0x1541148323065e 0x1d04448853d0612 0x289c29c85270816)) (q (w 0x4430680b309fe 0x17e400e80170cc6 0x2dca02ac0990aa6 0x1d9c4fe870705f6) (w 0x217a059c0011582 0x2cc44880cf896e 0x741e2800105fe 0x154c5f787d10f9e))))) (q (q (q (q (w 0x5c4a680550132 0x28a4525853c8167 0x2dca08cc5530cc6 0x1c7c17d85b505e6) (w 0x2b0450e877307fe 0x217c2c788910b9a 0xbfc059849f0c9e 0xf145d981190612)) (q (w 0x1f3c00082b3003a 0x2642a98bef0fa2 0x2ce00b894d00aa 0x173425e858f0c9d) (w 0x17d41928a1d0596 0x430b80b30a72 0xf14008809900aa 0x15600b894d003a))) (q (q (w 0x14e458283330451 0x241c0388a1c8133 0x157c487860d0cc6 0x1c600b894d00aa) (w 0x26c423582631815 0x1d84001839f0722 0x2e7c07883d109d2 0x17a44d7845d170e)) (q (w 0x149c44883550bce 0x1c427f840507fe 0x18345578099170a 0x241c4878309043a) (w 0x253402a855f0ad2 0x741e380170cc6 0x3c45b8841480ab 0x2e145c38c0b015e)))) (q (q (q (w 0xe242af81810312 0x8a4191832f0476 0xc241ac80170cc6 0x20ca038c6b7120a) (w 0x22bc40987fb073a 0x1cbc4ae89d50afe 0x224429984ff0e4e 0x128c27440998a4e)) (q (w 0x232c460886308de 0x1d9c10e874113fa 0x22fc39988a5109e 0xe9c1568755119e) (w 0xc2400b863d0132 0x149c448853309fe 0x6943e981728133 0x1fa460787f28167))) (q (q (w 0x15bc19a80b30132 0x1c410283870706 0x14cc293840d1122 0x4427f8539080a) (w 0xd6400e83c7078a 0x15435b89050612 0xe0c5fd833480e3 0x24143318ac70452)) (q (w 0x5c03880550d6e 0x264c3b885a08133 0x2afc2c480e910c6 0x270c39988cb069a) (w 0x28742dc86a9119e 0xb8a059c541002e 0x238c49887d700ce 0x126423780a9124e))))))) (q (q (q (q (q (q (w 0x4662f08abf01d2 0x5c000858f10ad 0x1604280811882e7 0x2ee448c41198afe) (w 0x1cbc4ad89d50232 0x2cc1d387270e5a 0x154c50e85b90c7a 0x5c1a685891122)) (q (w 0x1f52059cabf01d2 0x70c40988c70382 0x5cc05981a50fa6 0x154c5258099064a) (w 0x173418483590022 0x28742078401080e 0xe0c137826b070e 0x198c0388ac70452))) (q (q (w 0x5c00e86b7120a 0x3ec448409980aa 0x26c416a83750167 0xed45c381d1024e) (w 0x3a60d284a1002e 0x3445cf87811121 0x165c4d84119802e 0x464230839d00ce)) (q (w 0x1c9c4ae895b01d2 0x2abc05b81a5074e 0xe0c04c84a11816 0x101c2008229070e) (w 0x287456385b90b9a 0x198c184890500e2 0xd6400e83c7002e 0x1bfa02ac0550d6e)))) (q (q (q (w 0x7402a8a290816 0x1a643f3401d802e 0x42c46040558ffe 0x15f40e5849903ba) (w 0x1c628585791582 0x104c44e8951111d 0x9340ad854d073a 0x13a427280ed093e)) (q (w 0x1d9c50b89fd0ada 0x15e4285857700e2 0x1a0c1e383c50022 0x100449e8407157e) (w 0x17344f08a4b1122 0x5c4c8866716ee 0x1c600e80550bb2 0x13ac37b849f0d41))) (q (q (w 0x2ba204cc0170c7a 0x1cdc39c8099086e 0x2ec59a824c8133 0x1d443e486f701a6) (w 0x1d340f08a0f08e6 0x1e143c184370da6 0x2643bc81f30b42 0x18f445888b71152)) (q (w 0x27842a08695002e 0x2ee275814707ea 0x2efc23981d30499 0x10dc369874d03c2) (w 0x7cc2d087850f06 0x23e440e80990ef2 0x2ec34c892d1286 0x18f45e484e90a0a))))) (q (q (q (q (w 0x27842a08695002e 0x51c07881a507ea 0x151c32a40bb9122 0xc3417a81d50566) (w 0x7cc107877b0d96 0x16842d285890b2a 0x1d7438f898f12a6 0x51c07880bb0ec2)) (q (w 0x24f400880170c7a 0x27842aa88910d2a 0x5dc2c38bfb003a 0x102c2dc805500e2) (w 0x101c55f86830a2e 0x292c4488401127a 0x2ddc12d85cd13c2 0x7400b89910cce))) (q (q (w 0x10dc1e140718bb2 0x1a64496894311f2 0x1d4c3ab8713057a 0xbe416680bd0dee) (w 0x13143c2871f14ba 0x1e0c37984eb09d2 0xad417a40bb81f6 0x235404c81ff0616)) (q (w 0x150434c894311f2 0x13a4262814713c2 0x18440bb40bd89d6 0x12940f087c908de) (w 0x22dc45488a50ede 0x150434a80bd117a 0x13a426283f513c2 0x1a6445840bd89d6)))) (q (q (q (w 0x83c05e40d3925a 0x2ec3ca871f0e9a 0x168410987850f06 0x26604c877903e6) (w 0x18f4433894311f2 0x27842a08695002e 0x131428b83f501a6 0x3ec34184eb09d2)) (q (w 0x26445440bb828e 0x2ec34c884b116e 0x13ac5e484e9098a 0x150434a80170c7a) (w 0x145c1fa80d313c2 0x22440a380fb0d06 0x195406380c08133 0x16243cd85470cbe))) (q (q (w 0x2643ae898f0b42 0x21b412680030722 0x2ddc12d807117f6 0x224434189910cce) (w 0x17645258517157e 0x17342038401081e 0x4400b85b90816 0x1c600e893d13c2)) (q (w 0x266467846f1181 0x1a0c44885271295 0x278400b83cd12ee 0x10ac60d40bb927a) (w 0x3063cc88a8817b 0x1e5a074c0710d21 0x5dc448867108de 0x14e4299852700aa)))))) (q (q (q (q (q (w 0x1c405d801101d2 0x932074c01d0182 0x27f427480ed073a 0x42c02a88910ece) (w 0xe3c27f85390a4e 0x2ec00881770d22 0x3a40a380c100e2 0x2a8434840bb803a)) (q (w 0x2ec3a0869081d3 0x27841e2807101d2 0x17ca038c01d127a 0xb2c30d839d156a) (w 0x176c0658207040a 0x12cc26d868f0ca6 0x13c2c683cb085e 0x13e205dc42503aa))) (q (q (w 0x17425b8a8517e6 0x110426385f31606 0x7542c680bb088e 0x260c2bf40bb884a) (w 0x5240b3824d1716 0x14ac542813b00b6 0x8bc1258b0300ce 0x13c05d84ff12aa)) (q (w 0x5c21281d50b1a 0x1c449e89e10022 0x180a05dc01d02ee 0x14ac27c40f189ae) (w 0x3ec02a8891096e 0xc5c2de811101c6 0x93462688d50282 0xe6c1cf8391028e)))) (q (q (q (w 0x11bc4f080170006 0x207406081770f2e 0x1c44f0804f0d32 0x42e00e80bb0022) (w 0x1274363806f0329 0x64a08cc13f027a 0x1b0c08c85bd0b3e 0xe6c0a3830b03fe)) (q (w 0xe9c148828d0006 0x309c45283170752 0x229c425846f01a6 0x1dcc3698731100e) (w 0x93406081771326 0x49e3cb886d0233 0x22940b9c3930499 0x201c09381c5035a))) (q (q (w 0x5dc05d810b009e 0x1c400e89e10022 0x136c56d8aa88177 0x5c2bb84b309ae) (w 0x2a940278011127a 0x1a1a085c01d13c2 0x2a140a480c50196 0x2c0c2f984b71366)) (q (w 0x30e2093cbe7134a 0x264c3b987310f6e 0x1520a4c3090d32 0x6fc46a817b8662) (w 0x49c0608149038a 0x42c21084470882 0x2a9440e81770176 0x24f44f08017009e))))) (q (q (q (q (w 0x7434c80110f2e 0x1540d981728217 0x6e414141278662 0x49e0bb812711aa) (w 0x51c072832500a9 0x1b4037849d0d8e 0x1b0c12e81930b7a 0xd6c1ae829103fe)) (q (w 0xe9c1d580030686 0x1a6443388e901a6 0x1b4c398846f0612 0x49c61c89930ee6) (w 0x440bb86990f2e 0x74060810b00e2 0x51c15987c081cb 0xe6c32a81a5049a))) (q (q (w 0x22442a38587073e 0x16342e882430ae2 0x4400b85750b9a 0xc241e383c5127a) (w 0x2074085853300e2 0x744f080e50aaa 0x2c043ee41498d32 0x22420b9c1a50352)) (q (w 0x27841e686831296 0x15418b81108303 0x1f740f3861111aa 0x9340a081730f3a) (w 0xf1c008879710da 0x27842aa881d0182 0x14cc0a481810d32 0x5c00e810b01ca)))) (q (q (q (w 0x3945fd814681cb 0x257c14740e5803a 0xec4126850d11aa 0x20742c381a50336) (w 0xf1c34c855508f2 0x19c3a080710612 0x2784212810b12ae 0x52600e893d01ca)) (q (w 0x54407c84750905 0x6542c0857f029e 0x1cbc4ae89d50326 0x20c3ee41738e4e) (w 0x6061d580030526 0x1ea45608b190ecd 0xcc40a380550606 0x5cc0c088d5071e))) (q (q (w 0x219c47480d3031a 0x224403383090d32 0x124425e89e282e7 0x9340ad808d010e) (w 0x5dc2bb812702e6 0x1d044ab80910292 0xf1c03880e5084a 0x5c34c810b078a)) (q (w 0x743cb893d13c2 0x163407840878022 0x1244ab81d51336 0x4400b8425047e) (w 0x23600e893d13c2 0x6cc072c17b1149 0x261456040f18372 0x7b2085c8911456))))))))) (q (q (q (q (q (q (q (q (w 0x2bfc060815d12e2 0x278425b85410122 0x217c0718527002e 0x1e5c00b810b096e) (w 0x21b412680f10022 0x13c2ae81770176 0x7402a89e1010e 0x2c409a85bc8217)) (q (w 0x38c237806d00de 0x217c57f80c1109a 0x149c25b8091017a 0x1e5c2a0893d002e) (w 0x3c4453884b0022 0x5dc05d886d049a 0x21c027855d02ea 0x52093c01d13c2))) (q (q (w 0x1b4c3708ad50096 0x2eac56087730e62 0x42c09388911456 0x229c42580d300aa) (w 0x5dc12680f10612 0x2ec4368c27114a 0x1b1200ac087003a 0xbd41b382910172)) (q (w 0x1cc438f83a70756 0x22a4232823e8097 0x64205cc9930b02 0x2e43b986d30096) (w 0x19c093889101f6 0x34c49e80170c7a 0x3c418488bd1096 0x309c4528177049a)))) (q (q (q (w 0x443cb886d13c2 0x96c1928147010e 0xcac00e833316ee 0x33a025c0bb002a) (w 0x138c0ca889101c6 0x22a404187c8819f 0x264c58780b90006 0x12c067895d0ece)) (q (w 0x157400a8325028e 0x1e5c49e89e1002e 0x21b412680f10022 0x7404381770176) (w 0x2b7c61388a4802b 0xc2445e804b8e4e 0x2ec436824d01e2 0x54403801d02ee))) (q (q (w 0x108454240b9810e 0x4ec27180cf1122 0xc9451540d38326 0x34c085c73f028e) (w 0x64c0ca813b01c6 0x3c449e89e1002e 0x5dc05d886d049a 0x2e44ae801d010e)) (q (w 0x19c04681188173 0x93407880150172 0x1e5c0bb80bb10da 0x4600e80870022) (w 0xb4436a80350239 0x4f41bb86bb03fa 0x154075834f05ea 0x1f241cd8611028e))))) (q (q (q (q (w 0x1ac036806f0006 0x27c436f81d70182 0x2b7c393872b12ba 0x18f40338c27114a) (w 0x212c49e89e1002e 0x9341fa88bd114e 0x4ec071810a802b 0x5c0c98195019e)) (q (w 0x1c41848015049a 0x2a942a88555100e 0x74043801113c2 0x544ae804a802b) (w 0xc242aa8807117a 0x27840088aa500e2 0x564368087003a 0x1f240e081bb01c9))) (q (q (w 0x1c400a81a51602 0x153c5528aa1100e 0x21c00885550aa2 0x170a008c01d13c2) (w 0x1a6440e40158512 0x1a9448a4017900e 0xd600888bb003b 0x34004800f180d)) (q (w 0x3e1fb822c801b 0x2a92025cad10995 0x125c09740718c22 0x21e2b3846d12ca) (w 0x21c2b3848708d9 0x23634f8826810f 0x2e609b82e90265 0x22b40a1814d100d)))) (q (q (q (w 0x198c56340bb93fe 0x33e287869a8183 0x34e44581b50f8d 0x8a2072cb271125) (w 0x1b3c31340c18182 0x118402b809a81e3 0x230204dc5a713d2 0x3c2bf410b8bbe)) (q (w 0x1d9c1d483a70b02 0x1bac4ae86e50e4e 0x2a14068400f86be 0x47600386be8233) (w 0x13e2093c58d0199 0x342097c4af0a3e 0x4d62ad843d13d2 0x88a0a1c3ad01a1))) (q (q (w 0x50c25b8a8f1826 0x28ec2da8a3704f6 0xf2c27883e10b92 0xf2a09ac955026a) (w 0x21420a1c4d70e82 0x22920a4c1010212 0x1814526414d8f56 0x1ecc22c88cf10c6)) (q (w 0xae4060415d889a 0x2644698011178e 0x15fc2c0869d09fe 0x1f2c0ae8a170ece) (w 0x30622684dd0f46 0x302a045c08b0005 0x230a0aec003072e 0x2bbc53a84ff1296)))))) (q (q (q (q (q (w 0x5ce0c986ef0e96 0x1f2a0bdc4b70c7d 0x19c0b984710e16 0x2304465808b1052) (w 0xac016884502ba 0x1e2c1b641738e42 0x6063a285070836 0x1d6c1b6801105b9)) (q (w 0x6042338a750e92 0xe5445283d902a2 0x22fc46483471116 0x137c2bf4151909e) (w 0x285c3698767032a 0x153420984590e9e 0x5cc09d8151093e 0x20a400985e100ce))) (q (q (w 0x232c46185410116 0x5740bd88631182 0x1c84015802d108a 0x1b4c1ca8a808027) (w 0x116434c874f114a 0x19c2a684131386 0x5460bd88c30a82 0xe5445286991385)) (q (w 0x15040b9c3471116 0xe542aa86408303 0x54409d8b0d1116 0x20a40338181093e) (w 0x606463817b1186 0x283c2dc86fd0515 0x10d41fb8aa50822 0x2a1c3a58a7508ca)))) (q (q (q (w 0x4ec37686ef167e 0x137c2628151032a 0x178431e8067093e 0x20a401088bf1192) (w 0x13fc46388cb1186 0x5ec43180130302 0x22c0ae87211182 0x5cc015802d108a)) (q (w 0x19c39088630026 0x230c2a0808b1052 0xb4422815d02f6 0x14d407040138056) (w 0x153c2aa8aa5030e 0x1c2c2eb402b834a 0x22c0ae80130056 0x4e00380290042))) (q (q (w 0x86029815f10a1 0x113404b839716c5 0x29ec460802d8026 0x153402b855f11aa) (w 0x86009802114fe 0xd1c2eb80750005 0x20a4431861f00ce 0xa045c59d09ba)) (q (w 0x155404581518112 0x8424f84bd10a2 0x29d2010ca7f0026 0x1bbc20d874b086a) (w 0x22e0a086e9167e 0xac0aec03f1549 0x1d1404587f7189a 0x3d407c87e90d92))))) (q (q (q (q (w 0x5040cb80e301da 0x20a42a0884f117e 0x1c40c3402b9012 0x222c1a387f7189a) (w 0x218c01588a5072a 0x153424f81511182 0x19c005804500ae 0x137453f88290bc2)) (q (w 0x302015c0210b3a 0x270c2ab8a0716be 0x2304209802d11aa 0x214425e8a7b0a9a) (w 0x150400980670056 0x234a015c02114fe 0x1a6400889c30d3a 0xb6374895d0ece))) (q (q (w 0x4ca022c8a50a82 0x61c2a8852f02ba 0x25402281a5189a 0x116404882900ce) (w 0x1544297875f1549 0x69462681870e86 0x3144528045005a 0x14c428816d017e)) (q (w 0x19c01088090056 0x29fc41485410026 0x1f8c30687a48043 0xa0410b88a5142a) (w 0x1ec404b82e50592 0x49c53d8adb0caa 0x16345328851097a 0x4c26e80211196)))) (q (q (q (w 0x49c39f402194fe 0x299436b8851018e 0x8446180130b1a 0x1a643a0878c8057) (w 0x3144528ab90d56 0x4c029885102da 0xac01088c3096e 0x14645c188028057)) (q (w 0x1a6446983491382 0x194c45280110cae 0x19341cb810f0fd2 0x15c04b88510292) (w 0xac39f8a8514f6 0x29fc01088c3096e 0x1dd45d440138026 0x34c41240218c0a))) (q (q (w 0x1f2c0ed87888057 0x6d40ed87be805b 0x14c2016c02d0362 0x289c1e540458852) (w 0x295424d408b89b2 0x1e408181a2812b 0x19b40278640812f 0x1f4c1c540bf878e)) (q (w 0x34e0148a568183 0x1392076c3d30c51 0x10a4182410f93fa 0x10a402e85f282a3) (w 0x3240628a7a80bb 0x189434b831c82bb 0xe8c0a58187189a 0x52e1d182d91002))))))) (q (q (q (q (q (q (w 0x194a0afc293176d 0x68a0b6c19f0d6a 0x12a20b9c15900e6 0x117404d8c29144e) (w 0x2de204dc0d107ce 0x34404d83d312aa 0x18dc13c82548137 0x2b1420f8607079e)) (q (w 0x30bc4e6418188f6 0x21e0ef80868313 0x2e4a012c3970049 0x5f44e7419580ca) (w 0x65e0c2813882fb 0x66e1e8850909d1 0x27a012c0251105 0x171c121409f813a))) (q (q (w 0x11bc4ec41bb84da 0x27e04f87b8837f 0x10941f4808f08c5 0x7060f28bc0811f) (w 0x70e1c7839b10dd 0x71626d84d10ca5 0x1eac5c2855300a9 0x163460085fa8393)) (q (w 0x74e422802483a3 0x920ebc34d0049 0x1ac44741dd8dae 0x1ac47b41e18f8e) (w 0x154c3c941e58fb6 0x72607581c883cf 0x25ea0bec48502f9 0x920fec63717ba)))) (q (q (q (w 0x1ac5e141ff861e 0x47608e8024840b 0x1e920f3c56503cd 0x31340c387f70c4a) (w 0x52a10bc14d0427 0xe94460414b8356 0x1c40a58216843b 0x52e62687f7030e)) (q (w 0x52c31280711481 0x52e62681870fee 0x1efa109c2131149 0x1f8210bc7c30362) (w 0x71e10b81c7036a 0x22ca10bc633119d 0x92110c8b71676 0x12dc0124223942a))) (q (q (w 0x8b633580248453 0x92120c6510049 0x163401242438ca6 0x92e31e85928493) (w 0x9212dc63d0981 0x19a4012425d8cc6 0x99e257802484c7 0x92136c4b30049)) (q (w 0x12f4012426f896a 0x9ce25d802484e3 0x9213cc6650049 0x2a14012427b8592) (w 0xa0e31e85908503 0x92145cabd0049 0x2f8c012428d96d2 0xa665f58024851f))))) (q (q (q (q (w 0x92156cbd30049 0x2aec01242af92ee 0xade2698024856b 0x9215ccbe70049) (w 0x18f42f242bd9296 0xb261aa80248587 0x920bcc1790049 0x1c3401240918122)) (q (w 0xb4636d8024859b 0x9216ac5d10049 0x198401242d98bfa 0xb7e411802485bb) (w 0x92171c7c50049 0x2fb401242e5929a 0xbae32f802485d3 0x92179c9b30049))) (q (q (w 0x295401242f98b52 0xbfe39f802485f7 0x92181cae30049 0xd2c01243058e52) (w 0xc3656d80248617 0x92187c63d16f9 0x18f45ea431f9796 0xc9631e86728647)) (q (w 0x92101c2030049 0x34401240cd819a 0xca661d802481a3 0x92195c5750049) (w 0x18f4388432f943a 0xcce43b80248663 0x19d20f8c63d03e1 0x14dc01243358c7a)))) (q (q (q (w 0x5860b080248697 0x1f6208cc1190049 0x18f440f434d8c7a 0x2f605e802486a7) (w 0x921aac6790049 0x4d4012409b8136 0x49e0938024826b 0x92045c08b0049)) (q (w 0x5b401240138026 0xdb655c802482db 0x92097c12f0049 0x5ec0124095812a) (w 0x7160e2802482f7 0x920e8c1d10049 0xc5401a40258342 0x142448a41a1970e))) (q (q (w 0x1eac1a6436f9212 0xdde281888a86eb 0xdda1bdc7ab1111 0x72c2d643778332) (w 0x69c2d6437f8366 0x4120d3c805037a 0xe260d180a700be 0x21aa1c7c62506ed)) (q (w 0x129c1c7407f80fe 0xe3c0d387e4871f 0xe762aa8b86834f 0x222c0e588950732) (w 0x69c1c787e50726 0x6cc2b488948397 0x1f940d381cb104a 0x173c01541a7871e)))))) (q (q (q (q (q (w 0x14fa0d3c4a7034e 0x20142e7888b0356 0x65e29781968397 0x694098810506ed) (w 0xe240cc888a871f 0xe3c06e817f08d2 0x2b4031805f032e 0x65e0e581a5014e)) (q (w 0x212444580970331 0x60c0bf80d9076e 0x1c640e5805f034a 0x2592051c0a3034a) (w 0x1114051852f16aa 0x1c62051c1cb034a 0xe640a34183834a 0x11a444583898332))) (q (q (w 0x29456e818301ba 0x69c0d281970146 0x1e442440a38396 0x3641bb807980e6) (w 0x60e0e58add0146 0x14c06280291091 0x6940c18718832f 0xddc2b3852e8307)) (q (w 0x4c409c81cb020a 0xdd408c4139834a 0x1dc02b80530236 0xa409c800b00e6) (w 0x14e05181a50262 0x66203ac07510d5 0x11a4445807795ba 0x3740c1805f015e)))) (q (q (q (w 0x72c02980d900f2 0x21aa06ec1a50146 0x36406e884900f6 0x14e0e580a300a6) (w 0x69419384690e2d 0xac203dc12b0252 0x28e05280a7091e 0x30244aa82e70181)) (q (w 0x306095839902ae 0x1da06ec0cb0485 0x72c0d381a50182 0x11fa060c88b00a6) (w 0x72a08cc23b05ce 0x255405341298ace 0x304094819900f2 0xe22060c88b034a))) (q (q (w 0x222c0d380c10a5e 0x14bc25381988183 0x72c44580c100c6 0xc84030807a8183) (w 0x1ee02981cb0182 0x3640bf80971091 0x1ec0d281050266 0x222c03b81cb00be)) (q (w 0x14c0e580610642 0x25e2b181ca80ef 0x674604826b0715 0x1cc0ac80a50732) (w 0xe8c04b8199020a 0x1ec0e581a7034a 0x1ce029812500ee 0xdf405281970315))))) (q (q (q (q (w 0x694193832d08d2 0x2ba04bc1250396 0x25946048a470232 0x21240cc80c50096) (w 0x4940e581a5020a 0x1dc04b888b00e6 0x1d6014807500a6 0xe7c604826b0145)) (q (w 0x25940cc810304c2 0x1cc03a80a5014e 0x69409280971116 0x1ce03b80530396) (w 0x19dc07888ff0675 0x68c444815b06c2 0x22740cc839902e6 0x266c247896508fe))) (q (q (w 0x29c144823b08ca 0xc240d388a3014a 0x37c05c807700a6 0x1ec0d280730266) (w 0x8ec05740758396 0x6640258965066e 0x14c1d1807500f2 0x36406f80b900ee)) (q (w 0x1ec0d280730266 0xe340a3404b8396 0x12e0d3804b1116 0x140c445807f0331) (w 0x72a029c1cb15ba 0x1104055407395ba 0x9e423f83cb04d6 0x67c121816d05da)))) (q (q (q (w 0x17c02788790d26 0x68c083810501fe 0xdcc445819904c2 0x69c45181a506fa) (w 0xf401c803f0396 0xf603980530096 0x68c0918a990209 0xe40e581a504c2)) (q (w 0xddc01e80530096 0x129c015403d80e6 0x224a015c503007a 0x69c45186970aaa) (w 0xdfc44a403d8396 0xae01587e5007a 0x296a01ec1df15ad 0xfe015888b0692))) (q (q (w 0xdea025c2c301a1 0xe72029c8a30d32 0x184c3fc405f828a 0x125431d4073940e) (w 0x1de03981f080eb 0x7f203cc86d1899 0x175a03dc6130546 0x25e03d807f90da)) (q (w 0xa051cb290add 0x28c57080ab8c96 0x98c0398097054a 0x25e03b86130d72) (w 0x85440c81bd03d1 0x15a44f58085060e 0x1ae4131807b012e 0x1dc0d280730c26)))))))) (q (q (q (q (q (w 0xe0c436814a810b 0x2da042c085070e 0x1e204bc1a51436 0x1d203cc0850102) (w 0x1fc3098bc50ba6 0x25c042808100f2 0x2f6c5e84075810a 0x1fe2498b0680f3)) (q (w 0x209a03dc38300f5 0x22b445788ab1622 0x2061778047100e 0x16e4042c3150af5) (w 0xd44878c0b110e 0xcf403d807500e6 0x124c3bf40978926 0x184c3d588bb010a))) (q (q (w 0x1ec0a6809700ea 0xde40084075812e 0x1dc309807505ca 0x26fc111890e80eb) (w 0x1b6413586b306f2 0x1d432b80730c26 0x1b641bc801100ee 0x2aa03ac0750cae)) (q (w 0xb944f68ab114ee 0xd6435c84db00ee 0x18c203bc61300ea 0x136c03b856f0882) (w 0x1fc03a83590d72 0x2482039c61300e6 0x1c5203ac8d30dce 0x1db203bc0050eca)))) (q (q (q (w 0x195c171407b8aa6 0x226459d89810b12 0x1fe15e832b079a 0xdc435c80c702d9) (w 0x10432b85f90486 0x223c1a485bb1302 0x50c4bc88990cde 0x106444e807f0116)) (q (w 0x155c2ad822910be 0x25b43b3895b140e 0x2284015857f0ed6 0x33406382fe80ff) (w 0xd2204bc2cd03ba 0x228444a8803071a 0x13fc4bc87631536 0x25c17186570056))) (q (q (w 0x28e1148ad30b1e 0x22743e386850151 0x1602055c46f08e2 0x2ae01580ab15f2) (w 0x2ac44a8553101d 0x100c447805700a2 0xaf40488849079a 0x104c17d80a305be)) (q (w 0xa2c1408ad30796 0x77413d82d10452 0x1d64028c58f012e 0x1d8c16f832b1092) (w 0x77413d822915a6 0x11a40f54057812e 0x9c0f080a70152 0x38c03384fd153e))))) (q (q (q (q (w 0x209401581910326 0x15fc3b3816b12ba 0x112416f834b09fe 0x5bc2bb82d90882) (w 0xa3402b813b02ca 0x25c16882290056 0x217a051c2b50af2 0x2a62ad87730622)) (q (w 0x162c44a80a30afe 0xb6441282df09fe 0x8a4015816f02d6 0x1fc02840a3812e) (w 0x2a3c01884ff0b66 0x225417f82f905be 0xad402b828d0aa6 0x1dc02840578452))) (q (q (w 0x15c42483970eb2 0x77413d822915a6 0x28a028c2b5012e 0x14a028c0510276) (w 0x2efc29f4057940e 0x1b4c0a3855f100a 0x162c44a862b0ee6 0x1f9401584ff111e)) (q (w 0xf1442f80e30a52 0x514444822900ae 0x544454057913a 0x56c1c9880508aa) (w 0x562c5889509fe 0x38c42f855b028d 0x4ec00a88250322 0x15fc3b986d30452)))) (q (q (q (w 0x13fc015858b112a 0xfc45140159112 0x20143e3855f17c2 0xfe0158af106ae) (w 0x1154445828907f5 0x25e401f88250726 0x2b4c07184130ec6 0x5417c82ff0502)) (q (w 0x1cc44aa82291112 0x22542bf87730da6 0x223c27f802b0b16 0x18b200ac14500ae) (w 0xbfc0fd80e3021a 0x1b4c028854b084e 0x162c44a857f0ee6 0x19c00a84ff0056))) (q (q (w 0x59c412403f82f6 0x4ec02d819303f6 0x19c0bd803f0502 0x1b4c4aa8051045e) (w 0x162c44a857f0ee6 0x5600a84ff0056 0x5a423285bd1049 0x57409d88490c32)) (w 0x2a942c7889514f6 0x8a401580910f7a 0xdb407182df00a2 0x3f802a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,174),(4,98967590600839),(6,981886985429156008),(7,47688082829924539403196348378600677402),(8,2039994),(9,8670956108524597166144),(10,8080651303613637738550),(11,138550948626460),(13,8043618171432042995739),(14,136354072559675),(15,1058472916629209118),(16,9335137998015014060238),(18,1139540460714762354),(21,12214255649),(22,72846082531392026856136735),(25,1085481322133446801),(26,14631256184),(27,1085496717980852429),(29,65289410570967669760229511),(30,123709554925713),(31,8080642292016336486454),(32,34156139369260888915304480),(33,1040445326933483655),(34,1058459725174530187),(35,14362787926),(36,8855446075510126411918),(37,981902930294194377),(39,14698479773),(40,8338914727844826202166),(41,16912924726),(42,138550948593688),(45,114363102093451),(46,1062978718636040331),(47,123707273224246),(50,1058470171944542347),(56,123709756219537),(57,139104395567159),(58,614085966415537235827725041696),(60,1085497268072366281),(61,1139531115134173217),(62,968388282986668167),(64,4543799557759496850596632258363447),(66,36574286156377732552253472),(67,123709487816849),(69,1058472920589369458),(70,102265185525790),(71,8670956121173276352647),(72,8080646800015688802418),(74,67707926540712351242518642),(75,8338914727845095194738),(76,8855365002463449587776),(77,1085494518420791410),(78,1139543212648112304),(79,1139543212648005808),(80,1040449725315375251),(84,874062140374211393029618786330),(89,963872578529910807),(92,7969808679346279465096),(93,8043618172539943247899),(94,8670956121169920614514),(95,581898015011997952938223976583),(103,1020135437826175645975857856537),(104,119861197521010),(105,114363102060679),(106,1058460275534078091),(109,9150666051479267909830),(110,1098993768202395762),(112,534854175943384603354314457224),(114,8043618185727237677083),(115,36574286156395326617550880),(116,1121523865665241272),(118,614091105900292572029103235270),(119,16443343048),(121,65289410557456870878118033),(126,1067469673812541582),(133,7600923336368410181665),(135,1860035030454779974),(136,2398346975798534291481),(137,12618090910408166268950),(138,309521584070535900715876286496),(142,8486470661086043594866),(144,7870367244415686452791706793541649),(147,1058472916428152946),(150,1139531116141166734),(151,968391028141899890),(154,76473450461719648668385394),(161,1058466323519627468),(163,138550948839478),(164,7932964726946336424000),(165,105563720744993),(168,1062978718568669323),(169,8855419042361449373723),(170,188022327369750),(175,34155991687204313848086545),(176,1121520566325100658),(187,138553499009120),(188,7969961827575354515570),(190,1085491219147391136),(192,8892389103253648261258),(195,864778000343957537),(196,8486475169637500330190),(202,8670987648569691291822),(205,103367622153040725921095702),(208,981886985562497081),(221,75264524642109967228846253),(223,1445717609303105568),(224,1013424279059439769),(225,1499200),(226,14295646322),(227,711652313672458273),(228,1013393482733314071),(231,544988885588344857),(232,596758131850837821648973447282),(233,1058472919313989746),(234,1135039063265132746),(235,9335174026812032729202),(236,9335137988668561154249),(237,132506251927705),(238,1017933926738837618),(242,9150512881256066441231),(243,9335106470618532020431),(246,279803768244540444497489870862),(247,118210990121095),(248,1785971),(249,194621209395299),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,8707921675711564857458),(256,7969961829224621981831),(257,74962293205176722878677106),(258,100949475365900790123454481),(261,511841506800300719987525046715560516452374),(265,7084387480707046834209),(267,886437612163876186140134916160),(269,8892398125847945208020),(270,7600923335263932129311),(272,886437612163849164542370693178),(273,1062978720179241074),(274,1035927981128999046),(275,4612122915974116999197),(276,120410953375858),(277,36574286124865179208646681),(278,139104664068210),(279,119310971953294),(280,277330306866150144393750085666),(281,9150449851754554531870),(286,19647221536757595215470614),(287,1058466322915647630),(288,134155586650226),(289,134154512908402),(291,1044962122311327951),(292,129208120270962),(293,15705333875),(294,138550948642846),(295,9150512907648506642489),(297,1058448728246075526),(298,837765199746654346),(299,123159933567072),(300,626468692313877894762253312090),(301,981901281160478835),(302,139104933027954),(303,589388002770738417019819339684221330645021),(305,139104664330354),(306,1139531116678103190),(307,118211795902578),(310,120410819158130),(311,117112149532786),(312,120410684416114),(313,118211661160562),(320,986406529451376754),(321,15436898419),(326,9298276030116244635762),(327,76171477279255118197964914),(332,1139534964968824946),(340,15704998003),(341,299615645461932311582196629529),(342,8892389116448459006066),(343,1058473471284658290),(346,15168348274),(347,124259109585010),(348,1062978720179503218),(350,986407080079966322),(351,9150422813659485626426),(352,1117024664621293736),(354,10551929459065653248025),(355,8597218685024632193230),(356,9003029041347177382002),(357,837769598330101906),(362,76171182131349938308202610),(363,36574175493945280184918033),(366,71032952232058840738758770),(367,986407080079450226),(369,1099002568590942322),(372,1139534962686836850),(373,8338874179505261527154),(376,1058460275534569670),(377,986406527370879090),(380,1049459124130234482),(381,986406529921523826),(383,986406526230118514),(384,75264192600716640590979254),(385,8338910223695174844530),(386,9335174026812368273522),(389,1058472919582457970),(390,1099007517198532722),(391,16912957555),(395,1135009371148263485),(396,9150449853955188408377),(397,11806461178465904492561),(398,9298023790048297885727),(399,69521536649080876564021362),(401,123157785501792),(402,626472622171607639805522198643),(404,9187564043225642999922),(407,1139547610493419634),(408,15101018227),(409,1058473471284396146),(410,1917043),(412,1116998273120780440),(419,26297162157928485549760526),(420,1116998272919207993),(422,102266796138550),(423,10551785325185745502233),(424,72846451650959024357851345),(425,12483534963),(426,1017931725836279922),(433,7084252354570109820987),(438,986407080079573106),(439,9150593986729276547159),(448,1040450275608486038),(470,70730683825120790760251596),(473,9298167906338033598497),(489,132505379938511),(490,1040455773166362759),(491,1085485721589465289),(492,123615100291544634567647238),(495,1085481323139809415),(504,7084401006900166336668),(505,15101132957),(524,9335137998014275797193),(525,12175328519691929477130),(526,8523382168583667310797),(529,1008893187613794337),(536,8634058125027579117706),(541,113813212414094),(549,15704998013),(551,8560329705972183711912),(552,1058459725644292241),(565,1008911880251703329),(566,1013428127618662560),(572,123709286916303),(574,86441553801713007995387935),(575,819754099772031030),(580,1139543212648259760),(581,846816881224440323224990384150),(582,1013428127685329041),(583,132505379938449),(590,117570471175457090184601610),(592,123159933690012),(593,1271282688770091462077457424766480533688680471),(596,14564286664),(597,12470512453668838203410),(600,118211795427475),(604,123616834470152191827386402),(615,977399330801049742),(618,65289853522512868277403784),(625,10551929453568162258958),(630,12617969311018801094687),(632,1139543212648243404),(649,123314123386405014953541657),(654,8043600154838469697559),(656,14362001441),(657,114363102503110),(662,12482723894),(664,932356186829086859),(674,1589806406348177440),(697,124807925784691),(709,123709756743895),(711,15705358563),(716,710614156725252678529719926816),(717,10551893412126692392977),(721,1950076232918024206),(723,972895730972352647),(728,806238351946498182),(731,126458267345102),(734,3579028655864109285398),(736,130305752514731),(738,931043344219167655751412285492),(747,1008911880251637793),(750,9150670557827942711496),(767,113809252556943),(768,129207784546474),(775,1819518576525467666),(778,34155733468823776454246414),(786,139103321661585),(789,12987016787981637378080),(801,8892375602350840471697),(802,7626953570371634206016490371997718),(806,98416425255046),(814,986402131404865678),(822,1058466322848104590),(833,9298194954326089850951),(846,1585333595798167584),(851,15053101673180065120314),(855,1085495067505189009),(861,14351864145614343323654),(862,8486466158039661658246),(864,14647012050793696149510),(865,14315123789751604543522),(866,2312442300355490579888528234397714),(867,14942159955973048975366),(868,15089733908562725388294),(870,3449143),(872,1917146),(873,3547423),(878,3318037),(880,3547417),(881,76473708761179823500034248),(888,309519768837001462063827255318),(890,9150666030035837517881),(891,846853145309220564801958363154),(892,15237960912789815353375),(893,14610379815411035881530),(896,1950157048700657686),(897,96718677800160054364004384),(898,1040445877025063113),(900,12322861933837510909966),(901,9731956871),(903,1139543212648243401),(906,8523413684433464967302),(909,11437373169657520209951),(911,3547447),(913,931005871798895159290219675704),(914,80273610948675),(920,3547457),(921,128655746875456),(922,118071179614531193319503968690908673177191760875039581545097805846),(926,15052993570294320398402),(928,1058466323519627465),(931,1040455773166624934),(933,3481935),(934,3514703),(940,1058466323049701515),(941,3449175),(955,11437499272096421175334),(958,1044962121573064870),(963,1000285777286429109445917474850),(967,139103926231226),(968,1121528813870399654),(971,138554572750960),(975,15704997918),(976,4178636939804741314811721683304474),(978,138551350526011),(980,26296202859679909463449614),(981,187),(987,11806208973589243494429),(988,1139543212648169648),(990,1040450275608510671),(992,215419400557778545337688121373),(1000,128655343976476),(1019,864778000343892001),(1022,1116998270905163831),(1025,4464634536726706454560),(1030,869296444452053127),(1031,138554170064950),(1047,9150404801458388541468),(1052,8634085138376321482785),(1054,15704997955),(1057,123615100178952994481725446),(1060,819735405792378934),(1062,837749804301860922),(1064,864771402066083904),(1066,4464634536726639345696),(1069,981864992377716826),(1070,1008886590141939808),(1071,118211594518678),(1073,8486466157489234174016),(1076,1135006073687965820),(1078,159),(1082,26296202859679909463449626),(1084,119861130453138),(1085,1139539913509036205),(1087,9150566928848098377817),(1088,1085495068646342832),(1090,36574175471427282584936465),(1091,1139543212648366256),(1096,14362820694),(1149,8043744286519219970071),(1151,129206173704365),(1159,15705260218),(1181,136355146842232),(1182,16913350842),(1192,12322934001327489499206),(1194,1777873),(1195,113813011112078),(1197,3383655),(1198,3383583),(1199,2629919),(1203,932357836364963985),(1205,1292568830941724704),(1206,3449209),(1209,8855364983771751915550),(1212,119311441690777),(1219,3088695),(1220,10551893412126692425745),(1221,1085496717980590253),(1222,36574286196931022469922886),(1223,3481959),(1225,1585329197751590944),(1226,8892141388778314014750),(1227,977397681265098894),(1229,116562259992721),(1233,1139543211574436047),(1236,14631256171),(1240,119859250970654),(1250,1139543212648366288),(1252,1139543212648317130),(1256,1121530463808848073),(1258,3514721),(1259,2892097),(1260,176478126473248),(1262,98967590625448),(1263,1008926723591340128),(1264,16913219770),(1265,1134987379708313724),(1266,123709756678351),(1267,972895730703859847),(1268,1040449725382910154),(1270,16980385992),(1272,3383607),(1275,16926990787607296603275286),(1277,26599578080260235488083990),(1278,3383639),(1283,16980336840),(1284,9150593984536427307062),(1286,9150593972441799458873),(1291,3383631),(1304,1139544862318485692),(1308,9150670557827942449320),(1311,1008893188151312417),(1316,65289669010057027776749704),(1318,1085497268072161425),(1320,1693488165703065656),(1321,13872496542762679066649),(1325,11806479192865622130720),(1326,11437373169657520111647),(1327,11806208974138932191257),(1329,1058466322848465038),(1335,19647258430258388293386262),(1341,1058466323049865370),(1342,72846304000435343800713398),(1345,1013428127551529110),(1348,1040449725315760270),(1349,112736502093620529255030818),(1350,20605407258874308076646580062158987298),(1352,1058470171944280203),(1353,118211594559638),(1354,1040455772629491847),(1355,118211594494102),(1362,15101288648),(1365,1085494517279621265),(1366,151046518514938761147261861910),(1367,126458468450406),(1368,132506252378321),(1369,123709555318944),(1375,1058466322915647686),(1381,1080982122230399088),(1383,157786428866592),(1385,120410617782426),(1390,123705595469969),(1394,1121528813870252208),(1395,29319698144468883111936022),(1398,1292586425275514912),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1401,1040449725517127830),(1402,1396207697397170198),(1405,29319698112943136233275424),(1406,16926990841650492131721238),(1412,29319698112917294823981078),(1414,26599578080272879938953242),(1415,1585329197751205905),(1418,15101239470),(1419,9150404794861318774800),(1421,1022632166377712273343293677590),(1425,1121528813870317752),(1426,134702188298408),(1429,24181431311140196295327758),(1430,2892087),(1431,29319698004843549425926166),(1433,15906537672),(1434,10551929453568162258970),(1437,13208413754460270772294),(1438,55617266144289887205113992),(1442,2914887322415409610766),(1445,106394327382951211756339232),(1448,113643491624268673533354039),(1454,534855084408654759800486330503),(1456,105565599457344),(1465,128655344189494),(1466,8634058125577939419334),(1474,119859250921496),(1475,119859251167286),(1479,9150422813660022513722),(1480,8265069192108837552161),(1483,284753715345052498618726211606),(1485,1292568831210225696),(1486,128658297012326),(1487,119860593377358),(1498,119859250855952),(1499,34155991687204313848217632),(1502,9297870667660967288857),(1506,16980181149),(1508,188030850195478),(1516,1040450275608436886),(1517,132506990485703),(1519,136351925076083),(1522,9150593984536695742522),(1527,128657894359136),(1528,8296332496021207130562548075782162),(1530,13208765039629923311714),(1531,29319698144455136666443802),(1533,183),(1536,1085496717980950733),(1539,981886983147176070),(1541,119859653853248),(1542,711654509541597217),(1546,58034269170230913495998497),(1547,1139537714016346311),(1548,8043645209531005018145),(1550,131956026589296),(1553,8302021239699354034383),(1554,127008761258150),(1555,193),(1561,118761685377159),(1564,16912449600),(1572,8855419053355559501905),(1574,1008911880251736097),(1577,1085494517279613073),(1578,65289927079803932852248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c4e28b4b1129 0x25743b386991146 0x2224412880515e2 0x21243ac8169017a) (w 0x38c16f802b018a 0x624163888f06da 0x5401f80510492 0x1b2428940578452)) (q (w 0x15fc233806f00da 0x1d2c3b3845308b2 0x51a03bc6ef12ba 0x222457888050abe) (w 0x225c03b886b072e 0xf34015888d108e 0xfc15e888f01c6 0x4043f280b10826))) (q (q (w 0x1440fd810d104a 0xdb402b82810856 0x14a01fc01505be 0xfe01f88950aa6) (w 0x163c1f08a07101d 0xfc00a82bd00a2 0xfe0088a08802b 0xac44688470946)) (q (w 0x15e44448015008e 0x2824087405188de 0x12ac4c981d70ece 0x106c21983c105aa) (w 0x104c02687450eae 0x211c4a8845717e2 0x11c2a0802b111a 0x18742bc85e1002a)))) (q (q (q (w 0x18aa026c24908de 0x13450b8767007e 0x5401580511132 0x8dc23f403f8af2) (w 0xca43c881bb1646 0x11c015869c809b 0x1e41e54051802a 0x92460086050aae)) (q (w 0x16e41e382dc80a7 0x195c029867b051a 0x25b4272849f061a 0x1443b3876b13fa) (w 0x74402688a11412 0x113400a80470492 0x1c3c4e8404d8af2 0x21aa028ca0704ba))) (q (q (w 0x11c43dc87c7053e 0x14450484a308ca 0x22740268899028e 0x22344238579007e) (w 0x11c07a88890056 0x1a64451403f802a 0xfc44a88890aa6 0xae42a3830c807f)) (q (w 0x10407385f90cae 0x22842a9889508de 0xac44e8147060a 0x226415785b909c2) (w 0xf3400a804707a2 0x262c38a402b807e 0xc341758b25000e 0x17241e5826d056e))))) (q (q (q (q (w 0xabc11c802b1802 0xf4444c824903a6 0x54023803f079a 0xfe18a83a68057) (w 0x10618b836311a9 0xfc026c9d70d39 0x15e60a885c80a3 0xa4018854708c5)) (q (w 0xc65fd80c90236 0x10602083171149 0xc6064803110f1 0x3244cd85ff08c1) (w 0x1de018826709e6 0x216c1cb86a51099 0x42400180c90112 0x1eac42640798062))) (q (q (w 0x118c214885b0d4a 0x13cc064810900f2 0x221455740798062 0x1d45c28bb51596) (w 0x1d62f682870512 0x2ed401a82d71595 0xa1c2fc8289170a 0xb84012407f8be2)) (q (w 0x9dc12289dd05d2 0x1d443d807f0b82 0xcbc1c883490672 0x99c2d383d308ca) (w 0x1dc51f825713c2 0x118c01781d30046 0xa421d83cb080e 0x13bc2d3826709e6)))) (q (q (q (w 0x45c00183970062 0x8e0648bfb00f2 0x8a012c0450005 0x7ec2fb402383e2) (w 0x1094014802503ee 0x13cc064802314c6 0xe5c45340238062 0xc419a8228804b)) (q (w 0x8e01186d10046 0xbe014864d0001 0x10c403acc2308c1 0x8c01884f3005e) (w 0x24c1cb884c805f 0x216c23681e30d4a 0xc42798abf05e2 0xbc0148bfb022e))) (q (q (w 0x17da03bc0c90046 0x7dc0fd807708b6 0x1de01780c90052 0x118423c81f104cd) (w 0x13cc03b8a630046 0x1b42017c02f0062 0xc022808900ea 0xc42798023005e)) (q (w 0x96c068402390da 0x6ac07d823c805f 0x236407d8bc88063 0x1ef40118380808b) (w 0x1de1cb883c80eb 0x20aa03cc0030bc2 0xcfc38d407f873e 0x24e1898a5f058a)))))) (q (q (q (q (q (w 0x6e459a833f074d 0x1c6c40581db11ba 0x22fc04987eb0062 0x28e35288da8127) (w 0x1d44bc847b083a 0x1b4c57880248157 0x2be07d81550ec2 0x229c352855511b5)) (q (w 0x5045a240b7872e 0x1ac0d48397114e 0x1a5c55288da8183 0xa7c62987b911d2) (w 0x202c06087cd092e 0x2de03c88e1016e 0x12b432b86590619 0x16e410d88e9010a))) (q (q (w 0x18e431b87b911ce 0x21603c88e115ca 0x13e4063c0e30b79 0x1194247851f095a) (w 0xd7c08887eb010a 0xa7c0d68391117e 0x202c1cb88a70282 0x23741cb88a70146)) (q (w 0x202c06087cd016e 0x202c0d680af11b2 0x22fa042c0b711ba 0x1a6445340af8722) (w 0xd6404f40b7872e 0xc541d5803f0512 0x27604e8bc48183 0x27413b83530445)))) (q (q (q (w 0xe5c05b88e90c0a 0x216042807911c2 0xc2418a8b2311cd 0x1cc4369871f0126) (w 0x236407d81550ec2 0x22a049c8bf00ea 0xd4c01bc249006e 0x1e4470833d0126)) (q (w 0x1e6012808511ae 0x1fac58680ab11b1 0x24c1af811109fe 0x6ac1cb88a70282) (w 0xee445f80791016 0x1e61c8808511ae 0xab460080ef05c5 0x1e443840858492))) (q (q (w 0x24e1cf887080f3 0x13a03cc0791056 0x236a055c42507ae 0xe5c33688a708fa) (w 0xd1c0c880670276 0x32607d83bd0772 0x8fc35e80bf07a5 0x229c35288db084a)) (q (w 0xa740be40cd872e 0x6d40db88bf11ba 0x69406680830f9a 0x2f243b086d30192) (w 0x1e41cf882b01f6 0x1abc3e640c991b2 0x168403584650b72 0x1d2c4c7845908a6))))) (q (q (q (q (w 0xee407d8bc90eba 0x237c46c83bf0776 0x1a6447440cd80f2 0x221c05b88e881b3) (w 0x235c066807e816f 0xf4c04a407f8192 0x155c4e2829f1562 0x1a9447488db016e)) (q (w 0x1fc1cb88a70d32 0x2a4a064c5b9016f 0x108c09d80c7818e 0xcc2428a7b11ba) (w 0x2bea066c4651056 0xc7c27f88dd0372 0xbec06688d70312 0x20ac1dd83b90452))) (q (q (w 0x28c2328391117e 0x1a9445340cd914e 0x5c4062885e81cf 0x2ac53d805b0302) (w 0x44473405b8452 0x13fc3d386810157 0x2dc2d082c712b6 0x39c46d822900b6)) (q (w 0xe7c1cb80c9019a 0x237c1df83b900fe 0x96012869f00f2 0x21c202dc69f114d) (w 0xe5c4384025804a 0x2bc18a80aa80f3 0x1dc4388079004a 0x154c46e402590e2)))) (q (q (q (w 0xee4272850900ff 0x242057c8d9077a 0x36205bca070e82 0x28c4538091140e) (w 0x2464388397114e 0x2aa051c0791079 0x32c1218657131a 0x238c46f83bf0772)) (q (w 0x24403c84ff004a 0x236c1398a7b04e6 0x28c03c88a70d4a 0x54404787248157) (w 0x236c0a180ab088e 0x28c03c88a70d4a 0x42047c8710122 0x263c59d88e7072e))) (q (q (w 0x24c41580450eba 0x21c41df83b9011e 0x11601288e311be 0x11402dc07900b5) (w 0x1e64a8807e808b 0x23a459d87830e9a 0x1a9434c88e711b6 0xeec1dc88a70022)) (q (w 0x9447188df077e 0x21c41cb804511ae 0xeec1dc8078808b 0x49c1388a7a80f3) (w 0x235c54a872500ff 0x2bc3ae874b00f2 0x236c47480971522 0x44352869911ce))))))) (q (q (q (q (q (q (w 0xbbc1248397114e 0x1dc438802511c6 0x96438804500b6 0x1161248397012d) (w 0x21c4012839b1119 0x16e23280c6804b 0x1de03a895513d1 0xf9c03a851b132d)) (q (w 0x23e12482b480f3 0x2460e9821f0005 0x74c142807901a1 0x1e604882490e2a) (w 0xd44160826f02c1 0x7d4216846108f2 0x23c25f40938472 0x1804049800b05d6))) (q (q (w 0xe5c13f82850616 0x92438a82af03a6 0x1e65fd80790122 0x2c94074860d051d) (w 0x3094111821905fa 0x24612486010796 0xbac3588301051d 0x2c18184bf0122)) (q (w 0x10041f0842d0592 0xc2c11183cb07ba 0x1e412486010116 0xb22048c249056a) (w 0x24e15a86b101a2 0x9bc0fb82511629 0xf741e58263061a 0x244124809307d6)))) (q (q (q (w 0xf2a049c0790c16 0x28e0ff83dd083e 0x1e404985610572 0xae405180788127) (w 0x2ccc051c249056a 0x2c12a40ab811e 0x2c942278303072a 0x2204164823504ea)) (q (w 0x309420083e105aa 0x24c03c8249078a 0x24405182690bd6 0x18da03cc0ab011e) (w 0x2e6c0c8408f891e 0x24e4b581928123 0x1a0433f865b0461 0x2ae21282808147))) (q (q (w 0x1fa43e581af1051 0x151458740af838e 0x21c3ee40c5839a 0x2ef40d981af1246) (w 0x294412040c79082 0x83400082490666 0x25b417a82f70566 0x281c49e40c98d9a)) (q (w 0x32c1f681f902de 0x8a417f8a9709fa 0x2f62065c6d10002 0xae2066c3cb0116) (w 0xa64066860b087a 0xa06cc0cb0492 0x13e2073c24907aa 0x22c06680e984ce))))) (q (q (q (q (w 0xbfc2d881dc8117 0xd5412940cd85e6 0x180406680d913c2 0x22e12480e70116) (w 0x2472066c5090b05 0x35206cc5530d3a 0xf9c06d40e79336 0xfc4af84e281b7)) (q (w 0x3c64b3800281df 0x1b1a07fc0250d81 0x9439e4103804a 0x41e01286ba820b) (w 0x210a086c02507b1 0x9424e410f804a 0x46601284a2822f 0x3a08dc02504bd))) (q (q (w 0x1c04121400f804a 0xd3a012c6570ee6 0x2242091c1b9159e 0xe5c0194125867a) (w 0x6e0ba801a8067 0x21e205dc18d0175 0xb43fb402f805e 0x109c096402d8bae)) (q (w 0x19415441298112 0x109c54483970506 0x18bc143412b8112 0x81c10482250c36) (w 0x15dc2f981c50596 0x25c55284410b1e 0x1640b181290256 0x117c4ab800b000a)))) (q (q (q (w 0x2242138a89072e 0x224213865d17f6 0x5bc094893c8257 0x23fc503861a8253) (w 0x15cc22182870c5e 0x4a403285f30616 0x1af422f853112ae 0x1402c84270112)) (q (w 0x109c044865d0256 0x6e461c40058006 0x149402783b280b3 0x1ffc114836d152e) (w 0x203459e4065818e 0x29415382a110d2 0x1f7446a803900c6 0x248c1d981b70372))) (q (q (w 0x2aca044c841034a 0xf2c04481298a4a 0x4bc0d289e303de 0x8ba044c0c70ffe) (w 0x13e41e580d10882 0x4bc0448273152e 0x22603280c70ffe 0x1f74068843d01e1)) (q (w 0xf2c2928923036e 0x21041398a9709f2 0x3c606387ff025e 0x248c0db870b0fb9) (w 0x3c44f18c330a4a 0x31c3ff80650112 0x4a43ff40659082 0x248a044c1a5018e)))))) (q (q (q (q (q (w 0x166044884100b2 0x30c1e583e313c5 0x12c44f1408981be 0x3cc09983cb004e) (w 0xecc27d84f90112 0x9e02c8979034a 0x164013848d0381 0x6e401e8922804f)) (q (w 0x210401388d5063a 0x16406387ff12f2 0x315412d84f6804f 0xfcc2b1840907fa) (w 0x235449181c10aaa 0x6a40da81b7103a 0x1ffc4bc80270fba 0x6940328059018e))) (q (q (w 0x1740c040279082 0x191201ec47b0c0e 0x27542bf4059862a 0x3ac0d98b2e80bb) (w 0x1760d9805c80cb 0x133406b86dd0c1d 0xb4c0d9811f016a 0x1b843b9857e8113)) (q (w 0x1743d68a530112 0x14640d980eb00ca 0x1961ee8a7c80bb 0x22645281b9104d) (w 0x2d642081b911a9 0x1f9a061c50915d9 0x31e45d8b8f0456 0x35e14b82950bad)))) (q (q (q (w 0x2e608480390171 0x38607084d509f1 0xea078cc170579 0xa01dc5290212) (w 0x9cc06e40d781ae 0x2b422280a481bb 0x2b604580ca814b 0x29e031870b014d)) (q (w 0xf2c00483e31491 0x2d72030c06300c2 0x161c2eb4063834a 0x21b461381a500c6) (w 0x32e2c3846a80c7 0x21b461381a500c6 0x309c0d280ca80c7 0x61401d40cb90da))) (q (q (w 0x37c030403b87e6 0xe405c81370266 0x32c084803b0bae 0x21b461381a500c6) (w 0xec2c38c4c8077 0xee4368c27034a 0x29a030c089115d 0x25e462685d70072)) (q (w 0x21b461381a50a4a 0x21c057403b8076 0xec2358063830e 0x1fda01dc86d184e) (w 0x21b461385d707e6 0x61a044c03b0812 0x22401c846b010e 0x18a01cc86d184e))))) (q (q (q (q (w 0x802031c86d184e 0x11e42aa83f3005e 0x4cc01d800701be 0x69403185250212) (w 0x42429280e10072 0xe400381a500c6 0x8ec06b8008800f 0xf2c05280b9026e)) (q (w 0x4cc06f8c3303de 0x313423580390212 0x1c0d28c270bae 0x306412b400790da) (w 0xec4aa80068013 0x40403d8026800f 0x2e613846b0016 0x1fda013c0b51245))) (q (q (w 0x1d2017c18700e2 0x6ac413403989fe 0x8c27a403b900e 0xa011ca8307b6) (w 0x40408e40338066 0x15a42aa89e080c7 0x1c64368c270296 0xd4c34f803b16c1)) (q (w 0x20e405e80568077 0x2434c86a30016 0xec0a5807100c2 0x1eac0038c2710da) (w 0x2e1ed83ca800f 0x7ec1a98097180d 0x266c02583ca80e3 0x133c27e404b8882)))) (q (q (q (w 0x9442a407b89f6 0x143c00e40258afe 0x21e0898914803b 0x1daa044c55f1025) (w 0x1c7c58d40a58192 0x2be3d787a7014f 0x1d9a05ac2490041 0x139a053c773014e)) (q (w 0x25b4366875b00b2 0x122c3ad808700b3 0x30448b40878eb6 0x2454462872b0e06) (w 0x49407d8b97010e 0x1a044c38776810f 0xc5401840b98b72 0xc64498811122a))) (q (q (w 0x1d9a065c76b0d39 0x142012c0250df2 0xe1451840d786c2 0xa7c04740df845a) (w 0x3ec015888e81c3 0x264c34e88f681e7 0x11c4061859a8203 0x243c05a89e08187)) (q (w 0x41205ac1f1089a 0x1e448741058a22 0x4760ed87f08227 0x38c07d808b1121) (w 0x23dc060888e8117 0x12a403b411f9182 0x1e1a092c0750e1e 0x40c090831b06ba)))))))) (q (q (q (q (q (q (q (w 0xc5443a4103820e 0x4a605a8b9e8243 0x7c403a8037121d 0x764032412b8252) (w 0x1962b58bc507a6 0x20403c848503cd 0x4ac5fd888900ca 0x4a40f8818d1176)) (q (w 0x4a62918b748103 0x2064f086a50101 0xc2094c4850251 0x22441b7850f023a) (w 0x2d44768125010e 0x224c48a88c5115a 0x2e2043c08117f6 0x1d1c12384ff041a))) (q (q (w 0xfe405140b980ea 0x24241b78b51019a 0x28e48a831510b2 0x12140ed80cf0fe1) (w 0xfc1d5835d0146 0x27c44ea87270f4e 0x2244018871b0e3a 0x1674043824b0172)) (q (w 0xc5405a88ed0c3a 0x224c15d88c5122a 0x21e04088ad17f6 0x1bc408a803911f5) (w 0x23b4043891706c2 0x224c18a88ad016a 0x204462891517f6 0x224403280308073)))) (q (q (q (w 0x22b405a88ed0136 0xe40408bfb118a 0x10fc13e86348063 0x11941d689e908c2) (w 0x16e400185830efa 0xdc09486811212 0xde03a83e709fe 0x4a43ab83cd0ded)) (q (w 0x64484810d00f2 0x2cd452e80d7029e 0xdc44888fb01de 0x27c44fe896d13aa) (w 0x1c9c395872f12ba 0xc448b83610e06 0x2fec44983150072 0x23b445688c5122a))) (q (q (w 0x6605a808110b2 0x42c5c881db0439 0xb405a8033031a 0x1b0a00cc019031a) (w 0x1d45f2402d822e 0x6460e403189fe 0x3243b589928067 0xc64457890f0116)) (q (w 0x1a940f888bb1112 0xce5cf803317f6 0x1bb401f83430321 0x243c04580c90e56) (w 0x22b448a8893062a 0x44c0f88bfb0066 0x36c03a403383e2 0x3243b5857e806f))))) (q (q (q (q (w 0xc6445780310116 0x2fec01988bb1112 0x243c35281f100f2 0x1cac1a1803e8063) (w 0xe62cc80c90322 0x242401b889106de 0x22b403c82490116 0x243c48a83151222)) (q (w 0xcc5fd80311126 0x6660581f10032 0x7c40c680790011 0x30200cc90f0032) (w 0x1f24238830f13b2 0x22a445d8889115e 0x281a018c69f17f6 0x641878605149a))) (q (q (w 0x1bc2d140318062 0x264c08b81070ee6 0x412019c13f027a 0x2cac57784170a2a) (w 0xcc2de811700da 0xd9414884b90d86 0x6fc01f83ab06d2 0x222418c8353100e)) (q (w 0x212c458803397f6 0x22a4457846f1176 0xc634f8031116e 0xc6407980c90195) (w 0x2144488bfb1112 0x22bc45d80310032 0x19605280cc806f 0x222418c88910116)))) (q (q (q (w 0x11bc001839b008a 0x22ec4578037116e 0x252201bc0310032 0xd0c59a40458d32) (w 0x1e639586ed007e 0x51c040c3150192 0x22445fd80f3008a 0xc400c8053010a)) (q (w 0x157c40d4087806e 0x11423785bd0282 0x29c06c409b9282 0x25c448889d0dea) (w 0x2012051c0190492 0xd0c398855f007e 0x18ac58487730282 0x26c28480a308de))) (q (q (w 0x6412480971122 0xc54053862a8147 0x142405181470f2e 0x25c44880f30136) (w 0x92400c808717f6 0x2242043c0370062 0x25c04580c900f2 0x24845fd8895141a)) (q (w 0x92400c8037010e 0x13452d40378062 0x1345fd824e809b 0x14c04288f91122) (w 0x13647b88a90032 0x22c44885090071 0x2fec447824f012e 0x23dc477804d11e6)))))) (q (q (q (q (q (w 0xc412480371152 0x3ec02c40318032 0x142434e876b069a 0xde21280771122) (w 0x1f0437889df1025 0xaec03b889101f6 0xdc4578895141a 0xc42128bfb17be)) (q (w 0x1fc0fb40378032 0x9241858195152a 0xc42128005006e 0xde5b080318032) (w 0x6401b80530f49 0x70a01cc031114a 0x2bd40e9404d8062 0x1dcc1e683450e3e))) (q (q (w 0x14240668ae71612 0x222c04b808b1122 0x26401b8249009a 0x234c45280190072) (w 0x214201cc031118e 0x65432e8043024e 0x1401b82490026 0x640188039084a)) (q (w 0x154c34988bc8063 0xde34f80190062 0xe601f80c90e55 0xc6401c85550081) (w 0x10e00c88bb1112 0x1040a383150071 0x20402f4039808a 0x154c02180450072)))) (q (q (q (w 0x92404b889101e6 0xc400c803717f6 0x2a944f28704806f 0x640188037084a) (w 0xe62a987a4806f 0xdc45280190062 0x157c34c80268063 0xea01bcc4d004f)) (q (w 0x15a01dc031031a 0xabc1f280031522 0x151c15c81d50436 0x15642af828f04e2) (w 0x641248c4d009e 0xee01d8031031a 0x63401d8555005d 0x2502017c0310032))) (q (q (w 0xcd2018c69d0202 0x1194069403b805e 0x116017893a8087 0xf8417d813514f9) (w 0x13649e8a070aae 0x1f2414f8aab140d 0x224407d80c3127a 0xbc4548889009a)) (q (w 0xec00c8bfb008a 0x38c0a08afc809b 0x405687d10566 0x24f400a83150abe) (w 0x14e07d8080809f 0x13e027889116e6 0xbc01d8045009a 0x2242026cbfb0032))))) (q (q (q (q (w 0x134001405785fe 0x3c2026c02f17de 0x38c064405989fe 0x16431580ad0ed6) (w 0x19202cc3191112 0x11bc02c889101f6 0x22a44448319116e 0x2fec022803b0032)) (q (w 0xec00c804f009a 0x24f40178bfb008a 0x1360178bef005e 0x13e03086a31071) (w 0x136017818d009a 0x193401483df140d 0x29f2014c005015a 0x155c1ee8481132e))) (q (q (w 0x22443d48067140e 0xc6400082b30052 0x1345fd802f1112 0x224202cc0190076) (w 0x2dcc00080530052 0x134022802f00b2 0x24f400c803b17f6 0x10c0fd4029805e)) (q (w 0x13fc09d80a11612 0x1a72021c0e300ea 0x9607d8509004a 0x8342bf8b2d05ed) (w 0x38c02182f90efa 0x8a427f831515e6 0x1404b8075002a 0x2fec0178b728087)))) (q (q (q (w 0x18843d38b5080b3 0x1c6c1d580cd13e2 0x324159872b0ed6 0xc5402988b70002) (w 0x10c448805901f6 0x1145fd804d005e 0x2fbc01480190076 0x634017804f005e)) (q (w 0x6401787328033 0xbc49e802f0f1e 0xa634f852c8033 0xa7c3e4806b0e11) (w 0x3043938a170912 0xa445488bb115e 0x17bc2098021064a 0x1a7c00c82830c0a))) (q (q (w 0x10940f84021866a 0x8400c82831392 0x11bc0194021866a 0x212c4588bdf1152) (w 0x312014c021116e 0x20c3e480338526 0x2fec18c855701fa 0xa40ca84250bde)) (q (w 0x840f88283116e 0xcd4191869f0032 0x865b08331061e 0x5404b80c10b1d) (w 0xee2a980888053 0x1cc04e829b0019 0x2fec444800d8742 0x278448780df031a))))))) (q (q (q (q (q (q (w 0x5e403840438042 0x12c03e80e70a52 0x15ac48780d1178a 0x1f9c5da804593c2) (w 0x222418c805d0066 0x54c00d802117f6 0x6e01a80bb0086 0x27f45fd84ed1111)) (q (w 0x22445f2869d0ece 0x150c01a85790036 0x15a44f0401b915a 0x6c2b488ae8067) (w 0x39200dc0bb13c2 0x63406f8bfb001a 0x3605d89e1121e 0x13fc0f98bf509f5))) (q (q (w 0x25b408686810ef6 0x1cac07180f712b6 0x68401f8a6f0e4e 0x24442dd8bfb01ca) (w 0xd44d48021001a 0xd0c1a28019155e 0x29ba006c6a510b2 0x2fec07288fb0342)) (q (w 0x1a941a28343001a 0x1bc0f6400d8036 0x1bec45488b701fe 0x163c2f080ab0832) (w 0x4fc09e8bfb012e 0x38c20988af100e 0xa042a9855f140e 0x4ec2a0822905fe)))) (q (q (q (w 0x2b9a00dc8bd1096 0x14242378615031e 0x942a988ae8087 0xc6444488911176) (w 0x6445e801b17f6 0x15a00dc00d0042 0x9653780e301f6 0x92025c82f100a)) (q (w 0x157c4a48147062a 0xd141a18bfb0096 0x4ec006801b0282 0x2c03d400d8042) (w 0x1f244c488a9007a 0x1f9c09783a101c2 0x38c07580671122 0x25740c88193166a))) (q (q (w 0x63430280c10e4e 0x6fc01f400b9112 0x22445f28bf68037 0x22242bc80d1004b) (w 0x189415f404b97f6 0x3ec1e889fb0f42 0x12c45780d11122 0x22cc45e818d1152)) (q (w 0x12e45b8bfb1112 0x1f9c5c7812300b9 0x11dc0af404d9176 0x16c06a81fa809f) (w 0xa6413384b113ce 0x243c022856f0942 0x243c22889790af2 0x16ec0278bb50006))))) (q (q (q (q (w 0x15e40268025008b 0xd3a012c8891176 0x1f9c0e481110e6a 0x27b2026c84b1162) (w 0x201c02685250046 0x22bc2dd88890066 0x2c45b804b004a 0x2fec18c88bb121e)) (q (w 0x22f4010800d1166 0x2a2c1d540238032 0x25b439382cf0b8a 0x3ec376895d0122) (w 0x8c4488b3510ea 0xc6400588b70b76 0x22cc4878bfb1112 0x22c442588bb117a))) (q (q (w 0x2e00680210032 0xf4c07683db0dc5 0x1772011c58f0532 0x3a41e540258802) (w 0x1ec01e83db09e2 0x1a408140238046 0x181401289c48067 0xd6c5468c1c804b)) (q (w 0xfc060867d0992 0x25b439382590d02 0x24c376895d0512 0xd44f0890f0326) (w 0xf6352890b10b2 0x27c51c809d07e1 0x12e0398605053e 0xd74148802d15f9)))) (q (q (q (w 0x6c5db834106b6 0x1a9448588591892 0xf44586402d8b76 0x3445c28891003a) (w 0x307401682570c4a 0x1b40018bb50096 0x27844878b9f00d6 0x2e1c0d0803d006a)) (q (w 0x2c00c8aaf17f6 0x23ea00ec021001a 0x25740c880e30046 0x1a02011c0c10e4e) (w 0x11428e887f015e 0x6845c386a513c2 0x242016c0350b76 0x2a0c4f64045955a))) (q (q (w 0x2abc4f0802d04ae 0x2e1c0d0804501c6 0x307402288fb17f6 0xf4033801d0046) (w 0x1a945fd8b870342 0x243c4f08035155e 0x3401080190016 0x181420c85dc8017)) (q (w 0x8e20c8a06803b 0x8a016c22904c9 0x3c40d40238452 0x154c2af8a0d001f) (w 0x8c44880fb008a 0x84005800d0326 0x24ec45d88651256 0xa011cbfb1142)))))) (q (q (q (q (q (w 0x155c01181e501c2 0x1134005893b0c0a 0x66c2a988948047 0x113406080f31132) (w 0xa444886ed0eb6 0x64010895d0e4e 0x2fbc07d819a806b 0xd43c78b9d16e6)) (q (w 0x1d6c39380291122 0x8400c86ed12ba 0x7604a801c806b 0x224402582290aa6) (w 0x8400c80f30056 0x25c059402b889a 0xac01ec58f16e6 0x8c01a81910006))) (q (q (w 0x2c00680210032 0x9455f402397f6 0x24ec47b80259346 0x96012811e8057) (w 0x45b982b30241 0xac0148891004a 0x8fa012c0190042 0xb444880f31346)) (q (w 0x19c01e802981c6 0x1c9c4ae81910326 0x8400c8023004a 0x8e5fd800b001a) (w 0x644012c0e304c9 0x248405489928057 0xd62a982291282 0x1144578993116d)))) (q (q (q (w 0x154c3b3802d01c6 0xaa016c015062a 0x8a401a802d12ba 0x189401889208057) (w 0x11410287fd162e 0x24d445d89411142 0x11340118bfb0032 0x25743b386ef0e96)) (q (w 0x24c2016c00d0322 0xc6284819b0c56 0x22bc44a8a0d0089 0x1d9c01680310aa6) (w 0x644376895d0eb6 0x1134015889101e6 0x2c5fd800d0032 0x3a015c0230042))) (q (q (w 0x2484432892b0abe 0x2dc4488b350aa6 0x3e45d88a111ee 0xc5445480250089) (w 0x561148015016e 0x22a412780f30089 0x12e2012c021111e 0x1c8c01f83ab05b6)) (q (w 0x222418c88b70d4e 0x1bb44b688b11096 0x2252016c95d0e4e 0x25743b385530d3a) (w 0xc5402240318322 0x640c8802d0062 0xb62f085410042 0x1af43e380bf1335))))) (q (q (q (q (w 0x64c0338033047e 0x1a743b987310da6 0x225c4238553112a 0x3e407d80f51112) (w 0x22440128425005a 0x64015800f002a 0x840058bfb001a 0x2242007c023031a)) (q (w 0x25c159831510ea 0x163c49d800116e6 0x1dcc39887b68003 0x248c2ae857f002e) (w 0xdb427f852512f2 0x3ec07588910ffe 0x228c18a804501c6 0x400788bd1292))) (q (q (w 0x64006800b17f6 0x1aa44f040018042 0x18c038400b8002 0x1ab40e7400d8212) (w 0x15dc0068055018e 0x222445d86a9115e 0x88432187c8801b 0x25744ad80030b36)) (q (w 0xaf401f83cd0e4e 0x342aa858b0082 0x10ac05588a90b6e 0x2b4c2c4858f01c6) (w 0x25c17f82f90502 0x435480190452 0x222445d80210016 0x142006c13b17f6)))) (q (q (q (w 0x22bc5f288030d5a 0x1d5a007c8911176 0x1a0c10886f7021e 0x1d844f8866d14ba) (w 0x4f408d872700ce 0x104403803f01de 0x3ec007844b0aaa 0x1aa409d800d1122)) (q (w 0x8400585410002 0x6445988bb1096 0x365fd83191112 0x2c427f82df0405) (w 0x2f4362867f0e46 0xdac356820f12da 0x2bf4376804106ce 0x1aa40c8809113ee))) (q (q (w 0x22ec42588b10002 0x3418c88891166 0x2fec01080970b1e 0x201a00ac0190016) (w 0x25e445782270aba 0xdb43f384ff0a4a 0x8400a80e301d6 0xc64444800b0002)) (q (w 0x76c15f400b97f6 0x25b43ad820b0e46 0x1041b586ad041e 0x21d404889f70dda) (w 0x224400780fb166a 0x222418c800d0016 0x435488bb1166 0x434c801917f6))))))))) (q (q (q (q (q (w 0x2e114801c8003 0x2022006c0011815 0x3e45281410abe 0x224400580e10741) (w 0x644376875b0336 0x155c0078bfb0052 0x63434c88d50c0a 0x6446588d3114a)) (q (w 0x231c00680210026 0x10a007c0011182 0x56460889110c6 0x222c0a482ab00a9) (w 0x2fec17f80bd0abe 0x4ec0a08809002a 0x5646088cb114a 0x13f42c483cd042d))) (q (q (w 0x6441cd80e3012e 0x1d9c369895b0006 0x5411489930ee6 0x23044678021001a) (w 0x5e00088d30032 0x7628481191611 0x5400e80171121 0x230400788cf0132)) (q (w 0x234c452884f0042 0x231c00680191196 0x374428400f8002 0x1405f84db0d7a) (w 0x16009866d084a 0x141e9899b0091 0x4c0c68425047e 0x640008021001e)))) (q (q (q (w 0xe44524005801a 0x1ccc002800d0002 0x63400440018002 0x2b745c240058002) (w 0x6340a58005176a 0x1600081b1036a 0x6e40d5803b02ed 0x52c2aa8001000a)) (q (w 0x160028001031a 0x9c45240099816 0x4002818d0426 0x1554004400d8012) (w 0x63400080050426 0x2f6c55f4001801a 0x164d18a070c0a 0x1482001c04b0005))) (q (q (w 0xdc34e4007800e 0x11c5a887ad13aa 0x20cc41382ef016e 0x20dc2dd8c271052) (w 0x20fc41d808d1362 0x15f2004cc270002 0x16ec34087ad13aa 0xd7c2af8800801b)) (q (w 0x3428480070036 0x2441689731362 0x20fc41988271076 0x41198829106e) (w 0x232003c2ef184e 0x26c2004cc270002 0x26540474005800a 0x20cc60685d701be))))) (q (q (q (w 0x11a006c6051052 0x20cc001800b0d3a 0x34060872f13aa 0x1c00480050aae) (w 0x441f882905de 0x309c00089b1184e 0x21b46138001049a 0x9342a989b08007)) (q (w 0x21b461380010006 0x21b441340038022 0xc34f8c27005e 0xbc436801e800b) (w 0x440028003184e 0x309c000879e8007 0x2092001c0110006 0x309c000800317f6))) (w 0x3d5801110da 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h95 h97 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3940,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z902 82),(R u98 Z1828 98),Z2768⟩,⟨⟨Z335,(R Z4030 u23 23),Z335,Z335⟩,Z1167,Z2043,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z542,Z4119,Z542,Z542⟩,(R u95 Z1372 95),Z2224,Z3498⟩,⟨(R u110 Z713 110),Z1540,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3962,(R u65 Z115 65),(R u65 Z115 65)⟩,Z963,Z1886,Z2878⟩,⟨⟨Z388,Z4048,Z388,Z388⟩,Z1222,Z2065,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z590,Z4139,Z590,Z590⟩,Z1426,Z2254,Z3589⟩,⟨(R u95 Z767 95),(R u95 Z1600 95),(R (R Z2615 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3980,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1010 82),(R u110 (R u98 Z1942 98) 110),(R u61 Z2918 61)⟩,⟨⟨(R u65 Z440 65),Z4067,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,(R Z2115 u97 97),Z3321⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,(R u61 Z1454 61),Z2276,Z3661⟩,⟨Z791,(R u34 Z1723 34),Z2655,Z3896⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),Z2990⟩,⟨⟨(R Z510 u66 66),Z4093,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1319 82),Z2179,Z3439⟩,⟨Z652,Z1504,(R u110 Z2367 110),Z3724⟩,⟨Z819,Z1780,Z2700,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R u98 Z1838 98),Z2783⟩,⟨⟨Z342,Z4034,Z342,Z342⟩,Z1182,Z2047,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z547,Z4124,Z547,Z547⟩,Z1394,Z2229,Z3506⟩,⟨(R u110 Z717 110),Z1547,Z2488,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3966,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,Z1894,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,Z1226,Z2080,Z3177⟩,⟨⟨Z601,Z4147,Z601,Z601⟩,Z1433,Z2258,Z3615⟩,⟨Z779,(R (R Z1630 u31 31) u64 64),Z2623,Z3860⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3984,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,(R u110 (R u98 Z1949 98) 110),Z2946⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,(R u34 Z2131 34),Z3327⟩,⟨⟨Z626,Z4167,Z626,Z626⟩,(R u95 Z1474 95),(R u110 Z2309 110),Z3683⟩,⟨Z795,(R u98 Z1739 98),Z2679,Z3902⟩⟩,⟨⟨⟨Z302,Z4016,Z302,Z302⟩,(R u82 Z1109 82),Z2014,Z2997⟩,⟨⟨Z517,Z4101,Z517,Z517⟩,(R u82 Z1328 82),(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨Z659,Z1514,(R u110 Z2371 110),Z3759⟩,⟨Z824,Z1790,Z2733,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3951,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z937,Z1850,Z2793⟩,⟨⟨Z346,Z4039,Z346,Z346⟩,Z1200,Z2054,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z556,Z4129,Z556,Z556⟩,Z1399,Z2235,Z3560⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R (R Z2538 u97 97) u114 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R Z1903 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z406,Z4057,Z406,Z406⟩,Z1230,Z2094,(R u110 Z3220 110)⟩,⟨⟨Z612,Z4154,Z612,Z612⟩,Z1439,Z2265,Z3619⟩,⟨Z783,(R u95 Z1638 95),(R (R Z2642 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3988,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,Z1965,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,(R u18 Z1296 18),(R u110 (R u98 Z2148 98) 110),Z3337⟩,⟨Z632,(R u95 Z1485 95),(R u110 Z2357 110),Z3697⟩,⟨Z810,Z1763,Z2683,Z3907⟩⟩,⟨⟨⟨(R Z321 u23 23),(R Z4020 u23 23),(R Z321 u23 23),(R Z321 u23 23)⟩,(R u82 Z1120 82),Z2020,Z3004⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1349,Z2205,Z3465⟩,⟨Z665,Z1530,(R u110 Z2378 110),Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3958,(R u1 Z100 1),(R u1 Z100 1)⟩,Z952,Z1867,(R Z2804 u114 114)⟩,⟨⟨Z377,Z4044,Z377,Z377⟩,Z1212,Z2058,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z562,Z4135,Z562,Z562⟩,Z1407,Z2242,Z3575⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2560 18) 34),Z3829⟩⟩,⟨⟨⟨Z172,Z3976,Z172,Z172⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1247,Z2103,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z617,Z4159,Z617,Z617⟩,Z1443,Z2269,Z3637⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),Z2647,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3997,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1074,(R (R Z1984 u47 47) u55 55),Z2966⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,(R u18 Z1305 18),(R u98 Z2157 98),Z3388⟩,⟨Z646,Z1500,(R u110 Z2362 110),Z3716⟩,⟨Z815,Z1769,Z2693,Z3915⟩⟩,⟨⟨⟨Z331,(R Z4025 u23 23),Z331,Z331⟩,Z1158,Z2039,Z3071⟩,⟨⟨Z530,Z4113,Z530,Z530⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨Z679,Z1535,Z2435,Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2753,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3943 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),(R u98 Z1829 98),Z2778⟩,⟨⟨Z336,(R Z4031 u23 23),Z336,Z336⟩,(R u95 Z1169 95),Z2044,Z3111⟩,⟨⟨Z543,Z4121,Z543,Z543⟩,(R u95 Z1373 95),Z2226,Z3500⟩,⟨Z714,Z1541,(R (R Z2460 u47 47) u64 64),Z3791⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3963 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,Z964,Z1888,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z395,Z4049,Z395,Z395⟩,Z1223,Z2068,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z593,Z4140,Z593,Z593⟩,Z1429,Z2255,Z3602⟩,⟨(R Z772 u111 111),Z1606,(R (R Z2616 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3981 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1943 98),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z441 65),Z4068,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1271,Z2117,Z3323⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,(R u61 Z1457 61),(R u61 Z2295 61),Z3665⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),Z2665,Z3897⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),Z2992⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,(R u82 Z1322 82),Z2185,Z3445⟩,⟨Z653,Z1510,(R u110 Z2368 110),Z3741⟩,⟨Z821,Z1781,(R u61 Z2705 61),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1839 98),Z2787⟩,⟨⟨Z343,Z4035,Z343,Z343⟩,Z1196,Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,Z1395,Z2230,Z3524⟩,⟨Z718,Z1548,Z2513,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3967,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),Z1898,Z2897⟩,⟨⟨Z403,Z4054,Z403,Z403⟩,Z1227,Z2089,(R u61 Z3182 61)⟩,⟨⟨Z607,Z4149,Z607,Z607⟩,Z1436,Z2259,Z3616⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),Z2630,Z3861⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3985,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1058,(R u98 Z1950 98),Z2947⟩,⟨⟨(R u65 Z449 65),Z4073,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1282,(R u34 Z2132 34),Z3328⟩,⟨Z627,(R u95 Z1475 95),(R u110 Z2311 110),Z3684⟩,⟨Z796,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3903⟩⟩,⟨⟨⟨Z309,(R Z4017 u23 23),Z309,Z309⟩,(R u82 Z1113 82),Z2016,Z2998⟩,⟨⟨Z518,Z4103,Z518,Z518⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨Z660,Z1515,(R u110 Z2374 110),Z3760⟩,⟨Z826,Z1791,Z2736,Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R Z938 u23 23),Z1852,Z2794⟩,⟨⟨Z347,Z4040,Z347,Z347⟩,Z1202,Z2055,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,Z1400,Z2236,Z3561⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R (R Z2539 u97 97) u114 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),Z1905,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4059,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2096,Z3221⟩,⟨⟨Z613,Z4155,Z613,Z613⟩,Z1440,Z2266,Z3620⟩,⟨Z784,(R u95 Z1640 95),(R Z2644 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3991,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,(R (R Z1979 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z471,Z4077,Z471,Z471⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3339⟩,⟨Z634,(R u95 Z1487 95),(R u110 Z2358 110),Z3703⟩,⟨Z812,Z1764,Z2690,Z3908⟩⟩,⟨⟨⟨Z328,(R Z4022 u23 23),Z328,Z328⟩,(R u82 Z1121 82),Z2021,(R Z3015 u114 114)⟩,⟨⟨Z524,Z4110,Z524,Z524⟩,(R (R Z1363 u31 31) u59 59),Z2211,Z3467⟩,⟨Z666,Z1532,(R u110 Z2379 110),Z3764⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,Z953,Z1877,(R Z2805 u114 114)⟩,⟨⟨Z378,Z4045,Z378,Z378⟩,Z1215,Z2059,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,Z1412,Z2250,Z3577⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1597 95) 127),(R u34 (R u18 Z2561 18) 34),Z3830⟩⟩,⟨⟨⟨Z176,Z3977,Z176,Z176⟩,(R u82 Z1007 82),(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1248,Z2106,Z3317⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1445,Z2270,Z3639⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),Z2652,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3998,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,Z1988,Z2969⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,(R u18 Z1306 18),(R u110 (R u98 Z2160 98) 110),Z3399⟩,⟨Z648,Z1501,(R u110 Z2363 110),Z3719⟩,⟨Z816,Z1777,(R Z2696 u114 114),Z3916⟩⟩,⟨⟨⟨Z332,(R Z4026 u23 23),Z332,Z332⟩,(R u95 Z1160 95),Z2040,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,(R u95 Z1368 95),(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨(R Z694 u46 46),Z1536,Z2453,Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2755,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3944,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R u98 Z1836 98),Z2781⟩,⟨⟨Z340,(R Z4032 u23 23),Z340,Z340⟩,(R u95 Z1172 95),Z2045,Z3112⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,(R u95 Z1379 95),Z2227,Z3501⟩,⟨(R u110 Z715 110),Z1545,(R u110 Z2476 110),Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,Z1892,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z400,Z4050,Z400,Z400⟩,Z1224,Z2076,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z594,Z4143,Z594,Z594⟩,Z1430,Z2256,Z3613⟩,⟨Z777,(R (R Z1628 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨Z194,(R Z3982 u23 23),Z194,Z194⟩,Z1021,(R u98 Z1944 98),Z2922⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1274,(R u34 Z2119 34),Z3324⟩,⟨⟨Z624,Z4165,Z624,Z624⟩,(R u61 Z1466 61),(R (R Z2298 u46 46) u47 47),Z3670⟩,⟨Z793,(R u98 Z1735 98),Z2670,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4013,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2011,Z2994⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,(R u82 Z1323 82),(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨Z654,Z1512,(R u110 Z2369 110),Z3756⟩,⟨Z822,Z1782,(R u61 Z2708 61),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u98 Z1840 98),Z2788⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,Z1197,Z2052,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z551,Z4127,Z551,Z551⟩,Z1397,Z2231,Z3553⟩,⟨Z724,(R u127 (R u95 Z1583 95) 127),Z2525,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R Z1900 u97 97),Z2898⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,Z1228,Z2091,(R u61 Z3184 61)⟩,⟨⟨Z608,Z4151,Z608,Z608⟩,Z1437,Z2261,Z3617⟩,⟨Z781,(R u95 Z1634 95),Z2636,Z3863⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,Z1958,Z2958⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1290 18),(R u34 Z2137 34),Z3333⟩,⟨Z628,Z1478,(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨Z797,Z1746,Z2681,Z3904⟩⟩,⟨⟨⟨Z315,(R Z4018 u23 23),Z315,Z315⟩,(R u82 Z1115 82),Z2017,Z3001⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,(R u82 Z1332 82),Z2198,Z3463⟩,⟨Z663,Z1516,(R u110 Z2375 110),Z3761⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,Z2745,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3955,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z940 u23 23),Z1854,Z2795⟩,⟨⟨Z348,Z4041,Z348,Z348⟩,Z1210,Z2056,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1401,Z2240,Z3566⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2551 18) 34),Z3826⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3973,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z997 82),(R u34 Z1906 34),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1236,Z2100,(R u110 Z3222 110)⟩,⟨⟨Z615,Z4156,Z615,Z615⟩,Z1441,Z2267,Z3632⟩,⟨Z785,Z1644,(R (R Z2645 u119 119) u123 123),Z3869⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3994,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,(R (R Z1982 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R u18 Z1302 18),(R u98 Z2152 98),Z3351⟩,⟨Z643,Z1490,(R u110 Z2359 110),Z3704⟩,⟨Z813,Z1765,Z2691,Z3909⟩⟩,⟨⟨⟨Z329,(R Z4023 u23 23),Z329,Z329⟩,Z1156,Z2025,(R Z3016 u114 114)⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨Z671,Z1533,(R u110 Z2380 110),Z3765⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R Z2751 u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z961,Z1880,Z2859⟩,⟨⟨Z386,Z4046,Z386,Z386⟩,Z1217,Z2063,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z586,Z4137,Z586,Z586⟩,Z1413,Z2252,Z3578⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1598 95) 127),Z2594,Z3831⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,(R u82 Z1008 82),(R u110 (R u98 Z1936 98) 110),Z2912⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,Z2109,Z3318⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,Z1447,Z2271,Z3641⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2653,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4000,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),(R (R Z2005 u111 111) u119 119),Z2977⟩,⟨⟨Z497,Z4085,Z497,Z497⟩,Z1311,Z2170,Z3418⟩,⟨Z650,Z1502,(R u110 Z2364 110),Z3721⟩,⟨Z817,Z1778,(R Z2697 u114 114),Z3917⟩⟩,⟨⟨⟨Z333,(R Z4028 u23 23),Z333,Z333⟩,Z1161,Z2041,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z532,Z4115,Z532,Z532⟩,Z1369,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨(R Z695 u46 46),Z1538,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3784⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z2757,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R u98 Z1837 98),Z2782⟩,⟨⟨Z341,(R Z4033 u23 23),Z341,Z341⟩,(R Z1178 u119 119),Z2046,Z3113⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,(R u95 Z1384 95),Z2228,Z3505⟩,⟨(R u110 Z716 110),Z1546,(R (R Z2486 u111 111) u128 128),Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3965,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,Z1893,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z401,Z4051,Z401,Z401⟩,Z1225,Z2077,(R u61 Z3149 61)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,Z1432,Z2257,Z3614⟩,⟨Z778,(R (R Z1629 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3983,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1046 u23 23),(R u110 (R u98 Z1948 98) 110),(R u61 Z2931 61)⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1277,(R u34 Z2125 34),Z3325⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,(R Z1468 u31 31),(R u110 Z2307 110),Z3680⟩,⟨Z794,(R u98 Z1736 98),Z2678,Z3901⟩⟩,⟨⟨⟨Z300,Z4015,Z300,Z300⟩,(R u82 Z1107 82),Z2013,Z2995⟩,⟨⟨Z516,Z4099,Z516,Z516⟩,(R u82 Z1325 82),(R (R Z2193 u47 47) u59 59),Z3458⟩,⟨Z657,Z1513,(R u110 Z2370 110),Z3758⟩,⟨Z823,Z1789,Z2732,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u98 Z1841 98),Z2789⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,Z1199,Z2053,(R Z3121 u123 123)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,Z1398,Z2233,Z3559⟩,⟨Z735,(R u127 (R u95 Z1586 95) 127),(R (R Z2537 u97 97) u114 114),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),(R Z1901 u97 97),Z2901⟩,⟨⟨Z405,Z4056,Z405,Z405⟩,Z1229,Z2093,(R (R Z3203 u46 46) u64 64)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1438,Z2262,Z3618⟩,⟨Z782,(R u95 Z1637 95),(R (R Z2641 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3987,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,Z1959,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4075,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3335⟩,⟨Z630,(R u95 Z1484 95),(R u110 Z2356 110),Z3688⟩,⟨Z804,Z1752,Z2682,Z3906⟩⟩,⟨⟨⟨Z318,(R Z4019 u23 23),Z318,Z318⟩,(R u82 Z1119 82),Z2019,Z3003⟩,⟨⟨Z521,Z4105,Z521,Z521⟩,Z1341,Z2200,Z3464⟩,⟨Z664,Z1525,(R u110 Z2377 110),Z3762⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,Z1856,(R Z2802 u114 114)⟩,⟨⟨Z352,Z4042,Z352,Z352⟩,Z1211,Z2057,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z559,Z4132,Z559,Z559⟩,Z1404,Z2241,Z3572⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2557 18) 34),Z3828⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3975,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z998 82),(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1238,Z2102,(R u110 Z3223 110)⟩,⟨⟨Z616,Z4157,Z616,Z616⟩,Z1442,Z2268,Z3635⟩,⟨Z786,(R Z1658 u128 128),(R (R Z2646 u119 119) u123 123),Z3872⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3995,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,(R (R Z1983 u47 47) u55 55),Z2965⟩,⟨⟨(R Z484 u2 2),Z4079,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1303 18),(R u110 (R u98 Z2154 98) 110),Z3359⟩,⟨Z645,(R Z1498 u125 125),(R u110 Z2361 110),Z3706⟩,⟨Z814,Z1766,Z2692,Z3914⟩⟩,⟨⟨⟨Z330,(R Z4024 u23 23),Z330,Z330⟩,(R u95 Z1157 95),Z2031,(R Z3017 u114 114)⟩,⟨⟨Z529,Z4112,Z529,Z529⟩,(R (R Z1366 u31 31) u59 59),(R Z2218 u111 111),Z3489⟩,⟨Z677,Z1534,(R u110 Z2381 110),Z3769⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,Z962,Z1881,Z2871⟩,⟨⟨Z387,Z4047,Z387,Z387⟩,Z1218,Z2064,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z588,Z4138,Z588,Z588⟩,Z1424,Z2253,Z3579⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1599 95) 127),Z2604,Z3832⟩⟩,⟨⟨⟨Z185,Z3979,Z185,Z185⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R u61 Z2917 61)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,(R Z2112 u97 97),Z3319⟩,⟨⟨Z620,Z4162,Z620,Z620⟩,Z1453,Z2275,Z3651⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),Z2654,Z3895⟩⟩,⟨⟨⟨Z275,Z4008,Z275,Z275⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z2978⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,(R u82 Z1316 82),Z2174,Z3434⟩,⟨Z651,Z1503,(R u110 Z2365 110),Z3722⟩,⟨Z818,Z1779,(R Z2699 u114 114),Z3918⟩⟩,⟨⟨⟨Z334,(R Z4029 u23 23),Z334,Z334⟩,(R u95 Z1166 95),Z2042,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,Z1370,Z2223,Z3496⟩,⟨Z702,Z1539,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2767,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
