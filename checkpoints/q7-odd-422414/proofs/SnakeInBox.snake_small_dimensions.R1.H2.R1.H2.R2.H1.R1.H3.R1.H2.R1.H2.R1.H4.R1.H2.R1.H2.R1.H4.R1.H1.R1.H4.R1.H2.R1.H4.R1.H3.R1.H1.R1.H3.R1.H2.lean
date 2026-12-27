import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2536394 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288703019) (lf 9003002018649834406036) (lf 3178789)) (node (lf 113811198697611) (lf 3825639445) (lf 105181121531399715324264476) (lf 3391859)) (node (lf 119307280507017) (lf 1532063) (lf 1925227) (lf 1425454)) (node (lf 53328528793617) (lf 6241755211) (lf 66528306159701) (lf 138554572243056))) (node (node (lf 13356032135) (lf 3288719375) (lf 53332287348761) (lf 3375425)) (node (lf 792721505079361672) (lf 66524279021593) (lf 139103053652125) (lf 3506557)) (node (lf 50029859659787) (lf 178126521466952) (lf 13429734148749316948012) (lf 2031736)) (node (lf 123705863954577) (lf 5302214727) (lf 2039929) (lf 123705863954577))) (node (node (lf 10403045515) (lf 62126769446959) (lf 136903762026649) (lf 3260747)) (node (lf 1220629) (lf 12685107371) (lf 123709823844512) (lf 138548129792016)) (node (lf 85837127663781805736280084) (lf 1035945575865450695) (lf 876647) (lf 131954281152576)) (node (lf 1482921) (lf 1728595) (lf 1711436585126035516) (lf 1482921))) (node (node (lf 25840603766799) (lf 132503030833297) (lf 120960977617098) (lf 3318163)) (node (lf 118207768879251) (lf 139100906021045) (lf 127558852591782) (lf 119857237147676)) (node (lf 1288047087694594070) (lf 58829979639883) (lf 1990771) (lf 131956025983066)) (node (lf 12416524425) (lf 1089990970954121427) (lf 3326211) (lf 12416524425)))) (node (node (node (lf 9799024774) (lf 7315365933) (lf 1540279456911376406) (lf 3326245)) (node (lf 6420178585566483398790) (lf 16443154611) (lf 123709890977949) (lf 3375481)) (node (lf 6789122479188201341064) (lf 1441187618913452080) (lf 7181262891) (lf 128654538260526)) (node (lf 53328528777241) (lf 5436448781) (lf 136905641320629) (lf 53328528777241))) (node (node (lf 110511187435657) (lf 97318524510351) (lf 66526963769369) (lf 3522881)) (node (lf 5570224147) (lf 136901614280857) (lf 9298167940976811278492) (lf 85771570872336)) (node (lf 102814874558611) (lf 14228750536) (lf 139104127639757) (lf 117660227125306)) (node (lf 106113677893777) (lf 13893189830) (lf 1693419987324829752) (lf 106113677893777))) (node (node (lf 13624369291) (lf 35737416572945) (lf 136903761928345) (lf 3359063)) (node (lf 86321931657363) (lf 12550824091) (lf 15705358563) (lf 102264782405656)) (node (lf 103914386186381) (lf 1646665) (lf 843823) (lf 123159127523406)) (node (lf 127004935774343) (lf 12470404365078758055954) (lf 139104127525053) (lf 127004935774343))) (node (node (lf 43432789794823) (lf 132504104607889) (lf 1810525) (lf 3490145)) (node (lf 118208171532435) (lf 106115557138589) (lf 13282160193960348811304) (lf 131951865233436)) (node (lf 10805829783) (lf 113813212455051) (lf 1666395641519685682) (lf 131956428636256)) (node (lf 58827831877675) (lf 1089990970954113170) (lf 3383707) (lf 58827831877675)))) (node (node (node (lf 10134560903) (lf 15906218155) (lf 118761685926086) (lf 3162419)) (node (lf 97316511015049) (lf 12685058197) (lf 121510733389981) (lf 3506553)) (node (lf 7969822190145161576584) (lf 12953559217) (lf 129758144512202) (lf 1687630)) (node (lf 35736342700049) (lf 13758980237) (lf 139104933028053) (lf 35736342700049))) (node (node (lf 2885787659) (lf 11745452199) (lf 123709622509769) (lf 3227973)) (node (lf 12013707411) (lf 136901614182553) (lf 1585320401323098192) (lf 105562780467216)) (node (lf 120407194820755) (lf 12027736546106405347334) (lf 139104396091565) (lf 128655343566906)) (node (lf 123705863905425) (lf 53331750412365) (lf 136905574121688) (lf 123705863905425))) (node (node (lf 112710479093899) (lf 97318524526737) (lf 9150593986187708924056) (lf 3539287)) (node (lf 117110136348821) (lf 35738222026781) (lf 6913024071) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 7584161873) (lf 136353267253326)) (node (lf 3825606697) (lf 118211795902611) (lf 139104060407996) (lf 3825606697))) (node (node (lf 96216999387275) (lf 1378164161628233746) (lf 68725718605909) (lf 3309923)) (node (lf 963857191810515078) (lf 139101174472861) (lf 136904835915977) (lf 105563719991326)) (node (lf 18144022470681) (lf 120410416439435) (lf 133605898215603) (lf 136354877866086)) (node (lf 129204361732267) (lf 14832804051) (lf 3522841) (lf 129204361732267)))) (node (node (node (lf 11208351879) (lf 15906218125) (lf 1777753) (lf 3391803)) (node (lf 720655664502898824) (lf 1515577) (lf 139103322218701) (lf 3375485)) (node (lf 50029859676187) (lf 12953460897) (lf 1062978719843958954) (lf 1884262)) (node (lf 88521357631633) (lf 1695823) (lf 1135043461982863540) (lf 88521357631633))) (node (node (lf 5033517067) (lf 792729753094504590) (lf 119311441666201) (lf 3211591)) (node (lf 12013756563) (lf 1414163272303001642) (lf 15101296856) (lf 126453501706256)) (node (lf 6862900449933387776138) (lf 127008023109831) (lf 925803) (lf 119859653066816)) (node (lf 8265006124671624773784) (lf 53331750412305) (lf 2072701) (lf 8265006124671624773784))) (node (node (lf 918828891648401546) (lf 132504104607919) (lf 1558296054712647706) (lf 3490139)) (node (lf 47830836371475) (lf 68723839311901) (lf 127558852821190) (lf 1277980)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 16175169768) (lf 131955757547606)) (node (lf 15637749927) (lf 133605361377491) (lf 3195139) (lf 15637749927))) (node (node (lf 96217938927759) (lf 102266662445202) (lf 68725987057749) (lf 3244397)) (node (lf 84122774184073) (lf 1581243) (lf 132506789159081) (lf 126454441230366)) (node (lf 18144022437905) (lf 981897982156300426) (lf 1099011914909499570) (lf 136355146301546)) (node (lf 129205167022219) (lf 16443449557) (lf 3408159) (lf 129205167022219))))) (node (node (node (node (lf 1138823) (lf 3020251149) (lf 1761367) (lf 3195173)) (node (lf 113810124955783) (lf 12416622771) (lf 123709890978005) (lf 3506547)) (node (lf 101715094446217) (lf 1433759) (lf 7315742795) (lf 105564793733166)) (node (lf 53330676293663) (lf 7315497035) (lf 13724936103172250435636) (lf 53330676293663))) (node (node (lf 40134926082057) (lf 3154468879) (lf 66526426882073) (lf 3408193)) (node (lf 1204243) (lf 11511056563710483300376) (lf 9298167940976811344076) (lf 3539325)) (node (lf 50031738740763) (lf 1679561) (lf 139104396091627) (lf 2064508)) (node (lf 123708011454623) (lf 5302214671) (lf 66528305946681) (lf 123708011454623))) (node (node (lf 11476787339) (lf 62125695688721) (lf 136904298930377) (lf 3342667)) (node (lf 29139004497941) (lf 103916399648939) (lf 1859683) (lf 85772107743256)) (node (lf 85837127663781805736280076) (lf 963883583378350214) (lf 876623) (lf 138551351017536)) (node (lf 1482925) (lf 63228026200147) (lf 139104664527069) (lf 1482925))) (node (node (lf 43432789811215) (lf 106114751733905) (lf 120960977617050) (lf 3375457)) (node (lf 87421443301511) (lf 103916399599773) (lf 127008761233574) (lf 123155772080156)) (node (lf 1288047087694594062) (lf 12175328513094859710474) (lf 64329148424243) (lf 138553095848026)) (node (lf 15637881001) (lf 981902380739747986) (lf 3350935) (lf 15637881001)))) (node (node (node (lf 1543626759) (lf 7315234829) (lf 119311441748167) (lf 3244331)) (node (lf 1187857) (lf 12685090997) (lf 139103053766869) (lf 3408249)) (node (lf 7969714099905612644488) (lf 1441187618913452064) (lf 130307900334283) (lf 131953073193006)) (node (lf 35736342732817) (lf 7315628109) (lf 139104664576213) (lf 35736342732817))) (node (node (lf 900812294115631238) (lf 11879702695) (lf 123709622509781) (lf 3547567)) (node (lf 3422773267) (lf 106115288604825) (lf 9298154428528259072156) (lf 86871082516496)) (node (lf 120407060603027) (lf 1630279) (lf 139104127639725) (lf 119859250413626)) (node (lf 123705863938193) (lf 13893189774) (lf 136905641238745) (lf 123705863938193))) (node (node (lf 13624500363) (lf 62126769446953) (lf 9150593986187843240136) (lf 3408215)) (node (lf 99516071190675) (lf 846779546229620890) (lf 16242229475) (lf 105563317338136)) (node (lf 103914386137229) (lf 5973352521) (lf 647215) (lf 126457662455886)) (node (lf 127005338427527) (lf 12470512453668838203410) (lf 139104597410012) (lf 127005338427527))) (node (node (lf 43433863667727) (lf 7084346957107568115856) (lf 53332555817037) (lf 3514795)) (node (lf 118208171532423) (lf 139101174472885) (lf 136905372803303) (lf 136349911810076)) (node (lf 10805829775) (lf 129207314784459) (lf 1666395090623021106) (lf 138553498501216)) (node (lf 58827831894059) (lf 1744981) (lf 3244303) (lf 58827831894059)))) (node (node (node (lf 11208302727) (lf 12685025453) (lf 118761685926038) (lf 3326259)) (node (lf 97317584773263) (lf 16443220149) (lf 139103053766813) (lf 3539321)) (node (lf 7969822190145161560200) (lf 12953559201) (lf 129758144512170) (lf 1753174)) (node (lf 53328528744465) (lf 15906611405) (lf 139104933028021) (lf 53328528744465))) (node (node (lf 2885804043) (lf 96218744414351) (lf 136904298930391) (lf 3260741)) (node (lf 10403111059) (lf 864792845361676440) (lf 1585320401323098144) (lf 113259361976336)) (node (lf 120409073901723) (lf 118211393167559) (lf 132507057627309) (lf 131953878499386)) (node (lf 123708011454617) (lf 53331750412361) (lf 136905574121656) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 1794139) (lf 3359067)) (node (lf 954862087519248530) (lf 68723839311931) (lf 128108608643271) (lf 128653061865496)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 7584161841) (lf 138552290541646)) (node (lf 7046897705) (lf 133605361361107) (lf 1139544861982818492) (lf 7046897705))) (node (node (lf 113809185431691) (lf 133603213615283) (lf 68725718605901) (lf 3342691)) (node (lf 1253401) (lf 139100905971869) (lf 136904835915945) (lf 113260301500446)) (node (lf 18144022470673) (lf 129206509461643) (lf 134156727894226) (lf 138553901154406)) (node (lf 129205167038635) (lf 16443416787) (lf 3375389) (lf 129205167038635)))) (node (node (node (lf 13355835527) (lf 8707709976289488486540) (lf 53332287348821) (lf 3506491)) (node (lf 792713258540826760) (lf 66524816023605) (lf 123709890863261) (lf 3391869)) (node (lf 50031738724379) (lf 106115557171361) (lf 129207784521898) (lf 1917034)) (node (lf 123705863954589) (lf 5436465227) (lf 1117027414004367540) (lf 123705863954589))) (node (node (lf 9597722763) (lf 1450033) (lf 136903762043033) (lf 3342663)) (node (lf 14161240211) (lf 1414163272303001626) (lf 123709823844512) (lf 128652524994576)) (node (lf 8043492070650799079562) (lf 118211393151111) (lf 925799) (lf 123158187999296)) (node (lf 8265006124671624773776) (lf 62127843434513) (lf 1711436585663037532) (lf 8265006124671624773776))) (node (node (lf 1171471) (lf 132503030849681) (lf 1558296054712582170) (lf 3539291)) (node (lf 47830836371463) (lf 68723570810909) (lf 127558852821158) (lf 102265050841116)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 132506990739632) (lf 123159932829786)) (node (lf 12416589993) (lf 120410953375891) (lf 3227907) (lf 12416589993))) (node (node (lf 113810124972175) (lf 3825639475) (lf 68725987057741) (lf 3309933)) (node (lf 101715094462613) (lf 1581231) (lf 1080992019110232232) (lf 128653464518686)) (node (lf 35736342749209) (lf 1053962173263995018) (lf 133605831098546) (lf 138554169589866)) (node (lf 837765199746654346) (lf 14564368533) (lf 3440927) (lf 837765199746654346))))) (node (node (node (node (lf 1204359) (lf 3288702989) (lf 1540279456911474758) (lf 3227941)) (node (lf 113811198697607) (lf 12685058227) (lf 123709890977997) (lf 3277173)) (node (lf 101715631349897) (lf 105565599940766) (lf 7315742763) (lf 123156980039726)) (node (lf 18143888220177) (lf 6241787981) (lf 139104933028083) (lf 18143888220177))) (node (node (lf 84122371432583) (lf 97318524510375) (lf 66526963769429) (lf 3440961)) (node (lf 1812127763) (lf 106115288703129) (lf 8265136760400524181660) (lf 3383707)) (node (lf 87421711769747) (lf 1745097) (lf 132507057873101) (lf 105565599039546)) (node (lf 88521223381137) (lf 5302181903) (lf 1693419988130267224) (lf 88521223381137))) (node (node (lf 13624270987) (lf 35737416605713) (lf 123709622395033) (lf 3162451)) (node (lf 46731190542357) (lf 103916399648923) (lf 194620672491619) (lf 86871619387416)) (node (lf 86322065875085) (lf 1035941177416278150) (lf 876591) (lf 117661569302606)) (node (lf 12081004712) (lf 63228026216531) (lf 139104664527037) (lf 12081004712))) (node (node (lf 43433863553039) (lf 132504104607913) (lf 120960977551514) (lf 3408225)) (node (lf 118208171548823) (lf 139100906021037) (lf 1908841) (lf 126454307012636)) (node (lf 1288047087694561294) (lf 120410416455883) (lf 1666395641519816786) (lf 126458870415456)) (node (lf 15637749897) (lf 1089988771796639890) (lf 3514795) (lf 15637749897)))) (node (node (node (lf 4764917767) (lf 11879686315) (lf 119311441748119) (lf 3326251)) (node (lf 44533509398543) (lf 12416622741) (lf 121510733455517) (lf 3424633)) (node (lf 7969822190145161576596) (lf 1441187618913386528) (lf 130307900334251) (lf 1523770)) (node (lf 53328528777233) (lf 14832738507) (lf 139104664576181) (lf 53328528777233))) (node (node (lf 900812294652502150) (lf 97318524477583) (lf 136903762043093) (lf 3178821)) (node (lf 5570453523) (lf 136902151184553) (lf 9298167940976408625308) (lf 95667175669776)) (node (lf 120407060603019) (lf 56630151028807) (lf 130307900154029) (lf 123157785346106)) (node (lf 123708011454621) (lf 13893157006) (lf 136905641238713) (lf 123708011454621))) (node (node (lf 42333143965709) (lf 62126769446929) (lf 8265118743802991411352) (lf 3424599)) (node (lf 99516339658901) (lf 1548349) (lf 16242262243) (lf 113259898847256)) (node (lf 121506572181645) (lf 7047094345) (lf 1974385) (lf 128656685744206)) (node (lf 95668787273862) (lf 120410953392339) (lf 139104597409980) (lf 95668787273862))) (node (node (lf 81605370723237347941498886) (lf 1466419) (lf 68725987057755) (lf 3539297)) (node (lf 711652314142883974) (lf 106115557073053) (lf 132506789404873) (lf 138548935098396)) (node (lf 720663361889681550) (lf 129206375243915) (lf 134706483716307) (lf 128658296356966)) (node (lf 58827831861259) (lf 5973385237) (lf 3227925) (lf 58827831861259)))) (node (node (node (lf 13355786375) (lf 15906250925) (lf 118761685827734) (lf 3211577)) (node (lf 97316510998665) (lf 16443154581) (lf 139103322218709) (lf 3187075)) (node (lf 1269787) (lf 12953526449) (lf 1062978719843958954) (lf 1785946)) (node (lf 53330676293657) (lf 14832738445) (lf 136905641074869) (lf 53330676293657))) (node (node (lf 5033287691) (lf 11745452175) (lf 123709622509721) (lf 3293509)) (node (lf 12013723795) (lf 1116998273120764072) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 120409073868947) (lf 127007486189767) (lf 1135037413930401964) (lf 138550948364346)) (node (lf 123708011454609) (lf 62127843434569) (lf 136905573990584) (lf 123708011454609))) (node (node (lf 112710479126669) (lf 132503030849705) (lf 51133398278171) (lf 3391835)) (node (lf 1237015) (lf 68723570860061) (lf 128108608643239) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 7583965233) (lf 126458199326806)) (node (lf 11879653543) (lf 120410819158163) (lf 3162371) (lf 11879653543))) (node (node (lf 87420906365063) (lf 133602810945683) (lf 51133398229021) (lf 3309929)) (node (lf 31337759285257) (lf 139100905906333) (lf 136905372803273) (lf 119857371365406)) (node (lf 35736342749213) (lf 129207314768011) (lf 134156727894194) (lf 131957099724906)) (node (lf 129205167055019) (lf 14295916693) (lf 3391773) (lf 129205167055019)))) (node (node (node (lf 11208417415) (lf 1433647) (lf 53332287348809) (lf 3522875)) (node (lf 792721505079378060) (lf 66524816023593) (lf 139103322218653) (lf 3416479)) (node (lf 32437673615379) (lf 869298094524989600) (lf 1941613) (lf 1966192)) (node (lf 88521357598865) (lf 5436465223) (lf 1135041812513849524) (lf 88521357598865))) (node (node (lf 10403029131) (lf 35737416622125) (lf 136904298930389) (lf 3375433)) (node (lf 14161436819) (lf 1414163272302936090) (lf 15101296800) (lf 131951059927056)) (node (lf 8043618172539877081226) (lf 127007486173319) (lf 925775) (lf 126456722931776)) (node (lf 160532187676712) (lf 53331750363153) (lf 1711436585663037500) (lf 160532187676712))) (node (node (lf 17043571204107) (lf 106114751766673) (lf 1558295504352788506) (lf 3244381)) (node (lf 10256777027746147745798) (lf 68723570745373) (lf 1044962122311188646) (lf 105563585773596)) (node (lf 1302559) (lf 1044953874296258696) (lf 16175169712) (lf 126458467762266)) (node (lf 11879653513) (lf 133605092909203) (lf 3285391) (lf 11879653513))) (node (node (lf 113811198713999) (lf 4094074931) (lf 68725987057693) (lf 3285391)) (node (lf 101715631349911) (lf 1581215) (lf 1117020816129196200) (lf 131951999451166)) (node (lf 53328528793625) (lf 1679437) (lf 2007157) (lf 133057014022256)) (node (lf 1053937981860438154) (lf 16443482325) (lf 3490079) (lf 1053937981860438154))))) (node (node (node (node (lf 1204363) (lf 7315267629) (lf 1540279456911474710) (lf 3309861)) (node (lf 113811198828687) (lf 12148170901) (lf 139103322218715) (lf 3252619)) (node (lf 119309428007049) (lf 1581121) (lf 59930564976683) (lf 126455514972206)) (node (lf 35736342732825) (lf 7315529805) (lf 136905641320661) (lf 35736342732825))) (node (node (lf 92919001391241) (lf 11879702699) (lf 66526963769417) (lf 3506497)) (node (lf 3422740499) (lf 136902151184565) (lf 9298167940976811344028) (lf 83572547584016)) (node (lf 87421711769739) (lf 1745101) (lf 132507057873069) (lf 113262180548666)) (node (lf 123705863938201) (lf 113813078204559) (lf 1693419988130136120) (lf 123705863938201))) (node (node (lf 11476885643) (lf 62126769446957) (lf 136904298930329) (lf 3277139)) (node (lf 10182981059645553156114) (lf 12550824107) (lf 133606435250403) (lf 1245208)) (node (lf 121506572230805) (lf 1035945575462789254) (lf 843855) (lf 119860592590926)) (node (lf 127005338443943) (lf 63228026183699) (lf 139104664395965) (lf 127005338443943))) (node (node (lf 43432789794827) (lf 132503030800529) (lf 120410617757850) (lf 3440993)) (node (lf 118207768879239) (lf 139100906021021) (lf 62129454243913) (lf 128653330300956)) (node (lf 88521357582479) (lf 129206509478091) (lf 1666395641519816754) (lf 128657893703776)) (node (lf 1400875) (lf 1089990970819895442) (lf 3547567) (lf 1400875)))) (node (node (node (lf 9597689991) (lf 12684992683) (lf 118211661586583) (lf 3211569)) (node (lf 79724190736521) (lf 16443187381) (lf 139103053766861) (lf 3449251)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 130307900137643) (lf 1572928)) (node (lf 53330676293661) (lf 15906480331) (lf 134706483601589) (lf 53330676293661))) (node (node (lf 1138699) (lf 11879702671) (lf 119311441764505) (lf 3195205)) (node (lf 10403094675) (lf 136902151184537) (lf 1843297) (lf 1179664)) (node (lf 120409073885339) (lf 56630687948871) (lf 139104396091597) (lf 126456320278586)) (node (lf 106113677861009) (lf 113813011087502) (lf 136905641107641) (lf 106113677861009))) (node (node (lf 86321394720907) (lf 91882494582086001678942224) (lf 9150562459341049888920) (lf 3490135)) (node (lf 117108525703317) (lf 35738222026797) (lf 1892455) (lf 123155503644696)) (node (lf 121508719730837) (lf 99135754527527676485877768) (lf 7584194609) (lf 131955220676686)) (node (lf 126455112851590) (lf 133605092925651) (lf 139104597278908) (lf 126455112851590))) (node (node (lf 87420906365067) (lf 1378133375302656018) (lf 53332555816989) (lf 3162467)) (node (lf 963853893275631750) (lf 139101174472877) (lf 132506789404841) (lf 1294366)) (node (lf 1318945) (lf 129207314800843) (lf 134706483585203) (lf 131956831289446)) (node (lf 10994736874783114616842) (lf 14564368595) (lf 3211543) (lf 10994736874783114616842)))) (node (node (node (lf 10134610055) (lf 15906349229) (lf 118211594469526) (lf 3359035)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 123709890928797) (lf 3219847)) (node (lf 32437673631771) (lf 12953526433) (lf 129758144315562) (lf 1835104)) (node (lf 53330676293649) (lf 15906480269) (lf 139104664330421) (lf 53330676293649))) (node (node (lf 5033385995) (lf 11745419407) (lf 136903762043081) (lf 3342661)) (node (lf 14161207443) (lf 1531963) (lf 1585320401054597152) (lf 123154966773776)) (node (lf 120409073868939) (lf 127008023060679) (lf 1135039063399170220) (lf 113262583201856)) (node (lf 7084274890716363292816) (lf 62128917192783) (lf 136904768684216) (lf 7084274890716363292816))) (node (node (lf 112711552966797) (lf 106114751783057) (lf 1558296054712647754) (lf 3440987)) (node (lf 47830836387863) (lf 68723839311925) (lf 128108608413863) (lf 86871887822876)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 132507057856689) (lf 128657222615126)) (node (lf 12416524455) (lf 133604958691475) (lf 3187075) (lf 12416524455))) (node (node (lf 113809185431687) (lf 133603213598867) (lf 68725718605853) (lf 3178861)) (node (lf 84628054252196339615170568) (lf 7084401006900703232156) (lf 136905372803241) (lf 123155906297886)) (node (lf 53328528793629) (lf 1053962173398221003) (lf 134156727763122) (lf 133056611369066)) (node (lf 129204361715851) (lf 14832836821) (lf 3359007) (lf 129204361715851)))) (node (node (node (lf 13355901063) (lf 3288719403) (lf 66526963769431) (lf 3350935)) (node (lf 792721505079378056) (lf 66524816023577) (lf 139103053717661) (lf 3441021)) (node (lf 32437673615371) (lf 630857) (lf 68727060930667) (lf 1982578)) (node (lf 123705863954585) (lf 5436465167) (lf 1135043461982617780) (lf 123705863954585))) (node (node (lf 13624254603) (lf 35737416622097) (lf 123709622493337) (lf 3162443)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 15101264032) (lf 136349106503696)) (node (lf 1286173) (lf 127008023044231) (lf 925743) (lf 128655746220096)) (node (lf 1417385) (lf 62128917192721) (lf 1711436585662906428) (lf 1417385))) (node (node (lf 17043571204103) (lf 132504104607917) (lf 121510733439179) (lf 3277149)) (node (lf 87421443301523) (lf 103916399665309) (lf 1044962122311188646) (lf 113260167282716)) (node (lf 18144022454295) (lf 1663051) (lf 16175136944) (lf 128657491050586)) (node (lf 15637815465) (lf 133605361344659) (lf 3293443) (lf 15637815465))) (node (node (lf 113810124955787) (lf 7852171315) (lf 105181121517887267174711324) (lf 3359091)) (node (lf 101715094462601) (lf 1532079) (lf 1117024664621220008) (lf 138549069316126)) (node (lf 35736342749201) (lf 5436448843) (lf 68727597867123) (lf 136355548954736)) (node (lf 1053944578930204810) (lf 14832803989) (lf 3522847) (lf 1053944578930204810))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90e121824d0e05 0x90c35682410d61 0x14ec29e874a8487 0x1dbc29f87068d5b) (w 0x14ec2a4870a8e07 0x1a942fb47038e06 0x18823c1c6210e0f 0x48c0b047858d4a)) (q (w 0x1e2603e83aa8f0f 0x189a314c5e70c51 0x17f62fe830f0bca 0x18943c5c68f0d19) (w 0x1e3e26384d88f1b 0x199a21cc4390651 0x1a3634687918d1e 0x198a3c9c183096d))) (q (q (w 0x1a9430b47958e0e 0x11823cbc6630c2f 0x76427f479986de 0x1e7600b83ac8f37) (w 0x17fa3cfc3690651 0x15b428845ff8bce 0x1e8e09181628f43 0x5fc35b47a58306)) (q (w 0x9dc00447a78306 0x184634a86108f53 0x9c60de82710c02 0x9e23d5c2d30611) (w 0x185c31047ad8506 0x1ec629185588f5f 0x14422f6c6870bd9 0x18cc19047b38a46)))) (q (q (q (w 0xa940e245dd8bba 0x1ed622284be8c67 0x1ede34d869d0cc9 0x1ee638080870e21) (w 0x19a23ddc5e90d31 0x1ef631386698cd6 0xbac0e247bf896a 0x17de3dd85f685d7)) (q (w 0x188a3ddc7950969 0xc343e0c69b0d3a 0x1f1635286528f87 0x179430d47c78cc6) (w 0x186634e86188bcb 0x179432c47c98bf2 0x1f2e3e286988bcb 0x49609281270011))) (q (q (w 0x12f23e6c3390751 0x111421f83290932 0x125419447cf897e 0xaac31947d18932) (w 0x123c1b284648c67 0x10e621784388fa7 0x223eac3d90821 0x1e342d347d780fe)) (q (w 0x1f6e13682ba8fb3 0x12f23eec0b301e1 0x1a3c32647df890e 0x10243f0c5fb0d1f) (w 0x1f9635286488fc7 0x1c823f3c48f0651 0x1fa638b8713083e 0x1a6a3f5c7e50cc5))))) (q (q (q (q (w 0x10ec2da469b8d3a 0x1fbe0ec81c48fdb 0xc82324c7850c91 0x178c304462d8c5a) (w 0xa0431b85e3837a 0xdc423242818642 0x1e162c285b48c13 0x1c32301c6030379)) (q (w 0x1ef418647f18602 0x7d60fa85168fe7 0x144a3fac5850ae9 0x1a7432a47f7898e) (w 0x11643fdc64b0ff3 0x1ffe3e884b88ffb 0x1572400c5850b61 0x53c06948038a5e))) (q (q (w 0x222069c29107fe 0x20161d683a9008a 0x1bca403c7e302c9 0x1bb2404c6f90a8e) (w 0x592405c2d305a2 0x151c3aa480d8bfa 0x14b428a47458e8a 0x104a28ac36703e2)) (q (w 0x157a217c42f07a2 0x1b92296c1d503b2 0x203e39786f9022e 0x1c2a408c3570abd) (w 0x1c22409c7750a8a 0x1c26409853f0a72 0x1c1638285450ecd 0x204e10782170a2d)))) (q (q (q (w 0xaf240ac33d0759 0x19fa40bc2d503d6 0x1a96310867f8d4a 0xad240cc4fd0abd) (w 0x9aa40dc1bf0386 0x1f04185481d83b6 0x1f5e04187d6903f 0xc2a410c20d0389)) (q (w 0x1a7434048238c42 0x209611d855c8d03 0x2413c6210619 0xeb22eac5d70baa) (w 0xfc425645d7803e 0x20ae3d7830a9053 0x223d7c7af0579 0x179c30e482d8166))) (q (q (w 0x187628e85c08bcf 0xeba417c6170d31 0x148c289483186de 0x20d61b787149067) (w 0x1f9a41bc5230b95 0x4d423147e78916 0x174414985ca9073 0x172c149859a9077)) (q (w 0xa1413c483d8ba2 0x38c06f8008907f 0x210e27685589083 0x1742422c51d0ab1) (w 0x1a54322484787fa 0x18fe34a863e8c8b 0x904385823f0d79 0x147c2e0470b843a)))))) (q (q (q (q (q (w 0x212e19a83ac9093 0x213621883330829 0xca2427c3d908cd 0x121419448518666) (w 0x215616a86dc90a7 0x215e00e8021082d 0xeaa42cc3f70651 0xccc1d4485b810e)) (q (w 0x217e1b2832890bb 0x15642ae81df09f9 0x10ac218832890c3 0x219610982f690c7) (w 0x12f2433c33b082d 0x110c19448698336 0x21b61a8832890d7 0xca2437c51d1049))) (q (q (w 0xa3c2ce487187e2 0x214a439c5b10b6e 0x78c27d48758906 0x170243bc5b10b6a) (w 0x7122f4c5e90d32 0xb342e8487983b6 0x21f61fc85ca90f7 0x12ca43fc3510685)) (q (w 0xc9c25447f38fe6 0xefc25b44a7894e 0x22061ec84128953 0xea2441c3fd0ae5) (w 0x78c2da488586de 0xd4420948878b62 0x1843574889882e 0x119c1c684629117)))) (q (q (q (w 0x223e06b8160911b 0x58a448c69d0bf1 0xb4c0bf82bb0f92 0x224e26385728f93) (w 0x14d23ecc7d90615 0x17a432948958726 0xd5401645e988ae 0x13ac2af4653802a)) (q (w 0x10243f584b6912f 0x226e16987229133 0x1e1c32ac8910ca9 0xca2448c12308b6) (w 0x157a44ec445087e 0x16a444fc23b09ca 0x21aa450c29f061e 0x85444a486b887a))) (q (q (w 0x12da44ac55f0ab2 0x22960b188a38f2a 0x582453c0630772 0x10843f148a9822e) (w 0x1b0a3f1c88f01ae 0xb2455c6a702e6 0x3e050809d001e 0xeaa016c339082d)) (q (w 0x1c3a456c0490082 0x1f1c25948af8306 0x1a0a459c4591163 0x1a0e32c85650cd6) (w 0xd8c2f0861f0c85 0x14a428848b58002 0x73245cc367116f 0x22ee26c84e303b2))))) (q (q (q (q (w 0x193632687910965 0x1e4620387e102c9 0x12da451c8a302c1 0x8440fd43b38766) (w 0x18de31b8320917b 0x193a45fc7c10b81 0x1c0fd464f8cd6 0x7c20948c184f2)) (q (w 0x6c1d448c38822 0xb5415d48c58756 0x230c1a28410918f 0xea446283469193) (w 0x23363ca81629197 0x10cc25c48cf896a 0x234e3e384b491a3 0x101a46ac3930971))) (q (q (w 0x16da46bc6670d1e 0x236627984db03ae 0x712318c6310641 0x841a148db8552) (w 0x237e26c88dd89b6 0x138a470c33d09c5 0x9e23cdc4d90f36 0x13ac2d842c38586)) (q (w 0x23961af88ca91c7 0x13ea473c5850b95 0xd9c46548e983be 0xdac242846091d7) (w 0x23be2be85be91db 0xc82478c12308b5 0xa242cf46358c6a 0x2322479c5730af6)))) (q (q (q (w 0x8340fd48f58866 0x23e627b81c491ef 0x196247dc4410b69 0x4dc23346598cd6) (w 0x7ec0e182788cd7 0x23fe24585ca91fb 0xaea480c42b1191 0x48c25987978f2e)) (q (w 0x12c1bc49038306 0x172a482c5130a22 0x12fa483c58b092a 0x1692484c4bd07ee) (w 0x2d4004490b89ca 0x243e19c8410921b 0x16fa488c90d0825 0x13ac2ac4913905e))) (q (q (w 0x245e0318162922b 0x10ba48cc171111d 0x177c000442f81c2 0x17862f080008bbf) (w 0x22ecc5d90001 0x18040de40018bb6 0x180630281bc8bb7 0xc820dec6070379)) (q (w 0x18f41a743218c5e 0x17d634e85f4869f 0x19ba2f8c62b0be1 0x1a5c2ec46058d2a) (w 0x180e34b86028bb3 0x2190c6970641 0x1a1c30040018d0e 0x181e34386308c03))))))) (q (q (q (q (q (q (w 0x177a315c67d0c81 0x198431a45df8cc2 0x183630f860c8c5f 0x1782309c61f0c25) (w 0x60445345e18c3e 0x18c60be87e28c3f 0xea231ac38d0971 0xb1c47e463d8656)) (q (w 0xcfc1f14641817a 0x2062330c0bd0012 0x19be29a8215037e 0xc2a33ec11b118d) (w 0xe4c2ae468785a2 0x1a5e14f830e8d2b 0x1a7612f82650389 0x220a3f1c52f10c1))) (q (q (w 0xfcc2bd481987e2 0x14c40e248838aea 0x231e3fd845c914f 0xea447ec04506f5) (w 0x85429a491b875a 0x173a48ec5590abe 0x3642f0491f907e 0x116a490c16501b6)) (q (w 0x11dc08d85c10f96 0x161c471492385aa 0xb4c14f830a924b 0x24a621188a0924f) (w 0xf8a495c8bf0619 0x2f41f1492d816e 0x126c0d584bc925f 0x17042fb81629263)))) (q (q (q (w 0xc3c3c685a88bef 0x156411d84e51267 0xf042bb49358aba 0x223a49cc26d126f) (w 0x13ac44a493b8232 0x147411d892a927b 0x24ae27585590abe 0xc2a492c43d1249)) (q (w 0x1f2c22c493f8c52 0x11643fd84069283 0x250e1e2842301ae 0x251628f83610bd1) (w 0xab615382ad0389 0xb5408d89410b7d 0xc1a383ac9283 0x232c1bd8947808a))) (q (q (w 0x19f42b184589293 0x1e0c185467d8b7e 0xb643e185be9297 0x14da3e1c57f08ee) (w 0x253e28d894d8422 0x254603a806f0011 0x108c06b81790f21 0x2556291890492a7)) (q (w 0x1014268c4d10ac9 0x25661b7846492af 0x1c1c3c586211141 0x11dc4a0495b8bf6) (w 0x257617481c49283 0x104a4afc28b0389 0x46c33e49618782 0x11dc22c467d88ee))))) (q (q (q (q (w 0xa4c2e849638232 0x1a0e341845692cb 0x14424b3c01b082d 0x63c3f94969871a) (w 0x10141ce84b092d7 0x195c3fc868f0cca 0x1fae3f5840492db 0x115c1cd83a10962)) (q (w 0x74c274496d92da 0x25b61e2896c89d3 0x25be24f84a10651 0xfdc43e49718ba2) (w 0xf9a4b9c83d10fb 0x25d620a8411016e 0x16ec2df82090a41 0x25e633c852092ef))) (q (q (w 0xcdc4bdc4ed09b1 0x16ec272884492fb 0xf0422c497f8b4a 0x260e00e81cc9303) (w 0x25f24c2c33709b1 0xd4c2ac497d898e 0x2626134855e930f 0x14424c5c4c711e5)) (q (w 0xf3c2b9498d898e 0x16342ba498f8b16 0x102405483ca9323 0x13a42d343cb880a) (w 0x2dc00444e98b4a 0x265617981c49327 0x11fe303865d08fd 0x159c2b280ad0791)))) (q (q (q (w 0x14941b58510815b 0x181e1c880988793 0x104232ec523130d 0x1edc2594997866e) (w 0x1ef425949998b7e 0x19ec4bb47bd8616 0x7540e6467b8c5e 0x267614481c49337)) (q (w 0x136a4cfc28904f1 0x12ca4d0c4e306a6 0xb444b548d791ae 0x26341c6890492d7) (w 0xcfc20a49a3898e 0x269e4c38410934b 0x1ec24d4c7bb02c1 0x148c4d389ab86ae))) (q (q (w 0x26b60eb81c4934f 0x224d7c56d0b99 0x24124d8c0e701c2 0x2ec1f249af935e) (w 0xdac47689b388ca 0x732476c327090a 0x35c20449b58042 0xc9419b8974936f)) (q (w 0xc8c276891c9373 0x258606a89609377 0x25fe34d878b12fd 0x132a4dec9ab097d) (w 0x148c3d8890509da 0x270627687b0937f 0xca24b0c96108b1 0x2532246c491091a)))))) (q (q (q (q (q (w 0x1246288851b0726 0x182e300860b03dd 0x172a4a6c0eb1349 0x26d426c49c38a5e) (w 0x271646c89b589b6 0x14424e3c5250ab1 0x10b419449c98a4a 0x13c426c49cb886e)) (q (w 0x26162788984939b 0x237e26c835111bd 0x112622484410651 0x13ac47183fd10e5) (w 0xc9427a8872939f 0x274643888c890e7 0x16da4d9c9b308c1 0x13ac4e249d3855e))) (q (q (w 0x275e169830a93ab 0xc324ecc12b08c5 0xdac45b49db85a6 0x164c17085ce916f) (w 0x5f406b889893bb 0x25864b0816093bf 0x7124f0c2930b39 0x17424f1c52711b2)) (q (w 0x279e29589e585ea 0x13dc2ad81db0b6d 0x164c0e249e98a46 0x27b6106826a93d7) (w 0x1fca4f7c4d30a21 0xb3c2ed49f185a6 0x207e40f85be93e7 0x24aa4fac3df0af5)))) (q (q (q (w 0xe3c23049f785a6 0xbb44ae49f98726 0x25760e0827885db 0x11b434c88450b75) (w 0x27ee29885cc908b 0x24be2b9892f0ae9 0x27124c2c4c71309 0xd7c31e49fd898e)) (q (w 0x19f616a867c8c7b 0x1f14202863d08ad 0xd44465463d8fca 0xfbc3cc49ff8752) (w 0x280e1b383289403 0x22d431d831f0661 0x3401b80a50bc2 0x101c202845708b2))) (q (q (w 0x93c301860e806f 0xcec3ce8414814b 0x1dc0398008849f 0x18b431f8362863f) (w 0x15ac13f85828c1f 0x1644194427f8aca 0x160e29585cc8ad7 0x9fa31fc48d08c9)) (q (w 0x34198427f8d0a 0x20f2198c407080a 0xda342c3290a52 0x242c4224037878a) (w 0x19944bf8666908b 0x25d2502c4b312ff 0xeaa503c3250666 0x282e28d8a098086))))) (q (q (q (q (w 0x1a244224a0d86e6 0x1f9433f8956908b 0x255e1e2857f108a 0xea2500c3f71401) (w 0x154c1874a0f866a 0xd9c4e445538b52 0x28462bf85be9393 0x18e2346c68d0965)) (q (w 0xbbc1754a138642 0x285619284a485d7 0x92e123824b0bc5 0x9c22f1c3c50c79) (w 0xd7c1d5463d84f6 0x28662c481c4942f 0x118a50dc38d10b1 0xeaa50ec5770172))) (q (q (w 0x161c2b94a1f86e6 0x119a511c3cf1443 0xeaa09ac3df026a 0xe3c2ac4a2586ce) (w 0x28a627587cd144f 0x104a515c3670751 0x13ac4fe4a2d87ba 0x23ae19188ea93fb)) (q (w 0xca2517c0b50f59 0x28c629189ab10fa 0xeb2519c1db0abd 0x23f619c87cd11fa) (w 0x28d619183270895 0x21841d5838f0cdd 0x289e513891c8cdf 0xda51bc38d10e1)))) (q (q (q (w 0x12cc33187e50f8a 0x28ee19583ac9473 0x26d251ec33d075d 0xf7c4ec4a3f89d6) (w 0x105405b890e93b3 0x7644c14a418672 0x1e6a4c1c4d9082a 0x71226cc4d906ae)) (q (w 0x14bc41e4a43851e 0xac42db4a45864e 0xcd44e64a4789e6 0x29261ee8278939b) (w 0x1012525c3c5080d 0xdc40044a4d878a 0x29462bf87d8949f 0x294e06b83c50f21))) (q (q (w 0x26ca52ac5e50579 0xccc2084a57890a 0xd444d5891a94b3 0x164c2da4a5b8646) (w 0xbac1c985cc94bb 0xd5c27b85ab0652 0x14bc2b54a5f87ee 0x13dc17585d10b9e)) (q (w 0xff4194456b89ea 0x12f422187d094c3 0xc5c2db4a63897e 0xca41c98558862f) (w 0x299e29882ac94cb 0x15aa534c4870971 0x9740e2456b94be 0x22b4416425d84c6)))))))) (q (q (q (q (q (q (q (w 0x297e1c8805884c7 0x1e6a535c11b08b1 0x744c9479b898e 0x1c541b7871a803b) (w 0x29b62b9871e9327 0x1b62537c3d90e3d 0x11b4237872305ce 0x1c6c2a1871094e3)) (q (w 0x29d62a5871094e7 0x27c253bc2d30e19 0xfb414049f188da 0x5040e882050712) (w 0x15dc38f42058286 0x14f429f87b88503 0xfb614f87208713 0xc323dcc0e50d8d))) (q (q (w 0x1efc4ed4a7985a2 0x10a43dc47bf88da 0x1ee625787210fd2 0x1c8a53dc4c70a35) (w 0xeb43884a7d85b2 0x2a0645f89da94ff 0x2a0e2be857f0501 0x1ef6214829f0f79)) (q (w 0xb7e17182df0389 0xb8e08e811f0bc1 0xb5e14d82d70615 0x2a1616987af13b5) (w 0xca2428c8510829 0x12e4543c49b092e 0x25ae237896a9513 0x1b62545c3670f11)))) (q (q (q (w 0x126c24c8a7d94fa 0x14f41c48a7e951b 0x11cc2388a128713 0x1f143f280370662) (w 0x8ac4084037878a 0x151c38c835109c2 0x14f438e854b0e02 0x8ac270447186ae)) (q (w 0x14fc11b87009427 0x64116899a951f 0x157c547871c845b 0xeb438c84e1045a) (w 0xd441ab84710e22 0xeb4117855e9337 0x11c4388835106ae 0x1524380853b0e3a))) (q (q (w 0x8dc27144719336 0x1c442a28701075a 0x1c6c2a087190a86 0x287448d499b899a) (w 0xc9c1fb83f907de 0x2a3e117855c943b 0x266c50e8329071e 0xeb402280850012)) (q (w 0x151438084710752 0x150c38885390e3a 0x11b4502499b8e36 0x11bc4594a058afe) (w 0x132c4b48836943b 0x148c51884eb0b56 0x89c3804a918f62 0x132c2a485131527))))) (q (q (q (q (w 0x15642ae84eb0e32 0x1bbc03d86ae952b 0x198c259817d0326 0x25b438883ad0bc6) (w 0x1c5c363871308da 0x149443584491396 0x10645488723152a 0xda54bc71f1336)) (q (w 0x2114236895712da 0x262438740378afe 0x1b1c0c981950d5e 0xd3401b87130872) (w 0x1a7c3c585a509ca 0x28144bf85bb0962 0xde2bf841908da 0x293422b83a10e21))) (q (q (w 0x1a643f287c50bc6 0x29fa1d0c3c50b76 0x1bbc529805b00c6 0x1b640d5819b0d5e) (w 0x1c4c0b783a108ee 0x227443184bd0d8e 0xfdc2bf80370e2e 0x149429183290e46)) (q (w 0x140423884190a3a 0x1bba1d0c71f1336 0x48438b86d910d2 0x1174234846d08ee) (w 0x19c41af85df08ae 0x130c26280a70a22 0x101c2b28569001a 0x3628083c5149a)))) (q (q (q (w 0x5bc36386970e1d 0x1b6425e8435035a 0x11a423684770e2e 0x8c06380f6814f) (w 0x180406a867d0542 0x9f420b867b04de 0x159c1e083c70786 0x18442f684c50aca)) (q (w 0x25dc33b86790c0a 0x218c21a837d0d8e 0x16fc2dd82090832 0x9a438740238afe) (w 0x9bc1de82d30d5e 0xf1c1e1827d0cf6 0x184426285650ace 0xe1c4bb86770c0a))) (q (q (w 0x16fc01187170962 0x3438980a70b76 0x1f1433f869b0cd2 0x18a42f885e70fca) (w 0x1a4c344868b0d22 0x140420c857f0b4a 0x139438f854d1336 0x133c2ae823b0ab2)) (q (w 0x2a5c39083a110c2 0x152c549400d88e2 0xe341d485170e22 0x343918a31148a) (w 0x2a5c39083a10aba 0x151c388400d9336 0x1c340bf89da8047 0x29e18182ff0dde)))))) (q (q (q (q (q (w 0x96412d870f0d5e 0x152c380855d0476 0xbfc53b870e818f 0x31c28e85bd05f6) (w 0x1a4c34586290d36 0x1c0420c857f0b4a 0x2912063c4e50a96 0x157a07bca310fce)) (q (w 0x9f627582099426 0x3dc39180c70411 0x1c64380827d0e42 0x221438885470a96) (w 0x11c438f800d0e2a 0xfbc2b9400d9336 0x142c2ae40f787f2 0xfe41f78573045e))) (q (q (w 0xea41d683670652 0x1c444cd800d08e2 0x1c642a487010a8e 0x9f62a587008413) (w 0x15743fb8711044a 0x3dc19485251392 0x3410484c709c6 0x1c42006c99b08e2)) (q (w 0x1c8a104c53d1456 0x1c1c43e8621014e 0x9340bf87a30a16 0x8dc387870d09c6) (w 0x14ec38c82fb05fe 0x1abc02d8a010e2a 0x1c4429f870100fa 0xeb41c486ef0a7a)))) (q (q (q (w 0x1c4410483290752 0x266c006871d0a7a 0x294c363400d88e2 0x1b1c44e87168413) (w 0xe1e18186ee8543 0x242a1c4c1230c3d 0xbec38743a18afe 0x1c021dec5a7053e)) (q (w 0x159e29f83c38606 0x3da2ddc07d0e01 0x2041d545e3898e 0x17c61f783e28bdb) (w 0x173a302c0f70e3d 0x247c48e4611850a 0x134c266857705fe 0x29341e288c68cf3))) (q (q (w 0x1bbc386871f0246 0x106418182ff01ee 0x19e433dc00d0656 0xfdc1af8007001a) (w 0x11c419483ef07f2 0x150438c85390e3a 0x1c6419c87130e36 0xdcc38a871b0a82)) (q (w 0x342f6837106d2 0x19f650f871a8cf3 0x1c840b784410411 0x159436c857f02a6) (w 0x192c3fc868112c6 0x280438a8a4d078a 0xca439183f707f6 0x131c29285230e3e))))) (q (q (q (q (w 0x11c450685170986 0x16c38d83730656 0x1fc377803b0082 0x1c6419c87130cfa) (w 0x152429f871d001a 0x106433c87010a8a 0x28c45488a448077 0x28e4234846d0e46)) (q (w 0x82638d84190e3e 0x1c6c1b98a090075 0xee33c87010a8a 0x19e637782fd0e1d) (w 0x1c3a33ec181032e 0x1a2e39086c7124e 0x10f421f81ad02de 0x157221fc3f7097a))) (q (q (w 0x1c042928517044e 0x1c6429d85490e3a 0x134c2ac469186ce 0x1a5e4e485250d27) (w 0x145c422c2350755 0x93432489da90d3 0x1c3c3868a4d02fe 0x1abc17d82ff0e2a)) (q (w 0xd9c1938a8b1366 0xcac263871f0e26 0xe4c34b871d0672 0x1ff2324c5290e46) (w 0x7123feca4d078a 0x11dc36c48c7838e 0x1924422851a9217 0xd9c42d86ef10d2)))) (q (q (q (w 0x1a5c38e853f0e02 0x192600684190d22 0x11b422b835f10d1 0x1b1c2bf83bc8d23) (w 0x1c5c435889d0e42 0x192c3fc83c50d22 0x1c5452687e50d12 0x3419584191402)) (q (w 0x1924194887d0e46 0xe842ac43bd88e2 0xe8620c886b0e42 0x115c2ac835f13dd) (w 0x1c741d0871708da 0xf141de87010a7e 0x1f94344864b0ff2 0x10645008715149a))) (q (q (w 0x21f4391800d0656 0xe8623886490652 0x14ec38e8a9510c1 0x1c7c23883a10e32) (w 0xeac1af867a877b 0xd1c2a4801b0e02 0x1c5400687190996 0x11c432483291402)) (q (w 0x5f4104467b8e26 0x10f422087170d8e 0x10fc309826e8413 0x1c5c262827b0ce6) (w 0xdc2b485650b4e 0x28c10487210afe 0x19ec267833d0012 0x18a4280803b0732))))))) (q (q (q (q (q (q (w 0x1f9434486810ca2 0x258c36c83bd0a3a 0x293432587f9078a 0xcac38f84190e26) (w 0xca45008715001a 0x22d201bc4710c92 0x28c23980db006a 0x1ff422e816102c6)) (q (w 0xcf408a816f0012 0x85c38c815902b6 0x1c7429b853b0432 0x16e44b186d9006e) (w 0xfdc280803b0732 0x19442ff83c507f6 0x1c54526864b0ff2 0x11c432483291402))) (q (q (w 0x34195871f0832 0x120201bc713077a 0x36c32f87870306 0xe41b188b50c56) (w 0x1ff422e82bd0702 0xbc4386870f0246 0x17fc1e2813f05ce 0x192c3fc86510bce)) (q (w 0xe61668723149a 0x1c5c44e89190d8d 0x1b6408c87fd08de 0xcf400480a30072) (w 0x173c38e853b0e32 0x17fc01b87231462 0x10643898a4d0ca2 0xec1cc800d0656)))) (q (q (q (w 0xfe41fb83eb0a02 0x19241948a010e2a 0x1ef201bc71f08e2 0x1c3c386846d05a6) (w 0x28c417d82ff0e46 0x15240be871d0e02 0x1c5c36387210a76 0x218c21c89cb0e32)) (q (w 0x1c5400680370672 0x11c432483291402 0x1c642a483c2806f 0x4fe00683390073) (w 0xe601b80390ddd 0x1c82104c037070d 0x11b42bf871710d6 0xe8428e85c10b7a))) (q (q (w 0xbf4386870f05a6 0x1c7451887230602 0xe410487010a7e 0x1c4c526864b0d36) (w 0x1c7c01b86ef027e 0x1c54006832b0832 0x11c432483291402 0x1c4c4db86c6806f)) (q (w 0xcac20c8863113a 0x11b44814039801a 0x186c32780390e2e 0x9b416981230576) (w 0x15dc377870f0e1a 0x106418182fb05fe 0x11c419483ef07f2 0x1704437830c827f))))) (q (q (q (q (w 0x28c409f87228413 0x14ec2a4871d0e02 0x1c5401b85e30e32 0x11c432483291402) (w 0x4fe12686ae806f 0x223a10cca570651 0x4c437780390fc2 0x12f4231816f022a)) (q (w 0x22741fb83ef0d8e 0xce438984710652 0x150438c833d0012 0xdc38d803b001a) (w 0x8641ef846084df 0x9bc1938365090a 0xcf4004833908e2 0xdc38d85410e32))) (q (q (w 0x214a10cc03b001a 0x15fc38f426f87ee 0x134c259857912fe 0x9ee391891d08fa) (w 0xe8626b85570471 0x6ec015828b0211 0x95412c825b038a 0x14c40ff83a10abe)) (q (w 0x1c8413d887d0b9e 0x18c40bb86c70892 0x2e43ee86ef0db2 0x118c08a81310256) (w 0x1514380832b0832 0xce438985390e3a 0x150438c833d0012 0x1c5c01d80370e36)))) (q (q (q (w 0xfec00683a70432 0xd9419483ef07f2 0xca41f7883908e2 0xcf4004847106ca) (w 0xdc38d85410e32 0x1182098c03b001a 0x4c40ddc4650176 0x150438c833d0012)) (q (w 0xec00680370e36 0x1f9c49e844a8263 0x11c410c813107ee 0x1c6419c85390e3a) (w 0x3401b871b0a82 0x1c1c54688268263 0x4640b981630e1e 0x16c357823b04b2))) (q (q (w 0xeac3c4855d0db2 0x1bbc48a844b0936 0xca41c9838d10b6 0x1514380847107ee) (w 0x1c6419c85390e3a 0x3401b871b0a82 0x15e210cc1310e2a 0x1c7c1e0857d04ea)) (q (w 0x1e2c52684050b4a 0x9ee31086250fca 0xb3416c85d10e45 0x94c0e2827b061a) (w 0x139427784d30476 0x9ee19585590aba 0x16c16c84770bed 0xe3c29783ab0e46)))))) (q (q (q (q (q (w 0x1b6408c827b0a3a 0x6cc0d386ef0e1e 0x113c25e819f02de 0x11c420c8327146a) (w 0x14e438e85450e02 0xcf400483390e26 0xdc38d85410e32 0x4c438a803b001a)) (q (w 0x24a213dc7210432 0x1f9436386290d12 0x1c7401c889d0ca2 0x1c6419c87130a72) (w 0x216c377800d0a82 0x1c04098803b06f6 0xe601b871b0a8a 0x14c40e282f30b9d))) (q (q (w 0x11b423787230db2 0x1f9452686048743 0x134c1d084b30cc6 0x8ec1d0c55f09de) (w 0x1c741958419061a 0x1c6419c87130a72 0x3401b871b0a82 0xfe410c81310e2a)) (q (w 0x9dc15d870c874f 0x1c7c22a857704da 0x19a452684050966 0x188431386170fca) (w 0xc341d38824877b 0x106401c8717077a 0x1c4c29c871d0656 0x1c6419e80090672)))) (q (q (q (w 0x3401b871b0a82 0xfe409887150076 0xe9e238832907de 0x1c7419584190741) (w 0x1c6419c87130a72 0x3401b871b0a82 0xfe410c81310e2a 0x94c2e785348743)) (q (w 0xca41fc82190742 0x1c0429c871d08e2 0xe8601b871b0a8a 0x28141dec2750e3d) (w 0xa6439181c5052e 0x24d42e984ef04a6 0xb341d085590aba 0x106401c83a70e2e))) (q (q (w 0x4c438a833d0012 0xca41fc83fb0432 0x1c6417d870f08e2 0x1c0429c871d0a82) (w 0xec01b871b0a8a 0x60c1504039801a 0xbec387803902f6 0x9ec1bd885b0dde)) (q (w 0x1c6c2a287010076 0xe63908131006e 0xe8213dc2fd0ddd 0x16cc38b828b032e) (w 0x2454297859310d6 0x1c3c1298255038a 0x157c12d86af04b2 0xe42a0871909d6))))) (q (q (q (q (w 0x14e438e85450e02 0x562150c0370e36 0x32c38686d90252 0x11344fb82cd05b2) (w 0x11c4257846d1256 0x1c5401d80090672 0x9540e282190262 0x1c8c129800d067a)) (q (w 0x1bbc0bf8397064e 0xa8448e838f10b6 0x1c3c12d86af122a 0x1c64275855f04b2) (w 0x151438080390a82 0xdc38d85390e3a 0x16c06b88068077 0x1c5c22383ab0d8e))) (q (q (w 0x216c377817f0076 0x1abc150891d071e 0x157c12c825b0e1e 0x1c4c01c84eb122a) (w 0x1c0438e87190672 0x1c6c2a285390a82 0x341958419006e 0xe64e3886a806f)) (q (w 0x151c38c85251229 0x150c38d853d0e3a 0x277a01dc0370e22 0xc0c35786ef0772) (w 0x1b1c389855f04b6 0x1c5c01d84491396 0xcac20c84eb0072 0x1c642a1871b001a)))) (q (q (q (w 0x1c0429e871d0a8e 0xee01b87110a96 0x12dc3368629014d 0x1c3c35783b9032e) (w 0x29e11d825904b6 0x10643d887230abe 0x14f438e85430e36 0xdc388854b0e02)) (q (w 0x224c063871e8197 0xec39085470e32 0x20dc39180cb07de 0x11c419483f707f2) (w 0x150c38d853d0e3a 0x2942063c0370e22 0x14942ae40cb85a6 0x150c38d853d0e3a))) (q (q (w 0x134c11385128253 0x4a405387230f62 0x152c38085470e32 0x1c6c29e871d0a4a) (w 0x1c44063800d0a86 0x144a053c419006e 0x1c6c00682270d26 0x1c742a387190a86)) (q (w 0x1c442a587010a7a 0x14f438e855d006e 0x32a006c0370e22 0x1c3c386817b053e) (w 0xc0c17d82ff0dde 0x1c8c2f186c70e3e 0x14942918329113a 0x1c840538717001a))))))))) (q (q (q (q (q (q (q (q (w 0x1c6438e87010076 0x151c29e854b0e36 0x11c401b87110a86 0x21c1d6400d8832) (w 0xee1f7892c806f 0x115a043c2550389 0x1012053c4b30f8e 0x2272063c45d0ff6)) (q (w 0x77432941299262 0x56a098c099013a 0x3a057c157015e 0x3e05081e506b6) (w 0x253a0acc1d9039d 0xca20e7c98d098e 0x178c46f821986ae 0x1ea44fa42a1898e))) (q (q (w 0x16242ba43a18012 0x84c2ae43a784e6 0x10fe1c98860887b 0x58a220c11b102d) (w 0xcd4194444b8232 0x22227c7d3089b 0x2241d544558082 0x115e3f384628113)) (q (w 0x76208801d0829 0x1152238c2530ab9 0xfdc2314455802e 0x1ebc18644738652) (w 0x15ec4cf85728903 0x104c1a883448a6b 0xf642bd4345882e 0x15cc144857a8ad3)))) (q (q (q (w 0x9e42bd457987b2 0x11ca2e9c3d90af2 0x62c1864473911a 0x32408645f785a2) (w 0x219c1f784148c27 0xcdc45d43ef8676 0x146c45e85108c57 0x104c44484728c93)) (q (w 0x193e19b832888e7 0x1292328c3391175 0x197e2e785cd0726 0x1052339c3390759) (w 0xaca33dc35706a6 0x16d4443828b0636 0x171e2e389e08637 0x6600c801b09c5))) (q (q (w 0xf9200dc3370829 0xd4c1d6469187e2 0x13ac26d4693923a 0x75c1fc85b28d2f) (w 0xfe626d89b5138a 0x1f423d7ca1b0979 0xd4c1a347bd866a 0x1f7627a85588fa7)) (q (w 0xb1c289852b0389 0x16d444387ad0506 0x117c4e5892e8ff7 0xb1c15f851b0b9e) (w 0xafe2c285730aea 0x8663d682190b65 0x15cc05e87fb057e 0x146215fc5850aea))))) (q (q (q (q (w 0x17341c682850586 0x1732161c5290b96 0xa0c0e2852b05ca 0x14662da88870f5a) (w 0xb0c28c80f7057d 0x16142ba8573017a 0x76c2af8536857f 0xd5c2d982b3037e)) (q (w 0xbe428984490652 0xafc10c82c7074e 0x3dc2ba8573017a 0x144c1c7851a8433) (w 0x1e0403187c88587 0x1af439986fd0e82 0x93454243a78e9e 0x1c9a28cc6b30ea6))) (q (q (w 0x14f438845378a7a 0x26c08a83a70b97 0x138c330865308ca 0x231400c81cb0606) (w 0x704136800903f6 0x2f416382790386 0x22ec20583428ca7 0x1f2600181f7141a)) (q (w 0x14dc387853d0a31 0x194c084816f074e 0xa1c3d681e704da 0x5404d88c5003e) (w 0x119408a8019044e 0x240e584e30cc2 0x9e40e181fb0606 0x7ec17d80bd058e)))) (q (q (q (w 0xe5c29284fb0f92 0x7041918393071e 0xb0c16382790386 0x138c27d4287817a) (w 0x102c11382310aba 0xdac1b6892f03f6 0x70c2d982870a22 0xb1c13c87ad0382)) (q (w 0xafc10c83230586 0x3dc2ba8573017a 0x19403586aa8433 0x1bcc03086b280cb) (w 0x1e9c377406580ca 0x45c36f42878e1e 0x144a1b5c7270de6 0xd0c45d43978a4e))) (q (q (w 0xeb21d3c3790006 0xdcc004833d0032 0x288c1e982ff074e 0xb0c1cb88770652) (w 0x7143d681f30a36 0x86444385b50506 0xe9e2ba8573017a 0x2f43d682ff0e05)) (q (w 0xe9c27885750ae6 0x7143d681f3072e 0x16c444385b50506 0x15d42b980bd0432) (w 0xe9e34685a68433 0x14660eb82830569 0x136a29bc4c709c5 0xfc41f14653898e)))))) (q (q (q (q (q (w 0x166e423859a8cc3 0x144a346c53108e1 0x16623d3c1f10a56 0xefc3a745998b36) (w 0x148c2ad459b8772 0x1fee24d84bc8f93 0x17323fec46d0e45 0x193452548078b0a)) (q (w 0x187634d861c8c9b 0x24da412c57b0e3d 0xc9425548398afa 0x211e25e88458646) (w 0x3b2429c2770e3d 0x71242dc4131186 0x149c28b48698422 0x21f60f8839690df))) (q (q (w 0x4b61ba812d08c9 0x12d2444c16f097d 0x206425c48bd876e 0xa408548df81ee) (w 0x6d60da84be9207 0x24662918965106d 0x173248fc4eb0ab5 0x1732493c59305c2)) (q (w 0xd8422d49298a46 0x192e34d864a9257 0x24b61ab83510f1d 0x26d2498c4f309b5) (w 0x24de0df81f109fe 0xd0e1a1800507c5 0xca24a7c4c7057d 0x4f24abc52509da)))) (q (q (q (w 0xdbc1d5413d8092 0x1c8421186c692cb 0x10441a988c892db 0xf0432c8a6a92ef) (w 0x25fe44e84be8cb3 0x104c2b980b5133d 0x262644180f7079e 0x157a349c3230d25)) (q (w 0x1fa4259499b89ee 0x18363068642933f 0x1c74321c53f0e01 0x95e13482571367) (w 0x1c7a3fdc7fb1139 0x14a42e849b79346 0x27863fb871e93bf 0x1c624f7c1e70a2d))) (q (q (w 0x1c0427589f58a92 0x284e29f871c940b 0xc5400685b7140a 0x26ca502c2fb0e02) (w 0x25fa34ec2fb0d3a 0x12fa4d9c4bd0936 0x3425f4a1f90c6 0xaa51ac3191447)) (q (w 0x33408940118022 0x295e24986d88057 0xd7c53bc3ab0e21 0x58c22d805b00d6) (w 0x19b433185ff0f8a 0x1c4451b83aa94ff 0x35402d806b0826 0x29da548c16102c6))))) (q (q (q (q (w 0xbec380805b00d6 0x1aba53bc2fd0dde 0x22f41dc871d04d2 0x15143074a93896a) (w 0x384004802f1526 0xf041bf84131186 0x17e43fc845908b6 0x109c21286c71522)) (q (w 0x12cc25a84290fd2 0x1c8417d870114fe 0x1c5c23482fd0dde 0xa5a017ca05146a) (w 0x16fc060826d0afa 0x186434d81410576 0x267a14bc2d50bea 0xa5c2fc86651522))) (q (q (w 0x12343f386d90e46 0xc4418a802f0e2a 0xbe438682fb0e02 0x11a417e86ef0d3a) (w 0xbe5028a350e2e 0x286c2598a771199 0xbf4377802f0832 0xbe51a871708d2)) (q (w 0x105440280b7063d 0xccc12783ad0822 0x2a4c20c87e90e22 0x11a417e82fb0966) (w 0xc7e5028a350e2e 0x1c4c08880d70d8d 0xeb4199835106aa 0x35402d806b0e22)))) (q (q (q (w 0x19b42ff816102c6 0x1c0418a802f063e 0xc6417e86ef05f6 0x1c4419a8884805f) (w 0x15142a587190e36 0x1b64246831f8a92 0xbc09181170e2a 0xbe438682fb0e02)) (q (w 0x284a017c2fd0dde 0x604357837f84d2 0x1c0451a8717005e 0xbe17e86ef05f6) (w 0xac08682570021 0x222008c1c1019a 0x22617e82fb118a 0x2bc068885f0279))) (q (q (w 0x22b40448a5f02b6 0xbe4357861f0e22 0x1c5c0e182fd0dde 0x2be1bf8115097a) (w 0x1b1c21482fb0e02 0xc54188869d0022 0xc6401784bd0e2e 0x1c4209eca050e42)) (q (w 0x22435787150712 0xe4402a805108ca 0x5540ab80d10652 0x443638429027a) (w 0xbe43868311062a 0xbf4377869d0e42 0xc6401784bd0e2e 0x3342284011940a))))))) (q (q (q (q (q (q (w 0x2bc0aa405187f6 0xc44008841900a2 0x12f434e82fb0e02 0x465028319005e) (w 0x1fa440b89611325 0x1f1453b87110832 0x58c54984b30c2e 0x5042fc86650be6)) (q (w 0x1c8c23e82d5052e 0xc5406082950b9e 0x1a7417d87010622 0xbe43868117140a) (w 0x1c5c17e86ef02ee 0x14618c802f097a 0x1064214810d0d8d 0x19940b084b301aa))) (q (q (w 0x45c23e82970bf2 0x151438d408982ee 0x16342cb8685015f 0x14404487230b9e) (w 0xc4418a80110db2 0xbe438682fb0e02 0xbf4377869d0e42 0xc6401784bd0e2e)) (q (w 0x246438d4011940a 0x1c8c29f85450e3a 0x1c0418883150112 0x1c8417c870d05f6) (w 0x1c5c17e86ef0d3a 0x281418c802f097a 0xccc31887128113 0x162060c3ad0656)))) (q (q (q (w 0x5540ad803d04ae 0x70c18880890db2 0xc8c18c802f0d3a 0xedc25b403d8022) (w 0x1c1c13486630e3a 0x1ac30f81630d5e 0x22618f871480b3 0x1c1c33184b308da)) (q (w 0x1c44060805b02c6 0x4417d870100b2 0xc4414a85cf0e46 0x5f450287210852) (w 0x14436c80cd0d8e 0x12f438b803d0d3a 0xbf43778319005e 0xbc0918088805f))) (q (q (w 0x1c3417d87010022 0x4617e86ef05f2 0x1c7a017c5970651 0x1e6c38f403d8f1e) (w 0xee206803a80a3 0x1c0202cc3fd0b8d 0x162c47f408985f6 0x3460b8893a8183)) (q (w 0x1b209ec323137d 0x15d2000c0010bd6 0x259a036c8830b3e 0x96c2af4257802e) (w 0x1e3c26388dc84d3 0x8426b8158852b 0x1aa41dc86de8043 0xa5e1b0892282b3))))) (q (q (q (q (w 0xeac195835f018d 0x136c4d084fe818f 0x180c30a82a28623 0xc563e58a108547) (w 0x144c288804b03f5 0x263402588f6863f 0xa4c2d9437f8fee 0x1adc1dd87488713)) (q (w 0xfee16a8a108777 0x16fa212c0b30275 0x27ea214c9630f96 0x218a2cbc5310b32) (w 0x11dc4a145998936 0xfcc2ce45c78232 0x17ae2bf87208b3b 0x22301c96d0e25))) (q (q (w 0x21451e460f8032 0x18c61ec85728c2b 0x19aa342c3d91185 0x23bc2da466b86ea) (w 0x105c1a888588d3b 0x20e42df479b8826 0xdbc46547cb88b2 0x27141fc886c902f)) (q (w 0x290400443f989d6 0x16cc2e2855a9073 0x217e132899a8b8b 0x21b62c888030651) (w 0x13d4436856b0b69 0x155c2d9456b8abe 0x15143b6486d8b9a 0x45c37048cd8a92)))) (q (q (q (w 0x27ac436856a91bb 0x15ae2b5825f10be 0x16142d9485f85d6 0x1d241b0875a8b67) (w 0x237609188dc90db 0x217c13284f70b89 0x15ae53382658ad6 0x9922e2c3611121)) (q (w 0x21c446142ad855a 0x156c2d689fa90bf 0xab4177825f04ca 0x62435342658ad6) (w 0x48c36b418d831a 0x46436d42ad8236 0x1b1c06b87128ab7 0xf64239456b8dde))) (q (q (w 0xd4c1ab87d488e7 0x241b8897690e3 0x1f542bb84d3016a 0x286c1fe88190d0a) (w 0x11cc42788710652 0x21c61ec8463111a 0x3b2416c82d0825 0x23be00380030552)) (q (w 0x203611f80611019 0x90e38582430e81 0x1d32385c8bf0f55 0x10a245fc54b0a8a) (w 0x1ed2214c2d908ee 0x295422d48f7833e 0x24ee23c862e91ff 0x258623d84790c6d)))))) (q (q (q (q (q (w 0x24ea1d9c4270765 0x72c470442788f6 0x24ee1af88f091c3 0x25624b3c04f02a1) (w 0xdbc4624959825e 0x267e1b883aa9327 0x131c498c1c71261 0x18063008978937f)) (q (w 0x25e629283670a2d 0x12fa094c129097d 0x220c1f149c5833e 0x141c22d49fb8af6) (w 0x1fe43e545078b82 0x8ec18647cb8d36 0x48c23689a8940b 0x28d627787c89427))) (q (q (w 0x157a51ec5410ea9 0x246417b4a4189ea 0x299e2e185b094bf 0x131c3c789c907f1) (w 0x20441c9832887f3 0x21ac25f48118aba 0x29fe25e849b14ef 0x12f2548c5230ab9)) (q (w 0xfdc4084a938342 0x2a5620c84b89023 0x1f6c23681230f95 0xd844784a978246) (w 0x83410a85169533 0xae4055863c9537 0xa2c2e640ab857a 0xd5c4744a9d851e)))) (q (q (q (w 0x25c2474c7850b66 0x1ac3d149719086 0x2a7e27c832880d7 0x56a550c1b10979) (w 0x13bc2af4aa380a6 0x1ea63d4871e954b 0x1aba553c78302c5 0x924187423f847e)) (q (w 0x2aa60f2810e861f 0x16fa555c0af0e01 0x1fdc3734aad88da 0x1fde2a485450dca) (w 0x2abe2b785710431 0x2ac62a185390e9d 0x166c35983b70d79 0x1ace1e289628b37))) (q (q (w 0x1af62a585490e95 0x1c7a559c4f309c1 0xfb4363427384e6 0xfe627583f887db) (w 0x2ad62c982a90b69 0x157255bca030a21 0x17642f74ab98a62 0xcac52640dd81ba)) (q (w 0x17be29187688bb3 0x2aee2a5853f0e9d 0x21ea11fc23f0619 0x4643b0487b88d2) (w 0x175433b4abd8dd2 0x17fc22545218a42 0xaf410f830c8cef 0x17e438386190c42))))) (q (q (q (q (w 0x1d1c08d86de957f 0x8841118a849583 0xb4c0918abf0f46 0x2b1627585b69587) (w 0x4ea563c05302ad 0x2209dc003000a 0x48c3864ac98192 0x2b1e17a8ac69597)) (q (w 0x2b3619484f50b6d 0x2b3e06682f302a9 0x2a92568ca750e01 0x13c04c4ad384ce) (w 0xaa42c485b495ab 0x2b660c786d895af 0x1bf256dc18f0dbd 0x2f43d64add8a46))) (q (q (w 0x1b7205ec5730aea 0x10642ec47ad82ee 0x2b86297891495bf 0xf14525815f08b1) (w 0x20860ef882082bf 0xc42571c6770cb5 0x7ac3ba4ae5839a 0x5dc4544ae78e66)) (q (w 0x187630e855c95d3 0x2bae36a81950e81 0x2bb60c1817d0d95 0x2bbe0c181950d89) (w 0x2bc60be81770d85 0x2bc436281890dad 0x1b0c0c986a88313 0x148c18f418d831a)))) (q (q (q (w 0x292c3f0878695e3 0x2bd6193845095e7 0x2bde39a81eb0ef5 0x146a57cc3390829) (w 0xbbc2c14afb83f2 0x15741c7891a85df 0xa8a2c1c3390f9a 0x1e1c37041d383a6)) (q (w 0x108439442a39152 0x87412146c98d92 0x165e0e185968487 0x2032094c1a50251) (w 0x2cc22a472982fe 0x1c2e169870a88ab 0x7f2406c11b1439 0x46c3734a1d841a))) (q (q (w 0x2bfe08d86ec95fb 0x112a580c1790d51 0x1d8c376806102e6 0x1b12030c6ff0d82) (w 0x5c458048ab9156 0x151c3a74b019156 0x1b42356c6ad0ede 0x1dca3a7c7550846)) (q (w 0x1d5a3b7c77b0a82 0x151c3a44757947a 0x151c35c47738eca 0x150439746b980c6) (w 0x15043734a3d8e62 0x15043af4b038dca 0x8a41d54b058eba 0x24e45354b078a2e)))))))) (q (q (q (q (q (q (q (w 0x2c2630b87c50576 0xaea230c3d908c1 0x2c3616a8b0b822e 0xfea4cbc9970651) (w 0x150c3a543fb88ee 0x1b5c0c286aa8e97 0x1cba0c2cb011156 0x24aa455c7330a76)) (q (w 0x46c23788bd0f8e 0xab446e86f48f8f 0x2c3e08d892a9603 0x2bb65768aef0de1) (w 0x6ea0c9c1930d61 0x12440dd4aef86de 0x6944b34b1186de 0xf0423488d692cf))) (q (q (w 0x1b2a46bc46708ca 0x69408441938326 0xdbc3244b138192 0x2b1c4ca8154962b) (w 0x324013802912de 0x1eb63d686f082ab 0x154a58bc1a502a1 0x19b433386290f16)) (q (w 0x15542a889328aa7 0x1b5a2a8c553096e 0x154e3d6818f0306 0xd123d6c49308c5) (w 0x198c06a87c51302 0xd161db88bd1352 0x1cfa375c4930dd5 0x282245ec73d0a82)))) (q (q (q (w 0xa7418749338096 0x26063f18328861f 0x2bc24d4c52708e1 0x2662504c833041e) (w 0x151c39349998afe 0xa24308472f8e5e 0xd441aa810e8c23 0x1d2e3a5876c86ab)) (q (w 0x1d323b6c20104e1 0x1d2e3a585410a8e 0x2c6637c85410df5 0x2c6e05c80bb0af5) (w 0x2c760cb81950d4d 0x21aa58fc8190945 0xcf42654b2186ca 0xc1b788310c92))) (q (q (w 0x2c8e0d684bc8c93 0x141f783e710cd 0x2c9602283ac87df 0x10cc21584311301) (w 0x20b641684628857 0x218a593c36710c5 0x2c9c3e688610a4a 0x732593c4b90862)) (q (w 0xd74296822b0026 0x2ca6276855f09c2 0xa3c08281e10565 0xc5c1ae85b70b62) (w 0x41625f833509e2 0x69c07e87851089 0x1c7429c871a81fb 0xd7643a84b8862f))))) (q (q (q (q (w 0x1c72074c0e91459 0x193c3ea48499092 0x136c0ea899a8c9f 0x12f23eaca3f09d6) (w 0x131c29a4a2d90ea 0xcf44184a3f9192 0x2bfe57f87629063 0x1dd21bbc38d06ed)) (q (w 0xaf2595cab10a7a 0x1ac3a6482b9056 0x18840f587070ebe 0xa5a035c30d150a) (w 0x1cfc39b87430a3e 0xa5e3a086dd0e72 0x2a1638880630d5d 0x17e434d880b0411))) (q (q (w 0x1aa2104c7070c42 0x1162354c17f02ea 0x1e1c32a8b2d8246 0x2a1c276874a965f) (w 0xf045974b31912a 0x22bc38b4b3381aa 0x1a6c28348af8dde 0x275c31086230f8a)) (q (w 0x2a1c14f8ac11056 0x10c416987510d9a 0x1d1c39b8433086a 0x11a43a4874d0ea6) (w 0x1c0412d86b08ea7 0x1b743788441122e 0x1106156823b13b6 0x11043768a790e85)))) (q (q (q (w 0x196c31485ff0bce 0x20ae11d82ad1256 0x245c380825b0d69 0x2374169820900d6) (w 0x8ec37a87630e72 0x1c0412d86ba8d6b 0xb4c104806b122e 0x20ac37d877b0e7e)) (q (w 0x2a1c11d86b5055a 0x1ae23484311022 0x2a1c36681870dbd 0x1d2439b84350862) (w 0x1f1434c88488413 0x23fa35dc92b0d6b 0x1b8236fc361055a 0x202c36f86f502ea))) (q (q (w 0x1b2c0b886f09057 0x7ac41548498dba 0x1bec0ba86e69057 0x96c38088491056) (w 0x10c44088a87030a 0x1c02415c469086a 0x204447f825b03d6 0x1bdc14382d30246)) (q (w 0x1d6c3b3873b10da 0x824234882b0ed6 0x1dae0bd86c28eb7 0x20ae08d82d511fd) (w 0x6543874ac186c2 0x66c25f4b358d8e 0xe4c40c84aa966f 0x1b6259cc9a3098e)))))) (q (q (q (q (q (w 0x1c6c1b081eb1056 0x1c5423483030e02 0x202c47f482b8e22 0x1d0c57f8af706c2) (w 0x11a4415877b0ec6 0xadc18187010e22 0x27b2415c2fd166e 0x218428b855d09ee)) (q (w 0x68446a838d138e 0x23241f884bf0956 0xbf418188451672 0x1572415c82b166e) (w 0x5d449184410a3a 0x1b6431485ff0bce 0xd84495865b0dde 0x1b7a1b0c71b055a))) (q (q (w 0xd84388444183d6 0x1c54387882b08d2 0x2bde45f870086c3 0xd861b08b3b85f6) (w 0x96c44a80210471 0x16c06a86c1082a 0x171448b81e70e02 0x5d436f84410f46)) (q (w 0x17fc37686ff1016 0x11a43bd892b0cb6 0x1c040da80608883 0x17fc220874305f6) (w 0x1d8c57f892b0cb6 0x11a438883610ef6 0x89c18240619056 0xe3428b855d0632)))) (q (q (q (w 0xfc425f84ab11aa 0x21140308b391192 0x2a9a030c82b056e 0x48c1f689d70d72) (w 0x9542c482b2836b 0x13d452085b10b6e 0x6ac543897d036a 0x1c3c0b786ef034e)) (q (w 0x1f2a0dac715097e 0x6d418243618fb6 0x2cc43888723056e 0x12fc0d680611056) (w 0xc94251406180c2 0xc0c57b41b58646 0x1b062c488e28883 0x2c7436781910d6d))) (q (q (w 0x3a60748a3e8323 0x128c1c989a30d79 0xc0c38080e907e2 0x110403081b5056e) (w 0x131c1c98b1e81d3 0x187433246df9346 0xee43df84b50476 0xb4c37b86f30d56)) (q (w 0x179c3ed85768c3b 0x128c35183f107fa 0x11a428e83930b82 0x188c30b83608ddb) (w 0x8ec4ed83618c42 0x187409186ed0aba 0x1c5a30ec2d308d2 0x1eec48b46f38306))))) (q (q (q (q (w 0xa6434e46ff8772 0xb4c376855c8d3b 0x151c39e46ed8246 0x96c376473d8e6e) (w 0x1d7230ec1830c3a 0x1cf430e87470a8e 0x202435e87730e02 0x1840748a730dbe)) (q (w 0x187637986ee81d3 0x1bb60918a551659 0x1bce1c68a9b0d29 0x2cec36f86bd0111) (w 0x186391806101d2 0x3a65588b2b0e99 0x1bbc38d86b51531 0x1d1e03080e88d6b))) (q (q (w 0x12fa3a6c5430e35 0xd7c2f44763835a 0x206447984910782 0x1ab44d184c70a3a) (w 0x1cdc169849188d2 0x14f416987408f77 0x1843a387bb0922 0x1eee36f86ac8923)) (q (w 0x1d1c0308b390d59 0x1d1c3dd84910ec6 0x1b7a248c71500c2 0x1d1c4c28b39150e) (w 0x18603086ad0922 0x1dd43748ae71581 0x24ac38d4491856e 0x186454b47478f8a)))) (q (q (q (w 0x2aaa3ddc5f90eeb 0xa9c52447bf85f6 0x1f2e2da85730aea 0x1aba3edc1ad14fd) (w 0x5bc09187170dfe 0x18439141a98352 0x60c46988f080c3 0x82610487528dff)) (q (w 0x1b643d5811b06c1 0x1c3c1f6823b05a6 0x2bf23a9c4691022 0xc2438583610a3e) (w 0x1244169824107da 0xc0c3808753052e 0x824219843508d2 0xc2603084af1672))) (q (q (w 0x12bc104875b00d5 0xa5c16986b480d7 0x824234830900d6 0x1c5403084af1672) (w 0x2182035c0610b32 0x1daa104c4310866 0x824356429782ea 0x1841fb84ab0726)) (q (w 0x1ae030859900d6 0xbec3808b39117d 0x2184356406b80d6 0x1ac184c3930413) (w 0x10cc218859910c6 0x1b7c539406b80c2 0x6d4184436180d6 0x1ac03083f70946))))))) (q (q (q (q (q (q (w 0xd843a5449186c2 0x81c4f780aa86c3 0x1a6c4eb85c103a2 0x19b433286290bce) (w 0x2cd416984b30fe6 0x1c3c21d841908d2 0x12441b085610e2e 0x1ac2518393071a)) (q (w 0x1c72248c06107ee 0x1ad6388851f8a7a 0x1c5a385c0111021 0x4c4357475380d6) (w 0xf0412b80d5082e 0x187c45983451426 0x48c0d483b702fa 0x1c2c377871d0d8e))) (q (q (w 0x106421d8711072a 0x1d4c17e871508d2 0x128c1c986df0412 0xfdc03584a7036a) (w 0x1c8c248836100c2 0x60c45888f080c3 0x4c619b8b2880d7 0x60e03087d10e96)) (q (w 0x1c5438d85c50ddd 0x8260d884be8353 0x25da0c1c18301d1 0x1c6a12bc67b1666) (w 0x1f1438a86d9161e 0x1c3c53c86d8868b 0x1c5c56c870e86c3 0x1c6c3e387168923)))) (q (q (q (w 0x23fa2e2c71d0db2 0x21b40f5811b05a2 0x1c420f5c7670dc6 0xb4441145c58b8a) (w 0x8ec40184a48e17 0x1884209836107e2 0x11a40d4834501aa 0x6a638b85530e22)) (q (w 0x1822a9c5530e2d 0x6a622081830352 0x6a438a85530b89 0x25ba0c1c4410306) (w 0x2d42bd41318262 0x1d2a0d4c4130a6a 0x3a403081830262 0x60e31583288263))) (q (q (w 0x25341c9898f0606 0x1c02220c9a3098e 0x110418185c58d7a 0x2cba315c0610262) (w 0xcdc1e0841501aa 0x1bba3a9c6ef132e 0x1ab419487b104ae 0x126424a83290ea6)) (q (w 0x268a12bc06108d2 0x1d243b9853d0bde 0x18ac098806104ae 0x263c3a9832884af) (w 0x11a44d184c70726 0x127438b45ef80c2 0xe4c4c784a48ea7 0x1c523adc9a3098e))))) (q (q (q (q (w 0xc8c50a425784ae 0xc2618484a48ecf 0x1d6c3b388c907e2 0x95c257813100c2) (w 0x17be2f7871484af 0x26a412a8995135d 0x1c0429189a71522 0x176a3b5c6bd0d5a)) (q (w 0x1dac4b745db8536 0x18ac2f780610942 0x129212bc13104ae 0x1f44464843f07e2) (w 0x17bc4de87668bdf 0x1d6a315c5231346 0x18431586ad097e 0x18ae12b816f0262))) (q (q (w 0x64a3a9c0610ea6 0x77413381130322 0x53c17a81c503b6 0x269c54889af05e6) (w 0x12bc0b785230652 0xaa0a7c49f0942 0x76428c81c50052 0x15d41438aed0f1e)) (q (w 0xcdc271852b0b86 0x5bc4d184c70882 0x53c4b786ad095e 0x4c412b87530c56) (w 0xb4449f402b80c2 0x116436b86f10cb6 0x22a20a7c2ad165e 0x1b8437a82d11296)))) (q (q (q (w 0x5bc0b4814f0e72 0x1f4433d8a6301aa 0xa642c285b108d2 0x204c17b414f8f0a) (w 0x1d9c32f8a370516 0x1e142c282b7029e 0x1ab20a7c3f10782 0x53c4b784f5129e)) (q (w 0x16c4098894f12ee 0xae030802b0b0a 0xc6454841318f7e 0x148c4d185ef137a) (w 0x53c3b385ee829f 0x26820a7c5231346 0x64626383371306 0xbec380814f1575))) (q (q (w 0x53e030802b0262 0x148c4d789a70651 0x64c55d87008327 0x53c250849f05e2) (w 0x4c4030802b05f6 0x53e15682ba8263 0x134c19483f10821 0x201c264839309e2)) (q (w 0xa9c0e282eb05de 0x1e142d888870f96 0xadc01581310b0a 0x10c43e8402b80c2) (w 0x19b431483608263 0x8ec2a987170966 0x106423483031022 0x7ae0f5873a83bb)))))) (q (q (q (q (w 0x198a12bcadb0e6d 0x124438884b3068a 0x106423481eb04cf 0xac09881dd0e02) (w 0x1d6c21f41dd80c2 0x77438a41eb8ece 0xfdc09884a503d6 0x1c020eec0610056)) (q (w 0x22fc40884e10456 0x25bc1ab83510e96 0x28c40ee802b00c2 0xac03081dd0942) (w 0xac098871683bb 0x11a413381eb80c2 0xac03081310832 0x99c3ad86ac84cf))) (q (q (w 0xac030813103ba 0x99e0ee80e88263 0x1144153c92d0d59 0xac1fb82670872) (w 0x4c4250849d03ba 0xc22098cb3b00c2 0x1840eec75b0ece 0x7ac257802b07ee)) (q (w 0xa9c4b741eb8262 0x4c40f584a11462 0x2922098c02b00c2 0x13243fa8573050a) (w 0x161432f82b7122a 0xfdc252839300c2 0x7ae01581310866 0x12c412b83b715d5)))) (q (q (q (w 0x24e422c42578966 0x19b42f382ad029e 0x3a20a7c6630f8a 0x46c58441eb83d6) (w 0x1844b781ea84cf 0x7ae0158131086e 0xaf42bb86590c35 0x204c0e281e7050a)) (q (w 0x16143d884f70a2e 0xd3a153c11b059a 0x18dc1da832d09ce 0xc34185824b01ea) (w 0x30c06282a70ed2 0x2c2431085f30282 0x1d9439d811b030e 0x10643a486cf0dc6))) (q (q (w 0xb3421d85850866 0x46c52a8a6a8187 0x5b40b787f30dba 0x9ac0fd806f008e) (w 0xec37686ef044e 0x79c14285770782 0x145c409823b038a 0xadc3d88a9109ee)) (w 0x11e16685850832 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23575750664013640577925126),(6,217),(7,8596975459854200217740),(8,1581233),(12,127008760782983),(13,1040450275608436886),(14,972895730300936330),(16,15637995687),(17,1687655),(21,73450397984372782437875771),(22,1040449725517127830),(23,1139545409590984885),(27,113812742463647),(28,9187564045425740357849),(29,119861331779735),(30,1058473471284658290),(35,12706380459837548501688311980030334749791470491496433666711611),(40,74962256311735308865028210),(44,134706416558269),(48,76171292748756839694975035),(50,927828394320977935),(53,240188176272918688670088126495),(54,9298276039463032750258),(67,1085466478122492076),(68,1581102),(82,33851841631294956146851856),(83,29319845736440270149992480),(85,777460801270952862130324717608),(86,916177787583101432530488442964),(87,1916975),(94,1099011914909302969),(96,1139544312226996437),(97,852710758211464853833641812552076888991611877164151685011803197767739),(99,512567325562958454493633200154),(101,309521584070535900715809177632),(104,10551947485558790660121),(105,121508719665298),(110,3172948079714691530758),(116,16108044494),(123,133605831155925),(126,41377150551479012773752150068397547671),(130,9187519003930834624713),(146,87421711769734),(148,123705595469969),(150,1058466873409249419),(152,74962366929142210520268859),(154,1094495119531794579),(157,981871590655615111),(158,76473487400253688167121097),(159,79172421034033),(167,7160294778276284340555670570369083),(170,626446022704158281875865084041),(172,7600761199081552486428),(175,7018560508610361091499881717309471),(193,69823804979456633365446790),(194,711654513233231905),(196,711654513232846881),(198,702645114417979425),(200,73450914551753641461096622),(201,42041764588989783207700376048128065724),(212,8966135552100313743546),(218,1135030266232520905),(221,120960977551507),(222,222104838832168),(231,76171292834334579537576138),(233,3874104517194728964120),(238,344406966321066490630815503690946672443548),(245,73450877613230597279957051),(250,1062978718233223343),(258,386576056749472643801173466243810168381466),(260,123709554892945),(268,1121530463943221474),(278,11879637135),(287,11806564761258609205280),(289,1080969473349263407),(295,118761685901447),(299,7140002453971008934284202261315672),(302,106114953126033),(305,113809856585862),(306,139104932995265),(307,1022612225890252600466699935773),(308,132506721837201),(311,1013431426891849928),(312,4206091864026900660242),(313,102816485367922),(317,1581086),(318,1425487),(319,990463861641951598581708914770),(320,134154512908402),(323,1008911880251637793),(330,73450914556265487358607560),(331,702645109115854879),(336,73450914551754191149842636),(337,86446239585456102966550550),(342,711654509138894875),(351,1139547611231772898),(353,129207784546474),(363,11806479223652350337056),(367,103916399558813),(369,1842004685268148230),(374,106115557032093),(391,11806461178465904492561),(392,9150666051479267508390),(394,12802603403636021887036),(395,1966314),(397,9187577545776375799960),(399,8707921672960638042284),(400,216059672625224),(408,846849518089030855946956030024),(417,65894353330339971014918343),(426,7416487435122425118868),(430,123709756735688),(437,7600896314770914394139),(443,1053963823470985419),(447,73450951463264431780536494),(451,1433630),(452,1121523863249158325),(459,1085496717980573866),(464,8966135553747701547142),(467,36574286124867380446691360),(473,12987052816778052313120),(477,8265069165717538734161),(478,99517816004722),(481,1302574),(484,1085496717980950733),(485,846853145309220565352855535686),(502,136349642924089),(503,8929206034605582499975),(508,75264598474127207283941550),(509,114852565094406981922807837),(530,8043492070650799120522),(531,1824026575072108616),(532,37783211917454912755327005),(533,9335137995266167873751),(535,118211795427475),(540,119311441690777),(542,132506990387373),(543,9150670554528803823816),(548,136903761952921),(549,10551947455322220896270),(550,1040448076048335047),(551,76473081472792229632860314),(554,10403111055),(555,1139531116342476954),(560,1094495670428688586),(568,132506990272685),(569,1094495120403939478),(575,37480131907821365445066780),(576,19647258443765338347929626),(582,121510733349021),(595,1135030266232520860),(596,12987016787981636993041),(616,13651113095330674655303),(620,9150666051479267909830),(628,931039717331005828323848421448),(643,7708172341677700124820318760296474),(650,8670987641972487217325),(655,1966159),(656,277331515939561721610983522310),(662,16174620839),(666,1094498968359354514),(667,1094503917571063974),(680,36574175444400737622622240),(681,1008911880251736097),(685,6862891406993494630427),(691,1302641),(692,1094498968963571890),(693,117658348617751),(700,1094498968963571893),(705,72846414748459278966317232),(715,9335169527061702738093),(716,1013431426757615773),(717,1080977169931051089),(718,1135041812513841332),(729,1139547611231748280),(733,113809185431598),(738,15436726446),(739,309521584070549423607439925273),(741,1687665),(745,8966135553749580988562),(746,213856219643910),(747,113809588076679),(748,12618469225971206258775),(749,14315218372491477352488),(750,220457719136328),(751,222652312666118),(752,224851335921670),(753,1094503917571219669),(754,2842939),(755,3547451),(756,37782916774058281973399612),(757,136347831410803),(758,113813010899083),(760,981904030141407378),(762,3416349),(763,11806208973588706598929),(766,1292568830941724704),(767,3547423),(768,33853944816841031007174696),(769,136353804386393),(770,124259378307186),(771,7564079388915934544008),(772,990912328437547147),(773,32038452888361113923944458),(774,2711851),(775,1040455768535589002),(776,139102986346675),(777,65288783381671362860073107),(778,1040445326933483655),(779,3383611),(780,3416379),(782,123155906043937),(783,3579064710499651502097),(788,3547457),(790,213310893555784),(791,222656742391880),(792,1099011914909573335),(793,106115288629401),(794,123709555318987),(795,224306009833544),(798,4206114382025037512722),(799,986399382491603098),(800,950357939344203914),(801,1425521),(802,3187027),(804,599234011486632664189098901639),(805,3121495),(806,284755528881373903497283764246),(807,73450766923757856256327884),(808,8523413693780991524998),(809,1094503917638443174),(810,2842911),(814,1139543212648112327),(815,76473561110659443088392348),(816,995415378779332754),(820,3514721),(821,1058466323049701515),(823,623996742093032377856529334414),(825,127008023109774),(827,15975290212992829071374),(828,524318),(829,128107534688406),(830,6509830161),(831,3383667),(832,3416435),(833,35063091961364546388115530),(834,1094495120471548039),(835,11806208973589243494429),(837,96723216019005593642033184),(838,139104395583661),(839,3449175),(840,1089992620221554834),(841,9298244509316563935374),(842,132505983885488),(843,1121528813870399654),(845,3416445),(846,114857140314784724117061689),(850,3039553),(852,702640711069343775),(854,16108011726),(857,104576695600647841765384221),(858,1966286),(860,1035907084434268175),(861,594249001736863102085932482586),(862,15436726319),(864,9187573055923462799541),(868,7896044216647773003834),(879,623995230714383416589069009102),(885,9335169515515353694236),(889,1085496717645291693),(895,240188176272882659873069162527),(897,16108011694),(898,128657894260832),(899,3383583),(900,16108044462),(901,15200409883151800991773),(916,2398328957001978265617),(919,126457663143994),(926,126457663193152),(930,126458200178774),(931,15238064497780536762394),(933,15705358542),(934,1917007),(935,8486466127797655748697),(939,128658297241686),(941,42041764574133294031844151901581590684),(945,123709555220637),(947,1008927827197239452),(950,34456304550111119189278738),(951,138554170458236),(954,1032515439619671655611281924127),(961,2629919),(963,10551947470165694996502),(964,113813010899089),(965,3449209),(966,3088705),(968,26599578134303431016497166),(969,12986944725439260139551),(970,2892063),(971,1589803657770450970),(972,1058466873409683663),(973,995413729243398294),(974,113812742267015),(975,954876934080757899),(976,9039999100585275711690),(977,10551947470165694996494),(978,86441775180659589822799886),(979,1139539913509036205),(980,842271545871089778),(982,1139531116342124698),(983,1013429226794713248),(984,139104396075240),(985,1139543212648317130),(986,123708548317337),(987,3121505),(988,1116980128896524377),(989,710651029405472784137509625887),(990,9335092956520846581959),(991,1917121),(992,3121473),(993,309521584070549411513952895005),(994,3383643),(996,1139543212648366256),(998,127008023109834),(999,139103321718937),(1000,139103322218696),(1001,1049465171377447046),(1002,1121528813870399662),(1003,113810124980367),(1004,36574286084320138514333728),(1005,136904298733725),(1006,136905372827849),(1007,139103322202272),(1008,2810143),(1009,9335169526511208865992),(1010,3383639),(1011,139103053766856),(1012,136354475982937),(1013,1589819052812550214),(1014,1121530462063755417),(1015,128105185640615),(1016,1302586),(1017,29319845722916825407553568),(1019,8966180562803859251228),(1020,3416411),(1021,1013429223908679833),(1022,138544975421531),(1023,139103322177736),(1024,1139547611231748312),(1026,7637843854910089724038),(1027,1139547611231781052),(1028,126457662914590),(1029,1134992872366907451),(1030,29319808829438023770046493),(1031,8486340030308973068315),(1032,132505983983792),(1033,129206173802669),(1034,127007485706375),(1035,8671005662968670707912),(1036,133605831188693),(1037,136352328261805),(1038,7084382987553988771984),(1039,37783211921949166198521888),(1040,128105185681579),(1042,124258908258418),(1043,1855518784631472160),(1044,9298167940976341516444),(1046,66499000725604620498452614),(1047,3121467),(1048,8671010166567827783815),(1049,1139543212648317098),(1050,129206509461594),(1051,1139544862318485724),(1052,8523368657784717525126),(1053,139104060407989),(1054,9335169527061367455956),(1055,103916332540050),(1056,87421443301514),(1057,132506990731465),(1058,1135028616763613340),(1059,9298172442926029996188),(1060,7084261378817700397089),(1061,127007486189710),(1062,1013428127551529110),(1063,1094495120404332698),(1064,7969961830324536705174),(1065,102816350888050),(1066,7084252354570109820987),(1067,118211594215559),(1068,121510599164104),(1069,7969961829221736317074),(1070,118211393175753),(1071,8154433776310325674119),(1072,1117025214578606280),(1073,123709622509772),(1074,7084401006900703273116),(1075,968389382498336903),(1076,130304208887976),(1077,136904298930380),(1079,1085496716369961130),(1080,1094502817254269082),(1081,9298280542513911234761),(1082,123709890977992),(1083,9187577558973267247304),(1084,101716906614956),(1085,139104059367485),(1086,1085496717980590253),(1087,977398780709625990),(1088,1094495120471548054),(1089,133605831123122),(1090,129207314800838),(1091,136905573990569),(1092,15101263905),(1093,79167991570447),(1094,120410617782426),(1095,10551929440923711389721),(1096,27808651491856696322809878),(1097,1099011915513651410),(1098,1135039612953886941),(1099,136905372786864),(1100,29319698144468883111936022),(1101,138542827675707),(1102,123709622419609),(1103,16174096433),(1104,931027632500050764523907579929),(1105,29319698112917294823981078),(1106,29319698112917294823981070),(1107,1139543212782157992),(1108,10551803340134145040406),(1109,131956831895610),(1110,13892804747),(1111,123158188507169),(1113,29319845736440270149648410),(1114,32039412254177976394006534),(1115,1139539913509396685),(1116,1139539913509298381),(1117,1040455772025503878),(1118,128658297061440),(1119,15705161775),(1120,6862999541770848927915),(1121,118761685926023),(1122,13893189767),(1123,1040430481714544807),(1124,8486475169637500305608),(1125,1035945575932575944),(1126,15705358383),(1127,29319845686869884500393998),(1128,136904298954967),(1131,542278793642921171429886263318),(1132,1121523315976634537),(1133,1121498023584923801),(1134,981870484633411611),(1135,133605831221461),(1136,1040455772629491847),(1137,1121530463808970968),(1138,1035945575932559435),(1139,1139547611231781084),(1140,76473745663680668939780273),(1141,1058472370632253645),(1142,8929282601297611768013),(1143,9187311814154826997899),(1145,9298276039463033012434),(1146,75264118786712700272099528),(1147,123708548309145),(1148,1121528814004240556),(1149,1121530461929537689),(1150,8634116677871190270156),(1152,69521536631065378811396296),(1153,65289410570967669760229521),(1154,8707921672962785788108),(1155,1139544312227045589),(1156,15101239456),(1157,85770296336475),(1158,98416425255046),(1159,1040450275608510671),(1160,7969961829223145488518),(1161,1418702609883824188),(1162,136905372827879),(1163,10551893412126692425745),(1164,1139543212648267957),(1165,1053962173465329862),(1166,1135039612953886924),(1167,1121528814205984944),(1168,123623216985036756824997898),(1169,4612172457219889520669),(1170,9187573055923462873301),(1171,1139547610761617589),(1172,1139544862318485692),(1174,1094503917571219657),(1175,9003105606939157643476),(1176,1121523315976298665),(1177,13892935819),(1178,72846488039968136470396960),(1179,614090803705735664516096958635),(1181,12766061180315008196639),(1182,9298280541963685781725),(1184,4612208486017445355549),(1185,299616249518986732073845473305),(1186,309519165923766794971811274812),(1187,8486466158039729242251),(1188,70730646931632093518201032),(1191,1139547611231772903),(1192,87420973490319),(1193,36573216146123571549315086),(1194,76473450479738995181469900),(1195,8892398125847945208020),(1196,8670960626971927077021),(1197,86749319432977109074837529),(1198,102266595254418),(1199,103916265373864),(1200,1837537373954220104),(1201,12765709898993713274909),(1202,129207314800782),(1203,56825306493165181198278795),(1204,1062978719844114637),(1205,29319808829428677921341469),(1206,136349643120727),(1207,139103053611165),(1208,9335137998565105172637),(1209,9335169527061367455961),(1210,8929206035155875692742),(1211,8597218685024632193230),(1212,1085496716705767594),(1213,1085494518957547718),(1214,8966203116541158547657),(1215,123708749643929),(1216,9335169526511208923336),(1219,132506990485703),(1220,1094498968695120058),(1221,76171477315286115515269330),(1222,1094504467595583690),(1223,1139544311555875029),(1224,1139544311555596466),(1225,129207314800775),(1228,309521584070576447957808676896),(1229,136905372336297),(1230,134702188298408),(1231,120410415939723),(1232,127008761258150),(1234,1040450275608019079),(1235,9335137998014275797193),(1236,132506923163821),(1237,1139543212648243401),(1238,101716906573991),(1240,118207768879242),(1241,123705796829337),(1242,1044962122310992040),(1243,71335294367430789385797746),(1244,8929264583050610270409),(1245,1135039612953878729),(1246,9335137998014946812064),(1247,9187573052624927580329),(1248,1139543212648358089),(1249,1139544862318362829),(1250,123709554942105),(1251,132506923630797),(1252,1085496717980852429),(1253,136903762043084),(1254,1121523315976560841),(1255,76171514204273961841959128),(1256,69521389061617488005529800),(1257,1121523865061171353),(1258,9187564043226314375342),(1259,11806479192865622130720),(1260,1094495670428213395),(1261,11806479192865622065184),(1262,1139547609687875765),(1263,1139539913106628796),(1264,1062978720179241074),(1265,616566986089566322167060824244),(1266,1139540462862180509),(1267,1139539913106366621),(1268,9335174030111171870889),(1269,1139547611365474472),(1270,7084346957107501006992),(1272,309514329630174497402702397472),(1273,14314966168713455632424),(1274,1884207),(1275,616566985867709920896671506464),(1276,130306826453197),(1277,8966135553199758000274),(1278,75264598474127207284015278),(1279,1035947225669820618),(1280,1058466323519676623),(1281,1058462474557808840),(1282,1441249191900184608),(1283,8929206035155875651785),(1284,76473450479738993235148974),(1285,1058470171139195019),(1286,129207784562827),(1287,127007486197961),(1288,14020088512500852293692),(1291,13892698187),(1292,1121531013698519208),(1293,121510599155912),(1294,1053939631262097546),(1295,123709488201888),(1296,1121529913046376658),(1297,1843360),(1298,129206509478030),(1299,1135039612953886923),(1300,9187564043225576104141),(1301,129206509478086),(1302,123709756604576),(1303,102266997989527),(1304,1139543212648243404),(1305,132506721919145),(1306,9335137998015349260457),(1307,121510196502728),(1308,19109802627395240610011181250073182240),(1309,13892698183),(1310,128658297012282),(1312,136905372541104),(1313,134702590951592),(1314,9335169527061703000269),(1315,1121523315305160857),(1317,12618090910408166268950),(1318,12618090910408166268998),(1319,986402131471908998),(1320,309521584070535900715876286496),(1321,284753715345052483775252078606),(1323,139103053766684),(1324,972895731106570441),(1325,9335137988668561154249),(1326,1139547609419415733),(1327,5132046387855317505098096957554844),(1328,134705007132872),(1329,139104932864160),(1330,1085495068377907400),(1331,9335174027911947329752),(1332,139103322202328),(1334,134155586912370),(1335,120410953375858),(1336,851283140420542555),(1337,1917134),(1338,1687599),(1339,136904298823840),(1341,1094503917571096746),(1342,138548934615101),(1343,136904298463389),(1344,309517654212968340240143351840),(1345,945853786672275573),(1346,113259361591311),(1347,123709890822301),(1348,123709555277981),(1349,1058459725644292241),(1350,1013431425951080509),(1351,132506990272655),(1352,139104396075184),(1353,123709823377553),(1354,15101296729),(1357,129206173704365),(1358,139104060121269),(1359,1085495617529675945),(1360,123709823328401),(1361,66497856833787026402869393),(1362,132506654736553),(1363,1445673074652561422),(1364,70427898814747242390536340),(1365,1917102),(1366,14020088509750865256508),(1367,1121529913650340019),(1369,1121523314097201318),(1370,1139547609419391129),(1371,8707921672962383143112),(1372,139104395591853),(1374,8855419025868774957083),(1375,86742825904327641916506138),(1377,37782289463144991374442527),(1378,1121528813870317752),(1379,76472675437228434505547921),(1380,707149264137044102),(1381,102260688543771),(1382,9187564034979037544632),(1383,76472675473257231524511897),(1384,1687726),(1385,132506654679185),(1386,5903665248452677296264),(1387,1121529912375025817),(1390,9335119983611940306974),(1391,12618550336945597931607),(1392,1139547611097522381),(1393,12802450232314786193422),(1394,74962256293718159831400582),(1396,10551974491763392094230),(1399,1058466873409659027),(1400,76473450479738993033724076),(1401,284753715345052498618726211606),(1402,9150593986187239162008),(1403,15705161902),(1404,1040450275608486038),(1405,1058470170803527819),(1408,981871590654828571),(1409,128658296766492),(1410,128658297274458),(1411,8707921662516351344815),(1413,11584825526706189361181),(1414,11585118260681968443421),(1416,76171182131347190535807123),(1417,55616380669045303061651592),(1418,71032730817082911062605962),(1419,56825306493165181198278796),(1420,128658296782878),(1421,133605830647955),(1424,9187491979034602627275),(1425,123709823656093),(1426,113813078196363),(1427,74962293205220159091564751),(1428,1085494518286459078),(1430,12765561280206010277919),(1431,27808651527885493341773846),(1435,123709554942109),(1436,623995230714383414939600142492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba412081950fe5 0x1c0413386c30dba 0x95c331814f0606 0x161420c80c3008e) (w 0x1b62023c2cd0876 0x62425940c384ce 0x1c5c061866305fa 0x16142198419008e)) (q (w 0xe3438a82cd0876 0x197c252837d0726 0x7ac3ad858507ee 0x4c4219846900c2) (w 0x4c421b896f0056 0x1882015c0610056 0x1bbc18681190e8e 0x46436c40478db2))) (q (q (w 0x11e023871080c3 0xc0434a823b0e1e 0x12fc0b7870d08d2 0x30e01584a70956) (w 0x12ac0618a8d0e1d 0x2a3402340c3894e 0x11a434a823b0e1e 0x2324269891c808f)) (q (w 0xc9c1f888190822 0x1b12061c8450186 0x212414b86d9030e 0x1c341808047018b) (w 0x30c1fb84350956 0x1cca023c4a70056 0x1c6a061c7310a72 0x18438887230d76)))) (q (q (q (w 0xc043878a7d0dde 0xac02380c308d2 0x10fc43189d0808f 0x30e015870c80c3) (w 0x1ab207ac3f11201 0x129c0238b3900c2 0x30a023c715108a 0x1d2a023c04705f2)) (q (w 0x1c02098c047127a 0x4c4074414185fe 0x1a5411385c481d3 0xe4c47a8a370a2e) (w 0x3a459c80f50956 0x4c62538047108a 0xe4c09887a110ed 0x23d407a8a370956))) (q (q (w 0x11c21980e91672 0x1c9a023c845094e 0xac181830104fa 0xac17f870c81d3) (w 0x2aca07acaf70057 0x72c2714131838e 0x7f4165414f867e 0xe4c1c681f48313)) (q (w 0x2a1c0c885c4838f 0x11c01580f50b32 0xfc41fb88c88057 0x30c0e385c4808f) (w 0x6d436f80470946 0x642015c0f50056 0x68425f4191925a 0xbfc0c88328836b))))) (q (q (q (q (w 0x131c3ad898f0932 0x7120c8c0c30056 0xb8417287b109f2 0x125424c80610326) (w 0x64406186ad0056 0x62c355406181ea 0x11c0ee41c78dae 0x1d9c07a81910056)) (q (w 0x64c35a406180c2 0xb9c24f84a101ea 0x18601580610186 0xb2a0c9c1db11d1) (w 0x201c076850d0276 0x298c07e831b02d2 0x25dc33d83dd155e 0x30c21987d10b62))) (q (q (w 0x3d415f81910b0a 0x1d0207ec02b00c2 0x1c5c0c687f30a7a 0x4ee20c87110486) (w 0x4ea0c6c4f70ab1 0x19dc378400f801e 0x1fcc33687390dba 0x90c032871704ae)) (q (w 0x3c2d981e10142 0x154c0dc818d0326 0x221c20c843b01d2 0xb841728395038a) (w 0x197c25282cd0b92 0x1c0407e8767008e 0x1614061846905fe 0xac03080f50322)))) (q (q (q (w 0x1ab2007c0c305f2 0x272c2d884f509e2 0x3c4b785850942 0x71a007c02b00c2) (w 0x16644dc402b8d52 0xe6c4674047950e 0xe7c25a40618746 0x1f142ff866302c6)) (q (w 0x186030845b0cb6 0x27fa032c65508b5 0x24ba061c4331642 0x1b040e240e99432) (w 0x16dc2c4887881eb 0x1f7427a82150b62 0x2a6c2ae40fd9482 0x21ac07e413b8a4e))) (q (q (w 0xd7207ec4990fa2 0x1c42d40c38186 0x17e43fc8458831b 0xd1c0c6837a8323) (w 0x156a0c6c3ad0756 0x5920c9c1610f0e 0x8e438041c780c6 0x2b14147859c83bb)) (q (w 0x122402341e191c6 0x7ae14782b2808f 0x7d63d1878313ad 0xeac32d805b0ced) (w 0x7f61e08a3712c6 0x89e08b8aa70bed 0x184a120c0730759 0x45c0b14243834a)))))) (q (q (q (q (q (w 0x95e298843c8497 0x85648a8215112d 0x12f2133c6330639 0x49c0a94297893a) (w 0x256c44742a7809e 0xd4444242b38846 0xafe0bc86ca856f 0x1172172ca9f0f61)) (q (w 0xa2c2e742e7878a 0x1172175c5930b6a 0x20ec0e242ef8caa 0x13ac01c88e285eb) (w 0x24c11489ec8613 0x24e1b789650a36 0x246a114c38d06f1 0x2454475431b8f7a))) (q (q (w 0x28ca196c7dd0652 0x13d44a4434589ee 0x157444b855f0a5e 0x16b42e643479522) (w 0x299a1a7c3470aae 0xd863f387dd09ea 0x1c3a1bec3450b6d 0x1264522439b87da)) (q (w 0xed623484b88747 0x12e42e188430fa1 0x121c09e87d0876f 0x10c629889e4827b) (w 0x200446c89e90999 0x13dc1be443789ee 0x10f621881c486fb 0x10fe09182ef0f45)))) (q (q (q (w 0x164c21b82150389 0xd144f5444191c6 0x15642db85b10a62 0xd1427b88a6868b) (w 0x124647c834488a3 0x94c24fc8cd0e01 0x83440384cb1066 0x114424882570aba)) (q (w 0x12461e2845888a3 0xc0447784250311 0xfc417f83470f36 0x14bc29185570cbe) (w 0x249c1b0896f0fa2 0x70c1a284f513ba 0x164c2da828b0506 0x1c2c45e418988a2))) (q (q (w 0x5943838a3d1606 0x1bbc062818d00b6 0x314181849e818b 0xfc41a3879b01aa) (w 0xa642e7836112de 0x155c2c985b50516 0x148c27a852f0652 0xd142288ab50312)) (q (w 0x6263f385ce818b 0xd3c12780c51539 0x164c2da828b0312 0x3161a284f508a2) (w 0xa4400483d50801 0x31622080c48313 0x63615181930e55 0x20cc379820f0ba1))))) (q (q (q (q (w 0x31438841938a62 0xd8c30681ee818b 0x7be1b784668387 0xad2141c46d0965) (w 0xe22147c5af051e 0x7ac2db428b8516 0xefc25a41eb8b62 0x82622282088547)) (q (w 0x26ca1a2caa10fa2 0x12344ac4347834e 0x137411683ac869f 0x15bc1648462845b) (w 0x1704281845a8593 0xd8e4c387d086c3 0xe2631086891141 0x12f21f8c9190e45))) (q (q (w 0x15fc4a044019022 0x91412485da884b 0x286a220c30d0616 0xd461d583ad06a2) (w 0x121c3b08abd08b5 0x17e43fc845188d2 0x4162218104893f 0x12fa221c1750d0d)) (q (w 0x128625e807d06a2 0x128e25f84450f5d 0x12fc550820904dd 0x129e0ba87c284df) (w 0x1ba43b0877f0efa 0x14fc37e87810e82 0x28ac55b84d3138e 0x8ec3e788eb131a)))) (q (q (q (w 0x824094826f0946 0xe4c22384351212 0x1c0455084bf113a 0x1dda258c4a100f6) (w 0x1bec3bc86e7094e 0x15143af873f0ef6 0x9d40fe857a894f 0x240e284d302ea)) (q (w 0x1d7c39f877b0df6 0xea45698261112a 0x1fdc3848545119a 0x1f3c2588a1d094e) (w 0x4a413784a30476 0x22741c984470412 0x1cc03b8aa1097e 0xeac250807b0e02))) (q (q (w 0x180203bc0110946 0x28c406241fd8716 0x84428781fe84c3 0xcb20ffc2391266) (w 0x83c289426f8a4a 0x840ff42758ba2 0x157c2ae83ab075a 0x146a010c25b00fa)) (q (w 0xc120ffc37303ee 0x24640e2432d843a 0x12861b78a0a8717 0x1ec2251c1a51205) (w 0x2162253ca9103be 0xd66084810d06b2 0x119a0d7c1af0141 0x2ab2258c4651052))))))) (q (q (q (q (q (q (w 0x1da226ec30d0f82 0x1c021ddc59b0776 0x296c3e8425184a2 0x138e25f87df097a) (w 0x139e59685631559 0x18643fc869b0576 0x11b43d181230bf2 0x13e620f84b289ef)) (q (w 0x115e19283cd08ad 0x14362c583d30aed 0x1ac2120c2411009 0xac36e86f102e6) (w 0x31613280c48a33 0x29121cbc1f3072d 0x6641534553891e 0x1de0d880768333))) (q (q (w 0x89a153c9471195 0x994130422782ea 0x906001824084c3 0xeaa0c4c2930311) (w 0x1c1c413455780f6 0x10ec342455b82ca 0xe9e20f83a68877 0x19ca2b7ca1b0f99)) (q (w 0x15722c2c6510032 0x28bc2bb45338a66 0x166e30881c48b27 0x116622c865502c5) (w 0x167616987bb0f49 0x1b322d6c4a70389 0x20842ac410f821e 0x16be16185250aba)))) (q (q (q (w 0x9de1ee82770af5 0x1cd22bdc5af12a9 0x16ce40586db05b2 0x16de3a885470ee1) (w 0x1716232869108cd 0x146a2e4c2d31501 0x12fa2edc51110d2 0x155e42385570f5e)) (q (w 0xe40828a610971 0xe627589c70612 0xc2638c853b0e39 0x29922f7c44913a5) (w 0x2cc3cd43f787ee 0x131c46c85da8be7 0x183612a899a8c03 0x20b22c4c5890431))) (q (q (w 0x11841ec88c306ea 0x940ce810a86eb 0xf662c485da833b 0x812230c2010c15) (w 0x2c9442e42058696 0x20bc15e434b8666 0xfdc4e746118b82 0x14ec56e461389d6)) (q (w 0x19230dc6f91632 0x1d5436880d10232 0x19637c875d0dca 0x1b54228865501a1) (w 0x1bf437487590ec2 0xccc0da80650a76 0x8241d6835106be 0x1274234807d0f12))))) (q (q (q (q (w 0x1ab43e88703090e 0xddc32e834080cb 0x1f4432e86d281a3 0x6d636886d50a82) (w 0x6da1a0c2ff1479 0x1c0413482590606 0xd4c2af87b1119a 0x127406884e30fa2)) (q (w 0x1c740798403090e 0xc34168834081e7 0x1c0422d865b0c52 0x2c1458188bd0232) (w 0x1ec430d823b119a 0x1f441a989870abe 0x138c0b781b3033e 0x3cc0da871d01a2))) (q (q (w 0x121c24e84690806 0x1ec43ab40d186be 0x3ce3e8833306a6 0x1d144aa800f0995) (w 0x153406880f306ee 0x34638e84870932 0x3440dac53b0e31 0x9a6117870081a3)) (q (w 0x1f4c2af87b1119a 0x231407983ab0806 0xd8a068c30901a2 0xc24068874b0a46) (w 0x1ae406a810e81a3 0x18843838163031a 0xac46e82b3061a 0x1b32015c72f1012)))) (q (q (q (w 0x24d4211874f0a8e 0x23dc4de816f0736 0xb3417082910056 0x1cf454e858d0b9a) (w 0x8ec12d8259038a 0xd6c2db89a90e8a 0xb9407e800f1522 0x132c3e88a310f62)) (q (w 0x1d2c380852312aa 0x126424a849d0d7a 0x2b8c22d402b890e 0x1d7437286f90232) (w 0x3cc2a4826881e7 0x16c271816f02d6 0xea41d68a9106be 0x1274234802b1236))) (q (q (w 0xae06884870932 0x1d8437e849f0895 0x11a4079853b0dd2 0x1c0c01b8487093a) (w 0xeb402d83a906be 0x3ce01586ad01a2 0x3cc0b787cf0309 0x1ab43818065006e)) (q (w 0xae24e80d10056 0xde088828d0215 0x1cac08c82ad0db5 0x6440b0406591ba) (w 0x3ce565871481a3 0x20e207ec2551469 0x93c3e683ad008a 0x10241ce8792821f)))))) (q (q (q (q (q (w 0x1c1c33185fb0d1e 0x12d410284b28223 0x1884331830d0616 0xb442fc87070bea) (w 0x6462b08872830b 0x9ba102c52b04e9 0x2904194426f864e 0x1cec113872c84eb)) (q (w 0x2c6a146c6e30dee 0x744d04291898e 0x762638337125a 0xf3c44180f71221) (w 0x2f605e85b481ef 0xab650082b70651 0x9aa159c9130579 0x21d215bca91094e))) (q (q (w 0x25a44aa42098412 0x5fc37742e18a46 0xafa172c70f0d5e 0x1a9a15fc6b1068e) (w 0xafc0bd817f068e 0x178c496832882f7 0x1d4071816c82ff 0xf14091845c857f)) (q (w 0x1b4c2a086d08683 0x275c3c1878686a3 0xd8e00b85d686b7 0xdde37c8ac30eb9) (w 0x15c10d839302ad 0xdcc499851680af 0x2dc05981ee82af 0x17043db84b48437)))) (q (q (q (w 0x5b21cec54f0aaa 0x16d2093c12700de 0xf3c2c384130b26 0x7ea228c3290847) (w 0x149409d855d160e 0x6a20fdc97906ce 0x105a0d4c41109a6 0x15cc2bb84d3016a)) (q (w 0x6a4269827688bb 0x6a622e85ab0822 0x2c5222ec7b51459 0x100425f44958942) (w 0x12fc03b88108803 0x44a03bc1b11542 0x95c2cb414d829a 0x1340e141b1856e))) (q (q (w 0xaf422d82030062 0x17d430c87f90286 0xcec04283ae8063 0x4b4004404d86de) (w 0x1022096c48d07b6 0x70e2fd868f1476 0x25fa101ca2b10c5 0xc8c3f142b78366)) (q (w 0x15743148a048677 0x46c22d851d0cb6 0xebe16984771246 0x43a162c2c50ba1) (w 0x1a744eb410f8672 0xf2415043db85a6 0x14dc38f42a1898e 0x11464e584508813))))) (q (q (q (q (w 0xdd224fc5690e3d 0x1dd438f437582fe 0x1afc0318750894f 0xc6e243831a8a57) (w 0x118a29bc6930cdd 0x131c18f454f890e 0x3c473456985f2 0xc6e24c831a8ae7)) (q (w 0xd8207ac21501e9 0x1c021b0c7f90d36 0xb4c15d44998c1a 0x163c44942bb8246) (w 0x131c2c445779316 0x16362c6871e8b1f 0x1c7a2bac5750e3d 0x158426644c7898e))) (q (q (w 0x15c62b8871e899b 0xf9a2b6c56d0e3d 0x162c38f43e78ac2 0xf3e1e7871e8b17) (w 0x1c7a1e9c3d30e3d 0x15841f043d787ae 0xf962b083e487c3 0x1c7a1f4c56107d1)) (q (w 0xf7438f43df87be 0x161e2c3871e87bb 0x132a2c9c84f0e3d 0x23cc38f44cb8ac2) (w 0x16de483871e8b2f 0x20f22e6c98b0e3d 0x15844ba45d78ac2 0x186e492871e8c1b)))) (q (q (q (w 0x1c7a315c98f0e3d 0x206438f465192fa 0x1966441871e8cab 0x273a060c0c10e3d) (w 0x27f438f465d8ac2 0x19be4c6871e8cbf 0x1c7a33bc92f0e3d 0x15845034135826a)) (q (w 0x1a1e2b088ec8cf7 0x1c7a348c56112e5 0x276438f45e38bc6 0x174e2e9871e8d27) (w 0x1c7a2bcc5790e3d 0x73c38f42198432 0xe861d0871e839f 0x1c7a02cc56100b1))) (q (q (w 0x1b438f469591be 0xa5614a871e80db 0x1c7a342c6850e3d 0x262438f46318c62) (w 0x1a9e4c8871e8d3b 0x1c7a29ac5350e3d 0x11cc38f46a990e2 0xdfe1bf871e88e7)) (q (w 0x1c7a355c9fb0e3d 0xfe438f46b1929e 0x1ae653d871e87f3 0x1c7a35dc9bf0e3d) (w 0x15842a946c39126 0xfbe2b083ee8aa7 0x1c7a324c5610c91 0x3c38f46c59636)))))))) (q (q (q (q (q (q (q (w 0x1b06360871e801f 0x782327c64f0e3d 0x15841d141e18ac2 0x3a6074871e8747) (w 0x1c7a09ec5610279 0xb2438f46538ca6 0x10ee21d871e8593 0x1c7a286c50d0e3d)) (q (w 0x15842e246cb9442 0x1806300871e8b8b 0x1c7a2c4c5890e3d 0x167438f427784ee) (w 0xf661ec871e8b3b 0x184a00ec01d0e3d 0xa4438f46138ac2 0x5fe0bf871e8523))) (q (q (w 0x1c7a0d8c5610361 0x3dc38f44238846 0x1b36440871e81ef 0x1c7a05ec0bd0e3d) (w 0x158402341a98352 0xa86150871e808f 0x1c7a228c4510e3d 0x15a438f437586ea)) (q (w 0x15a62b9871e8ac3 0x1c7a07ac0f50e3d 0x15dc38f457395ae 0x163e2c7871e8aef) (w 0xaf2104c2091541 0x46c23b82d50a0e 0x173c297802e8237 0x1514380402f8ba2)))) (q (q (q (w 0xbc455186328a0f 0x1b46008870e8d9f 0x1f52369c32315e9 0x9ea36ac89704b2) (w 0xd1435746d782ee 0x68c0cf839a8db7 0x1b76008831c8347 0x6ba36fca110e45)) (q (w 0xbb4013844900aa 0x6ba370c2af063a 0x9c37081130296 0x1bbc0bb86d905da) (w 0x5bc157831d05fa 0x5f40ca8678855f 0x61c0b886788dc3 0x1c5c24e81718db2))) (q (q (w 0x1c5a371c6c70dc2 0x63c0c586db8db6 0x5dc0b986da8dcb 0x5de372870f04f6) (w 0x19f438b46db8dc6 0x19f636d86d9093a 0x49e0938ac90945 0x49c420806f15a9)) (q (w 0x128a093c96f0052 0x49c15f80e3028e 0x13c420412792de 0x49a0a3c16d0132) (w 0x14c0d74127801a 0xa94319825d035f 0x187438782f10dba 0x19f43578029024e))))) (q (q (q (q (w 0x1b6c36c896f093a 0x6ba093c16f0dc6 0x1b3c319825d0206 0x1c3c17886dd054a) (w 0xd14093816f0c3a 0x173c0ed828e835f 0x524420819d0212 0x51c0278125028a)) (q (w 0x52617e809f0132 0x13840cec5470e31 0x78c02a843910fe 0x7140a9810b03ae) (w 0x2b1c56780c91626 0x1c4442081250012 0x52403d806f00ea 0x2b1c56781c480eb))) (q (q (w 0x1d40128027024a 0x1d6093816f035e 0x1d603a81770db1 0x52603a81710d8d) (w 0x1c3c0ca8a930e2d 0x1d4363812705fa 0x5f414b871682e3 0x1b1c0a481710dde)) (q (w 0x12ea03ac16f00ea 0x60436387170ff6 0x49c0b786ef02f2 0x52617e80750d5e) (w 0x65c0b8c4bd0e2d 0x5bc0a481778e1e 0x49e03a86af024e 0x1b640b9818b0cf1)))) (q (q (q (w 0x1d603a86af024e 0x12fc36c86d70e2d 0xd62093c00d02de 0x9f20a4c32707fe) (w 0x8242ab87110606 0x5d437781870d8e 0x62c357816f00ea 0x49c387818f0e2e)) (q (w 0x53426041278db2 0x1874368414d913a 0x5ce0b781091082 0x51412e8147115d) (w 0x13c0a68173019a 0x5bc04c809f00aa 0xafc30e409f824e 0x32418e80090e1e))) (q (q (w 0x13c0b7814b028a 0x340894147824e 0x4a430e414b82de 0x49c12e870f02e7) (w 0x1540a6814682eb 0x52c093816f0142 0x49c0668174828f 0x52c0648951028e)) (q (w 0x28204fc127013e 0x76c4af414784ba 0x51415f80088297 0x5bc420810b0192) (w 0x5cc093804f001a 0x49c02986330e1e 0x11540a84145813e 0xaac12e82ed012e)))))) (q (q (q (q (q (w 0x3ec093816f054a 0x206c0a580a0812f 0x18740598a7f162e 0x49c0b788410012) (w 0x51404b870f01f6 0x1c45684097813e 0x26400b809700e6 0x26200bc14502de)) (q (w 0x282038c16f028a 0x187453f82b503b6 0x27c183807112a2 0x42c0648037028a) (w 0x49c006816f002e 0x1c40a3870e80e3 0x340a28017006e 0x10c02b401782de))) (q (q (w 0x33c06483290012 0xde093816f02a2 0x18742ae85670e39 0xdc10b82ed0e1e) (w 0x1ec5684037824e 0xba4387861d00f2 0xdc0e280cd162e 0xff42cf4037824e)) (q (w 0x1f943e2815f0502 0x1c4c3f485a70d12 0xa9423484131506 0x56c38a8299020e) (w 0x4ac05c82ed063a 0x1c3c06480b30176 0x104377861d0012 0x5bc3908037024a)))) (q (q (q (w 0xa409380750e46 0x23c0488027004a 0x204c0574037802e 0x19bc4a2871a80af) (w 0xf841e0871d09f6 0x1fb405f88110726 0xa1408683590292 0x714154828b0526)) (q (w 0x1234114871500ae 0x2c5c0a982d308d2 0x32438087f10e22 0x1bc03d812501be) (w 0x1c3c30e895100f2 0x5bc38b8037055e 0xa409380750e46 0x23c0488027004a))) (q (q (w 0xde0938129002e 0x27202bc129024d 0xa0414981c50426 0x192c525406f907e) (w 0x16d439087b91422 0x1c54330806f00b2 0x6640278469091a 0x39442080df0e26)) (q (w 0x35408080ff01f2 0x1c3c30e812502da 0x5bc16682ed05be 0xa409380750e46) (w 0xdc00b8027004a 0x2102013c0570e2e 0x4940b680f912ce 0x5c012812702de))))) (q (q (q (q (w 0x1b72012c027006e 0x9430e870f01fe 0x5c013816f00ae 0xdc008809c8053) (w 0x9430e870f02de 0x18cc1ac403780ae 0x5bc01b805500a6 0x9430e870f024e)) (q (w 0xc72014c02900ae 0x5bc066810304ba 0x2541334037824e 0xdc014815b00a6) (w 0x9c012861d0e1e 0x49c0b7801700ae 0x1bbc0c08170802f 0x5c357816f05fa))) (q (q (w 0x5c357816f02ee 0x1c5c47b8a86804b 0x49c38782e5032e 0x9e01280170d5e) (w 0xa638b818104f5 0x9c014849b056d 0x5c3578127004a 0x962238572802f)) (q (w 0x1c5a013c00d1111 0x5c36380270dc2 0x340d584be802f 0xa600b868a804f) (w 0x6b4591849b143d 0x13e00684b8806f 0x1c6417f85490e01 0x502029c00d021e)))) (q (q (q (w 0x14c02ac56b0e52 0x24ec1d540538dde 0x7d4310805b0f8a 0x1bbc029870d0052) (w 0x1c8c38a84bf0336 0x5c234849d0912 0x1c3c00680270d5e 0x2be42b540538736)) (q (w 0x1d8c029405781aa 0x1c02029c00d009e 0x3459b4059870e 0x1c601386ae80df) (w 0x172203ac49d0971 0x1c3403cc23b0a3a 0x14c17f8a410fba 0x151c2a487110e02))) (q (q (w 0x1c8c25c8469150e 0x6b40d3870f00ea 0xc2438c800d002e 0x12e203ac00d097e) (w 0x4140294047808e 0x3425f8a89034e 0x34023407b80ea 0x180c529404780ea)) (q (w 0x1274244865d0e2a 0x1b1c0238713009e 0x1d40068017068e 0x14f438e8027150a) (w 0x1ec03786ef0e22 0x1c444e68a88808f 0xc5c29e8719098e 0x1c74023800d0a76))))))) (q (q (q (q (q (q (w 0x188c34d85bc80eb 0x246244800e811f 0x2561be84f503d5 0x25e00683471512) (w 0x14a03ac0750fb6 0x9c5424053868e 0x1bbc00b87a3013b 0x27e03d870d00de)) (q (w 0x118c08a891700e1 0x1bbc00b871314de 0x1c6023848900de 0x1ec037809d0ddd) (w 0x5941a3856a813b 0x1c540388403013a 0x1bc3778017013e 0xa2038c07b0e22))) (q (q (w 0x1c43838621068e 0x1c62014c70d00ea 0xf0424b871b0b9a 0x254c25d85430a8e) (w 0x1c4c1a386c7001a 0x9c3578a85006e 0x1bbc2dc8029035a 0x1d4390804700de)) (q (w 0x13a014c07b0e22 0xa60148723093a 0x15201bc2ff1369 0x1abc01480470122) (w 0x69c0d6839b0e1e 0x1bbc01380531446 0x25c00684b900de 0x172a013ca23035a)))) (q (q (q (w 0x9e013871d00f6 0x15638e853f0281 0x1c62037c98712f5 0xc0c140718a82) (w 0x1ee32781b480eb 0x1c7403d82ad0b95 0x122c2478a6f134e 0x2d4239407b8fce)) (q (w 0x2462e9849f0d8a 0x2232038c0710e35 0x165c24289f9058a 0x127c537843310c6) (w 0xb2431840978c0a 0x1c204ec091093e 0x1a1432780090cd6 0x214c537888d1396))) (q (q (w 0x6e204fc091093e 0x2a1404c809b04ba 0x16c20b8867002a 0x5c0b0816301aa) (w 0x198c09987070dde 0x1a1421d84190966 0x4dc25683a1072a 0x165c04f8115025e)) (q (w 0x2442bc8a6f002e 0x5632a8469095e 0x1e6c2ff80d502c1 0x54259848f0cda) (w 0x1a1420c80970e2e 0x4dc09983a10dde 0x11a40488a6f002e 0x137c03d8070802b))))) (q (q (q (q (w 0x11cc3548857003e 0x29bc32a809f0b2e 0x19ac03a8070803f 0x223400f800905fe) (w 0x24424f885314de 0x45400a401f8caa 0x7ba00ac09d003e 0x29bc48784c904c6)) (q (w 0x343668685002a 0x54263819c803f 0x1c443a6801f0e22 0x26b45624015803e) (w 0x7e3608697042a 0x19c1e587e102c5 0x18b417185e10c8a 0x1d606c80db0c6e))) (q (q (w 0x11e419489c10e45 0x12dc1c2807507d6 0x114c00b84f90766 0x131c1e480150e26) (w 0x304037832880eb 0x1be26383c90a46 0x165c27283250529 0x1b0c2be806f0b4a)) (q (w 0x1f943c584050782 0x1fa403a86630cce 0x131c150801f0e42 0x12bc1cc80150e26) (w 0x1c3429e871d033a 0x174455c8a5e803f 0x2c32037c523090e 0x110c03787230c7a)))) (q (q (q (w 0x91412486190c42 0x89c2fc87070476 0x1abc542870f122e 0x5c22e82090366) (w 0x3640ae856b0732 0x1b6408b80150e26 0x1c5c28f870d004e 0x21f445d401f803e)) (q (w 0x1b0c29a899d000a 0x13b419483d30cb2 0xf40ec851f0792 0xcbc38c84c70812) (w 0x54389801f0656 0x17ac33a84e8803f 0x238a037c721084e 0x9541298ac51486))) (q (q (w 0x16cc42a874280eb 0x18a434c83da80f7 0xd2c3cf83a8812f 0x1e1c09182ee8133) (w 0xfc0248152813b 0x1ec2d98724807f 0x2dc1b180f08093 0x27e20f80a680f7)) (q (w 0x2dc00483730751 0x28603d840f01ce 0x2dc050824f01d9 0xea2050c07b081a) (w 0x22059c07b081e 0x2cc1b880b706c6 0x1c5404e870c8167 0xc9c050891a813b)))))) (q (q (q (q (q (w 0x1ec206840f0c1a 0xf3c04c40a18166 0x266050807b081e 0x1abc38e82a30e2d) (w 0x2dc3ce80088143 0x1ee03d8099081e 0x12fc25e88750be1 0x2dc077819f11ee)) (q (w 0x12fc0b383ac8133 0x2ce03d840d081e 0x1ec05983630131 0x2ce22f86608133) (w 0xeb205ac36301dd 0x3ac207800900fe 0x2dc05a807b016e 0xc9c1b283e2816b))) (q (q (w 0x2d41b988408173 0x11bc04f40bb80f6 0x141c3af86e70ef2 0x134c48d409f8e0a) (w 0x27c2d880bd0992 0xc041818169007e 0xf8c1bd83f507e6 0x2641e0803b07d2)) (q (w 0x2e4059871306be 0x2dc03d80b501ca 0x2d40718a4f0176 0x1f5c1d5807b016e) (w 0x2201dc07b016e 0xea01fc4c7141a 0x1ee52c803b802e 0x3a04cc03b0821)))) (q (q (q (w 0x97c299409f87ce 0x2c0416a80308167 0x43a05ac4770236 0x5fa05bca291396) (w 0xdd205cc4c71392 0xf24318832907fa 0x1f3205dc4c70ca2 0x14b432940bd86de)) (q (w 0x2fe29381c509de 0x148c5188a290d21 0x217424640c1821e 0x336537836f0f32) (w 0x22b40fd85f30271 0x29bc06681ef0f32 0x33e2638494819b 0xa8206fc4c70b09))) (q (q (w 0x39632f80e38172 0x2c2a073c31b0971 0x20541bc40eb85a2 0xa2416385db0586) (w 0x76453688250a6a 0x640028003007a 0x1a52076c409098e 0x10a436c40ef898e)) (q (w 0x1bbc38787230e2a 0x15d418081ab0afa 0x83418c837f04d6 0x12f44ab855d0c82) (w 0x7419480510586 0x3bc1f18673001e 0xf40ec80ed0782 0xc00284c70032))))) (q (q (q (q (w 0xca207cc4090396 0xf642c385ab0c6a 0x131c07c821909e2 0x3e6204803d03b2) (w 0x74102838b00a1 0x3bc1f18673001e 0x6407c86b101da 0x7642638003000a)) (q (w 0x12e2076c409007a 0xb0c339817f001e 0x22ec2048231046e 0x1b2a07cc0ed098e) (w 0xeb41bc40fb87ae 0x14d407783e281ff 0x1ae416180ff000e 0x102417f8231046e))) (q (q (w 0x3e407684c71176 0x3e62e184b881db 0x3e42e688d9006d 0x19dc00383e30a6a) (w 0xcd41a9833706f2 0x5fc35c89e10652 0xde07684c70586 0x1954161817f0971)) (q (w 0x19da01bc4c7006e 0x12e432a85c3001e 0x1b0c1eb803e801f 0xcf419a83290b16) (w 0x14a40bf84c7001e 0x102c1a1400f81da 0x3e619a8a02807f 0xb04189802905ed)))) (q (q (q (w 0x1744102883b097a 0x16dc33780f9136e 0xdc07684c7001e 0x23442d58294801f) (w 0x131c01f8a6d0b9a 0xa625c800f01da 0xa201fc3dd0011 0x3e448289b70646)) (q (w 0x1a5433780ed098e 0x7044da40f9898e 0x13fa07fc279098e 0xa207fc0ff12ba) (w 0x3bc07c83290726 0x75411289b48053 0x26841a981cf0abe 0x3c07684c70646))) (q (q (w 0x40601b80f90a1e 0x7042cf800d11b1 0xcf40078233039a 0xeac26383390cee) (w 0x143c07681010052 0x40e077803701f2 0x41e0e084f30b3d 0x136c08380e90621)) (q (w 0x272419c81030cee 0x3bc08083290052 0xdc00780f90422 0x58a007c4c701da) (w 0x58a014c0670242 0x6ec09c40378bfa 0x1aec380406788ca 0x1b3445b817e81db))))))))) (q (q (q (q (q (q (q (q (w 0x5fc00d40ef898e 0x269401f401b8652 0x1ff4053403f8826 0x1582053c7170e2a) (w 0x1572059c5250166 0x29c0b7860713da 0x1494337835f0166 0x3c26382c300a2)) (q (w 0x2ce2d58218814f 0x148c2e882c11411 0x27c0598051014e 0x4c0e483c114de) (w 0xf420484170586 0x10642f1817f0ce6 0xcfc00c814f003a 0x131c0018005134a))) (q (q (w 0x24dc463831e8027 0x1c3200cc4d70f62 0x7633685e70572 0xb3400e84b70e2d) (w 0x79c04d89df0776 0x64c49b401d8586 0x8d400e40518646 0x77c0f1810902de)) (q (w 0xc7c0e284ef03ca 0x2c400c865300a2 0x209420b826d077a 0x1b4c20c83dd04ee) (w 0xe342b4803f0012 0x19bc1b3839106da 0x3c19182c30a52 0x131c31580ef0036)))) (q (q (q (w 0x3dc2e640198026 0x76263800707ba 0x3fc03681c115c9 0x6c19182c303ee) (w 0x242638535079e 0x104a01fc013003a 0x6e0bf801b079e 0x241c78afb007d)) (q (w 0x7400d84c70a4a 0x24025866f0026 0x6c1618013003a 0x1624300401d898e) (w 0x7e445d85350816 0x4c003836d03ee 0x74263801b0586 0x6fc460403f8032))) (q (q (w 0x194c1de8231039a 0xf7413b81a9104a 0x4c00e803f0012 0x64263801b0586) (w 0x662c681c48027 0x1b0a00dc2e11231 0x12da00ec5770b1a 0x6c2bd403f883e)) (q (w 0x12e19c84d88037 0xe0c01a820b0a41 0x50c2e080a90016 0x1a6c0b0896308b6) (w 0x188c38387c50bea 0x2aa01ac4770c42 0x179c186830b03a2 0xbfc01040518c52))))) (q (q (q (q (w 0x1960ae80648043 0x1462036c3350481 0x267a04dc28702f6 0x1b443a409f8102) (w 0x1e44377406d813e 0x1c4c20c84450ad6 0xdc41d440a78782 0x1fc03683088153)) (q (w 0xd52036c609133e 0xc1440e82cb01a6 0x4ec2b88319036e 0x1b448e855f0942) (w 0x29c25f80a906a6 0x16c04f837107ca 0x122400b804300e6 0x121c242848310ea))) (q (q (w 0xc00380f10c12 0xdc4233899f00fe 0xdc4304887510ba 0x132c25088cc80db) (w 0xdc42c9809f0e02 0x2aaa039c3710f9a 0x1fac27c407f813e 0x1f4c2d887210fd2)) (q (w 0xab438983a90656 0x1ae4250856d0726 0x11a403f80430a2e 0x171423383c108ca) (w 0x5c0368073000e 0x1c5c0018371133e 0x1044cf400380da 0x125446640038006)))) (q (q (q (w 0x2bbc00440078e02 0x55c0fd40418006 0x151c1b540438a4a 0x264c020406d901e) (w 0x1fe19a8b2880e7 0x124204fc46d0c99 0x142053c2bd0bca 0x11a41f840a9840e)) (q (w 0xbcc4b7802e8157 0x1e1c03480dc8163 0x712014c0290f46 0x2a940e240b38162) (w 0x10b42114087810e 0x3761e8800881a7 0x169203dc07b1099 0x4c438040ef83a6))) (q (q (w 0x28e42688a4c81e3 0x1f9423683c50afe 0x3de14186630cfe 0x27e395809f0e69) (w 0x3e61e2846d165d 0x1c6a07fc9f50e01 0x1102080c50707f2 0x177c2ea81bd059e)) (q (w 0x17fc187816501b6 0x47408f866d0c52 0x1abc1dc861f096e 0x2262081c711150a) (w 0x4440b2839f074a 0x4264ed8722820f 0x1c5451c80f70155 0x2ae390841f0a02)))))) (q (q (q (q (q (w 0x1c62068c46901a1 0x107c07b40238046 0x1dc42a087788217 0x1c5435986d8821b) (w 0xc542484111804e 0x1c8403280491216 0x109401386d880cb 0x163417989288237)) (q (w 0x48612d855c823b 0x1c343f481030e41 0x1702081c7130e1e 0x1c42092c4f90f6e) (w 0x4fc186401f803e 0x4a62ea8440824f 0xbd2097c52312e1 0x4ce29181318862))) (q (q (w 0x9545524137946a 0x11bc09886d88273 0x1c5c291806108d2 0x48c2a5870101fa) (w 0x4c6386839914e6 0x48c09dc7fd00c1 0x4c638681310e2e 0x135411c413f802e)) (q (w 0x204c3e48379008a 0x17440e28865041e 0xe8c013813d1232 0x29cc291801b01fa) (w 0x6e2a587010732 0xf1c35185ff0051 0x1b64032811b07f6 0xa614f80270e46)))) (q (q (q (w 0x1c8c36c803503e9 0x9c09180490616 0x1c842a1854d0052 0x4fc386801b0e1e) (w 0x26c12d84008037 0x57409f801b02de 0x1c5a00dc54b0e02 0x3c53940298276)) (q (w 0x5c00d83990262 0x210c3ff401b8e2a 0x15ba01ac3a31462 0x11608780c11356) (w 0x39a032c00d021d 0x21ec55f409b801a 0x30609187a308b2 0x17441fe8a250949))) (q (q (w 0x1204166812f1252 0x30402d82210446 0x30609187010a46 0xd7c34785d90751) (w 0xf143d1843f0bf6 0x4c600d871081cf 0x71423489e70db1 0x1fa40558a39101a)) (q (w 0x140426780fd0e2e 0x30438740ab878a 0xd41e280450156 0x148c02287130e1a) (w 0xeb201ac1310036 0x39c02d8045818e 0xf1409187e90157 0x194389809b0183))))) (q (q (q (q (w 0xd609880350e1a 0xf14060811b0e45 0x1c3439080650e26 0x6e00d80350e22) (w 0xd64b78a5b00fd 0x2e41d6822f0b05 0x1a9a063c10f0672 0x23840e28009077a)) (q (w 0x131c07e887d03fe 0x19b412280508277 0xb444b5813d8a12 0x1abc36c806b0966) (w 0xc6c38d87170fd2 0x843868469006a 0x574182813b018e 0x2a3a01ac01b0262))) (q (q (w 0x4fe48d83ad0a5e 0x25ac27c813d00d5 0x1abc36c846f05a2 0x1c4c38b87210fd2) (w 0x84386809b0e36 0x574182813b018e 0x10f2035c01b0262 0xcd409c806b0162)) (q (w 0xc1409d8035027e 0x1c3c00d813102ba 0xf044d8802c806b 0xda41af805b087e) (w 0x23f43e683ad0da6 0x43c05c8339021e 0xe6c11d8036805b 0x19cc21a858300b6)))) (q (q (q (w 0x48c08780b9005a 0x4c400d870d0e1e 0x102411b83ac805b 0xf5c00e8086806f) (w 0x21f401b83350652 0x23840ff80091392 0xd843324037898e 0x1fa438b846d0506)) (q (w 0x1c6c39182d30246 0x1424308406b8e1e 0x1b6423b83af0a06 0x1c8c169871b004e) (w 0xd4035870f0246 0x4c401680370e1a 0x2b0c391401b8036 0x6c380870d0e1e))) (q (q (w 0x1e342d2401b806a 0x156411d84e513b6 0x1692016c57f0aba 0x18a43c589db113e) (w 0x14742de86a30d3e 0xb62bf82d3005a 0x6e00b801b0e29 0x1c4429e80358e3a)) (q (w 0x1ae0878712806f 0xb9a043c419083e 0x36423587c5116a 0x28e4331805f00ba) (w 0x1fa401f80e715e6 0x341df810f0e26 0xe6426787170d5e 0x112058c70d0246))))))) (q (q (q (q (q (q (w 0x19cc38987e9078a 0x154438b40c78246 0x1f406341318fd2 0x1c0438687210162) (w 0xdc01a853f0a72 0xce410140b18e2a 0x36445a40c7821e 0xc43c382e708ea)) (q (w 0x188431187070f8a 0x89c2fb805f00ba 0x31c36c871305a2 0x1abc18b8047049a) (w 0x14e429f81230732 0x25b41a28722808f 0x1c4c1e280450236 0x14fc380807d0ce6))) (q (q (w 0x1c843868123008e 0x2c401b801b006a 0x11638780170e2a 0x4a023c04b021d) (w 0x554089404b81c2 0x1c8c36c80c9034a 0xa6414882d305a2 0x1f4357405f87da)) (q (w 0x1e1c45181c3077e 0x27cc093407d8246 0x19b402e86290baa 0x1abc1df84a9114a) (w 0xfc138879680bb 0x1b62058c555048e 0x17c058896b0486 0x1f406a80db00ba)))) (q (q (q (w 0x28c38987e9001a 0xa6c14e80090096 0x3c14c83ed0e2e 0x1c8401a870d0246) (w 0x131c01b81ff11c2 0x11c0988643008a 0x3c26380350e42 0xd601b80450036)) (q (w 0x1c5401a801b062d 0x12d200dc0170e1e 0x175a01ac3b108f6 0x1314056403788ae) (w 0x16fc16b81fc808b 0x1c1c34d86210b7a 0x1bac48c40478bf2 0x1afc29581c5044e))) (q (q (w 0xb4452b85d08097 0x2ca02ec523059a 0x1c4a02fc1591086 0x12d401f8469006e) (w 0x58c125811500be 0x189c3838669150a 0x148c02e830d0c42 0x124c48c40378096)) (q (w 0x1adc0e28063051a 0x3f412980370e92 0x157411d870d02ba 0x574182801b0a46) (w 0x24843388044806f 0x177431b862f0c8e 0xd41d9811f08f2 0x1a6c33481631422))))) (q (q (q (q (w 0x188c31387070cfe 0xb4c2bf89db0c42 0x1c443908a850e46 0x12e00d8453099e) (w 0x269420983370259 0xa6c528405d882a 0x1b6402e81030fd2 0x11c0e3824b01aa)) (q (w 0x3435782450492 0xb4c2a685010036 0x1c84391857f0e1a 0x140438680370096) (w 0xde38b8711150a 0x2a42023c9610969 0x1c442a5870104b6 0x19c432380448097))) (q (q (w 0x1bc21385dd083e 0x284401a83b308f2 0x19fc34d878b0cd2 0x188431186250c4e) (w 0xb8c02340358afe 0x13e2022c069073e 0x17438987e900de 0x1b64022816501aa)) (q (w 0x1e2c15e83b3022e 0x1a7c2ff85e70cd2 0x8042de86a30d42 0x275c0e880a5040e) (w 0x15fc01a82d713b6 0x133c006872305a6 0x1c842a5850108a6 0xdc045870d0096)))) (q (q (q (w 0x1c5c388801b0a9a 0x41a01ac7110a3e 0x1c4c00f8721083e 0xd4263801b0122) (w 0x1ca00fc7110e2e 0x266439140358fce 0x1ca01bc89b083e 0x1c4c01b804588d2)) (q (w 0x283c38680bd006a 0x1c8400f801b06de 0xa440f740378e2e 0x1254470800907be) (w 0x7c0018037098e 0x1b7a00fc70f0036 0x8ec18686230d36 0x121c27680490abe))) (q (q (w 0x13c23488750912 0x147c00d801f0e42 0x8ac2af40378e22 0xc1443a84ed1342) (w 0x131c04880e30972 0x57400d80370a3e 0xd7201bc711003e 0x283c43a4047941e)) (q (w 0xdc1b780730093 0x5c387801b003e 0x157a01bca73003f 0xca422784ed045a) (w 0x12e09587ad07aa 0x1b6402588e10011 0x154c00184cd05a2 0x2ba4005824a80bb)))))) (q (q (q (q (q (w 0x7b438381bd0bbe 0xc34240862103d2 0x624017400b822e 0x14c427681c50652) (w 0x11a409c855d0abe 0x2017c00309f2 0xaf406d80330252 0x17fc2f38ae90496)) (q (w 0x8ec017866d0c52 0x12c36c81170016 0xc1cc80090146 0x174470829b053a) (w 0x1c6c00685450a0e 0x1c3403287130e2e 0x7c26680370e42 0xcc2000c01b0aa6))) (q (q (w 0xc8407586390ac6 0xfc1a6838508fe 0x1e2c33485a909f2 0x189c2c086170fca) (w 0xc2c3ec86210c4a 0xe6422984cf00ba 0x194389841f0b72 0x438d87170a0e)) (q (w 0xdc390801b0e1a 0x107c0164001803e 0x19438987170e46 0x401b87210e1a) (w 0x1c3c00b801f062e 0x173c29880188003 0x270c194400b8ba2 0x166c0e2850d0b1a)))) (q (q (q (w 0x1f9c09c800b04ae 0x574182800d00fe 0x1414054400b8036 0x13e409287f30cda) (w 0x21440a401985a6 0x11f436c86930012 0x1c4c283801908d2 0x1c3438d87e90e46)) (q (w 0x7c0058003002a 0x6c0008721006e 0x7c18b40018e2e 0x1c3c00b80010017) (w 0x7c04d80368003 0x21d402740158002 0x400f801b1376 0x8c000c00b002a))) (q (q (w 0xdbc33d88608017 0x27242918a310f66 0x30438940158996 0x1ecc1b78715002a) (w 0x2c000870d0996 0x540008070802b 0x540008308802b 0x1a6c27382ba802b)) (q (w 0x188431186170f8a 0x54391401985a6 0xb5c14e860a8037 0x6440f80330402) (w 0x11b427b84dd0566 0x2b0c169857f0246 0x140400d801f8e2a 0x1c4a00dc70d0e42))))) (q (q (q (q (w 0x11a431f812510ba 0xaf408a84650962 0xb4c2de86a30bce 0x14740f387230bd6) (w 0xf241b785110a36 0x132c390870d0036 0x1c5c00580150002 0x7e00f87208037)) (q (w 0x2c444c980030011 0x1c8c00f86ad005f 0x5400084cb1156 0x1c438b801b0a02) (w 0xac25c40158002 0x41d18a310037 0xcc230401f802a 0x7e00f87228067))) (q (q (w 0x101c58283c10a9d 0x35c3f281150246 0x10641c4895b111e 0x1c4c1a8802b0972) (w 0x12e419d842b113a 0x540008a3d0056 0x7c3b7801f0e42 0x7e00083090002)) (q (w 0xde28e808f0615 0x32c40f84190769 0xfe169857f0736 0x11a4025ca950059) (w 0x188c34d85bf009f 0x176169857f13b6 0x1b40b180330579 0x13f2019c15d0d7a)))) (q (q (q (w 0x211406a83ff1552 0x146a02fc18d0956 0x2594003836f046a 0x17fc2f3803300be) (w 0x147429285bd0d46 0x1574025855f0832 0x14042dc84cb005a 0xa6c14c82d30afe)) (q (w 0xfc02e823b053a 0x400a801f0e1a 0x13c40f40078e42 0xb4c01f8347000e) (w 0x54390857f0e1a 0xc240008071003e 0x1ea003c70f0002 0x13e200aca870b32))) (q (q (w 0x54593401f808a 0xb608e85ac802b 0x112c2fb808d0969 0xc40c286230cca) (w 0x1abc36c82d108de 0x1c5c38a802d0063 0x484280821d0732 0x1c3401180f30a46)) (q (w 0x1c4000868d000e 0xb600080ff0002 0x6c3d883571301 0x27fa00dc5230b6e) (w 0xcec21582a706f6 0x6c3a584b914b6 0x1c000802d0056 0x6e39180010612)))))))) (q (q (q (q (q (q (w 0x148c01a89870751 0x2c038802b86de 0x4184801b0002 0x15241bb401b8e46) (w 0xacc10080a4805b 0xa0c25a85a3011a 0x129c311866513b6 0x3cc38a846d0b3a)) (q (w 0xce169829d0536 0x1c5201ac43910a1 0xcc4eb8623094e 0xb4c0ae802d0a9a) (w 0x1c3400d87210e2e 0x22019c0070002 0x2184217850b0bda 0x12ac010869d036e))) (q (q (w 0x218c50f807b10be 0x560218015164e 0x1b6442288e5075d 0xe6c00683470972) (w 0x2d4357403f8b72 0x1a6c1a380770db2 0x188c2b586170f8a 0xfc4eb835b0c42)) (q (w 0x1c541cc815d005a 0x1c042dc8007002a 0x4386801b005a 0x56005803302ba) (w 0xaec15e876d13b5 0xa6c05186190c42 0x242fc8707053a 0x20404287a303ea)))) (q (q (q (w 0x2c1429b812300b6 0x1c0058015021a 0xb438082d30b72 0x574000870d0036) (w 0x235a00ac0010612 0x1562016c161022a 0x1f4c234855f00f2 0x264c1d48073019a)) (q (w 0x1c34000800b06de 0x57400380150036 0x4184800100e2 0x285c44840018e1e) (w 0x5c000400788da 0x5fc4f189048003 0x2e2c784c70b5e 0x2a4200ac37d01e9))) (q (q (w 0x6e4198af1041a 0x7ac15488a7123d 0x3421b8ac500ea 0xdc48f403389d6) (w 0x1d416982990afa 0x343918ac511c6 0xb63ca802c806f 0x23ea01fc1b3097d)) (q (w 0xf0419840458b0e 0x18fc0f7863b0692 0x36c08a82e30db2 0x1f940b281630496) (w 0x7c33686630bfe 0xe6426787bf06de 0x12bc3f487210e26 0x16c4b287be8097))))) (q (q (q (q (w 0x26ec1ae404b8096 0x13e006831714d2 0x13c1b780490f31 0x17ec34784070782) (w 0x15c4b686d91152 0x3438b803f00a6 0xfe389804b02ba 0xdbc00f841f0059)) (q (w 0x19401f870c805b 0x12e53a8088807f 0x14fc044403f807e 0x2434412404f8e3a) (w 0xf14055403b8076 0x1c343f4871501e6 0x19401f8713095e 0xf0400e80be80a7))) (q (q (w 0x1c8c23688b30aba 0x1c6c263801b0022 0x1fa4029804f0a0e 0xfc0798715095e) (w 0x37c38d401185f6 0x14c00882fb0a0e 0x1b6200ecad10023 0xa4234846f026e)) (q (w 0x1c54079806104b2 0x12bc53987110d6a 0x46008803f003a 0x11a40d989430d8d) (w 0x43c25c84bf0e26 0x1c8438b871501e6 0x76008803f001a 0xa638b800f0e35)))) (q (q (q (w 0x4401f8507003a 0x1e62008c04b05f6 0x9bc30982ad03c2 0x761b780bd141e) (w 0x1c8a01fc4cd0da9 0x15ac38b871501f2 0x574389826f0bde 0x15ac04f404b84ca)) (q (w 0x12c2f7872d0d92 0x7405b871304de 0x9940ae803f0072 0x2b44008804f09d6) (w 0xbec080403f85f6 0x12e008804f007e 0x22fc00580bb01c9 0x13c02582fb0e02))) (q (q (w 0x2e00b8011007e 0x2e00582fb01fd 0xccc21c80990069 0x2c13d40118652) (w 0xdbc00180668017 0x1c0201ac36f0092 0x8d4380403f83e2 0x12e28a87008093)) (q (w 0x1c02027c21d0cbd 0x8744ea40539516 0x17e10e88ba80bb 0x1c02030c87d0e01) (w 0x8743244063960e 0x6e10e801a80cf 0x1c02034c21d0fa9 0x1e9c380406d9262)))))) (q (q (q (q (q (w 0x1ce0ff870080df 0x6c2010c0210e01 0x1343804075843a 0x1e64708700809b) (w 0x33a03dc4710e01 0x1854380407d843a 0xce019870080ff 0x1aa01bc0370e01)) (q (w 0x982035c4190842 0x252040c3991172 0x34c4e584510022 0x18c2ae40118016) (w 0x205a031c52506ce 0x132c04082ad0322 0x1ee293807a8103 0xf34004821b0825))) (q (q (w 0x17a2026c003009a 0x146c289835f0a3a 0x9a41928274810b 0x2260218965102e) (w 0x11622480451599 0xac403dc07b0389 0x1162248573008a 0x22e2ce805b000d)) (q (w 0x126406180931481 0x11a046c06314ee 0x31c343836f055a 0x19e0418066808f) (w 0x20e27181a100e9 0x23e0788adf148d 0x27da048c2eb0389 0x291c46d409388da)))) (q (q (q (w 0x1c3a04ac449158a 0x12c19440998016 0xec00980fb01d2 0x3b403c80730012) (w 0x2626389cd005e 0x4e00580010ddd 0x124c084402f8786 0x89c33686d90c52)) (q (w 0x16ec35780a1049a 0x104234896500b6 0xc5c38e836f00fe 0xbac02b80d08077) (w 0x13540ee404b8552 0x71401f806f04a2 0x16d42d888870096 0x14c42583290b22))) (q (q (w 0x25bc048403f8dde 0x14e03689cd00de 0x1a3c4f3808f0389 0x27432b846900ae) (w 0x2c38783410dfe 0x1c541e286ef0e1a 0x285c006810f0e26 0xfc01886af077e)) (q (w 0x1c5c0798713078a 0x1c5418b871d0a72 0x1bbc01d810f0732 0x34005870f0e1a) (w 0x297201fc02f0612 0x130c13f404b8096 0xe0402986810bba 0xc42fc841d0836))))) (q (q (q (q (w 0x1e940738459087e 0x12c01f805b0b76 0x3cc38b85a10b72 0x14e418b8713078a) (w 0x3408783990e2a 0x1c3c38686ef0076 0x1c74184802f0016 0xe7400c89da8063)) (q (w 0xc439182d308da 0x1c5c377803b0e2a 0x2c387870d0e3a 0x2200cc3c30612) (w 0xc2400c83170d62 0x1ffa004c017005e 0x1bbc000800d020a 0x6600483090016))) (q (q (w 0x11dc32d87c5012d 0x3400c87230222 0xd4000800f0e2a 0x1c34005870f0dde) (w 0x31c38980270db2 0xc5c1e180090612 0x18c0404009802e 0xfbc06e8412801f)) (q (w 0x13438a800701aa 0x79c0424007801a 0x3cc1e2846d014e 0x1c389800f0e2a) (w 0x1c3c386872305a6 0x64419484cb00e6 0x18c1cc8261001a 0x1e004800b0002)))) (q (q (w 0x12427b88350a35 0xb4c265800700b6 0xe6403182610e46 0x1c3400486ef0002) (w 0x1e38b800b0e1e 0x1c54022856b0115 0x1c5c00380110112 0x984391870d0e1e)) (w 0x1bbc000839900c6 0x3c0090016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,14698537099),(3,581901339963830262790063767584),(4,131955288391726),(5,1581242),(6,217),(9,16644522142),(10,1121528813870317682),(11,33),(13,9335137998015013797935),(14,623997044324491785664011559027),(15,871580820129416288927610495008),(16,132505043869742),(17,1884366),(18,1121520014421336178),(19,1843357),(20,1040451368341291104),(21,1139543212648259791),(22,4766908537161725260207902129643542),(25,9335174030110903238702),(27,623997044324473679995298234400),(28,9187564045425673248975),(30,1058473471284658290),(32,1058466873409659014),(33,1085496716705767610),(35,8671010169867168505971),(39,75264524660127114650861615),(40,1072090530805345312992550797344),(42,1966267),(43,8523368653383382794263),(44,376862),(46,9187564043226314375215),(47,1040455772025176111),(48,1085496717980573742),(49,1085496716705767470),(50,15503909071),(51,581898014790542433616583876655),(52,1121528813870399535),(53,1040445319886348313),(56,1917158),(58,626472622171607621111005470767),(59,1085491219147202705),(61,1085496714893525038),(62,71032915284523648157630511),(65,42041866001037801724270873021028130863),(67,1040445321497026649),(70,41377110011421326634401488062211686446),(73,5050916748228279694517825171841056),(74,9187564043224837619865),(76,1523776),(87,1916975),(91,1121528813870309583),(92,8892389116448593272946),(98,1139547611097399374),(99,1058472921126330575),(101,309521584070535900715809177632),(119,7626485627524630825473626742292504),(123,20771641890459601515178760084308738080),(130,1121523315909451977),(133,2535600816706494325583344669671456),(135,127008090284239),(151,9335137998015349358749),(153,9335137998014610997405),(154,986399381619105906),(160,1531950),(209,1117016413451837497),(287,11806564761258609205280),(304,9335174030111171772494),(311,9187564045424532250829),(313,102816485367922),(321,12987070831177367224352),(406,105565599809583),(418,139103321661585),(423,8670956116774760177821),(459,1085496717980688557),(467,36574286124867380379582496),(471,596724881225056973188738842653),(475,9335156015712394027224),(481,1302574),(507,1085495068377948360),(516,1058472919313989746),(550,1040448076048335047),(556,27808651527870649867649038),(588,136905372278830),(611,129208120270962),(613,15436898419),(614,15705333875),(685,19647258394216945615552526),(739,309521584070549423607439925273),(757,136347831410803),(769,136353804386393),(775,1040455768535589002),(781,9187564043226247241842),(812,124259109585010),(833,35063091961364546388115530),(850,3039553),(853,8338910223695174844530),(858,1966286),(965,3449209),(968,26599578134303431016497166),(980,842271545871089778),(1011,139103053766856),(1012,136354475982937),(1014,1121530462063755417),(1015,128105185640615),(1023,139103322177736),(1048,8671010166567827783815),(1051,1139544862318485724),(1057,132506990731465),(1058,1135028616763613340),(1077,136904298930380),(1079,1085496716369961130),(1093,79167991570447),(1137,1121530463808970968),(1138,1035945575932559435),(1162,136905372827879),(1172,1139544862318485692),(1202,129207314800782),(1228,309521584070576447957808676896),(1250,123709554942105),(1252,1085496717980852429),(1272,309514329630174497402702397472),(1274,1884207),(1286,129207784562827),(1287,127007486197961),(1299,1135039612953886923),(1308,19109802627395240610011181250073182240),(1336,851283140420542555),(1338,1687599),(1352,139104396075184),(1385,132506654679185),(1392,1139547611097522381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x16541d787ed11c9 0x1c5442284ab0552 0x1c3c030808d038a 0xe6413087230e1a) (w 0x6dc36c84b90932 0x84031886b097e 0x2400586ef0002 0x1ea007c007004e)) (q (w 0x6dc00784cb004a 0x9c4358499097e 0x40318021000e 0xf0c004800b0dde) (w 0x9bc1308036800f 0x1c3c0048399016e 0x1e003870d0016 0x1c000c00100b1))) (q (q (w 0xda003c0710016 0xe64000800d018a 0x1c34005870f0012 0x27d4000c017000e) (w 0x261698998800f 0x3e38e853f0001 0x10439184690011 0x1c3c00080670056)) (q (w 0x21c009870d0016 0x8fa004c721000e 0x2b4c16685650d4a 0x4cc09784c30afa) (w 0x11a436c801b106e 0x28e41e2846f0e46 0x1c4c004871501ee 0x41cc800d021e)))) (q (q (q (w 0x2c3878501099e 0x263908007010e 0x8f410f80510cd9 0x1c8c16989f10506) (w 0x131c03e801b0e2a 0x2c38780010012 0x1c8400380870e1a 0x2004c00f0e2e)) (q (w 0x26004871b0a8a 0x68c39186030195 0x1c7425f8083138a 0x4c000800d0a7e) (w 0x31c386800b0e1e 0xa2008c0070012 0x4280801100fa 0x2bc00484af000e))) (q (q (w 0x2600b87210002 0xcb2008c4cd00d1 0x1f9a00cc0010016 0x6e1b78041141e) (w 0xeaa010c0b9009d 0x10c1304025944e 0x1c52014c0090732 0x1c8c0108093003a)) (q (w 0x24000802913ea 0x2bc386800b0e1e 0x8600780010e2e 0x8401c80110001) (w 0x60078009000e 0x2b8425e816b0049 0x186c00a832907ee 0x3c27580390002))))) (q (q (q (q (w 0x240108007020a 0x1ad4000c0170032 0x260008022800f 0xdc003800b0065) (w 0x29d4003870d0132 0x5c00480130002 0x60008a750786 0x504000400785f2)) (q (w 0x2e13980008013 0x2007c1f30001 0xc0400040118f52 0x5609a80008027) (w 0x200cca710001 0xe5c0004021869e 0x602a80008047 0x1fa438b847d1331))) (q (q (w 0x9639087230db2 0x22014c9f50011 0x20c400d402f815e 0xc61a280748037) (w 0x2452019c53f0011 0xbc019871d0a46 0x29d400440358052 0x1fa41db8928806f)) (q (w 0x1c3c2ad8791059a 0xee0878713000e 0x28e423480190ba1 0x6638987170fd2) (w 0x8ec01d80570062 0xac38a8a91078a 0x24019871d0a46 0xbc0038501099e)))) (q (q (q (w 0x1c4c1cc80350dde 0x340148037021e 0x210c3ff8018800f 0x1c54019871d0a46) (w 0x43c003805b0036 0x3401a80370732 0xa4267802f0a02 0x1a0c1af886e800f)) (q (w 0x254261857d001e 0x1e2c07783a6801f 0x11f416c82dd05b6 0x1b6401280d70cce) (w 0x1fa4010802d003e 0x7450787210bd6 0x43c389872306de 0x1b1a00cc717001a))) (q (q (w 0x9bc02e88e3001e 0xf1451c872100d6 0x6438a846d0216 0x1c8c26780090e2e) (w 0x3408787130732 0x1dc445400f8a02 0x4641e286c708b2 0x1b6438a84690b8e)) (q (w 0x9c02384b90e42 0x1c8c004800f0072 0x2bc006810f0e26 0x1c37780370002) (w 0x4c00b80090052 0x259400a860e8003 0xc00084c706de 0x17c32c844c8007)))))) (q (q (w 0x1e00080090022 0xf4204800b0fdd 0x1c002833d0d56 0xc50680231392) (w 0x1c7403280af098e 0x401b80090a7e 0x52 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h55 h61 h91 h95 h104 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1077 18),Z2166,Z3488⟩,⟨Z342,(R u18 Z1302 18),Z2355,Z3835⟩,⟨Z600,(R u127 (R u95 Z1595 95) 127),Z2700,(R (R Z4017 u27 27) u91 91)⟩,⟨Z786,(R u34 Z1910 34),Z2968,Z4164⟩⟩,⟨⟨(R u65 Z130 65),(R u55 Z1139 55),Z2230,Z3614⟩,⟨(R Z405 u104 104),Z1414,Z2375,Z3878⟩,⟨Z633,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2776 u50 50),(R (R Z4048 u27 27) u91 91)⟩,⟨Z812,(R u55 Z1970 55),Z3071,Z812⟩⟩,⟨⟨(R u65 Z231 65),Z1191,Z2265,Z3666⟩,⟨Z459,(R u95 Z1475 95),(R (R Z2487 u104 104) u128 128),Z3917⟩,⟨Z694,(R Z1793 u97 97),(R u63 (R u55 Z2817 55) 63),Z4075⟩,⟨(R u82 Z907 82),Z2064,(R (R Z3201 u61 61) u64 64),(R u82 Z907 82)⟩⟩,⟨⟨Z308,Z1224,(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z542,Z1533,(R (R Z2645 u119 119) u123 123),Z3951⟩,⟨(R (R Z747 u31 31) u47 47),Z1866,Z2912,Z4129⟩,⟨(R u82 Z1010 82),(R Z2111 u97 97),Z3327,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1094 18),(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨Z347,(R u82 Z1323 82),Z2359,Z3858⟩,⟨Z612,(R (R Z1628 u31 31) u64 64),(R u55 Z2716 55),Z4029⟩,⟨Z790,(R u34 Z1918 34),Z2995,Z790⟩⟩,⟨⟨Z185,Z1158,Z2242,Z3619⟩,⟨(R u1 Z421 1),Z1436,Z2379,Z3896⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,Z4054⟩,⟨Z817,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z817⟩⟩,⟨⟨(R u65 Z238 65),Z1199,Z2269,Z3716⟩,⟨Z486,(R u95 Z1485 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3924⟩,⟨Z705,Z1799,(R u63 (R u55 Z2824 55) 63),Z4105⟩,⟨Z953,(R Z2086 u33 33),Z3223,Z953⟩⟩,⟨⟨Z318,Z1228,Z2329,Z3762⟩,⟨Z551,Z1538,(R Z2670 u50 50),Z3957⟩,⟨(R u95 Z756 95),Z1882,(R (R Z2935 u59 59) u61 61),Z4137⟩,⟨Z1032,(R Z2116 u97 97),Z3341,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨Z385,(R u82 Z1331 82),Z2364,Z3863⟩,⟨Z616,(R u95 Z1634 95),(R (R Z2747 u119 119) u125 125),(R (R Z4038 u27 27) u91 91)⟩,⟨Z794,(R u98 Z1938 98),Z3003,Z794⟩⟩,⟨⟨(R u1 Z200 1),(R u95 Z1166 95),Z2254,Z3635⟩,⟨(R u65 Z440 65),Z1440,(R (R Z2456 u47 47) u64 64),Z3903⟩,⟨Z657,(R Z1769 u33 33),Z2794,Z4060⟩,⟨Z821,Z2013,(R (R Z3118 u123 123) u128 128),Z821⟩⟩,⟨⟨Z282,Z1211,Z2275,Z3724⟩,⟨Z504,Z1503,(R u55 Z2606 55),Z3934⟩,⟨Z718,(R u98 Z1827 98),(R u55 Z2865 55),Z4112⟩,⟨(R u18 Z981 18),Z2094,(R (R Z3227 u125 125) u128 128),(R u18 Z981 18)⟩⟩,⟨⟨Z329,(R (R Z1259 u17 17) u27 27),Z2335,Z3773⟩,⟨(R Z564 u91 91),Z1542,Z2681,Z3966⟩,⟨Z778,Z1893,Z2958,Z4156⟩,⟨Z1053,(R u98 Z2148 98),Z3439,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1121 82),Z2223,Z3591⟩,⟨(R Z401 u104 104),Z1394,Z2369,Z3873⟩,⟨Z622,(R u95 Z1640 95),(R Z2751 u125 125),(R (R Z4044 u27 27) u91 91)⟩,⟨Z805,Z1958,(R Z3013 u114 114),Z805⟩⟩,⟨⟨(R u1 Z213 1),(R Z1178 u119 119),Z2258,Z3644⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3912⟩,⟨Z665,Z1789,(R u63 (R u55 Z2808 55) 63),Z4069⟩,⟨Z826,Z2020,Z3177,Z826⟩⟩,⟨⟨(R Z296 u66 66),Z1217,(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨Z525,Z1516,(R (R Z2641 u119 119) u123 123),(R (R Z3944 u27 27) u91 91)⟩,⟨Z722,(R u98 Z1840 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4120⟩,⟨(R u82 Z1000 82),Z2102,Z3319,(R u82 Z1000 82)⟩⟩,⟨⟨Z334,(R (R Z1282 u81 81) u91 91),Z2341,Z3813⟩,⟨Z593,(R u127 (R u95 Z1583 95) 127),Z2692,Z3975⟩,⟨Z782,(R Z1900 u97 97),(R Z2962 u123 123),Z4160⟩,⟨Z1069,(R u98 Z2157 98),Z3462,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1082 18),Z2170,Z3489⟩,⟨Z344,(R u82 Z1316 82),Z2356,Z3840⟩,⟨Z605,(R u127 (R u95 Z1599 95) 127),(R u55 Z2703 55),Z4019⟩,⟨Z787,(R u34 Z1911 34),(R Z2991 u50 50),Z787⟩⟩,⟨⟨Z161,(R u55 Z1145 55),Z2233,Z3615⟩,⟨Z406,(R Z1415 u27 27),Z2376,Z3879⟩,⟨Z634,(R u98 Z1735 98),Z2781,(R (R Z4049 u27 27) u91 91)⟩,⟨Z813,(R u55 Z1974 55),Z3087,Z813⟩⟩,⟨⟨(R u65 Z232 65),Z1192,Z2266,Z3670⟩,⟨Z471,Z1478,Z2488,Z3918⟩,⟨Z695,(R Z1794 u97 97),(R u63 (R u55 Z2820 55) 63),Z4078⟩,⟨(R u82 Z910 82),Z2070,Z3220,(R u82 Z910 82)⟩⟩,⟨⟨Z309,Z1225,(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z543,Z1534,(R (R Z2646 u119 119) u123 123),Z3952⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1875 u33 33),Z2922,Z4132⟩,⟨(R u82 Z1011 82),(R Z2112 u97 97),Z3328,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1095 18),Z2198,Z3521⟩,⟨Z353,(R u82 Z1325 82),Z2361,Z3859⟩,⟨Z613,(R (R Z1629 u31 31) u64 64),Z2732,Z4030⟩,⟨Z791,(R u34 Z1922 34),Z2997,Z791⟩⟩,⟨⟨(R Z190 u66 66),(R u95 Z1160 95),Z2250,Z3620⟩,⟨(R u1 Z423 1),Z1437,Z2380,Z3897⟩,⟨Z651,Z1746,Z2788,Z4055⟩,⟨Z818,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3111,Z818⟩⟩,⟨⟨(R u65 Z239 65),Z1200,Z2270,Z3718⟩,⟨Z488,(R Z1498 u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3925⟩,⟨Z714,(R u34 Z1810 34),(R u63 (R u55 Z2826 55) 63),Z4108⟩,⟨Z962,(R Z2089 u33 33),(R (R Z3224 u125 125) u128 128),Z962⟩⟩,⟨⟨Z320,Z1229,Z2331,Z3763⟩,⟨Z556,Z1539,Z2678,Z3959⟩,⟨(R u95 Z758 95),Z1886,(R (R Z2938 u59 59) u61 61),Z4140⟩,⟨Z1038,Z2117,Z3385,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),Z3561⟩,⟨Z387,(R u82 Z1332 82),Z2365,Z3864⟩,⟨Z617,(R u95 Z1635 95),(R (R Z2748 u119 119) u125 125),(R (R Z4039 u27 27) u91 91)⟩,⟨Z795,(R u98 Z1948 98),Z3004,Z795⟩⟩,⟨⟨(R u1 Z206 1),Z1167,Z2255,Z3637⟩,⟨(R u65 Z443 65),(R Z1441 u91 91),(R (R Z2458 u47 47) u64 64),Z3906⟩,⟨Z660,Z1777,Z2795,Z4061⟩,⟨Z822,Z2016,(R (R Z3119 u123 123) u128 128),Z822⟩⟩,⟨⟨Z287,Z1212,Z2276,Z3733⟩,⟨(R Z510 u66 66),Z1504,Z2623,Z3935⟩,⟨Z719,(R u98 Z1828 98),(R u55 Z2866 55),Z4113⟩,⟨(R u18 Z985 18),Z2096,(R Z3229 u128 128),(R u18 Z985 18)⟩⟩,⟨⟨Z330,Z1268,Z2337,Z3774⟩,⟨Z565,Z1545,Z2682,Z3969⟩,⟨Z779,Z1894,(R (R Z2959 u123 123) u125 125),Z4157⟩,⟨Z1058,(R u98 Z2151 98),Z3451,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1126,Z2224,Z3595⟩,⟨(R Z402 u104 104),Z1407,Z2370,Z3874⟩,⟨Z628,Z1644,(R (R Z2752 u119 119) u125 125),(R (R Z4045 u27 27) u91 91)⟩,⟨Z807,(R u55 Z1961 55),(R Z3015 u114 114),Z807⟩⟩,⟨⟨(R u65 Z221 65),Z1182,Z2259,Z3651⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3913⟩,⟨Z666,Z1790,(R u63 (R u55 Z2811 55) 63),Z4070⟩,⟨Z827,Z2021,(R (R Z3198 u61 61) u64 64),Z827⟩⟩,⟨⟨Z300,Z1218,(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨Z530,Z1519,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z723,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z4124⟩,⟨(R u82 Z1007 82),Z2103,Z3321,(R u82 Z1007 82)⟩⟩,⟨⟨Z335,(R u18 Z1290 18),Z2343,Z3816⟩,⟨Z594,(R u127 (R u95 Z1588 95) 127),(R Z2696 u114 114),Z3976⟩,⟨Z783,(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125),Z4161⟩,⟨(R Z1070 u81 81),(R u98 Z2158 98),Z3463,(R Z1070 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1088 18),(R (R Z2191 u47 47) u59 59),Z3491⟩,⟨Z345,(R u82 Z1319 82),Z2357,Z3847⟩,⟨Z608,(R u95 (R Z1600 u91 91) 95),(R u55 Z2704 55),Z4025⟩,⟨Z788,(R u34 Z1916 34),Z2992,Z788⟩⟩,⟨⟨Z172,Z1156,Z2235,Z3616⟩,⟨(R u1 Z417 1),Z1432,Z2377,Z3881⟩,⟨Z645,(R u98 Z1736 98),Z2782,Z4050⟩,⟨Z814,(R u55 Z1977 55),(R (R Z3092 u59 59) u64 64),Z814⟩⟩,⟨⟨(R u65 Z233 65),Z1196,Z2267,Z3697⟩,⟨Z472,Z1479,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3919⟩,⟨Z702,(R Z1795 u97 97),(R u63 (R u55 Z2821 55) 63),Z4103⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2076,Z3221,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z310,Z1226,(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨Z545,Z1535,Z2647,Z3955⟩,⟨(R (R Z749 u31 31) u47 47),Z1880,(R (R Z2933 u59 59) u61 61),Z4135⟩,⟨(R u82 Z1012 82),(R Z2114 u97 97),Z3337,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1103 82),Z2200,Z3525⟩,⟨Z363,(R u82 Z1328 82),Z2362,Z3860⟩,⟨Z614,(R (R Z1630 u31 31) u64 64),Z2733,(R (R Z4034 u27 27) u91 91)⟩,⟨Z792,(R u98 Z1936 98),Z2998,Z792⟩⟩,⟨⟨(R Z191 u66 66),Z1161,Z2252,Z3632⟩,⟨(R u1 Z426 1),Z1438,Z2381,Z3900⟩,⟨Z653,Z1752,Z2789,Z4056⟩,⟨Z819,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3112,Z819⟩⟩,⟨⟨Z262,Z1202,Z2271,Z3719⟩,⟨Z497,Z1500,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3928⟩,⟨Z715,(R u34 Z1811 34),Z2859,Z4109⟩,⟨(R (R Z964 u81 81) u91 91),Z2091,(R (R Z3225 u125 125) u128 128),(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨Z323,Z1235,Z2332,Z3764⟩,⟨(R Z559 u91 91),Z1540,Z2679,Z3960⟩,⟨(R Z772 u111 111),Z1888,Z2946,Z4153⟩,⟨Z1043,(R u34 Z2132 34),Z3415,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨Z391,(R u82 Z1334 82),Z2367,Z3866⟩,⟨Z618,(R u95 Z1637 95),(R Z2749 u119 119),(R (R Z4040 u27 27) u91 91)⟩,⟨Z796,(R u98 Z1949 98),Z3007,Z796⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1169 95),Z2256,Z3639⟩,⟨(R u65 Z446 65),(R Z1442 u91 91),(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨Z663,Z1778,(R Z2804 u114 114),Z4064⟩,⟨Z823,Z2017,(R (R Z3120 u123 123) u128 128),Z823⟩⟩,⟨⟨Z288,Z1215,Z2283,Z3735⟩,⟨Z512,Z1510,Z2624,Z3936⟩,⟨Z720,(R u98 Z1829 98),(R u55 Z2869 55),Z4118⟩,⟨(R u82 Z997 82),Z2097,Z3317,(R u82 Z997 82)⟩⟩,⟨⟨Z331,Z1271,Z2338,Z3799⟩,⟨Z579,Z1546,Z2690,Z3971⟩,⟨Z780,Z1898,(R (R Z2960 u123 123) u125 125),Z4158⟩,⟨Z1064,(R u98 Z2152 98),Z3452,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1129,Z2228,Z3596⟩,⟨(R Z403 u104 104),Z1412,Z2371,Z3875⟩,⟨Z630,(R Z1658 u128 128),Z2753,(R (R Z4046 u27 27) u91 91)⟩,⟨Z808,(R u55 Z1964 55),(R Z3016 u114 114),Z808⟩⟩,⟨⟨(R u65 Z225 65),Z1184,Z2261,Z3652⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3914⟩,⟨Z670,Z1791,(R u63 (R u55 Z2814 55) 63),Z4073⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2029,(R (R Z3199 u61 61) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z302,Z1222,(R (R Z2302 u47 47) u61 61),Z3745⟩,⟨(R Z536 u27 27),Z1520,(R Z2643 u119 119),Z3946⟩,⟨Z724,(R Z1850 u104 104),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4127⟩,⟨(R u82 Z1008 82),Z2106,Z3324,(R u82 Z1008 82)⟩⟩,⟨⟨Z336,(R u18 Z1293 18),Z2345,Z3823⟩,⟨Z597,(R u127 (R u95 Z1589 95) 127),(R Z2697 u114 114),Z3977⟩,⟨Z784,Z1905,Z2965,Z4162⟩,⟨(R Z1072 u81 81),(R u98 Z2160 98),Z3465,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1089 18),(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨Z346,(R u82 Z1322 82),Z2358,Z3854⟩,⟨Z611,Z1606,Z2710,Z4028⟩,⟨Z789,(R u34 Z1917 34),Z2994,Z789⟩⟩,⟨⟨Z184,(R u95 Z1157 95),Z2240,Z3618⟩,⟨(R u1 Z420 1),Z1433,Z2378,Z3895⟩,⟨Z646,(R u98 Z1739 98),Z2783,Z4053⟩,⟨Z816,Z1997,(R (R Z3094 u59 59) u64 64),Z816⟩⟩,⟨⟨(R u65 Z237 65),Z1197,Z2268,Z3703⟩,⟨(R Z484 u2 2),(R u95 Z1484 95),Z2525,(R (R Z3923 u27 27) u91 91)⟩,⟨Z704,(R Z1796 u97 97),(R u63 (R u55 Z2823 55) 63),Z4104⟩,⟨Z950,Z2083,Z3222,Z950⟩⟩,⟨⟨Z315,Z1227,(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨Z547,Z1536,Z2653,Z3956⟩,⟨Z755,Z1881,(R (R Z2934 u59 59) u61 61),Z4136⟩,⟨Z1023,(R Z2115 u97 97),Z3339,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1107 82),Z2211,Z3546⟩,⟨Z380,(R u82 Z1329 82),Z2363,Z3861⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),Z2736,(R (R Z4035 u27 27) u91 91)⟩,⟨Z793,(R u98 Z1937 98),Z3001,Z793⟩⟩,⟨⟨Z194,(R u95 Z1163 95),Z2253,Z3633⟩,⟨(R u65 Z437 65),Z1439,Z2435,(R (R Z3901 u27 27) u91 91)⟩,⟨Z654,Z1763,Z2793,Z4059⟩,⟨Z820,(R (R Z2010 u111 111) u119 119),Z3113,Z820⟩⟩,⟨⟨Z275,Z1205,Z2273,Z3722⟩,⟨Z498,Z1502,Z2594,Z3931⟩,⟨Z716,Z1824,(R u55 Z2863 55),Z4110⟩,⟨(R (R Z967 u81 81) u91 91),Z2093,(R (R Z3226 u125 125) u128 128),(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨Z328,(R (R Z1256 u17 17) u27 27),Z2333,Z3765⟩,⟨(R Z562 u91 91),Z1541,Z2680,(R (R Z3964 u27 27) u91 91)⟩,⟨Z777,Z1892,Z2948,Z4154⟩,⟨(R Z1046 u17 17),(R u98 Z2145 98),Z3424,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z400,Z1337,Z2368,Z3868⟩,⟨Z621,(R u95 Z1638 95),(R (R Z2750 u119 119) u125 125),(R (R Z4041 u27 27) u91 91)⟩,⟨Z797,(R u98 Z1950 98),Z3010,Z797⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1172 95),Z2257,Z3641⟩,⟨(R u65 Z447 65),Z1447,(R (R Z2460 u47 47) u64 64),Z3909⟩,⟨Z664,Z1780,(R Z2805 u114 114),Z4067⟩,⟨Z824,Z2019,(R (R Z3122 u123 123) u128 128),Z824⟩⟩,⟨⟨Z293,Z1216,(R (R Z2297 u47 47) u61 61),Z3737⟩,⟨Z519,Z1513,Z2630,Z3940⟩,⟨Z721,(R u98 Z1839 98),Z2898,Z4119⟩,⟨(R u82 Z998 82),Z2100,Z3318,(R u82 Z998 82)⟩⟩,⟨⟨Z333,Z1280,Z2339,Z3810⟩,⟨Z589,Z1547,Z2691,Z3972⟩,⟨Z781,(R Z1899 u97 97),(R (R Z2961 u123 123) u125 125),Z4159⟩,⟨Z1065,(R u98 Z2154 98),Z3460,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u55 Z1133 55),Z2229,Z3613⟩,⟨(R Z404 u104 104),Z1413,Z2374,Z3876⟩,⟨Z632,(R u34 Z1719 34),Z2755,(R (R Z4047 u27 27) u91 91)⟩,⟨Z810,(R u55 Z1968 55),(R Z3017 u114 114),Z810⟩⟩,⟨⟨(R u65 Z227 65),Z1190,Z2262,Z3661⟩,⟨Z455,(R u95 Z1474 95),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3916⟩,⟨Z671,Z1792,(R u63 (R u55 Z2815 55) 63),Z4074⟩,⟨(R u82 Z906 82),Z2031,(R (R Z3200 u61 61) u64 64),(R u82 Z906 82)⟩⟩,⟨⟨Z305,Z1223,Z2307,Z3746⟩,⟨Z539,Z1532,(R Z2644 u123 123),Z3949⟩,⟨Z725,Z1852,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4128⟩,⟨(R u82 Z1009 82),Z2109,Z3325,(R u82 Z1009 82)⟩⟩,⟨⟨Z341,(R u18 Z1297 18),Z2354,Z3833⟩,⟨Z599,(R u127 (R u95 Z1594 95) 127),(R Z2699 u114 114),Z3980⟩,⟨Z785,(R u34 Z1906 34),Z2966,Z4163⟩,⟨(R Z1074 u81 81),(R u98 Z2161 98),Z3467,(R Z1074 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
