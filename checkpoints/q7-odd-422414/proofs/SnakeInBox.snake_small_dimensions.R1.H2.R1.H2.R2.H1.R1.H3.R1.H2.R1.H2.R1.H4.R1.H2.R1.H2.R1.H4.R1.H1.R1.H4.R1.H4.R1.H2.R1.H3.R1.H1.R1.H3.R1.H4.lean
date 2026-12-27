import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2577073 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033172003) (lf 90119) (lf 90119)) (lf 18143888220177) (lf 1859779) (lf 139104127639757)) (node (node (lf 24740957888523) (lf 15704342595) (lf 24740957888523) (lf 24740957888523)) (lf 96218610196615) (lf 7315496973) (lf 3195139)) (node (lf 7674638256168252850312) (lf 62125695688721) (lf 6241820693) (lf 3162439)) (node (lf 10404368996933625331722) (lf 35737953443865) (lf 123709890928797) (lf 9664659472))) (node (node (node (lf 2617368583) (lf 13087653934) (lf 2617368583) (lf 2617368583)) (lf 123705863954585) (lf 13893181639) (lf 132506990543024)) (node (node (lf 43432789794827) (lf 131955220676686) (lf 43432789794827) (lf 43432789794827)) (lf 15637881001) (lf 114912858300559) (lf 3522833)) (node (lf 14161240211) (lf 132503030833297) (lf 1728663) (lf 3539297)) (node (lf 8043492070650799079562) (lf 12617859226) (lf 12986944727638820388896) (lf 131951596797976))) (node (node (node (lf 13745036271623) (lf 14630469686) (lf 13745036271623) (lf 13745036271623)) (lf 8265006124671624773784) (lf 15638012103) (lf 66528305946681)) (node (node (lf 113811198697611) (lf 128657893703776) (lf 113811198697611) (lf 113811198697611)) (lf 7315234859) (lf 53331750395921) (lf 3326245)) (node (lf 17044108140551) (lf 1482805) (lf 1794139) (lf 3506545)) (node (lf 121508719730837) (lf 16980091053) (lf 2007269) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 15369502784) (lf 1812062219) (lf 1812062219)) (lf 1482915) (lf 129207314784459) (lf 8389566525)) (node (node (lf 79724190736521) (lf 16913309820) (lf 79724190736521) (lf 79724190736521)) (lf 1360113478899417102) (lf 123709085524113) (lf 3473719)) (node (lf 84122774184073) (lf 30239992635415) (lf 68725987057749) (lf 85771570872336)) (node (lf 720663361889681550) (lf 106115557171377) (lf 1925227) (lf 131951999451166)))) (node (node (node (node (lf 1204359) (lf 15704809578) (lf 1204359) (lf 1204359)) (lf 53328528777233) (lf 1745091) (lf 139104127393965)) (node (node (lf 86321394720907) (lf 933955) (lf 86321394720907) (lf 86321394720907)) (lf 3825541159) (lf 13758980237) (lf 3326211)) (node (lf 1812111379) (lf 62126769446929) (lf 14295916693) (lf 3359055)) (node (lf 120407194837147) (lf 106115288604825) (lf 139103053717661) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 11677769774) (lf 9597689991) (lf 9597689991)) (lf 88521223381137) (lf 927851487757353094) (lf 7852679219)) (node (node (lf 43433863667727) (lf 123159932829786) (lf 43433863667727) (lf 43433863667727)) (lf 10994736873683535806474) (lf 114363102478478) (lf 3244315)) (node (lf 46731190542357) (lf 132504104607889) (lf 66526963769429) (lf 3359079)) (node (lf 85835946946058649289785356) (lf 35738221977629) (lf 123709823844512) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 835638) (lf 92918464454791) (lf 92918464454791)) (lf 352291) (lf 14027399305) (lf 1693419988130136120)) (node (node (lf 113811198828687) (lf 138553498501216) (lf 113811198828687) (lf 113811198828687)) (lf 11879686315) (lf 132505178595533) (lf 3244331)) (node (lf 30238650327047) (lf 7852171285) (lf 121510733439179) (lf 3424633)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 1612345298024710182) (lf 10940039198))) (node (node (node (lf 9597722763) (lf 12885835840) (lf 9597722763) (lf 9597722763)) (lf 1482925) (lf 129206509461643) (lf 139104664527069)) (node (node (lf 97316511015049) (lf 983142) (lf 97316511015049) (lf 97316511015049)) (lf 792729753094504590) (lf 8265082710607389065360) (lf 3350935)) (node (lf 119309428007061) (lf 1396146124410372118) (lf 68725987057693) (lf 9664118800)) (node (lf 87421510402190) (lf 869298094524989600) (lf 130307900137643) (lf 11677319203)))) (node (node (node (node (lf 1335435) (lf 1335410) (lf 1335435) (lf 1335435)) (lf 53330676293657) (lf 1745101) (lf 1657386792527921232)) (node (node (lf 918828892453707914) (lf 16912449603) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046766601) (lf 15906611405) (lf 3514795)) (node (lf 10134659219) (lf 106114751783081) (lf 16443482325) (lf 3539279)) (node (lf 14698127515) (lf 105565532782744) (lf 9298167940976408625308) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 123705863938193) (lf 5973352521) (lf 66528306159701)) (node (node (lf 87420906365063) (lf 128657491050586) (lf 87420906365063) (lf 87420906365063)) (lf 15772000427) (lf 53331750412365) (lf 3440927)) (node (lf 117108257235091) (lf 8855301943827497320592) (lf 66526963769369) (lf 3539303)) (node (lf 86322065875085) (lf 11658900734476825231388) (lf 125359560868002) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 983094) (lf 92919001391241) (lf 92919001391241)) (lf 1400995) (lf 8560262142083443769480) (lf 1024091)) (node (node (lf 7600842271574581174410) (lf 15705350250) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879686285) (lf 114912858284177) (lf 3440943)) (node (lf 10671562903) (lf 16443154611) (lf 120960977617098) (lf 3187075)) (node (lf 10551681742394114621454) (lf 139100905906333) (lf 66527500755017) (lf 10603749406))) (node (node (node (lf 10403045515) (lf 13826023502) (lf 10403045515) (lf 10403045515)) (lf 1368103) (lf 8634058123378647646346) (lf 139104597410012)) (node (node (lf 97316510998665) (lf 15704457322) (lf 97316510998665) (lf 97316510998665)) (lf 96218677297294) (lf 8855446076609772716176) (lf 3473729)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 139103322218715) (lf 113259361976336)) (node (lf 35736342749213) (lf 106115221553312) (lf 129758144315562) (lf 12885426211)))) (node (node (node (node (lf 873787397950750854) (lf 16912769148) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677910173) (lf 1630279) (lf 132507057856689)) (node (node (lf 25840603766799) (lf 13825253454) (lf 25840603766799) (lf 25840603766799)) (lf 12416589993) (lf 1504246261309063238) (lf 3326217)) (node (lf 10403111059) (lf 132504104607919) (lf 1777863) (lf 3440993)) (node (lf 120407194820747) (lf 12013887643) (lf 1585320401323098192) (lf 123155503644696))) (node (node (node (lf 13355901063) (lf 12885426230) (lf 13355901063) (lf 13355901063)) (lf 123708011454617) (lf 5973286921) (lf 139104664330421)) (node (node (lf 113810124972175) (lf 138553095848026) (lf 113810124972175) (lf 113810124972175)) (lf 15771984011) (lf 62128917192783) (lf 3178789)) (node (lf 954862087519248530) (lf 63225610018867) (lf 15101272217) (lf 3375473)) (node (lf 121506572230797) (lf 16980123837) (lf 958565) (lf 123155772080156))) (node (node (node (lf 900812294115631238) (lf 113262583201856) (lf 900812294115631238) (lf 900812294115631238)) (lf 434221) (lf 58829174300683) (lf 1702428836518248538)) (node (node (lf 82208726765350394861289480) (lf 1876082) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906218125) (lf 132506252353741) (lf 3277107)) (node (lf 1253401) (lf 12685058197) (lf 1810525) (lf 3391869)) (node (lf 1288046537603203086) (lf 1441187618913452080) (lf 132506789159081) (lf 123155906297886))) (node (node (node (lf 13624369291) (lf 15033983072) (lf 13624369291) (lf 13624369291)) (lf 56628003266567) (lf 6241787981) (lf 1139544861982818492)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 981901281160872082) (lf 3178821)) (node (lf 1269787) (lf 31339772715033) (lf 139103053766861) (lf 9664512016)) (node (lf 53328528793625) (lf 811075) (lf 110016824868412175078228012) (lf 13825064995))))) (node (node (node (node (node (lf 155659) (lf 15033720928) (lf 155659) (lf 155659)) (lf 35736342732825) (lf 11953940565911115726914) (lf 139104127639725)) (node (node (lf 24740957921293) (lf 15705071722) (lf 24740957921293) (lf 24740957921293)) (lf 95668787273890) (lf 14027432139) (lf 3227907)) (node (lf 7674638256168252833928) (lf 62126769446957) (lf 14564368595) (lf 3342663)) (node (lf 87421711769747) (lf 66524816023593) (lf 139103322218701) (lf 138548129792016))) (node (node (node (lf 4764852231) (lf 113261375242286) (lf 4764852231) (lf 4764852231)) (lf 106113677910161) (lf 113812943986823) (lf 132506722107568)) (node (node (lf 43433863536651) (lf 13825359950) (lf 43433863536651) (lf 43433863536651)) (lf 15637749897) (lf 113813078204559) (lf 3326229)) (node (lf 14161436819) (lf 106114751733905) (lf 1630359) (lf 3162467)) (node (lf 1286173) (lf 103366039781530) (lf 123709890961617) (lf 10201481240))) (node (node (node (lf 40133852274697) (lf 15033172022) (lf 40133852274697) (lf 40133852274697)) (lf 8265006124671624773776) (lf 13490512009) (lf 66527500640313)) (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 62128917192777) (lf 3162407)) (node (lf 30238650343447) (lf 3825639475) (lf 6241869899) (lf 3539313)) (node (lf 6936696433977169445004) (lf 16980091037) (lf 1612345848116297798) (lf 10469916700))) (node (node (node (lf 5033287691) (lf 12885737536) (lf 5033287691) (lf 5033287691)) (lf 1417385) (lf 120410282221707) (lf 8389501021)) (node (node (lf 97316511015053) (lf 15704342630) (lf 97316511015053) (lf 97316511015053)) (lf 1360113478899384334) (lf 132505178546321) (lf 3506487)) (node (lf 101715094462613) (lf 1396146674501828646) (lf 53332555767837) (lf 86871082516496)) (node (lf 87971601793174) (lf 106115557171361) (lf 7315742795) (lf 10604134430)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 53330676293661) (lf 1679561) (lf 8855504637150434525356)) (node (node (lf 95118293082253) (lf 1597554) (lf 95118293082253) (lf 95118293082253)) (lf 2751782921) (lf 14832771277) (lf 3350935)) (node (lf 3422724115) (lf 106114751783085) (lf 14832836821) (lf 3440975)) (node (lf 10537361555) (lf 105565532881064) (lf 139103053652125) (lf 95667712540696))) (node (node (node (lf 10134560903) (lf 15369355310) (lf 10134560903) (lf 10134560903)) (lf 106113677893785) (lf 1646665) (lf 7718330419)) (node (node (lf 87420906365067) (lf 14630559834) (lf 87420906365067) (lf 87420906365067)) (lf 11745468587) (lf 114363102445710) (lf 3391773)) (node (lf 10182981059645284720658) (lf 7084346957107568115856) (lf 53332287332377) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 68723839311925) (lf 123709823778976) (lf 10940022812))) (node (node (node (lf 110510650499207) (lf 15704342582) (lf 110510650499207) (lf 110510650499207)) (lf 417827) (lf 15638143177) (lf 1693419987324829752)) (node (node (lf 6420178585566483398790) (lf 835685) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12684992683) (lf 114912858316945) (lf 3309867)) (node (lf 87421443301523) (lf 12416622771) (lf 121510733439131) (lf 3449251)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 1908841) (lf 95668115193886))) (node (node (node (lf 10403029131) (lf 12885884992) (lf 10403029131) (lf 10403029131)) (lf 1876141) (lf 129207314768011) (lf 139104664527037)) (node (node (lf 114908697059465) (lf 16912449638) (lf 114908697059465) (lf 114908697059465)) (lf 96768768688294) (lf 8855378520966094717072) (lf 3375425)) (node (lf 119309428007049) (lf 1515577) (lf 105181121517887267174711324) (lf 105562780467216)) (node (lf 1318945) (lf 106115490054320) (lf 129207851638955) (lf 11678277678)))) (node (node (node (node (lf 1597579) (lf 983075) (lf 1597579) (lf 1597579)) (lf 53330676293649) (lf 1876173) (lf 1657386792527921200)) (node (node (lf 918828892453732493) (lf 16913031292) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879653543) (lf 14832738445) (lf 3547567)) (node (lf 10403094675) (lf 97318524493969) (lf 14832803989) (lf 3244381)) (node (lf 10671579283) (lf 12685041835) (lf 1843297) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 11677876270) (lf 11208351879) (lf 11208351879)) (lf 123708011454621) (lf 7047094345) (lf 66528306159669)) (node (node (lf 96216999387271) (lf 131956025983066) (lf 96216999387271) (lf 96216999387271)) (lf 11745452171) (lf 62127843434573) (lf 3473695)) (node (lf 99516339658901) (lf 8855301943827497287824) (lf 15101272277) (lf 3342697)) (node (lf 103914386186389) (lf 12953559221) (lf 827491) (lf 10469531676))) (node (node (node (lf 110511187435657) (lf 16912449590) (lf 110511187435657) (lf 110511187435657)) (lf 1466531) (lf 1663051) (lf 942187)) (node (node (lf 7600842271574581174406) (lf 16107044965) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906250925) (lf 132506252353743) (lf 3457327)) (node (lf 10268893319) (lf 12685090997) (lf 120960977617050) (lf 3219847)) (node (lf 1288047087694594070) (lf 9298023808193998979228) (lf 66527500754985) (lf 13087522846))) (node (node (node (lf 11476787339) (lf 14630469699) (lf 11476787339) (lf 11476787339)) (lf 56628003282983) (lf 1679437) (lf 139104597409980)) (node (node (lf 114908697043081) (lf 138554169589866) (lf 114908697043081) (lf 114908697043081)) (lf 1450033) (lf 14698586323) (lf 3506497)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 123709890977949) (lf 119856431841296)) (node (lf 53328528793629) (lf 1597507) (lf 129207784521898) (lf 12886237248)))) (node (node (node (node (lf 1105927) (lf 11677384750) (lf 1105927) (lf 1105927)) (lf 123705863954589) (lf 56630151012359) (lf 132507057660081)) (node (node (lf 43432789811215) (lf 15369617486) (lf 43432789811215) (lf 43432789811215)) (lf 11879653513) (lf 1504246261309063182) (lf 3293453)) (node (lf 12013723795) (lf 132503030849681) (lf 1777815) (lf 3473761)) (node (lf 14698143899) (lf 103366039781530) (lf 1585320401323098144) (lf 15369175064))) (node (node (node (lf 13356032135) (lf 548918) (lf 13356032135) (lf 13356032135)) (lf 123708011454609) (lf 7047028745) (lf 138554908639412)) (node (node (lf 113811198713999) (lf 15033213024) (lf 113811198713999) (lf 113811198713999)) (lf 8633859947400709554314) (lf 53331750412305) (lf 3227941)) (node (lf 1237015) (lf 11289920812058490978322) (lf 14564270233) (lf 3441009)) (node (lf 121508719730843) (lf 12685058205) (lf 1876195) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 119859653066816) (lf 900812294652502150) (lf 900812294652502150)) (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 2072701)) (node (node (lf 82209907429036952849072140) (lf 983141) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1433647) (lf 123709085556881) (lf 3309875)) (node (lf 48932092846103) (lf 16443220149) (lf 53332555817045) (lf 3416479)) (node (lf 88521357615247) (lf 1441187618913452064) (lf 131957033566408) (lf 15369224222))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 88858040197222780681601030) (lf 7315529805) (lf 1139544861982818492)) (node (node (lf 7674566190327676371080) (lf 983154) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 6241853525) (lf 3227973)) (node (lf 17044376608787) (lf 66524279136297) (lf 121510733389981) (lf 128652524994576)) (node (lf 35736342749201) (lf 1630403) (lf 139104396091627) (lf 13825761358))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335398) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528777241) (lf 1646787) (lf 139104396091597)) (node (node (lf 42333143965709) (lf 16107044931) (lf 42333143965709) (lf 42333143965709)) (lf 92370185240710) (lf 14832738507) (lf 3285391)) (node (lf 1204243) (lf 35737416572945) (lf 14832804051) (lf 3162443)) (node (lf 87421711769739) (lf 66524816023577) (lf 123709890863261) (lf 85772107743256))) (node (node (node (lf 2617434119) (lf 119858445107246) (lf 2617434119) (lf 2617434119)) (lf 123705863954577) (lf 13490512007) (lf 1085497268139327664)) (node (node (lf 25840603750407) (lf 13825409102) (lf 25840603750407) (lf 25840603750407)) (lf 8560118009301034123400) (lf 114363102478534) (lf 3424537)) (node (lf 7748434236364146507923) (lf 132504104607913) (lf 118761350283414) (lf 3260771)) (node (lf 51129237069837) (lf 11946770586) (lf 123709890896033) (lf 10201530392))) (node (node (node (lf 9740205152083657170950) (lf 827446) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8265006124671490523280) (lf 14564335817) (lf 1693419988130267224)) (node (node (lf 113810124955783) (lf 15033319520) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 62128917192721) (lf 3211559)) (node (lf 30238247673863) (lf 7852171315) (lf 6241869851) (lf 3309941)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 1612345848116297766) (lf 10469965852))) (node (node (node (lf 2885902347) (lf 128655746220096) (lf 2885902347) (lf 2885902347)) (lf 1482921) (lf 129207314800843) (lf 8389369917)) (node (node (lf 114908697059469) (lf 16107044966) (lf 114908697059469) (lf 114908697059469)) (lf 1360112928808026126) (lf 132506252353681) (lf 3522871)) (node (lf 119309428007063) (lf 1396146674501828630) (lf 68725987057741) (lf 10939924496)) (node (lf 87971601793166) (lf 106115557105825) (lf 7315742763) (lf 10604183582)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 35736342700049) (lf 1745097) (lf 9298240007367613317292)) (node (node (lf 112710479126669) (lf 983107) (lf 112710479126669) (lf 112710479126669)) (lf 3825606697) (lf 15906513101) (lf 3449251)) (node (lf 1812127763) (lf 97318524526737) (lf 16443449557) (lf 3457359)) (node (lf 10537361547) (lf 105565532881048) (lf 8265136760400524181660) (lf 10200989720))) (node (node (node (lf 11208302727) (lf 11677777966) (lf 11208302727) (lf 11208302727)) (lf 123705863938201) (lf 5973286983) (lf 2007157)) (node (node (lf 96216999387275) (lf 15369715802) (lf 96216999387275) (lf 96216999387275)) (lf 129204361732267) (lf 113813011087502) (lf 3359007)) (node (lf 86321931657363) (lf 8855301943827497320616) (lf 66526963769417) (lf 3457383)) (node (lf 85837127663781805736280076) (lf 35738221912093) (lf 123709555343520) (lf 95667980976156))) (node (node (node (lf 92919001325703) (lf 16107044918) (lf 92919001325703) (lf 92919001325703)) (lf 811043) (lf 14564270217) (lf 1024115)) (node (node (lf 7600770206283894702214) (lf 1876070) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906218155) (lf 123709085573321) (lf 3326251)) (node (lf 10268893331) (lf 12685058227) (lf 121510733373595) (lf 3539321)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 66528037642343) (lf 10603642910))) (node (node (node (lf 11476770955) (lf 138551351017536) (lf 11476770955) (lf 11476770955)) (lf 1876149) (lf 8043708269824413548682) (lf 139104664395965)) (node (node (lf 97317584773263) (lf 131957099724906) (lf 97317584773263) (lf 97317584773263)) (lf 96768768688270) (lf 8855446076609906966672) (lf 3408193)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 123709890978005) (lf 9664225296)) (node (lf 18144022470681) (lf 106115490054304) (lf 129758144512202) (lf 442403)))) (node (node (node (node (lf 1335443) (lf 1335416) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 1876181) (lf 1657386792527724592)) (node (node (lf 1171471) (lf 119860592590926) (lf 1171471) (lf 1171471)) (lf 12416524455) (lf 15906480269) (lf 3383707)) (node (lf 12013707411) (lf 132503030849705) (lf 16443416725) (lf 3318163)) (node (lf 120407194820755) (lf 12685041819) (lf 53332555800657) (lf 113259898847256))) (node (node (node (lf 13355835527) (lf 11677925422) (lf 13355835527) (lf 13355835527)) (lf 106113677861009) (lf 5436416009) (lf 68727597867061)) (node (node (lf 113809185431687) (lf 14630666330) (lf 113809185431687) (lf 113809185431687)) (lf 15772016811) (lf 53331750412361) (lf 3490079)) (node (lf 117108525703317) (lf 8855301943827363070096) (lf 14564368537) (lf 3244397)) (node (lf 121506572230805) (lf 12953559213) (lf 860261) (lf 13087506460))) (node (node (node (lf 110512261177481) (lf 12885450816) (lf 110512261177481) (lf 110512261177481)) (lf 1859747) (lf 50033081294923) (lf 942171)) (node (node (lf 7600842271574514024582) (lf 16108003440) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12684992653) (lf 123709085573265) (lf 3506479)) (node (lf 10671546515) (lf 12416622741) (lf 120960977551514) (lf 3309947)) (node (lf 1288047087694594062) (lf 1581121) (lf 66528037642313) (lf 113260301500446))) (node (node (node (lf 13624270987) (lf 14631329882) (lf 13624270987) (lf 13624270987)) (lf 30239724199943) (lf 6241755211) (lf 139104597278908)) (node (node (lf 114910844559501) (lf 16107061360) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622125) (lf 14295916691) (lf 3522881)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 139103053766869) (lf 123154966773776)) (node (lf 18144022437905) (lf 581699) (lf 1941613) (lf 1335363)))) (node (node (node (node (lf 1006706695) (lf 105564793733166) (lf 1006706695) (lf 1006706695)) (lf 88521357598865) (lf 12027628456416746422278) (lf 132506990739664)) (node (node (lf 43433863553039) (lf 13825261646) (lf 43433863553039) (lf 43433863553039)) (lf 15637815465) (lf 1504246261309030414) (lf 3457297)) (node (lf 14161207443) (lf 106114751766673) (lf 1728711) (lf 3490145)) (node (lf 14698111123) (lf 12617924778) (lf 1585320401323032608) (lf 10201382936))) (node (node (node (lf 7305658333200028598407) (lf 1597494) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084274890716363292816) (lf 14027399367) (lf 134705476960436)) (node (node (lf 96217938911371) (lf 15369764960) (lf 96217938911371) (lf 96217938911371)) (lf 4094009387) (lf 62127843434513) (lf 3260709)) (node (lf 17044108140563) (lf 12148170899) (lf 123709622493337) (lf 3457393)) (node (lf 121508719763613) (lf 16980091061) (lf 1908965) (lf 10469818396))) (node (node (node (lf 1138699) (lf 123158187999296) (lf 1138699) (lf 1138699)) (lf 1384611) (lf 120410416455883) (lf 8389566573)) (node (node (lf 82209907429036952849072136) (lf 1876088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189316623) (lf 132505178579089) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 16443154581) (lf 53332555817037) (lf 3383707)) (node (lf 87421577519247) (lf 1441187618913386528) (lf 131957033566376) (lf 10604036126))) (node (node (node (lf 7453250302387237781643) (lf 835651) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 88859811084653856798556166) (lf 5436448781) (lf 3162371)) (node (node (lf 7674638247921714299016) (lf 16912449650) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 5973385237) (lf 3293509)) (node (lf 17044376608779) (lf 66524279136281) (lf 139103053766813) (lf 131951059927056)) (node (lf 53328528793617) (lf 1663171) (lf 132507057873101) (lf 14630469667))))) (node (node (node (node (node (lf 1138823) (lf 15704342563) (lf 1138823) (lf 1138823)) (lf 35736342732817) (lf 1679555) (lf 139104396091565)) (node (node (lf 9887797121271134789642) (lf 16107724912) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1384489) (lf 15906480331) (lf 3293443)) (node (lf 1543675923) (lf 62126769446953) (lf 16443416787) (lf 3342667)) (node (lf 10671595675) (lf 106115288703129) (lf 139103322218653) (lf 86871619387416))) (node (node (node (lf 4765048839) (lf 123156980039726) (lf 4765048839) (lf 4765048839)) (lf 123708011454623) (lf 13893165191) (lf 7852679267)) (node (node (lf 43432789794823) (lf 138552290541646) (lf 43432789794823) (lf 43432789794823)) (lf 1400875) (lf 936862535504150670) (lf 3522841)) (node (lf 15944596496403) (lf 132503030800529) (lf 1777753) (lf 3342691)) (node (lf 51131384569883) (lf 1548349) (lf 123709823844560) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 1876022) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 15638077641) (lf 1693419988130267192)) (node (node (lf 113811198697607) (lf 15033368672) (lf 113811198697607) (lf 113811198697607)) (lf 7315234829) (lf 123709085573325) (lf 3162411)) (node (lf 30238650327059) (lf 4094107701) (lf 6107521051) (lf 3252619)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 1612345848116068390) (lf 138548935098396))) (node (node (node (lf 5033517067) (lf 131954281152576) (lf 5033517067) (lf 5033517067)) (lf 1876137) (lf 120410416439435) (lf 14020088509751603462204)) (node (node (lf 88520417992841) (lf 933990) (lf 88520417992841) (lf 88520417992841)) (lf 97318524510351) (lf 8855446076609906966728) (lf 3277117)) (node (lf 101715094446217) (lf 1396146674501730326) (lf 53332555702301) (lf 95667175669776)) (node (lf 87971601760398) (lf 106115288670369) (lf 7181262891) (lf 138549069316126)))) (node (node (node (node (lf 1204363) (lf 933923) (lf 1204363) (lf 1204363)) (lf 53328528744465) (lf 1876169) (lf 1974385)) (node (node (lf 918828891648401546) (lf 1597560) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046897705) (lf 14027432077) (lf 3482023)) (node (lf 3422740499) (lf 132503030849709) (lf 14564368533) (lf 3490127)) (node (lf 120407060603019) (lf 101716906541208) (lf 9298154428528259072156) (lf 105563317338136))) (node (node (node (lf 13355786375) (lf 128654538260526) (lf 13355786375) (lf 13355786375)) (lf 106113677893777) (lf 4899528713) (lf 68727597867123)) (node (node (lf 113809185431691) (lf 14630568026) (lf 113809185431691) (lf 113809185431691)) (lf 11611234443) (lf 1712209) (lf 3408159)) (node (lf 99516071190675) (lf 8855234388183685070992) (lf 53332287234073) (lf 3506535)) (node (lf 121506840682651) (lf 68723839311901) (lf 106994141370980030466244642) (lf 10469425180))) (node (node (node (lf 110511187370119) (lf 933942) (lf 110511187370119) (lf 110511187370119)) (lf 1368227) (lf 15638012041) (lf 1024107)) (node (node (lf 7600842263877932630150) (lf 15704342629) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685025453) (lf 132505178595529) (lf 3359023)) (node (lf 87421443301511) (lf 12148170901) (lf 120410684874907) (lf 3162491)) (node (lf 1302559) (lf 139100905971869) (lf 62129454243881) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 13825065027) (lf 13624254603) (lf 13624254603)) (lf 1026919682631073954) (lf 8634004080183119200394) (lf 139104127525053)) (node (node (lf 114909770817679) (lf 15704408170) (lf 114909770817679) (lf 114909770817679)) (lf 96768768655502) (lf 8855446076609906933904) (lf 3440961)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 123709890977997) (lf 13087408144)) (node (lf 18144022470673) (lf 106115489988768) (lf 129758144512170) (lf 1335350)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 88521357631633) (lf 1026937276964864194) (lf 1657386792259289136)) (node (node (lf 17043571204107) (lf 123159127523406) (lf 17043571204107) (lf 17043571204107)) (lf 15637749927) (lf 1695823) (lf 3211529)) (node (lf 14161191059) (lf 106114751783057) (lf 1777875) (lf 3375457)) (node (lf 10671579275) (lf 12684976283) (lf 53332555800609) (lf 119856968712216))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (lf 123705863905425) (lf 7047159881) (lf 112434676543674628493180980)) (node (node (lf 96217938927759) (lf 14630715482) (lf 96217938927759) (lf 96217938927759)) (lf 129204361715851) (lf 62127843434569) (lf 3522847)) (node (lf 954862087250813074) (lf 1466419) (lf 15101272265) (lf 3285391)) (node (lf 103914386186381) (lf 12953559197) (lf 893029) (lf 119857237147676))) (node (node (node (lf 110512261243017) (lf 13087801408) (lf 110512261243017) (lf 110512261243017)) (lf 368681) (lf 50033081278475) (lf 876635)) (node (node (lf 1187857) (lf 933989) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 132505178595473) (lf 3522863)) (node (lf 10671546503) (lf 16443187381) (lf 120410617757850) (lf 3342715)) (node (lf 1288047087694561294) (lf 35738222010417) (lf 108807751456828358694338600) (lf 119857371365406))) (node (node (node (lf 11476885643) (lf 15033172035) (lf 11476885643) (lf 11476885643)) (lf 56628540203047) (lf 5167996941) (lf 139104060407996)) (node (node (lf 114910844690577) (lf 16107110512) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688749) (lf 14698569875) (lf 3547567)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 121510733455517) (lf 15369109520)) (node (lf 35736342749209) (lf 614467) (lf 68727060930667) (lf 1597603)))) (node (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (lf 106113677910169) (lf 12027736542807803314182) (lf 132506990739632)) (node (node (lf 25840603750411) (lf 128656685744206) (lf 25840603750411) (lf 25840603750411)) (lf 12416524425) (lf 1504245711217672206) (lf 3490065)) (node (lf 12013756563) (lf 132504104607917) (lf 14161600663) (lf 3514795)) (node (lf 14698111115) (lf 12617924762) (lf 1585320401054597152) (lf 128653061865496))) (node (node (node (lf 1122313) (lf 13825065014) (lf 1122313) (lf 1122313)) (lf 8264866511433774596240) (lf 14564270279) (lf 1135041811574325428)) (node (node (lf 113810124955787) (lf 15033221216) (lf 113810124955787) (lf 113810124955787)) (lf 3020251149) (lf 62128917192781) (lf 3309861)) (node (lf 30238247673875) (lf 98968060313746) (lf 123709622395033) (lf 3482023)) (node (lf 103914386137229) (lf 12684992669) (lf 1941733) (lf 128653330300956))) (node (node (node (lf 5033271307) (lf 12885729344) (lf 5033271307) (lf 5033271307)) (lf 1417379) (lf 129206509478091) (lf 8389566557)) (node (node (lf 82209907429036952849055752) (lf 16912449637) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360113478899417126) (lf 132506252353737) (lf 3424567)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 53332555816989) (lf 83572547584016)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 128108407095464) (lf 128653464518686))) (node (node (node (lf 15944059559947) (lf 1597542) (lf 15944059559947) (lf 15944059559947)) (lf 88859811120682653817520134) (lf 7315628109) (lf 3187075)) (node (node (lf 7674638256168252850316) (lf 16912449656) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 7852499029) (lf 3342661)) (node (lf 50029859676187) (lf 66524816023605) (lf 139103322218709) (lf 9664610320)) (node (lf 53330676293663) (lf 1728707) (lf 132507057873069) (lf 14631067738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2072480c5b70bf1 0x1daa481c3010612 0x240e481876705fe 0x105a482c4b90931) (w 0x10f42544907888a 0x2641704909895a 0x1ca63ae87289217 0x1bac486c75d0d59)) (q (w 0x1b42488c1d3121f 0x14c43ce49138e96 0x245e3ae86ea922b 0x32a48cc90f07b9) (w 0x132c254491b80e6 0x1bd634986f4923b 0x24564748915117d 0x1ad41ef86910de5))) (q (q (w 0x24860bc839e923f 0x1bbc491c74b0e91 0x249e1ef8647124b 0x24a63a4874b0e75) (w 0x1b3a495c53b082d 0x1d2c38c492d8eba 0x24be2cf87498e92 0x7fc2cf49318c92)) (q (w 0x24d62e686449267 0x75c49bc90d0e2d 0x24ee3ae87169273 0x96c37e87150d7d) (w 0x1d2c377493d8806 0x245e48b86ce927f 0x17b24a0c4650aa1 0x241a4a1c3fd0802)))) (q (q (q (w 0x251e25589458906 0x105a4a4c75d0e71 0x1ada265c4cb09a2 0x1d1c39a46b78d26) (w 0x25362fc86bb1297 0x100c2fc894b0df5 0x1a7e38f869e8bf3 0xad4178494b8e82)) (q (w 0x254613b82de929f 0xf7a4a9c92d0e71 0x1cfc359495585fe 0x53c0f349578da6) (w 0x1314107859e92b3 0x251e4a384ac92b7 0x25760ff81fb0ee9 0xf7c2cf86430c2d))) (q (q (w 0x190e37587170e72 0xd8a4afc22503cd 0x24a4309496186ee 0x132420b49638c96) (w 0x259e4ab81d492cb 0xf6c0ea83a71241 0x1a5434786eb0d66 0x75a34ac6cf0da6)) (q (w 0x19ca367c1f90286 0x79a490c2cb059a 0x15c44364969844e 0x18724b5c85b10ba) (w 0xf340e4496d8bf6 0x16ac281894492df 0x25c62aa85530b52 0x75a4b9c5fb0bd9))))) (q (q (q (q (w 0x21b24bac3dd121e 0xe1c1374977876e 0x25ee29f85ac92f3 0x16b24bbc3c312ed) (w 0xf0c1cf497d89a6 0x26060a881e292ff 0x1f2a4c1c15103cd 0x8844c049859302)) (q (w 0x54429d816e930f 0x1f3c1e687e69313 0x263638f871c9317 0x26462ce898f8de6) (w 0x16b2386c73f0e19 0x1c7c387499389be 0x1b7a4cac6d50e1f 0x24dc2ce468d8d1a))) (q (q (w 0x161c1e681cc932f 0x21d43ff80189333 0x6440c5818d0fff 0x26464c883dc9337) (w 0x267640c88930031 0x1fce42b87f30031 0x200e40188790031 0x105a4ccc2331331)) (q (w 0x16b42c1857f099a 0x131c2d5499f8b52 0x14fc29e84170b06 0x15fc20b49a1933e) (w 0xb4c1f749a38b06 0x25e24d2c3cb0cee 0x11742aa49798712 0x14d449549a78af2)))) (q (q (q (w 0x22b44d088949257 0x32444a49a990ea 0x1a3c36949ab904a 0x26b637882e30da7) (w 0x105a4d7c21f1301 0xffc2a849b1898e 0x1d7436e49b387fa 0x26de4928648936b)) (q (w 0xd9c4dcc9b50dd5 0x26f634886e29377 0x19c24dfc6b506ce 0x1ab24e0c5bf0b82) (w 0x1a3435846ad9292 0x185c34987429387 0x1ad44de8368938b 0x20f43f78018937b))) (q (q (w 0x1a4e34986d68fdf 0xf2c4e3c30b07dd 0x272e2bc84169393 0x1ad23acc75b0eb1) (w 0xddc46346918d22 0x79235ac84310ba 0x273e0cb89cd817e 0xee4470881912f1)) (q (w 0x32417649d1876a 0xcec34286d893a7 0x1be420146858d7a 0x944129839c93ab) (w 0x16fc2e0867293af 0x25e64eb897913b3 0x2066470881904dd 0x23861c3838912f2)))))) (q (q (q (q (q (w 0x1a2e12d868b0d81 0x64c360c14b03c5 0xfac164839c93af 0xee41cf49db876a) (w 0x277e496871693bb 0x7a24f0c98f07b9 0x2fc3f949e38336 0x65c0c987fe93cb)) (q (w 0x279442c49e78336 0x27a615a85f093cb 0xfaa4f5c0c903d1 0x253412d49ed8632) (w 0x27be4d683dc929b 0x1c224f8c19503c5 0x27ce38b875d8eba 0x12aa0e8c9c303a1))) (q (q (w 0x1c3435949f58842 0x1b7a4fcc49d13ef 0x70409c49139226 0x32a0e0c3590a26) (w 0x27ee25584a500ea 0x1c2a4fec1110381 0x6cc09c49ff8e96 0x119c2a84a018226)) (q (w 0x28162e685c69407 0x62503c91f03ad 0x4e2504c7eb1042 0x282e0898513036a) (w 0x1fee43887fb0031 0x75a506c34f0271 0x188a507c2e312ae 0x1cf2508c4450896)))) (q (q (q (w 0xa641f74a138d1e 0x28561ab838d071e 0xe361c882650719 0x14921c8c2fd07bd) (w 0x109c2554a178a4e 0x54410a81e29433 0x287614c832a9437 0xf250fc2950505)) (q (w 0xffc2924a21884e 0x9dc4574a2387f6 0x1492513c841144b 0x11742518a299256) (w 0x128e27b814d0aae 0xe72515c4f3082d 0x28be1538a2d866e 0x1682518c4270959))) (q (q (w 0xa8422845a18e92 0x55c0aa80189467 0xd2c1a9839e946b 0x28e610f8982946f) (w 0x79c0f2815713cd 0x28f63a8867c9477 0x28fe12d80050d72 0x66c4f380b10ee5)) (q (w 0x290e29886489483 0xecc287c50f0271 0x29161f6816d02ea 0x291e170891707b9) (w 0x19f633f867d0009 0x19fe0c4821903c9 0x1e92524c5050b21 0xa0a525c37506ee))))) (q (q (q (q (w 0xddc40e4283849e 0x154a527c81b149b 0x11742564a518336 0x295620c852494a7) (w 0x183452bc4cf082d 0x14742798491094a 0x192252cc5570aaa 0x11942f64a5b86fa)) (q (w 0x290e1be8a4294bb 0x17222d0c5310b42 0x16ec2d84a5f84ee 0x3140f34a6184aa) (w 0x299634786e094c7 0x299e03b80790be5 0x29a615385f50bdd 0x200a535c4650959))) (q (q (w 0xb3452c4a6d82ae 0x298423285f30bda 0x1cc03a85f294b3 0x29c6290855694df) (w 0x29ce1ef89b912c1 0x185a53ac37707bd 0x192a53bc4c50602 0x17ec2f74a798b9a)) (q (w 0x1c264a4870894f7 0x1632347c68f0de1 0xbb24a4c6770a22 0xa6c5104a7d856a) (w 0x1a3c39e4a218526 0x19ca39ec3df0d1f 0x24ac0ba49499292 0x18b41d3867494ff)))) (q (q (q (w 0x2a0e2fd86709503 0x17b2542c3770f9d 0x10042d84a878cde 0x108427845b184aa) (w 0x272a544c4ad0952 0x2a2e2a889cb8aea 0x674546c4f70aad 0x1cc05a8019151f)) (q (w 0x9a431e89209523 0x2a56286863c9527 0xf6c4dcc9b906c9 0x50c0e88364952f) (w 0x53429241d186fa 0xaea54cc0171256 0x6742a94a939526 0x10844e58a029537))) (q (q (w 0x4c23384ad0a3a 0xfec21089ca953b 0x19c254fc4ad0aa2 0xbb2550c67706b6) (w 0xbb2551c2cd05a6 0x19dc552c2cb059e 0xa4c1764aa39546 0x2aa61a8863c954f)) (q (w 0x1cb254fc51d153d 0x29c40f4472d94ca 0x2aae316867294cb 0x12aa556c32301f1) (w 0x186c3054aaf899e 0x2ace4a982e09563 0x1b7e36f893f07b5 0x19da49fc19b0749))))))) (q (q (q (q (q (q (w 0xffc2ab4ab58a22 0x1d443824ab787fa 0x2ae611381e28e0b 0x282255dc4d30b4d) (w 0x256255ec0c50192 0xee433a4959818a 0x20c417e877c957f 0x2b0e16d82ff1583)) (q (w 0x21aa560c9031581 0x17dc30a4ac586fa 0x2b1e3a5872a8bef 0x12a2564c56f0aa9) (w 0x15bc20b4acb80e2 0x2b3e2858416959b 0x1292568c56f0aa1 0x3144f24ad38842))) (q (q (w 0x6540f449e590b2 0x188414e85de95ab 0x143420b4ad78c3a 0x1434226841695b3) (w 0x14cc29b841695b7 0x2b7e21f841695bb 0xcc2570c56d1599 0xd9a198c33304c6)) (q (w 0x155a199c5c70e5a 0x13344d845c788d6 0x26c655986148e5b 0x1292559c0c90959) (w 0x271436b4ae389a6 0x1e4c3c480188daf 0xfc41a983ee8f13 0x1451e86f8938b)))) (q (q (q (w 0x10c02086f98806 0x5740af8129024e 0xd6c31f40418402 0x97400c40438cda) (w 0xfb414c838e824f 0x137c20b412987de 0x18fe05581e484bb 0x19b62d6848b0b51)) (q (w 0x28f62d584450b51 0x20ca572c50d0ce1 0x792573c8e704ee 0x105a574c0ab044a) (w 0x166a02ac26700aa 0x13142cf49e193c2 0x1c7e38f874095d7 0x2bb62bc84610aa9))) (q (q (w 0x195441785c71049 0x119425245c78ca6 0x2bc62b8867495df 0x18a4342c68504b5) (w 0xb1c49e4af3868a 0x155c242855295eb 0x8ec26d85aa95ef 0x154403c846e95f3)) (q (w 0x270c0eb4afb8aa6 0xebc1ed4afd86ca 0x26de4db83da95ff 0x169c2d4823109d5) (w 0xe7a580c411081a 0x8ac1f64b038336 0x14fc29e8416960b 0x97626c825c960f))))) (q (q (q (q (w 0x2c261a8835b0739 0x754585c9370b3d 0x192a586c09b0976 0x24be2e68531125e) (w 0xff420b84f308d9 0x1d7c0f78784961f 0x3fc014805a9623 0x2a9c178405b8206)) (q (w 0x2b2e03c8aca954f 0x117c589c6010bd9 0x2c5e05c84aa962b 0x1c7258cc21d03cd) (w 0x6240f2471d8e3e 0x2ac10e81de8e3f 0x167c4f9849883bf 0x270e4e183649637))) (q (q (w 0x1842585cb0b03a5 0x6143d64b1d8972 0x2c7e0fc82050f96 0xfc2590c4b50b3d) (w 0x7cc3d64b238646 0x2c9e1e683ec964b 0x2c12594c1f90f15 0x1bfc2014b2b876e)) (q (w 0x64459281d28dff 0x24ec36e4b2582f2 0x24ee05f81e88dbb 0x78a596c2391341) (w 0x24a43084b2f83d6 0x20b441885cd126a 0x1b9637b86e49663 0x2cce25480350949)))) (q (q (q (w 0x2cc641884b91661 0x2cd6308871d0b31 0xc9431182a107e1 0x2ce611c83ec966f) (w 0x12e448287090c21 0x2cf625c86149677 0x2cfe248848d0b4d 0x18dc37e87150e89)) (q (w 0x17342e146378806 0x1bee37d84028e8b 0x293c1be82390f15 0x2ca43e54b419036) (w 0x6451a814d1653 0x2b425a1c8210fd6 0x1bf42014ad188c2 0x1bf616185f88807))) (q (q (w 0x16645a2c7490c89 0x19dc33985590c5a 0x60c0588018968f 0x1d9c0c28a3503ce) (w 0x84c4c287cb0f5a 0x1fac0f581ff0416 0x27cc2ce47eb9042 0x2d2604d8a358936)) (q (w 0x11b25a5c19f0aad 0x2d362f785ed00f6 0x2d3e41687451061 0xe7a395c9ff0e55) (w 0x2d460c389ff876e 0xf7a5a9c09b03a9 0x27e40ea4b5586ea 0x26c3b349f98136)))))) (q (q (q (q (q (w 0x29862008a6096af 0x18f2506c1151419 0x94c19f463d8b82 0x13e61ff84f8867f) (w 0x11b215dc2510575 0x93c142446d87fa 0x10a61fd8428850b 0x11c231dc5c10c75)) (q (w 0x16fc305447187fa 0x11be1fe846e8c17 0x17724a2c3fd1289 0x16f42ed45dd8b7a) (w 0x18362df860c8bb7 0x2b022efc5bd0bbd 0x2fc55e4ac187aa 0x287e1278a1e957b))) (q (q (w 0x2a5256dc5c115b5 0x17045544a958b82 0x10e28880429553 0x116a20fc3f5083d) (w 0x924154445b87ee 0x175e2da85d68553 0x9ea19dc24b0675 0x91c13f427b848e)) (q (w 0x9f6123827c84ff 0x16ba20ec3f50839 0x16fc558424d849a 0x23864e888e08b5f) (w 0x2c024e8cab714b1 0x16e45794a598b02 0x128e55b84a28b73 0x2a42549c2511525)))) (q (q (q (w 0x1a1c0024a9184a2 0x1a2634480048d0f 0x12340c6810009 0x1ae412d40058d06) (w 0x1ae635d825a8d07 0x96a35dc6bd04b5 0x1d5432c425b8d7e 0x1afe3ab86588d7b)) (q (w 0x1aaa32cc74f0cb1 0x1d2c35246ab8eb6 0x1a7639f869c8d4b 0x1a9a350c6f70d41) (w 0x1d4439146a78dee 0x1c063a887008def 0x1b1a361c7510d85 0x1d4432c46c78ea2))) (q (q (w 0x1a063a986808cb3 0x1ae2002c7470009 0x1d1c37d46b98e8e 0x1c8e39b87248df7) (w 0x1a6a35dc7370d75 0x1c54343469b8e2a 0x100e38a84028d0f 0x1a8a34cc6e90d31)) (q (w 0x1ba436646a38dd2 0x1a2637486888d9b 0x62127c24f0031 0x95400c426184c2) (w 0x946128801884ab 0x62129c2530031 0x1fd400c425f84be 0x1c563e480188dd3))))) (q (q (q (q (w 0x62392c8050031 0x203400c47379022 0x1d1e3d580188e7f 0x623a5c8150031) (w 0x1d9400c474f9012 0x2e005826e8033 0x9ba008c01104dd 0x1fdc1374015802a)) (q (w 0x16cc1fc824c84df 0x16ce2838aa8849b 0x952021c5c10085 0xfcc37442558802) (w 0x9be43d826e8dd3 0x1c522d7c48d0b5d 0x21fc39247158fa6 0x1cde44587368e4b))) (q (q (w 0x1d1a39fc8870e7d 0x223c3a547478f6a 0x1d3e441874e8e97 0x25e200cc76f0031) (w 0x92c2dc47518772 0x16e60fe8b0c8497 0x94a3a9c34f026d 0x24f23aac0110016)) (q (w 0xaea2e8c5d10ba6 0xb2c15d45d380ee 0x484165c3a5073e 0x1a3c30a4757801e) (w 0x1d964fb81d48eb7 0x7543e547ab893e 0x19d416b860a8f93 0x1fde1e483ee8feb)))) (q (q (q (w 0x12bc2728b570935 0x20265098614900b 0x7240888359026d 0x16aa406c1e3038a) (w 0x20462c284db0462 0xf7240ac0730575 0x2494325475b8eb6 0xbcc2e5887b87be)) (q (w 0x282243fc6210c3a 0x249600880150016 0xfbc1c48387063e 0x126a49ec82b07da) (w 0x26c25e87658eca 0x2ac61dc867692f3 0x20920e8c33703a1 0x20cc2b68af38caa))) (q (q (w 0x2c06410882b082e 0x2c3630887090931 0x17b25abc8e107d9 0x141c33a4b598bea) (w 0x2d761e1867496b7 0x17cc5afc2cd0c19 0x19544194b618bda 0x19c42fa861096c7)) (q (w 0x2d9e019824e96cb 0x2a061ed8a810c91 0x15525b4c1431035 0x2c40f34b6b88ca) (w 0xd94314864696db 0x74c358868d1246 0x20b42e6881b0286 0x89411b87cb0f16)))))))) (q (q (q (q (q (q (q (w 0x169c418883309d6 0x2dbe58085a903d6 0x25045b8c653105d 0x5e45a08b6f16e7) (w 0x20ac20b84f30aa6 0x2c042d488331042 0x2b2c5998a089683 0x2d0441a4b6f8a9e)) (q (w 0x2d4a5a0cb63104a 0x1d9c40289f793ee 0x66c3e5480589ca 0x154c2298179100a) (w 0x208c0f584f30aa2 0x2d0455d85a90b4e 0x2c04410882b082e 0x105c2998b63104a))) (q (q (w 0x260a402c8211056 0xcbc1f549838442 0x2a640a98a089603 0x2dd629985a89683) (w 0x2d823fac7f50ce1 0x1a3c30b4b7788ca 0xd6c33b468f87be 0x2dee1ad863c96f3)) (q (w 0x19da5b1cb631049 0x17b25bdc67116f6 0x20ac4924b7d890a 0x8e011841e924b) (w 0x2dfe2c4858b082d 0xf1c1f883891249 0x20741f783cb1703 0x167430b87eb05e6)))) (q (q (q (w 0x2b925c1c4b90b9a 0x2e165bd8ae58a16 0x1fae10887eb0f15 0xe7a5a6ca611699) (w 0x2e2631e8b8786a2 0xf345c5c32907dd 0x81440e87670f5a 0x2e360f58211041e)) (q (w 0x2e3e1c483871249 0x2e46220843d0c39 0x111e31084470c3d 0x12625c9c35d02e5) (w 0xf7a011c49b0046 0x5440f04b9585e6 0xca45c0893c972f 0x82c104881d0ece))) (q (q (w 0x24f65c6878b03d6 0x24925c0c48708dd 0xfc4492c3c70646 0x20743b389a507da) (w 0x2e360f5820b0412 0x15ae37d87130ad5 0x1bee2fe84610bd9 0x116a389c32907e1)) (q (w 0x18e24e849900c6 0x2e3440e8b8f0f15 0x2ca25c6c20b040a 0x2ca65a1815702a6) (w 0x184430b847f0df9 0xe5c2a946fd8b9a 0x2dec33b85ef0a0e 0x20c45a1c5fb1506))))) (q (q (q (q (w 0x207c41485e10dfa 0x298441b8559106a 0x1cce34587329733 0x2e6e1ed898f0b35) (w 0x154c5cec3970ced 0x2d065a08524973f 0x20845cf89cb1722 0x15245bd4b9f9056)) (q (w 0x11842358b9f09e6 0x17ec53085ed0bde 0x2e862a58b7a973f 0x171a5d1cb8d0f59) (w 0x11ac2aa45c7833e 0x114c24d4ba5833e 0x7a42aa8095174f 0xf0415d4ba98336))) (q (q (w 0xee41d04bab874a 0x2ebe0c8839e975b 0x2d0e41585b11685 0x14944958b690f15) (w 0x2c6c58584190276 0x11843d687cb03e6 0x5e40c8819b08a6 0x20ac41085530aa2)) (q (w 0xf0c5d1859e9637 0x18b43a08675131a 0x17d43018b310c22 0x20b42e684b916f6) (w 0x2c6c27988351062 0x20bc5a188310972 0x20cc32688370ca6 0x1ce45cc859c9637)))) (q (q (q (w 0x1264386875d0e36 0x7cc0a985250832 0x20b43d687cb1412 0x6440cd819d08a6) (w 0x20c425c85530aa2 0x2cc641b8ba51686 0xe845b4c34d067d 0x17a45d8c3a51747)) (q (w 0x1be25dac5551767 0x165c0ea80a10ace 0x165c0f9859c8b2f 0x64459287ad028e) (w 0x2ea43e58bb502f2 0x1adc3ae898d1036 0x18443a187390e82 0x1fa440f88290bea))) (q (q (w 0x2e94504801b0972 0x2dec4198653105e 0x28240a9882d0b9a 0x1e2c59884f709e6) (w 0x149c29685290a62 0x2e945a188311636 0x19343298837105e 0x74a2cbc8351066)) (q (w 0x24f443f4b1b932e 0xca4190881d149e 0x111c25784bb0ece 0x112c4b64a4f8bf6) (w 0x18a41b24b25888a 0x149409d85a106fa 0x17bc158893d1036 0x166439086e514c2)))))) (q (q (q (q (q (w 0x2c942fd8b91149e 0x193441b8653105e 0x29842f6493d9066 0x156449e8549149f) (w 0x17ec2be87ad106a 0x272c5928b9f0f16 0x20dc410882b0b2e 0x20cc329882f0c9a)) (q (w 0x2c945cf878b0a62 0x272c329882f106a 0x165c419864d106e 0x9ea49ec8211056) (w 0x2d1c36183b9149a 0x17d4146841b0d06 0x192c5a785c50586 0x189c31986170c22))) (q (q (w 0x20a441689350b9a 0x12e432688370fd2 0x1ca450989231062 0x166438b871b0e32) (w 0xa3641884b904f7 0x2e0a161c82b1681 0x1c6c39c859d03d6 0x114c482870d0eba)) (q (w 0x1094504819d0aae 0x1e2c41682c30832 0x171c14685270a62 0x20c425c864d106e) (w 0x20cc2ac827a851b 0x261213dc8310972 0x1842161c1eb03e6 0x20b453085cd16b2)))) (q (q (q (w 0xb0c2ce871b1426 0x9ec298878b0ab2 0x12e414685490a96 0x15f43d6893d1062) (w 0x20dc41789cb0af2 0x2084419864d0ca6 0x20d42cb85591056 0xae40c683a084f7)) (q (w 0xb0e37583de851b 0x16aa13dc27b16c5 0x48c3ab441b84ba 0x5d44fe81768b2f) (w 0xac41d0459987da 0x106a3abc3b50b8f 0x136440247e996ea 0x155226cc5a709be))) (q (q (w 0x1934419482988a6 0x10445bd493d906e 0x28f42d58805091a 0x29362b88af293fb) (w 0x9ec413893d13fa 0x18045b849fd9066 0x1044419893d16f6 0x2d063028b7a9663)) (q (w 0x9ec4138b311009 0x1f2c0bc8b529663 0x18f41a88221073e 0xe9c1c28af10f16) (w 0x1bd435b83dd07be 0x207448186150e86 0x7ac13d8827106a 0x2c025a1c767127a))))) (q (q (q (q (w 0x2bc431e826506ae 0x194c41783b90c06 0x20cc5bd85f51686 0x20c4257840d13fa) (w 0x14dc2d384e109b2 0x9ec4138b31127a 0x2d3226cc83315e6 0x293426c482f8bf6)) (q (w 0x20cc13d8827127a 0x5dc088813884f7 0x28451f411182ea 0x15ec2bb841689b3) (w 0x17cc2488b5e8aef 0x83c3b3457b8bda 0x794594878b0156 0x7ac3e581e3130a))) (q (q (w 0x18c38289d4930b 0x82c4d2881c80c7 0x19bc1d049fd971a 0x2bce2fe85ec949b) (w 0x241e285848b120d 0x2c4a580c5fd0c39 0xf0433b4b1388c2 0xef433a4b318c06)) (q (w 0xe8408f833e9687 0x114c5ac4b47873a 0xb241954b4d8c22 0x10342088804969f) (w 0x2d6612e896c900b 0x74a580c25d1601 0x121c2a84b5f8286 0x17d459a4b838922)))) (q (q (q (w 0x2ea62458416971b 0xfaa5dac6070ce5 0x85c0f24bb7876a 0x2ca40f34bb98172) (w 0x26143b38b1f0172 0x7ac0fc820f0f96 0x62405c81e4930b 0x83c3e587ad0ece)) (q (w 0x2c7e0f581f9040a 0x1f22594c5031281 0x105a3e4c095157a 0x2bc5044bbb88be) (w 0x180c3394bbd816a 0x14442838940977f 0x2f0e0bc87c89783 0x15525e2c71d0c29))) (q (q (w 0x52c55e4bc78aee 0x105c3008b7a957b 0x2f2e03984a89793 0x2ca25e6c4690be6) (w 0x16cc33c4b298a16 0x2bce22f8af28cf3 0x25042aa84f71785 0x2a3c5044bc388ca)) (q (w 0x2f362328bcd1666 0x15545b7c12116dd 0x4925e7c4651282 0x1d242cd41258262) (w 0xfb418e89248263 0x12bc5c6492587e2 0x20942328bcd0bda 0x208c41885cd0caa))))))) (q (q (q (q (q (q (w 0x16325c6c82d04f6 0x17ec52e4bd1881a 0x193432a8837104a 0x209c13d8823171a) (w 0x20ac2d888351066 0x249611a892494bb 0x2e3618183070d15 0x1fac40e83b916ad)) (q (w 0x1d044c6859d03d6 0x12bc2fa86030c22 0x20942328bcd0bda 0x17343268655106e) (w 0x16c413d88231062 0x14c43c5882d1056 0x25261dc89488b63 0x195441b8b9f1049))) (q (q (w 0x14c43c585b10c9a 0x20cc4138a5d0a4e 0xee41ce45b1906a 0x20cc2d88b70904b) (w 0x20d65c789248b63 0x2b3a41bc22f07d9 0x6743e44925890a 0xc7447047c982f2)) (q (w 0x29761dc83ed07de 0x12a25abc0950951 0x2ef4504846988d2 0x2ef426884ab0846) (w 0x247622f891c9413 0x20845048bbd082e 0x9c20e4a099056 0x132452b40278b8a)))) (q (q (q (w 0x295e2678ad2883b 0x17ec5928ae5082d 0x2b9638e859e95a7 0x3a402c4b8f8c22) (w 0x13242678a2a973f 0x2d165a2859e8993 0x2dca5a0c4111681 0x9ec41185b10ab2)) (q (w 0x1f225b9c83316c6 0x147439084ad0d6e 0x119425785550b3e 0x16c42ac8827179e) (w 0x2dcc5b1827b1046 0x2f0a3e4c83316e2 0x10ac5448b990d5a 0x19d45e084171412))) (q (q (w 0x17b409085fb072e 0x119458985550be6 0x156441588211282 0x2d8c13d88230cb6) (w 0x1654530882d127a 0x16c43e484fb104e 0x9e01385c28f93 0x1f2641987c916e1)) (q (w 0x1542416c4110c15 0x282622e89a716de 0x78a544c71d0c2d 0x1f2c0c4867f157a) (w 0x7ac10981fd103a 0x2d923e5cb1f0f16 0x269441a4abd8c5a 0x1fac4c2881d0f16))))) (q (q (q (q (w 0x24f42d8855903d6 0x9ec41188270f92 0x20d60f589fc8fd7 0x1eb43f587cb0ecd) (w 0x9ec4118b63106a 0x1f242d88559104e 0x5340b745b1927a 0x1eb61e281c28ecf)) (q (w 0x14923e4cadd0b59 0x14dc2d347cb89f2 0x209e4d18bc88fd7 0x282456e48358a6e) (w 0x24f45b185710b4e 0x208441588050e5a 0x9ee2d8827b1046 0x268a2d8c14315f9))) (q (q (w 0x124430e48058a6e 0x15c455d4823882e 0x24f616986729057 0x2baa4c2c2f307d5) (w 0x79a4fec4c5178a 0x14ec09b4a098172 0x12240474137882e 0x2bf60ab81e88913)) (q (w 0x2c7e34186c70551 0x1fba5b1c2b90741 0xa9c1704b658306 0x2dc61c2885096df) (w 0x12b25b9c2b50749 0x6145b24b998a9e 0x2f0e15c83a496cb 0x2e6a5e4c15503d1)))) (q (q (q (w 0xb825e6c531070a 0xeac1ed4bcf922e 0xbe434143ab86fe 0x2ec53e4bd385ea) (w 0x16142c0841697ab 0xbd417c825a97af 0x2f6e0cd855697b3 0x2f761d0834d0749)) (q (w 0x211c00a80110fdd 0x2f860c883a097bf 0x2f7a5f1c31905d5 0x2cc1774bdf8016) (w 0x2f9e18d82ec97cb 0x17ca5f4c2b50741 0x2fb615a8beb94c2 0x2fbe553828505e1))) (q (q (w 0x2b325f8c34d0ce9 0x4842a84acd8a16 0x17f456e4bf38aaa 0x61c10d81e497eb) (w 0x17bc243846c97ef 0x27cc24d4bf98be6 0x2f7e4238bde93e7 0x2fee191838907e1)) (q (w 0x2ff61e2838707d9 0x2b7a3fbc31d0fed 0x2b7e25484ab090a 0x2ffe1e1818b038d) (w 0x21ea600c3c507d9 0x16a43dc2ff0b9a 0x16e08182a3089e 0xfc2151c2970509)))))) (q (q (q (q (q (w 0x47c1ce4c038446 0xe245ef4c058742 0x5fc0ea4c07870e 0x302e283863c9813) (w 0xd161a286db0675 0x12aa36dc2090f51 0x154a606c427016a 0x19bc1d14c0f9396)) (q (w 0x304e1a8833e9823 0x305608d803104a5 0x259236bc6d705c5 0x2b524b2c4a514ae) (w 0xd341e94ad582aa 0x26ee4dd83de87a7 0x2ea260bc11b04a5 0x2ea62ab85550a0a))) (q (q (w 0x28fa4f8c15513e1 0xacc5d84c19857a 0x94412782f09837 0xfec1fe8ab2983b) (w 0x26ee1ba89ba9567 0x307e0ab81550ffd 0xcfa610c2110f2d 0x308e1d083a50766)) (q (w 0xfb2612c4910c19 0x78a613c32f0532 0x5543c44c2982aa 0x12a421e8ba89857) (w 0x6640f24ba9895a 0x30be23285f2985b 0x9ce13c8273147d 0x19d433984910b19)))) (q (q (q (w 0x114c2fa85f084f3 0x108424584f09863 0x2d52278c4ad0952 0x245c16f4b5585fe) (w 0x1bac4da83629867 0x30de16b860c986b 0x30e60c4857d0aa9 0x22fa5d5cbab073d)) (q (w 0x108c5574c3b84ee 0x30f622084aa955f 0x10342ba8b5b181d 0x16043964b5b956e) (w 0x53c3ff4c3f8b5a 0x182433b4c418296 0x1fc0418a3e9887 0x17bc24385f280ff))) (q (q (w 0x27405487628107 0x1f5404c8770947f 0x12e45c74a3f947e 0x30ee61d8842971f) (w 0x12e44f9c9f30b3d 0x1f3c0fe876a988b 0x11845644c4790ba 0x31260c381e29593)) (q (w 0x17ba625c5690b35 0x12e424d4c4d8bfe 0x314617f8858989f 0x20c2f78c370741) (w 0x216405487ce986f 0x1dfc18b886898a7 0x44005873698ab 0xc2c0054c5791b2))))) (q (q (q (q (w 0xc2c3aa4c598622 0x944175430b8622 0x93c13780110016 0x316e13780110016) (w 0x31760a780c303cd 0xa120cac1950d81 0x1b0617682eb0066 0xbb4175807116cd)) (q (w 0x317e0cb83a096cf 0x316a630cc0516cd 0x31841d04c5b802a 0x13e2631c2ab18c3) (w 0x1c52632c54b0a0a 0x543ed800b0022 0x144431e4c678fb6 0x543f94c698ce6))) (q (q (w 0x31ae430800b0022 0x7a2636c0c30fe5 0x31b2637c14b0326 0x4c43244c6d817a) (w 0x64c0cb87f28263 0x31ce091855698e3 0xbaa63ac3530739 0x2cc214ac299052a)) (q (w 0x31a61e0860318d2 0x2d1a63bc21d16d9 0x3242374c798782 0x18f263dc55715ee) (w 0x24841668ab5956a 0x31f630185ee9243 0x2a941d042ad855a 0x29845fc4aa58556)))) (q (q (q (w 0x31d2640c2b518ff 0x2ad431d4c758696 0x12ec26288a08c77 0x320e11081e6956b) (w 0x321645b85310f2d 0x24ba643c25d0c45 0x126a644c20f098a 0x17ec30f4c8b8eba)) (q (w 0x323e0c18c28991b 0x16142d5848f0399 0x30a60c98c289923 0x2bde2ab8af708dd) (w 0x324e0ab80c303d1 0x94427b8c7b15a9 0xacc0cd8ab71926 0xcfc1d24c7b856a))) (q (q (w 0x325e0cd83a0992b 0xe7a64cc03503d1 0x33c0f44c9b867e 0x55c64c4c9d982e) (w 0x326e51b8c9a9933 0x65c0f280730741 0x19cc1ab863a993f 0x79460a839e9943)) (q (w 0x143c0b64c15993e 0x1360a7804d02ea 0xad4287c4910c15 0xd5c63a86750ce6) (w 0x32961de839c9947 0x17ca653c2b517f1 0xa5462d4ca9856a 0x27a2655c3b50766))))))))) (q (q (q (q (q (q (q (q (w 0x143c33a4cad8bea 0x328c1f6450f8ce6 0x83c4fe4ca38766 0xa045f24caf8a62) (w 0xa0405982e897cb 0x138420b42e98626 0xdc1774cb189b6 0x272c2c64cb38062)) (q (w 0x14445bf848b1346 0x11ac0c78554996b 0x10e400f8044831f 0x13b420584ee803f) (w 0x13be20884e889db 0x32de05780b50e29 0x1f5a65cc4b90b39 0x268c3f3865115c2))) (q (q (w 0x184a65dc7db0fa6 0x32fe17f8cbd8b9a 0x2f82660c05302dd 0xee41f54be18786) (w 0x1f8c32a87d69987 0x17ec5bc8a82998b 0x19cc65a867696f3 0x331e2e98a36996b)) (q (w 0x19ca664c25d0b4d 0x194c3f14ccb8bf6 0x138c20b4ccd8fbe 0x33460c88552999f) (w 0x12a2669c5590ced 0x89c2d64cd588ca 0x3366298878699af 0x336e206841109d5)))) (q (q (q (w 0x16266ec4af0b4d 0x2c1c4c94cdf8892 0xa5c1774ce18816 0x7b45af4ce3853a) (w 0x1d8c10987d896bf 0x12e441f495d92ba 0x1bc0484ce5909a 0xc741918bde99cf)) (q (w 0x25c62b9897099d3 0x5da675c56f15b9 0x2a441f4ced8266 0x33c631c841699df) (w 0x1fba4c8c20b1321 0x16ba679c14b029e 0x48463245af85a6 0x1226037848898cb))) (q (q (w 0x311a5dec0bb1779 0x8ac5fe495d92ba 0x2fee11a8bfa97fb 0x2492623c03b0509) (w 0xa2c00f492587fa 0xa2e05c8cb6803f 0xd123aac0150ea9 0x53c63b43458c52)) (q (w 0x31a61348c6898ef 0x2b7a65bc9b315f5 0x10545ad4adf8a16 0x328e1348ca296b7) (w 0x20ba026c2650099 0x91c139482f880a 0x17462da85d084e7 0x346068800701a5))))) (q (q (q (q (w 0x17b42f7807b08d9 0x1d56137875481a7 0x306a56fc90715bd 0x240264c1b801e) (w 0x20be205882e809b 0x182a5e6c2111799 0x15342384cf5859a 0x7cc3e3447180f2)) (q (w 0x11945d44cf79192 0x229c25d878299f3 0x16f42df861e99f7 0x33fe10287b099fb) (w 0x12f43ec823b0ec5 0x173447f4d018972 0x6140f24d0391d6 0x2c9e10c8b269a0b))) (q (q (w 0x2aba2ebc7330bad 0x2dc4af4733818a 0x17bc041860c92bf 0x239c2e688fa9a0f) (w 0x342e00a8c1c9a13 0x2c00880150e95 0x110429248dd91ba 0x343e08c81a09a1b)) (q (w 0x344626b84d3047d 0xe7a689c4950121 0x17ec5584d158232 0x346653080d29a2f) (w 0x181e303863b1769 0x2b7268dc4f315f5 0x252c06e45858b0a 0x4400a82549297)))) (q (q (q (w 0x228a68ec5bb0016 0x1b9a68fc77f097a 0x29842f746bb8d76 0xe8403c81a08dcf) (w 0x17343234d21980a 0x674639839e9a47 0x349615a8c6098e7 0x2d82693c4c51789)) (q (w 0x34a620083fd080e 0x34ae0be817b0d11 0x1552696c5170aa5 0x2cc1784d2f8322) (w 0x34c611783ee85e3 0x19ca5c6cb8d0dfd 0x12f42fb4d338c76 0x34cc416863c8bef))) (q (q (w 0x1534690482d8a1e 0x11d623a84029a6b 0x34de68382d30bdd 0x171269cc3010ec5) (w 0x6745b34d3b8b9a 0x16a414d85989a7b 0xe7a69fc23907e2 0x55c6154d41877a)) (q (w 0x350e4d683d89857 0x1e6c00880150f11 0x1d3a6a2c79b0016 0x234400a80110016) (w 0x5400582509a8f 0x227413b883e9a93 0x194c2cd88c49a97 0x353e1dc86729a9b)))))) (q (q (q (q (q (w 0x228a6a8c12315ed 0x9dc1994d53813a 0x5400588028667 0x8143af4d558022) (w 0x1ac0474d578412 0x1dd2035c1cd038e 0x626acc1f503f2 0x22f46aa4d5b8022)) (q (w 0x5400587249aab 0x315a466c8cd0022 0x265424d4c57802a 0x9dc474499585c2) (w 0x2a449c4d5d90a2 0xbf41ee49399972 0x358611183ee9abf 0x1cf617f873d197d))) (q (q (w 0x191c313c6270b89 0x31f61588c7c9ac7 0x78a6b2c2a705bd 0xbfc1ee4d678062) (w 0xdd40fb83da9ad3 0x5340a982509ad7 0x35be05488969adb 0x35c617e8099140d)) (q (w 0x3ae22480eb00b1 0x240e561890310cd 0xfba561c2990659 0x26e45aa4d73862e) (w 0x2dc5f349b986ea 0x35d618e83ee97cf 0xbba4bdc22112f5 0x15842014d778502)))) (q (q (q (w 0x35e615a8be08807 0x1bfa60acc1503c5 0x17ca2b0c5650ac2 0x14b45904d7b88d6) (w 0x100e2b284029643 0xb7c170802104fd 0x159619e839e84ff 0xdc61bd83710d15)) (q (w 0x30521bdc1871771 0x2daa6bec1870436 0x1b0c13f4b6b8322 0x2dc0f2427f8d06) (w 0x17e623f85f88d87 0x313a6bfc46517e5 0x61431f4d8188a6 0x360e2328b328c7f))) (q (q (w 0x12a26c2c6e506c5 0x117c2f84d878bd2 0x17c26c5c5fd1b13 0x13542d64d8d88c2) (w 0x16a42c08cb09b1f 0x20445838d918b5a 0x365621e86229b27 0x27b26cbc1490cf9)) (q (w 0x334a1a6c34d0696 0x18542ce8cd38bea 0x1bc43798a13131a 0x2e3625f8b8c9b33) (w 0xa8a6cdc4471395 0x123458340338066 0x367e26286149b3b 0x16a42d5853d1961))))) (q (q (q (q (w 0x2ce61c38b389b43 0x18845088491082d 0x365e0a38d969423 0x368e052809f0d0d) (w 0x16aa6d2c5fb0c41 0x28426d3c22509ca 0x36745c24a118a16 0x36762b885ab0b52)) (q (w 0x16a26d4c4d30c45 0x255c1704dab9346 0x29bc03b8ba89b5b 0x13746674daf8be6) (w 0xd5c1a98672999f 0x36ce27186229b63 0x36826dac5d9082d 0x22c0e64da1846e))) (q (q (w 0x36e61bb87ae9b6f 0x29d26ddc64d1169 0x1aa40c04a7585fa 0x255c1724181800a) (w 0x12bc07e46a983ae 0x37a6dfc2f31b7b 0xbbc13d40df808a 0xbcc04a827105ba)) (q (w 0xbbe18283de85bb 0x1aec1d8430586e6 0x1aee3288dba8763 0x36ee327864d11dd) (w 0x253a178c2b505e1 0x12e43be4dc184e2 0x23f255acab50ee2 0x22e635d88b90caa)))) (q (q (q (w 0x1e32677ccef0f99 0x1e3a5b8ca4b16e2 0x75a525ca4b158a 0x446a44ac58152) (w 0x18046c44d4984de 0x5400881a09b13 0x195432b88ee9b87 0x17b41fe8bba9b8b)) (q (w 0x27c6cb89d49777 0xc8419387549b8f 0x135c1938da49b93 0x227c32988a29b97) (w 0x315e46c8c569b9b 0x373e17e809d148d 0x2e02404c8090d65 0x374603d8b818bd2))) (q (q (w 0x234259ec2ff1679 0x1c7465c4dd38ca6 0x2c726ebcb3d1bab 0x314a38eccb90e3a) (w 0x145409c4dd985fe 0x2a2465c41138226 0x1c40d04a898972 0x32e44c789549bb7)) (q (w 0x1d546a483a4931f 0xaf414483b09bbb 0x158c37f4ddf868e 0x244c4b04de18ace) (w 0xac45a3491385ca 0x199432f89b69bc7 0x379e26b8da49bcb 0x371445886531169))))))) (q (q (q (q (q (q (w 0x371625780fa9163 0x6826f4c08b0391 0x3e26f5c0070012 0x546ad4ded80a2) (w 0x15a43e14d5b8016 0xf461e88de89bdf 0x37a609983cf038d 0x37c60c6818b1005)) (q (w 0x1d826f9c05102d9 0x25826fac20b0426 0x144c0b74a2f945e 0x36e43e24df78a16) (w 0x37e61bb88b69b73 0x37ee41f83771149 0x23765ef837711b9 0x4400580150e8d))) (q (q (w 0x6160c281de9bfb 0x4400580150e7d 0x28e051868683bf 0x2eea4bbc9770f61) (w 0xda26ffc4170c02 0x36944334e01866e 0x38160f987b09c07 0x3522703c18d0fe5)) (q (w 0x382e14e8e098592 0x23ca706c3cb0c0d 0x265c60448f38ca6 0x7f43b04e0f8abe) (w 0xf1c2874e1183e6 0x34e43f04e1384d2 0x385667b87e69a73 0x385e1328269065d)))) (q (q (q (w 0x1d8a389c2350e25 0x26c236dce110db6 0x1ee24d8c2a70bea 0x11ac0934e1183de) (w 0xed46ba4e1987fa 0x7fc0fc878e9c37 0x7fc10887869c3b 0x1e5c32a87a29c3f)) (q (w 0x4400587fe9c43 0xc746a24e23802a 0x38960fe81f90ebe 0x389e0fc81f30f09) (w 0x389c3c382050f51 0x77e46a81de9c4f 0x38a63ca85311149 0x388a715c3010c29))) (q (q (w 0xc746b04e23915a 0x38be6a488249c5b 0x1d826adc7771ab5 0x355e6ab8785041e) (w 0x218a718c3cb1c59 0x14c447f4e338b9a 0x83c3c34e358f4e 0x7e43af4e3783fa)) (q (w 0xfa271bce370ec6 0x38ee1178e39863a 0x1dfa71ec3c518ad 0xf3441b4e3f89ae) (w 0x38361348e0c906f 0x23ce6dd88f311f9 0x1fda71dc3c91c75 0x12ec3bf47f7845e))))) (q (q (q (q (w 0x2a46224e419146 0xedc11783e89c87 0x1c5c25d8c8a9c8b 0x391e15c85f29917) (w 0x2efa49ec93d0a1d 0xf2c301863b0796 0x39261a78172977f 0x37f253bc5cd14ed)) (q (w 0x8d45914e4b8646 0x393612885f29647 0xb82727c64d1031 0x1eec6fe496792ce) (w 0x155452485569bfb 0xedc11583e89493 0x38e61da8e389ca3 0xfc41d983b51c95))) (q (q (w 0x392e59587bb07da 0x394e032810d0301 0x2292616c0ab1859 0x1dfa72ac781013a) (w 0x12142384d539aa6 0xb6616c8d1288e3 0x44a075c02901d5 0xb6c481411386ba)) (q (w 0x30ae0a88c2a9207 0x18fa5dfc269177d 0x104c580463f842e 0x344e08d8d149603) (w 0x34fa202c40519c1 0x389470e4ce18712 0x16d62da85d69a2b 0x17e22ebc2690c0d)))) (q (q (q (w 0x8a46c945b78b6e 0x181e0fd8d708bf3 0x2f1a69fc2351c95 0x34d41d04bc7956e) (w 0x2c062038b009a6b 0x2842202c40f0809 0x7cc707440f99fa 0x35c625d849a9423)) (q (w 0x2052277c40d09dd 0x32f44594d938592 0x38961668d489c1f 0x33c2717c7551c5d) (w 0x9b44e586751682 0x392e16482ba99e3 0x169a72bc19113fd 0x19543b94e598ae2))) (q (q (w 0x18fc4014e5b8efe 0x38b61da8e2c9cbb 0x302272fc1f50ec1 0x22d43e1809903de) (w 0x1e1a730c7e30efe 0x7b43e34b119622 0x7b43e04e638fce 0xecc62b4e658fc2)) (q (w 0x2c1c2d64e67876a 0x39ae1e283e89cd3 0x397e58881ed1cbd 0x106e2d4853d0835) (w 0x39b62d48a950ce9 0x16aa683c2d71a0d 0x24a449a4e6f8ae2 0x2cc11f4929997a)))))) (q (q (q (q (q (w 0xad46948c609ce3 0x39d65f987369ce7 0x1b6c3ba8e110fb1 0x271e1e489c68db7) (w 0x23e2708ce650f41 0x399647a88f98c9a 0x23ec47fc64d11fd 0x39e60f687b89cef)) (q (w 0x39ee47283010ef1 0x39f63d181ed0f85 0x19da707ce0f116d 0x268c2d54e7f9346) (w 0x8043b14e818a6e 0x2c4672f8b110f52 0xfc204bc0970d11 0x4f404b4e5f8622))) (q (q (w 0xf3473640978282 0xf2c6ba41418b0e 0x39b619183e89aeb 0x1f3a741c38510f5) (w 0x1daa742ce1d1c3e 0x37641724e87841e 0x8744eb4dd985be 0x198432f89e09d13)) (q (w 0x3a3605b8b189d17 0x912559cab31839 0x62c70340b7816e 0x31c43e781f30f62) (w 0x10844d384169c0f 0x3a460c38c149d1f 0xe7c15383a7148d 0x225274ac3a51d27)))) (q (q (q (w 0x236244ac8a30caa 0x6343d44dd39ba6 0x61c3a34e97832e 0x30cc1ee4e998326) (w 0x2b9657286169867 0x1e3a74dc0af08d1 0x8a40b64e879d0e 0x38143e74e9d825a)) (q (w 0xade15b8d7a9c0b 0x35ee432865310d1 0x381410581ff0f51 0x3a7e2be85529c0b) (w 0x3a8643181ff0fb9 0x62c751c1ff0e29 0x1fca752ce051c0e 0x10f42144ea39d46))) (q (q (w 0x2f2e03d8bca9d4f 0xbba754c05101f9 0x94c5d542ef8706 0x1dfc75487a29d57) (w 0x366e3378d9a9d53 0x5ca5f8c35117e1 0x1e8a756c43f0886 0x238a757c79f0ca6)) (q (w 0x1142471c8e70ca6 0x3022758c5d900aa 0x3932759c90d012a 0x12842364eb59366) (w 0x84c108875e8943 0x65c1058e989d6f 0x6347524e079c0e 0x135c74d4e999c0a))))) (q (q (q (q (w 0x1ec4104876a9d4b 0x3a0c3c34df59bea 0x66449d4eb98fc2 0x2ace0648ab29277) (w 0x129275dc9a30b4d 0xcaa75ec3fb07fa 0x16fc30e4ebf856a 0x67c2aa45bd8b7a)) (q (w 0x1104214446388c6 0x119c56585549d83 0x255417f89ac9d87 0x11a605f84689d8b) (w 0xb92763c4f71535 0x12345c24ec98d26 0x145c5684ecb95ba 0x2e742f74ad195ba))) (q (q (w 0xff422f8adc973b 0x2b5c1fd8bf49d9b 0x2aec29b8ecd15c6 0x2fd618f8d4895c7) (w 0x3482766cd210be5 0x9dc4b04ecf8cde 0x18b41d389b69da3 0x66c60a4ed38cee)) (q (w 0x3b5e103875e9dab 0x209a5b6c15716d9 0xe9276cc5331382 0x8343b04edb98f6) (w 0x3b444724edd8406 0x121c5c24ed1909a 0x3b5e76b87849dbf 0x2bda770cc1703c5)))) (q (q (q (w 0x10942924ee389ee 0xb4616880909dcb 0x20c2773c0fb0202 0x83400c48319da2) (w 0x10635280409da3 0x187414e82c91d7d 0x16a275fc6210bde 0x2fba774c5390442)) (q (w 0x65c5744bef8566 0x3bb606281e89dd7 0x29845bb4eef82ae 0x5d41aa81389de3) (w 0x17ec0694ef382de 0x3bde24685ec9deb 0x3b5a77cc5210aa5 0x292c41c4ed79dba))) (q (q (w 0x7ec0f887609df7 0x1e646ac87d88ec3 0x7fc4324d599c6e 0x7fc42d4e379182) (w 0x1dcc109885a9dfb 0x3bf677e87d69dff 0x1eda3efce370fbd 0x1f3a71bc7d703e2)) (q (w 0x3c063d8878f03da 0x216a781c1f70f09 0xc8c0814c219842 0x3c1e0fb88569e0b) (w 0x2442784c23b07dd 0x1672488cd6b0286 0x12ec04e8c8b9916 0x1e6410687749ad7)))))))) (q (q (q (q (q (q (q (w 0xbc2144eb79d6e 0x3c3677e88a89e17 0x265e25d899716a5 0x3c3e19383211c45) (w 0x16e245849300b5 0x397a249c1f11e05 0x13842d64e5f8712 0x138411b85ac9e07)) (q (w 0x1f540fd87709e23 0xbcc67e477190b2 0x1ee40f887d89e27 0x74a702ce0510ba) (w 0x4b43b34f15937e 0x3c5e2fd84468ecf 0xf625e8c40b17a1 0x3a1c42e43d985fe))) (q (q (w 0x7bc00c4e879d6e 0x3c0e11d8f029e33 0x1d7a78dcb7107bd 0x80c10387891dd6) (w 0x3a5c5748edc9e3b 0x73c78e87850e8e 0x1e1c10187a89d2f 0x79c0588ed69dbb)) (q (w 0x3a5e6148e9702ae 0x124e78084931db9 0x3b5e3e381f110d9 0x1da276ec27713dd) (w 0x2d22780c77904ee 0xc546bb4b498976 0x3c7e0c38a1a9e3b 0x3c861db82191d21)))) (q (q (q (w 0x2d22791cb711a85 0xe247284b4983fa 0x3c9615982509ca3 0xf6c17983a718c1) (w 0x124424289e89e4f 0x6ee0dd839c9e53 0x3592795ca3f05c1 0x9dc4264d6585e6)) (q (w 0x58c0e14f2d91ca 0x26fe4df8ac49e5f 0x3cc627082250b59 0x1b5a799c6a50ddd) (w 0x1dac48184bd013a 0x81c3b14f3590ce 0x54458c47a98f52 0x3c9e79383de9633))) (q (q (w 0x3cde3e0820b1185 0x3ce646381ff0fc9 0x3cee42181ff0f99 0x1d4279ec0b30079) (w 0xee44f6831918c6 0x2fd61928bf498c7 0x27642fd8cb515ad 0x78c05b81e89e7f)) (q (w 0x3d064878d68816f 0x286a3d4c7610f51 0x315a0dac989036a 0xa42284f438532) (w 0xcc1764f45806a 0x16c4420403385d6 0x370e6e18ddc9e8f 0x3b326eec09b03ad))))) (q (q (q (q (w 0x1c439b4ecd856a 0x4860f381e30242 0x14ae295852f0dfd 0x1cda297c4190939) (w 0x34140f3815702aa 0x156c2db4d058432 0x3d2e20785ac9e93 0x11fc30a4f4d8fd2)) (q (w 0x12fc38b87390b3a 0x3d4612080f89e9f 0x1dfa7a9c4c501b9 0x36641ef4f558612) (w 0xb261648f429eaf 0x2646d6cdad03ad 0x9fe1d6827e9e87 0x1be27acc7170b3d))) (q (q (w 0x572280c5010212 0x3062799c9551e66 0x43403280250512 0x75c0ea82e305c2) (w 0x30661a386b70d26 0x43401280650d11 0x2b140ea82e305c2 0x3d6e054890d125a)) (q (w 0x3d760c3821703c5 0xf722dac28f0b69 0x306637a83df1832 0x4f40ae810903a5) (w 0x78c0c187368213 0x1cda09ec18518ee 0x1dfa0c2c0b10156 0x82c3e18213027a)))) (q (q (q (w 0x7fc3f182110f46 0x1f8c3d1815103d6 0x1e8a09ec1ff0422 0x1dfc1078f5f82a2) (w 0x52c39b4f618c7e 0x2ab462b414b829e 0x2ab61e483c5036e 0x4f443481851a09)) (q (w 0x52c3d1820f0efe 0x3d7a682c1551ec2 0x341668287c3040a 0x3e471d832318ad) (w 0x5860b081630266 0x5dc0b1c38718ad 0x734483831d0646 0x23640b080fb01f2))) (q (q (w 0xe1c69f4f5f9116 0x1f0c045832318ae 0x58e1c481629a7f 0x3d7c0458d3f07d2) (w 0x1cdc018802b155a 0x1e8c4348119031a 0x1cda556c7c30efe 0x1f0c0448153029a)) (q (w 0x315c1918dec9a7f 0x5840e183c9078a 0x39120b0c7c31a7e 0x4cc3d64d3f82c6) (w 0x34fc071832318ae 0xf247978e3a8f5b 0x2ab40b087ad0116 0x7cc3d1877f0f86)))))) (q (q (q (q (q (w 0x34143f181f903fa 0x58609e886903d6 0x4cc62b83231ca1 0x14471e47ad8fee) (w 0x58c3d6816d0386 0x39b462b47ad8fee 0x58c09981bf155b 0x3c47358c56837f)) (q (w 0x1eb40df816d00a2 0x1dfc3e187f702c6 0x78c3f181fd03e6 0x58409e886903d6) (w 0x1445fe8c56837f 0x2ab23d6c16302da 0x58c3d681b30266 0x5bc48381028367))) (q (q (w 0x6ce3fb81b28f5b 0x1f0a556cdf318ad 0x7f40f9877f0366 0x58409e886903d6) (w 0x64c0c2413d837e 0x61c3e182090efe 0x6fc09e87e303ce 0x79a09ec16103d6)) (q (w 0x1f0c0f18183030a 0x83c10287e30efe 0x58409e87a303f2 0x3c0c5eb413d83d6) (w 0x6e407d41618b52 0x3d607a81cc8307 0x5820d9ccd11171 0x222c46c881115ba)))) (q (q (q (w 0x58609e88c503d6 0x222c46c85850b55 0x6fe09e88c503d6 0x14cc24781871019) (w 0x4f446281eb15ba 0x241c3d181f50fc6 0x1dfc46c888b037e 0x15cc45c416182c2)) (q (w 0x2314247c587037f 0x7ac0b085a9027a 0x1aea0b0c13d118a 0x32c40f585a90ada) (w 0x1f0c100877f1116 0x4f446287a302c2 0x2364658853311b2 0x1dfc09e88c51116))) (q (q (w 0x1e8c0b087c30402 0x2447828e668b0b 0x30b42b7844d182a 0x22e47168acd0336) (w 0x8043bf888b11b2 0x39f43f187a30f86 0x23142d585ad02c2 0x196c2c281eb027a)) (q (w 0x236474085ac8adf 0x4f446281eb1116 0x32c42bf8b748b0b 0x7ac44588d90b0a) (w 0x8043bf813d118a 0x23f43d181610f86 0x268c45c41618ade 0x5ba2b7c5ab15c2))))) (q (q (q (q (w 0x14e42c2c5a91416 0x98c13480eb159b 0x25a40b081eb03c6 0x15ba131c13d118a) (w 0x222c46c826312f6 0x58409e88c503d6 0x2f0a131c16102a2 0x5440b0456f832e)) (q (w 0x3384075859896eb 0x2e7a2ccc5a90b5a 0x315c1ac816d0052 0xa6c500816c973f) (w 0x14fc29e8b9f04ca 0x2dd44b481e30b32 0x98c0b183f107da 0x58409e88c503d6))) (q (q (w 0x166629c8ce084c7 0x280609e88c502c2 0x315c1ac853902e1 0xfc41f682cf1402) (w 0x58409e88c503d6 0x1dfc0f787c286b3 0x7ac1f0831d1922 0x222c46c8b0702c6)) (q (w 0x5840b4813d118a 0x1dfc3d68da087c3 0xb541e487c303de 0x5a40b583e107de) (w 0x23140f5888b11b2 0x58c13187e3027a 0x6fa0b5c16106b2 0x1dfc0f787c30282)))) (q (q (q (w 0xed41f78141863a 0xe1c0b1816b0b52 0x4f446281eb06b2 0x5ae13187e302c2) (w 0xe1c13181410fc5 0x5ac0b285a902c6 0x58409e88c503d6 0x5041da83ee8283)) (q (w 0x5060b081eb02c6 0x7bc3bf83231ccd 0xfb413187e30f86 0x2cac0f5814107e2) (w 0x1dfa0a0c1610282 0x1f0c29f82071e22 0x222c46c85871346 0x504434813d118a))) (q (q (w 0x231410387c3037e 0x1dfc0a08869027a 0x2314055898282c3 0x78a0b2c161027a) (w 0x5940a587370326 0x5960f5816118ee 0x1f8c0f885f90f85 0x231444588d902ca)) (q (w 0x5840a08869027a 0x5961bb884e82c3 0x231444588d91b41 0x1f8a0b0c161027a) (w 0x81c3e181fb1436 0x50443481610efe 0x1f8c10387c3030e 0x21a40b0877f03f6))))))) (q (q (q (q (q (q (w 0x4740c241618282 0x16a47988bd682d7 0x80c24787c2830b 0x50443481610f46) (w 0x6ca0dfc13d118a 0x98e281850d16ba 0x6140df85ab1962 0x80c3f1877f0f86)) (q (w 0x5843d181f7041a 0x4f4462814110d2 0x50644588d903d6 0x1e8a0b0c143109d) (w 0x85c04741859256 0x23d42fd88b8837f 0x17d42f489fd0aaa 0x39044ca42d58282))) (q (q (w 0x119422988a31aa6 0xb5433b88b90aaa 0xad43bf883305fa 0xe844628217054e) (w 0x21a40c38d7d1d22 0x79216ac88b1e42 0x61c10b8f5d02d6 0xd6615a8aa682d7)) (q (w 0xbf404a83c984f6 0x1bd43ae83dd0936 0x39042cf87210e2e 0x20321f0c77f1146) (w 0xf844628b070436 0x114c230816b0912 0x6cc45c855508ca 0xe9c1dd83c318ae)))) (q (q (q (w 0x149c0a088d905aa 0x222c7908869030e 0x2f8463d82ba82d7 0x98c0b588f31162) (w 0xb3433b88f282d7 0x5ac1df83a105aa 0x71a0b5c527030e 0x4da0dfc1cb037e)) (q (w 0x4de44588d9022e 0x222c46c8edf15b9 0x12ac696846c85ab 0x75c0e9809502f2) (w 0x105c21f89450282 0xf8644588d9090e 0x243449186eb1501 0x5841f044898d62))) (q (q (w 0x149c0a083850912 0x98c47d816b0fc6 0x2e14243892b0f46 0x14021f0c88b11b2) (w 0x5740af801d00c2 0x1adc35386cf03a6 0x24c4098874d08f2 0x18b41be81430c92)) (q (w 0x21a41e68675109e 0x24ac21587a307c2 0x23ec5c28487082e 0x222446b888b11b2) (w 0x98c2938141101e 0xb54462816b0fc6 0x7428b81b2803b 0x6ce69788b8803b))))) (q (q (q (q (w 0x19da1f0ce8311cd 0x2e2433a480d8c02 0xf7c6ef83dc9403 0x243436986eb05c6) (w 0x2a40ea89670d66 0x320413d4a1b85fe 0x23d459988a31436 0x236420b8ad3088a)) (q (w 0x50440788d71116 0x22c450081790cb6 0x28040c58737101a 0x1f8c0d983c31162) (w 0x7469781a302d6 0xad470b416b84c6 0xd5c58483eb106e 0x21a468b86750c7a))) (q (q (w 0xf0c69788b102d6 0x7600e81b304c6 0x63445c83c316c5 0xd3c09b416b831e) (w 0x1bc03d81cb0746 0x118c6688d2f0a06 0x23cc458818d0786 0x1e8a00ec01d02d6)) (q (w 0x5040f3821d07c2 0x12fc31b406f8172 0x175474584ff0692 0x192c324859f0b36) (w 0x1bbc3798923131a 0xbfc1c289551e66 0x5ae0cb81e4826f 0x4dc3d1821d0296)))) (q (q (q (w 0x222446b806f0276 0x1be41980b90282 0x228c25c8d0915c9 0xbfc47d814100de) (w 0x14bc292406f9066 0x31dc0f38121012a 0x190c3ae8151043a 0x48617f81410972)) (q (w 0x8740908a091145 0x149c29887a302a2 0x1be41988fb00de 0x1f8a090c4290a49) (w 0x235c0d181871436 0x22d209bc179101e 0x259c0bc85470aaa 0x178c47785f1054e))) (q (q (w 0x63e2fa84530282 0x7542f385470d7d 0x1a4c35b8f5b05c2 0x63c30a87430e72) (w 0x126c0a0880f1112 0x222c46c8834831f 0xf8447d41b38a66 0x222c46c81850a4e)) (q (w 0x231209ec13d0822 0x222c46c813d15ba 0x236456e413d8822 0x213a0e5c4111116) (w 0x29440bc87e31222 0x236410888b1181e 0x2a0c281840d1116 0x4f447a8675074e)))))) (q (q (q (q (q (w 0x72c462850d0a16 0x222c46c8411030a 0x6161d78d68827b 0x27d20e5c65913a9) (w 0x87c0f14263812a 0x118e29888fa8693 0x21fc27fc4830941 0x292c45885fb0bda)) (q (w 0x5644278a6111f6 0x1f0a286c14110d2 0x2bac2af877f042e 0x2d54379898d0b36) (w 0x50428688f5109e 0x78c434800f116a 0x118e231815503d2 0x369426e84d71a31))) (q (q (w 0xbfc3bf88f50bf6 0x22c445c82f305fa 0x14be1e187c28a1b 0x138c2ce8cb50abe) (w 0x178e44588d9095e 0x18de45c8c691161 0x2036222843f15dd 0x242a41ac5270b35)) (q (w 0x34c4434490b8602 0x25417082f305fe 0x13441e184210956 0x1c84349890b0efe) (w 0x134615382b51066 0x131425580b50efd 0x2314268859d095e 0x3afa4fac4230282)))) (q (q (q (w 0x34cc05a8db11802 0x23d42fd841d155e 0x62c0d7873713ea 0x23645bf85870ab2) (w 0xae41e185891116 0x19cc5c38d329403 0x8a40b74a098bf6 0x9dc35481430f46)) (q (w 0x45462b805511ce 0x222c1cf8d13067a 0x98c41983c30282 0x12bc262884f0efe) (w 0x27d441a859d04a2 0x280450488f509a2 0x16242c582a70ab2 0x23645bf8587118a))) (q (q (w 0xae415883c31116 0x1565308141056a 0x1552131c21b1891 0x7d43c744d18336) (w 0x2a9455380108b17 0x1c2424d48358566 0x27d625d8c8a8e13 0x30da500cc650a49)) (q (w 0x1fca504c5ef0bfe 0x39fa540c15702aa 0x19d25aec5fb1e2e 0x12142364b6386a6) (w 0x440058d0a96eb 0x301456581a0970f 0x2f0e63a8b46973f 0x2da261ec0951879))))) (q (q (q (q (w 0x3d145574c498236 0x2f2c060807c9917 0x12aa03ec4671596 0x3063108b9101da) (w 0x2d02670cb711df5 0x32c42d54d058b06 0x8c42d44d0b844a 0x3cc46d54d198b0e)) (q (w 0xf0c6be4d2d844a 0x161c10d85a89a63 0x264e4c98daa8437 0x34fe30285fb196d) (w 0x3256007807b1929 0x35f62b8882f1345 0x2a0a4fbc9f70935 0x5e43b24dab8a0e))) (q (q (w 0x377e2a88c0f08a6 0x1c342d384af0935 0x7526f6c6b30ab2 0x250c65a4df38132) (w 0x120c06949438bf6 0x15642ce44838bda 0x50c0fb89ba9c77 0x27c6cb81d29377)) (q (w 0x7dc4884e3d83e2 0x2af655e86469223 0x253a722c2b51e4d 0x37ec42c4e51806a) (w 0x39b618486149cd7 0x253273ec17f16bd 0xd1c1d68289010a 0xf7417180db0c2a)))) (q (q (q (w 0x1a8439c818512aa 0x1c443ae86f50d26 0x6144804085840e 0x1ae434d8735010e) (w 0xb1c1ef834704b6 0x1a6e26b8620810f 0xc646308cab07e1 0x391413d46b9856a)) (q (w 0x155a480c3910e6b 0x2b0c0bb4cab88ca 0x10145eb841a9cff 0x3a061ab838a8837) (w 0x4040d8803102dd 0x2c6a745c0470206 0x371609d80311b8a 0x40a48fc91f03a9))) (q (q (w 0x71276fc08d09ba 0x144c09c4efb825a 0x3c9e1db83a09e0b 0x3cbe13282690659) (w 0xbfc4aa80a9179d 0x2a5c19b8e949e67 0x79409d83a7012a 0x26827a2c1e3182a)) (q (w 0x13ec57a4f5b8442 0x167406d82910876 0x3d4c57586d70c2a 0x263434f84c51e9e) (w 0xb8c49687390daa 0x48c19f42918602 0x3d3e262859c95eb 0x268c788c53f1e21)))))))))) (q (q (q (q (q (q (w 0x8d470d4f539b42 0x24845e14f5d91c2 0x3d7e25c859e9243 0x3d86300846113d1) (w 0x3d8e28783511059 0x2c2433942ab8556 0xad453d4f65877a 0x106e116841a9ecf)) (q (w 0x187417985cb124d 0x15dc5b549278c42 0xa84663838e96d7 0x188c66187511786) (w 0x353a663c3b91c1a 0x359453d4f698c72 0x17ec2e94d659b4a 0x3dae6d88c75146e))) (q (q (w 0x7540eb81491a55 0x37827b7c09b1edb 0x174c1ce4f718d32 0x1c8c36c45d3873e) (w 0x1714087833b049a 0x18d413b836306ce 0x248c3468ac70c8e 0xef41e08c5a821f)) (q (w 0x12bc2ce433b996a 0x21a432a885a8c6b 0x1c8e04d89f68db3 0x27de4288a791091) (w 0x12ce25b84b30dfd 0xfbc1f682991c11 0x29e62138a6a896f 0x18527b9c07b14c9)))) (q (q (q (w 0x2b72618c49b1862 0x16aa7bac9931a0a 0x17ec5bd4f77881e 0x3dee26f8ae09ef3) (w 0x12ac21fc43f1249 0x14dc76c49258952 0x154c2d9839e9db3 0x3df62b883b9157e)) (q (w 0x216a7bfc90d03a5 0xddc4aa4f819c6e 0x3e0e427886911f6 0x2e8a70ece1d10b9) (w 0x23125d1c56f0572 0xb7a7c2c8c10ca6 0x14c44744f8785fe 0x243413b87170b36))) (q (q (w 0x3e260a181d31e2a 0x19a42be8af1047d 0xdf43c0423f8cde 0x344467a47818ebe) (w 0x169c5c185e9196e 0x15c433b88250aa2 0x328c70b4af18772 0xa6471249c5938a)) (q (w 0xfb44e28ca11786 0x9a5c1c3b907de 0x1bdc12688e71a12 0x222429489d50e02) (w 0x12e425f843111ae 0x2e9c2f8402791f6 0x373c37582a70eba 0x19dc1d38d69174f))))) (q (q (q (q (w 0x23644458d7c9f17 0x272c5e08a829f1b 0x7527c7c4cf083a 0x3e4604c84c51012) (w 0x3b0c01a8bf3024d 0x3e4e5778cd508ca 0x3fc07e80530481 0x15c42be89cb0122)) (q (w 0x36be2328dae9f2b 0x13ec23f84370dfd 0x167430a86171266 0x1a247a988c50972) (w 0x28405381470efe 0x26340ea81d316a6 0x1bcc3d1890d1426 0xf7448886eb0de2))) (q (q (w 0x236446b8889101e 0x74a050c1411116 0x1c2430a40a78276 0x3e5e74784aa8e13) (w 0x18427ccca6114cd 0x2ac42fa84af1a12 0x3e761348c789f37 0x1cda7cdcf9b11e9)) (q (w 0x284c7cd4f9f833e 0x1f8c0a08b530d66 0x105c781877f0b4e 0x222c2798add1992) (w 0x5e445188d90ae2 0x2cfc5bd4f7d9efa 0x1027cdc5710822 0xdf44bc86b108b2)))) (q (q (q (w 0x1f0c427814316be 0x155447a823302f2 0x34143d188ef1cde 0x6cc76582d511f6) (w 0x1dfc7cd85270a72 0x2224407847315f2 0x228c44588d911ae 0x1062b887e30282)) (q (w 0x1042b88f7d0aa1 0x23ec0e88af085ab 0x5040bc854f109e 0x26c11c87a30466) (w 0x2b742d4823b0efe 0x15c444588d90082 0x74616a87e31146 0x1040e88f7d0aa5))) (q (q (w 0x165c57b40418ae2 0x315a0e8c00f033a 0x315a16ac31f064a 0xfbc1f6829906ae) (w 0x11662be8d2e863f 0xa341d088b100f6 0x5ca146c18d0786 0x8a46604f7d809e)) (q (w 0x296652c84e69983 0x3e6e6d2829d12d9 0x28f27d0c4f30aa1 0x85c72d4fa3845a) (w 0xb8404a809d03ca 0xbfc59e87430d26 0x2fa42f4827b1872 0x61c1e183a1054e)))))) (q (q (q (q (q (w 0x28dc25b42178bea 0xf0c1d08219164e 0x17a422c4e5b830e 0x22ca7d2cd7b0db2) (w 0x17ec10b88f50caa 0x125c5c08c391162 0xe842df8e5b1f4a 0x321210bc1870786)) (q (w 0x3bfc4fe8c15042a 0x17d43b988b310ea 0x396c7d285fb1582 0x22c45f483a10b7e) (w 0x1cda5c0c1870786 0x8543d184631dde 0x2e0432a888b182a 0x2fa413d88951772))) (q (q (w 0xf0c2df8e5b1162 0x1d4a10bc217030e 0x30540df82150a12 0x334455b84870246) (w 0xb3410b857d1a5e 0xf0c0c3839f0742 0x6fc1a8863a837f 0x19cc1e18187073e)) (q (w 0x388a0dfc3c3037e 0x126a10bcc570caa 0x353a231c59d0a86 0xa9c4ca45439826) (w 0x225472084628c77 0x306439044638caa 0x1d4e05482ff1972 0xc8462b83bd1e7d)))) (q (q (q (w 0x178c7cd882f1b4a 0x3064388872108c6 0x235c444880f0a1a 0x225405486551116) (w 0x118e45c88b10bf6 0xa9c1cf817912cd 0x330c7b2835105e6 0x353c1dc8ca11a66)) (q (w 0x22e42fd84630db2 0x118e44a80a91162 0x1d740ea8547189d 0x32e439087170d6e) (w 0x2a432a846311ea 0x8ec3bf4463912a 0xa9c158890b063e 0x178e1dc8d4f0be2))) (q (q (w 0x242c1798f090efd 0x2f0c1f6482f85c2 0x38aa5dcc23b1703 0xa9c5dc877f1a3e) (w 0xee42f185f5105e 0x284c44a80a91162 0x2c7a417c8b90da6 0xb8c1d482bd0512)) (q (w 0x14341ee83df05c2 0x114c22b882f0db2 0x235c40788b10bc2 0x1acc36988950152) (w 0x161c3e1890d0dd6 0xe82417c6551172 0xaa402e8c050342 0xaf414486830d8e))))) (q (q (w 0xf741ef83a70752 0x3024171890d0dd6 0x235c40788b10bc2 0x7c40e7850d054e) (w 0x301258fc6550f86 0x1cdc53085ef0cde 0x32c42558e9b0846 0x264054877f112a)) (w 0x15fc15388b1012a 0x236444588b91346 0x1773 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,120960842965106),(15,1188999232510689289),(17,100957333674368742474727496),(19,108203067222123155433398353),(25,128104917229738),(32,76472860111860045643497586),(33,16443482301),(38,55616823422433217888854151),(42,626468692424697998284239552543),(45,70428083376767420421308561),(49,454634856505781752285016908601761049657410),(53,544755279439118145865691332752),(55,52594139870936434452734017),(62,8080610766818475344011),(63,16616688715103144019930474951534026758),(65,129207784546474),(66,3735528645998027023593271840337698645522653198),(67,1961678858904729135355793793274191221388332295640783626250),(75,1012654900665982928595003252751),(80,42039147841191108332791535121090207770),(81,1002755310541277317199544049670),(83,1288112508703596570),(91,554655172496268449266531500182),(96,72846488431846734121148561),(104,927837191354318991),(105,8707921672962785788108),(111,370271081356612996638333846223948859146246),(117,114910240563337),(122,544756790596415182150296567953),(132,708186330525489717430808944659),(135,69953158878997602074465058027009925167),(136,534854176828936409132123234440),(137,134700644655253),(144,7969939309027394764934),(146,64383048328715367900954771),(147,873791246241448070),(148,869298094256423064),(152,36574286124867380446691360),(155,3184722106666397499097440338698272),(158,9335029899521811816495),(160,933921),(165,716156463526002802),(176,62674243362839),(177,869296444452053106),(178,66528104423481),(181,87971601694859),(192,222849155601896803509655912454),(193,547232367410423296172934414472),(194,96718677764131256539545629),(199,454653798491558947710443768470965909184526),(202,986376289995923603),(217,1139539913442271346),(218,66800567845489255233298568),(221,995393385593544859),(223,1139498127436365921),(224,121508719665298),(229,2515301073221988173244702252400706),(232,1053962723153789075),(239,1080962878159519856),(267,119858848432296),(269,1139534415279677597),(287,626469296887661843296864632976),(293,526949196901974034),(294,194621209395299),(295,873790146729820294),(296,873792345753075846),(297,873796743799586950),(298,124804368777350),(301,14905419600110310195234),(302,8892357587952331268290),(303,873793445264703622),(304,873797843311214726),(305,123705729720470),(311,107214464712872),(313,2089335797133173826439968242941962),(316,76473561110659443088392348),(317,1425454),(318,10847144907794660253702),(319,27586980878749665626076606430770404511516331360285),(321,11678318759),(322,11275657350),(325,932325396946477086),(326,16979828875),(328,153824247165768652291024141555170449432590),(330,101716571013289),(337,15637733510),(340,1342130966025822218),(341,76473413581726354796568747),(342,1139539913509036205),(347,1058470171944280203),(349,1053937981860438154),(353,1855518784363036704),(356,833264898989711474),(357,1053940181017772170),(360,918831641232777354),(362,1085473625149415538),(364,130302598029450),(366,3288653839),(372,788223404620783751),(375,11806461178465904492561),(376,1058442130840756359),(386,11806208971389213605905),(389,564559297937638673671957897362),(399,9039773894211399843954),(408,1080969475564880016),(409,31435871654542306642878486),(413,5132034006338898674631670427410600),(415,12081062034),(418,222109200965650),(420,869282149592932502),(422,1085473625216540847),(428,129204361699470),(440,123617129618052973334986786),(445,113810125070481),(454,12886417560),(456,11806208971939372072977),(469,11806479223652350337056),(472,307039355139001662269479469084),(484,129203958825006),(488,76472675437228434505547921),(489,9298023808193931870364),(492,11806425149670160793647),(496,299615948062281556619916738585),(513,122408351372412926619615298),(514,1085491218744606873),(519,8892326058356624605360),(525,8892357587951122882713),(526,8892357580805304344770),(527,1468229558448218118),(532,113263121064070),(543,1026942225639628999),(547,132506990485680),(556,139102919409821),(557,12175328519691929477130),(561,539804120387218684754820071455),(564,1058460275534192779),(566,981897982156300426),(567,1053955576194228362),(568,128657693171867),(570,122407429003676895716900930),(577,8707921672962785812686),(580,710654055225011279457386168352),(583,15101304989),(585,864778000343957537),(592,8043721780623295242378),(593,68916852324267943271751823),(601,123314603015258981840576578),(603,8412584595705812050080),(612,72846193333483350229901506),(613,8412670175645416308881),(616,120960977551519),(620,136126074233601554334350604022784301588486),(630,1080987069898670224),(631,1008923428546789520),(632,72543814313632103021019278),(636,119860996235410),(639,981899631356141706),(640,16617236399593237087901235419493253126),(646,981847395292028975),(647,9335151511563211866284),(661,123314123386405014953541657),(663,139100905422876),(673,1139540461050290322),(688,123315045737123898500644930),(690,103366240977043),(693,2515266406971510306941989988876316),(695,129204562944139),(699,8412710713539151020189),(701,9298240006267967611082),(706,557138306314228841378277933192),(709,7084234306634415071249),(715,128657021845651),(716,123708011520153),(720,299616551934913576221182001177),(727,130307833077937),(728,16926990841650492131713038),(729,16443400371),(730,297137347494716231541116469282),(731,307042076882487431396084695084),(732,3579064710499651502097),(734,16175112400),(739,129205234147482),(744,2454431560583041301546289728946210),(745,1053945678844510380),(747,139104395690157),(749,16108036296),(750,16108036264),(751,15638003880),(753,411103140863090928118026164642688822272031),(763,111225787599529898527817745),(764,8412728714190879137937),(771,2398328957001978265617),(773,1080994218401956012),(774,1135039063399170220),(787,13208395741161340067878),(794,1585381974309830688),(795,1786029),(797,51684530623402246461054990),(798,16443408564),(799,87421711687819),(801,1020099166546597742856454406176),(812,1751968432419323994),(822,123709555318944),(828,9335115471769533120691),(830,14351864145614343323654),(831,986394431937814670),(832,14499438098204019736582),(833,14315123789751604543522),(834,282280554021248159845097685010),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,3449143),(839,34155991687204313848217632),(840,3514655),(841,3547439),(842,91582698169463164836765710),(844,3350793),(845,1085497266461343889),(846,3481873),(847,3514641),(848,3547409),(849,3350805),(850,3449113),(851,3547417),(852,14206428078128464511811598),(853,3416349),(854,3023135),(858,123158187999289),(859,3547423),(860,72846451628423431887118496),(861,1785981),(862,1819522426829881434),(863,1837536825339363418),(864,96768768688296),(865,788217906391629969),(867,3186987),(870,3350827),(871,10551974489564368805902),(873,3481903),(875,34155991687194967395319822),(876,14631305280),(877,1008893188419747873),(878,2892087),(879,1400655222267117600),(882,3547447),(883,15839617194),(884,80273610948675),(890,3547457),(891,3187043),(892,2028448957264014187361744988487686),(893,1085496717980950733),(894,4103505916690493054526937070523963172245274690),(895,15052993570294320398402),(896,3187015),(898,3187019),(900,34156139261164601313984526),(902,3481935),(903,3514703),(905,1085473625417654417),(906,711649014735487006),(910,34156139369260889183739936),(911,986376289995956366),(913,24181431311140196295327761),(914,80273610948710),(916,3383655),(917,2941263),(918,8412728724089973891266),(921,1085481323139948679),(922,96722736412619043062005792),(923,80273610948722),(926,299615645646426766220542205984),(927,1080944184179867760),(930,13208413754460270772294),(931,702641815480746012),(932,3088737),(933,80273610948728),(935,1053922586415644778),(936,1139516821013364889),(937,153824247165833033334017361607349995044895),(938,1026919683100868776),(939,129205569691802),(940,3416445),(941,34156139261156903793066016),(942,3383631),(944,702640711069343775),(946,24181431311140196295327758),(947,7969714102104837218440),(952,7600923336367873310753),(960,684626312023171088),(964,684627416971264024),(980,711654512695713825),(981,23879015370781403396653070),(982,310374242490502703344517289643383903584392),(996,8412728721890614984864),(997,8043753310218397859986),(1007,8634085138376321482785),(1012,8892357587952868016288),(1013,123709823779017),(1015,80273610948662),(1017,864771402066083904),(1018,9335151511563212128460),(1019,106114483200145),(1021,927821796849270862),(1023,981864992377716826),(1025,1008886590141939808),(1026,9335079445721964552386),(1028,1292595222710714416),(1030,1058466323519627465),(1032,123708816728209),(1034,1053937981860438159),(1036,1135006073687965820),(1041,596757225045801650684908077250),(1042,139101174382762),(1043,76473229087284363116740802),(1044,120960977158219),(1045,9335137992516986142927),(1046,9335133493863080427692),(1047,390681546245571133342876142580300630982687),(1048,93700606240982004757176370),(1050,8412526041762085585035),(1051,1139516820946133137),(1085,299615645461891771489036132384),(1087,596758433233301074223644999712),(1098,14631419982),(1112,1917146),(1116,2064602),(1126,98967590600806),(1134,810742502201499705),(1136,869296444452053116),(1137,1917030),(1145,2064618),(1148,138554572169328),(1151,16912416883),(1152,96722736412619043061891089),(1153,1080969473349263407),(1154,12322934001327489499206),(1155,1026942225639678146),(1156,113813011112078),(1157,11142342353119804121105),(1158,3383583),(1159,2629919),(1160,2398346975798534291481),(1161,299601136580997818180438376462),(1162,123155503693913),(1163,2629935),(1164,1292568831210160160),(1165,6420237140058287759494),(1166,1058459725644046478),(1167,19647110820264355939172366),(1168,1139514072234361005),(1169,3449209),(1170,8412710712440176369806),(1171,596758433233301089616807788576),(1172,36574286196933771584536624),(1173,1026940025743884441),(1174,3383599),(1175,299615645461932312132019552281),(1176,36574286124865180886564896),(1177,12986944725439260139551),(1178,13872496542763753201752),(1179,2892063),(1180,279803768724178316658479456278),(1181,986402128519151755),(1182,9335151511563211866289),(1183,120408470012063),(1184,1058466873409683663),(1185,76473450479740094089068732),(1186,1026940026280878283),(1187,68916778559838786648817806),(1188,76473265962754263198736540),(1189,111526358554691710335696904),(1190,2515288693821595256373964144181282),(1191,129204361674894),(1192,11142297321521979711530),(1193,3023151),(1194,11806425149669892284448),(1195,2482463),(1196,932333094467477639),(1197,12987016787981636935697),(1198,1008911880251637793),(1199,1013406134097330321),(1200,11437526296992653131814),(1201,36574175493949131160223792),(1202,72846193301955953345216706),(1203,14508844018487257410519054),(1204,1013416029701980302),(1205,8154325639884241059904),(1206,1139543212648366288),(1207,76472675527300427052957836),(1208,68917073739262014017216666),(1209,1139543212648317130),(1210,19647258394216945615552526),(1211,864795040625983516),(1212,34155069322960886986653713),(1213,1013424278857834649),(1214,1085491219751624864),(1215,139100167577754),(1216,87971601793177),(1217,123705729687694),(1218,106115490054193),(1219,123705729695897),(1220,7416311780993062305928),(1221,6973580914923319853086),(1222,3514721),(1223,279803768724178326555694850080),(1224,29319845686888028388589597),(1225,76473450448213247899746464),(1226,24181431311148993462222862),(1227,29319845682366284873023505),(1228,9335065917326600863884),(1229,86322065752154),(1230,1134987379708313724),(1231,76472970819351584162988192),(1232,76472970819346635487969433),(1233,9335079445721964413122),(1234,1139531664957218976),(1235,1139531116141191322),(1236,76472860107331154563776590),(1237,8043496567099238236206),(1238,1445681871819423758),(1239,106113543651481),(1240,71635164107590728847581198),(1241,14765744323),(1242,3383607),(1243,36574286084320138514333728),(1244,279794095952431733781381193750),(1245,2398324453952576544793),(1246,1292563332980850710),(1247,195611453197918226425913270294),(1248,16980418780),(1249,1292563883072307222),(1250,9335133471322622132368),(1251,869290946961080477),(1252,1139516820342284448),(1253,9335079443522806939842),(1254,932333094467485835),(1255,113810192195723),(1256,9298217484421070184602),(1257,932341891634380959),(1258,14315123807345938333762),(1259,87971601784979),(1260,16980418748),(1261,106115221569709),(1262,139101174382746),(1263,2892079),(1264,29319845722916825407553568),(1265,120407194779790),(1266,7084265876919165763648),(1267,87421577379930),(1268,129758144315567),(1269,932341340804694166),(1270,1085473625686343855),(1271,19647258394225192422604814),(1272,120407261962387),(1273,29319698112943136232964110),(1274,29319845682389374684241934),(1275,1693415588204314678),(1276,24181431293125797785845777),(1277,62871780463815627174445190),(1278,34156139337730741036646417),(1279,106114818744474),(1280,995414278193504406),(1281,990912328639307915),(1282,13208413754460270542886),(1283,19647110820264355939139598),(1284,9298217483318471245978),(1285,121508115734677),(1286,116560246309013),(1287,14508844000472858901004302),(1288,3579078221848289452046),(1289,3481969),(1290,1103485275215233176),(1291,115462009700441),(1292,114363101986951),(1293,168798831366662514352691419859677067051034),(1294,7084382987553988771984),(1295,12416565415),(1296,7637749276568598986887),(1297,14497112214),(1298,981834200481390631),(1299,119852807610407),(1300,68916520269388009625034902),(1301,8412701701942118252738),(1302,12617859123),(1303,93698687540876768562208806),(1304,113813010628743),(1305,65289669010057027776749704),(1306,29319845686895725909377038),(1307,12416622746),(1308,106113543643278),(1309,87971601694810),(1310,123709823721632),(1311,927828394320977935),(1312,716157562500366352),(1313,13872496542762679066649),(1314,477900471655519808304731799688),(1315,19647258394225192691040270),(1316,76170591763467142023053466),(1317,105563317280823),(1318,1139541012685078682),(1319,15839617226),(1320,120960977617055),(1321,986402131606552718),(1322,118761349890119),(1323,132505044336841),(1324,594276508710496062912792690845),(1325,13872496542762075086873),(1326,9334921783996314689660),(1327,13208332681418425950255),(1328,227),(1329,932333094467453063),(1330,986399379740115086),(1331,129207784136843),(1332,129207783759915),(1333,1058466322848465038),(1334,8264857500385557954656),(1335,129207784038539),(1336,120410080493719),(1337,299601136617913825975664427040),(1338,96718529974000387191210001),(1339,111225640025575111036100625),(1340,1058466322848006279),(1341,1139543212648317098),(1342,129204428857486),(1343,564562320289099202343851966600),(1344,864778549764112448),(1345,1139544862318485724),(1346,7084261359569871495198),(1347,9335110971469111836861),(1348,34155991763780352463994912),(1349,76472970792326687528386754),(1350,120410080493715),(1351,14698496147),(1352,66196326485781251903070351),(1353,76473192193789066321682570),(1354,16443449524),(1355,19647258430258388293386262),(1356,8412661165696778182803),(1357,120960977617043),(1358,9335079442422489530507),(1359,76472970792325038260936846),(1360,139104060407989),(1361,1139531663749259406),(1362,96218878525582),(1363,96218677321870),(1364,16443408563),(1365,139104060145781),(1366,3732409077475763985571115783299186),(1367,1085481323139809415),(1368,139104060408001),(1369,7637740263871517638790),(1370,1080977169931051089),(1371,14698438810),(1372,1013416029702013078),(1373,1085491220020134095),(1374,7627097211314617322301904040624184),(1375,139104597278913),(1376,1080959577744744497),(1377,8855301948225745174700),(1378,10551893420373096783894),(1379,3449191),(1380,1058469622188712090),(1381,114363102093451),(1382,68008718901850589315121288),(1383,8412710712439907877058),(1384,8670996659068286476482),(1385,76473450479740094625972418),(1386,120407194755214),(1387,1085497267870892232),(1388,9039931536143424225474),(1389,1103501219409182857),(1390,1026944424662892738),(1391,8412710712440109154446),(1392,8412728729038447247554),(1393,72846451628440476129558735),(1394,34155991763778153507848224),(1395,95665162477607),(1396,1013397337668722827),(1397,12987016787981636993041),(1398,1139539913039519898),(1399,1058466322915647686),(1400,344403144303753732556274404127462789447832),(1401,1085496717980852429),(1402,14161445043),(1403,8634062630277010899082),(1404,1013430876196315281),(1405,70730278001252019864174786),(1406,87421510336647),(1407,11806479192865420607517),(1408,8892389116998885998797),(1409,120409141166239),(1410,869298094524833945),(1411,8412728726838417309849),(1412,16443154602),(1413,29319698112917294823981078),(1414,34156139369251542462447686),(1415,68916557171886655438127242),(1416,711654513233231905),(1417,1139539913509396685),(1418,1139539913509298381),(1419,936862535235395729),(1420,87421443252366),(1421,29319845686869884500394006),(1422,13577312604388730871887),(1423,6125827489311397458983696046743566),(1424,12987052816778052313120),(1425,869295894494912657),(1426,1139543212648243401),(1427,1139516820946149533),(1428,1058466323519676623),(1429,106115221397657),(1430,76472970819346635488239769),(1431,87421510402081),(1432,139103993299117),(1433,114363102478471),(1434,34156139369260889183813712),(1435,1085481872358973600),(1436,1013416031648391321),(1437,34156139369260888311283782),(1438,111225344855148633803726895),(1439,130307229155533),(1440,139104395952333),(1441,139104597278901),(1442,36574286156395326617550880),(1443,12617941162),(1444,3579082724901046706193),(1445,120410617757835),(1446,111229846392136172734906443),(1447,7084346957107501006992),(1448,106114818760861),(1449,10551893412126692425745),(1450,96718234826095207838384153),(1451,114363102478351),(1452,626470506330048875623198916802),(1453,1139531116543705242),(1454,626470506330030859573341421744),(1455,10551785325185745502233),(1456,9298240006267967471818),(1457,1139544860908789941),(1458,716158662817660982),(1459,7158129430352400441490),(1460,12685041810),(1461,71032804604059206840500381),(1462,87971601719431),(1463,1360181098931675150),(1464,10201079865),(1465,129204563075226),(1466,995415378242396298),(1467,76171182131347190535807180),(1468,1139543212648267957),(1469,139104060408020),(1470,1062978719844114637),(1471,9335079443521531822237),(1472,106115489939616),(1473,9335133490564880924816),(1474,139104060408025),(1475,68915929865478614002499726),(1476,134704403021978),(1477,1085473625686147217),(1478,153824247165813226898073070772647151149090),(1479,34156139369260888915304480),(1480,132506990485703),(1481,74054676273597726984421512),(1482,1441249191900151840),(1483,720663361889706126),(1484,8080624277618901082254),(1485,29319845722916825407619104),(1486,9335115480016877224091),(1487,539804728908844577287895744667),(1488,9335115471219844604059),(1489,1058433333942435979),(1490,129207382007947),(1491,436961776118924993248335153082583321026574),(1492,68916852324294334302339214),(1493,9335106441478050889866),(1494,139101174317210),(1495,120409141166237),(1496,11409768594),(1497,1067482317927432338),(1498,1139544862318100653),(1499,106115221553325),(1500,557139818873248684302802345999),(1501,71335294353922738880110792),(1502,932325396946477102),(1503,139103993077933),(1504,1103511116020621519),(1505,12617982122),(1506,1589832798117167152),(1507,8412701696994047139994),(1508,87421510377614),(1509,114363102224523),(1510,4464548965583463874585),(1511,1445681871819456526),(1512,1008927827197239452),(1513,117269494144196338226946082),(1514,1058459723698135185),(1515,8412728729037172129949),(1516,122105197422654854925770786),(1517,120410617757855),(1518,12148097178),(1519,98967590600758),(1520,139102919147677),(1521,1085473624813813926),(1522,792729753027223687),(1523,1085463728873529489),(1524,129205234163866),(1525,15772237994),(1526,15772237999),(1527,96216798027910),(1528,139102986346675),(1529,120960977551507),(1530,8892357570357997478059),(1531,123705729720462),(1532,8670987648019868237962),(1533,106114214731921),(1534,106115020071065),(1535,9335043381186522153107),(1536,869295895300276381),(1537,869295894964723857),(1538,12617859219),(1539,869296444452053046),(1540,10551947455322220896270),(1541,16443400372),(1542,114363102011527),(1543,76472970792326687394119834),(1544,9335119975916701565082),(1545,16443138194),(1546,873801692541608090),(1547,873796744135131270),(1548,71946493676246668789299004826024402958),(1549,11745312907),(1550,7158124910807975280774),(1551,981872140075745370),(1552,8043645190835213647905),(1553,106114281848978),(1554,1135039063399309484),(1555,594269556464551942327150837904),(1556,10738720915),(1557,87421308977176),(1558,986376289995858059),(1559,1058470171944542378),(1560,7464753749120721654331490009743374),(1561,19647258394225192691089440),(1562,1445686270402904102),(1563,9298240006267967193242),(1565,123151745146919),(1566,1049453076279795727),(1567,564568668145920500156685615261),(1568,8043496572600890507354),(1569,1139531665762648237),(1570,34155733468823776722681870),(1571,13356040359),(1572,12685041815),(1573,12987070831177165439005),(1574,1085496717980573866),(1575,12322934001327489499150),(1576,7600923311624432263215),(1577,7600923336362504347663),(1578,797233348962942992),(1579,98967590600818),(1580,8412584591307564245127),(1581,8412526042313250930856),(1582,788217906391621767),(1583,103365502820491),(1584,873801693615481002),(1585,9335137975472810746009),(1586,14832787611),(1587,810742502202261534),(1588,16980467885),(1589,864790096045736000),(1590,7084337941660231131200),(1591,87421443268750),(1592,864778550032515136),(1593,120410080772243),(1594,12416622762),(1595,87421443252359),(1596,139100301926570),(1597,120408268693663),(1598,139103993348269),(1599,1058465773025312906),(1600,1058465773025353866),(1601,1013397337601654926),(1602,981868288160776281),(1603,72846340947976033335263408),(1604,36574175471427282584936465),(1605,72846340893923491622494343),(1606,1139543212648366256),(1607,87971601817747),(1608,8301958174457740894356),(1609,96217939001479),(1610,111612511076491),(1611,120409141100703),(1612,109412078534791),(1613,103366509412498),(1614,4178656753193337445729113929236614),(1615,103364831731851),(1616,139104060145849),(1617,9335133471322622255264),(1618,139100369076394),(1619,8670987648019868278922),(1620,129207784521903),(1621,1058466323049865370),(1622,129206173687917),(1623,36574175493945280184918033),(1624,8412728724089973784721),(1625,96768768532615),(1626,76473265980763713637466300),(1627,8634067138824709456076),(1628,12987016787981905813536),(1629,1013431425616298014),(1630,13577348635934797389872),(1631,111225640025577860217970735),(1632,65289410557456870878118033),(1633,139101174431920),(1634,14631026718),(1635,76473450475225498271482030),(1636,72846193360509896266252482),(1637,1139544862318485692),(1638,15704768542),(1639,8892357580805304238225),(1640,120960977617053),(1641,139100838273117),(1642,1058466322915647630),(1643,1013428677374386335),(1644,5829855740962542395422),(1645,1080981022584717456),(1646,123709823844433),(1647,941344690761965702),(1648,12886147129),(1649,128104850071694),(1650,1080977166776803382),(1651,918845935957803149),(1652,869293696008462390),(1653,8412728729038447386818),(1654,65288783476248604570755208),(1655,927828388281180175),(1656,76473450407667105881620661),(1657,716156463526002742),(1658,1080994218401956011),(1659,9298167905236373741599),(1660,71032804604059206437519502),(1661,9298086833846011830353),(1662,16175112368),(1663,7084252339176946802713),(1664,58336611359628461123166238),(1665,138546787524713),(1666,139104395993293),(1667,76171182140359338062487722),(1668,7651336297),(1669,68917073743775511530954897),(1670,1049457474527633558),(1671,8043492070650799120522),(1672,72845492303137862524829848),(1673,12617703571),(1674,54408192786748712834834463),(1675,1139543212648267969),(1676,1139534415279661201),(1677,70730278001253669131616450),(1678,124806650757288),(1679,927820695726858321),(1680,8043694750227223527580),(1681,13872496542763753201720),(1682,1058452577677869231),(1683,13023910282176974159889),(1684,138554573152451),(1685,123615100178952994481725446),(1686,76472970819351583290286225),(1687,120960977551517),(1688,1139534413803282589),(1689,139104060145844),(1690,8154375214669480837276),(1691,9298240006267967250602),(1692,8855148803289835233310),(1693,13208413754460270772262),(1694,8080547699381262172315),(1695,76473450488742895968469198),(1696,139100369076378),(1697,19647258430254539801411598),(1698,810742502202212376),(1699,1053941280395296874),(1700,1026919682631098536),(1701,113254932537383),(1702,12987516693038102151200),(1703,139104597409985),(1704,70730241049200031368896650),(1705,927820695726317583),(1706,1008905284121591904),(1707,702645114417979425),(1708,1008893188151312417),(1709,810742502202146832),(1710,8053448743),(1711,11806208974138395328529),(1712,869298093987979409),(1713,931039112868091513011654033446),(1714,747792257178849425033580109862),(1715,720663361889624199),(1716,11806425149670160719904),(1717,29319845682389375690997777),(1718,873792346222944394),(1719,8265069139324829949967),(1720,12322861933837510909966),(1721,869298093920878737),(1722,1139516820207960209),(1723,792729753027199111),(1724,1139539913039274141),(1725,15705047104),(1726,626470506330030859575153508546),(1727,1058466873409659027),(1728,12323339334091253866510),(1729,1058466322915647623),(1730,1950089428668399654),(1731,8744815151213861757070),(1732,1139539912234213546),(1733,1085496716705767594),(1734,1062978719374221482),(1735,1013428677307007121),(1736,68917073725751215135105169),(1737,1053939631262097551),(1738,1085495067035623600),(1739,117570471175457090184601610),(1740,794833976715789493584905240608),(1741,626470506071744914045481230512),(1742,76472970819353232557736089),(1743,13577312604388260708369),(1744,8412728728487013326993),(1745,122406174417886809864421391),(1746,1139543212648169648),(1747,1085491220019667089),(1748,1085495068646301872),(1749,9335137998014611366099),(1750,14508844018487257410486286),(1751,71032804635591001771622539),(1752,139104060121269),(1753,1085495067035435153),(1754,72846377841457033391915177),(1755,66497856833787026402869393),(1756,85766269509660),(1757,1917053),(1758,6493907013966452818001),(1759,5350195369497797992497),(1760,129204361478183),(1761,68916815309192502525018268),(1762,217805806949117113752611850760954694590490),(1763,136126905203972540194504757103782497804303),(1764,8892357563211104788625),(1765,9335137998013738590353),(1766,15705161806),(1767,23878683284360327426474001),(1768,130305953980587),(1769,1917157),(1770,13614206086488030568480),(1771,279807093454708262015361998880),(1772,747778050492341194612722188326),(1773,8043492070650799079567),(1774,10551893412126692392977),(1775,2821354641690967975066603128347013027576668174),(1776,123314123386407213708361757),(1777,129205234204845),(1778,37783396393906147640672288),(1779,9335137998013738647697),(1780,76472675473257231524511897),(1781,981871590655615111),(1782,86748729565011464688320526),(1783,702630268997738589),(1784,1008892638596743264),(1785,10551749296938616569873),(1786,864776900026572833),(1787,8154420235271450837128),(1788,981834201152561207),(1789,113254932684857),(1790,810742502202245148),(1791,626468692683038006252437831874),(1792,1396214294466838550),(1793,76473228997194226210832448),(1794,1008911880251736097),(1795,7084265881866364264481),(1796,1026919682966642856),(1797,1049464069583937707),(1798,139104395731117),(1799,111230030823545363965362224),(1800,8855148809893817745441),(1801,9335151511563211907253),(1802,9298167906338033598497),(1803,1080963428250927248),(1804,8670956114573656211590),(1805,106114483224721),(1806,8265006119717513207839),(1807,711652310518341665),(1808,14630977560),(1809,981883686357368922),(1810,1067478468093370536),(1811,711654513232846881),(1812,927825092632322126),(1814,106114483216529),(1815,9335079428127026675880),(1816,1139516820207952017),(1817,864757656492777536),(1818,1134990677303369817),(1819,8043492070646436339745),(1820,869295894763405457),(1821,1585388571379499040),(1822,529526884168629542562048714466003387629583),(1823,1085482423053860880),(1824,927820695726727249),(1825,279803768576604378913216659487),(1826,96722736412679516805595168),(1827,129207784521867),(1828,65288783476259049662759048),(1829,1053939631262097546),(1830,71032730740514567887077510),(1831,1135006073687965811),(1832,1058455325584441479),(1833,222849155933965218984551964678),(1834,927820696128970767),(1835,120409476710557),(1836,1139534415481471184),(1837,1139536063003615389),(1838,67705712670180088998838368),(1839,869290946692645017),(1840,86446239594516636052111407),(1841,9297870667660967288857),(1842,16913399920),(1843,106115557032050),(1844,68917073689727917956006041),(1845,113262583201849),(1846,13577312604387119996945),(1847,1139534415481405600),(1848,554650034045021749428909891719),(1849,9298240006265417105583),(1850,8117553791810533376114),(1851,2064504),(1852,8264843959342521901081),(1853,1080943082251624495),(1854,10551947467966604615705),(1855,39881221349444341421271402074963345544),(1856,134703060820136),(1857,299615645461891771488432029721),(1858,864778000075071521),(1859,1008911879848984609),(1860,87421443268753),(1861,4381515510643743258064598974210183),(1862,788217356233130129),(1863,626466576730749234180510990490),(1864,873801692541608093),(1865,440758341246273838331061338126),(1866,53802880862786068028850190),(1867,68007981027584590993694753),(1868,7084261378266736893985),(1869,1058460275534078091),(1870,55616380669045303061651592),(1871,1139531116342124698),(1872,864777996719628321),(1873,58034269170230913495998497),(1874,1085496716705276043),(1875,114912791158918),(1876,515036255314420323076102357008),(1877,626468389196970286512340025478),(1878,7416487435122425118868),(1879,15704719384),(1880,40047374898444427758836872034806734993),(1881,15237654669660730417181),(1882,581900130890490747562029564038),(1883,1008889889078911009),(1884,39880044870635198900265773264640671774),(1885,76472970819351584230146242),(1886,13960339651),(1887,72846488553454369890631824),(1888,128106930692230),(1889,990912328505090187),(1890,34154552733070276633559054),(1891,14765744275),(1892,1950084479993561102),(1893,76472970819353783857455298),(1894,71032730812568865336443036),(1895,626469296887657362787786801308),(1896,44131105699797613446176793),(1897,5132056291677862923232846442594336),(1898,986394983639810207),(1899,9298023790048297885727),(1900,9335110970919289036994),(1901,986386186674364570),(1902,255035295351214087569393582094),(1903,72845344589573134576918664),(1904,58639506906351264882311302),(1905,8634062628074497925258),(1906,972892981723054215),(1907,515044717463179285298995609736),(1908,123709823377561),(1909,123705729622155),(1910,932332544376094855),(1911,113810125045895),(1912,9298240006267497734348),(1913,534854175943384603354314457224),(1914,76473450479738995181469900),(1915,1058470171273437386),(1916,120960977158295),(1917,66496823744058005826723980),(1918,8043645194133748531233),(1920,79167991635984),(1921,1013428676904624273),(1922,995394484165582994),(1923,878307482668359705),(1925,113263121064073),(1926,8265123235304366096417),(1927,8892312527214696603738),(1928,123708548259985),(1929,16175112241),(1930,16926990787607296603275286),(1931,1139543212648112304),(1932,44131105699797611298676765),(1933,1441235448004739104),(1934,1085463728806281351),(1935,10671595673),(1936,106665581207709),(1937,45941579492327859956269070),(1938,873794546454118534),(1939,106114281873562),(1940,129207449002159),(1941,91281500151110780208930858),(1942,131948911910951),(1943,1080969475833340078),(1944,1013428676904345745),(1945,279798327561762288056119066655),(1946,594269252609454745176567570470),(1947,8855446047466539458593),(1948,1008893186003181601),(1949,1008893182312103969),(1950,59848285179029953738506375),(1952,10588940040805330313248),(1953,14508844018487257410486289),(1954,32237024477032272720320204814317641760),(1955,539769060025627662843553980430),(1956,2515288693821484652492157908172844),(1957,72846082662024456953004192),(1958,72846193360503297719795872),(1959,12987016787981905428497),(1960,37222278540424197716425408041853223048),(1961,9335079445720152088721),(1962,648581026087968817),(1963,5131915129334377353029298560565280),(1964,1855536378696826912),(1965,76472970819346635487961241),(1966,869296443176919164),(1967,12987016787981637378080),(1968,1139539913039519919),(1969,9335133493863080419500),(1970,139104060088490),(1971,1139543212648317103),(1972,1139540462392582325),(1973,9335137970524203106476),(1974,8296213649545309759541139105619982),(1975,67962582249264943892357097775792627729),(1976,80095025335184220712615965),(1977,8080444107242574299275),(1978,9335137994166656057504),(1979,72846082644010058443522208),(1980,1139543212648267988),(1981,72846193360510446223368386),(1982,65289410679054060817121415),(1983,1860004240370647062),(1984,8043645194137707954209),(1985,11806780960982314639392),(1986,15705309280),(1987,11142342363015744405542),(1988,1967621529448431369233158063210521),(1989,2821365533219031979407115230928592283971493902),(1990,76473450479738445626982514),(1991,626470506330030856275813327042),(1992,2292179709579346624818027962777617),(1993,71032509456154577713250473),(1994,189337904956158272134139502579021241914072770907586698),(1995,5132014196578297730914743707975822),(1996,15771852939),(1997,1139543212648169641),(1998,16979959978),(1999,986373540344283250),(2000,120960977641674),(2001,1013430875927584921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577073,get4 s2577073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee46048957163d 0x22e42c387c303e2 0x298453d49578caa 0x19bc5168362963f) (w 0x298447385ef04ee 0x239a516c8b11172 0x6cc2d34bb992a2 0xa9c45c8a2d1873)) (q (w 0x222c206872d1772 0x143442788b111b2 0x1bac4da892d06ea 0x2d6447a884f16aa) (w 0x22c4445840d11b2 0x65c1684b599172 0x113408081e501f6 0x1f8c798822517ee))) (q (q (w 0x102c04a80a91aa6 0xdd40a18a0685a3 0x22e40d988b09773 0x349433785a68367) (w 0x32f430882f3095e 0x17bc47a85f51a12 0x222c4738a611ece 0x23ec45c88b1056a)) (q (w 0xdd472286f11426 0x22c40a0888b109e 0x8b476785a697ef 0x3d6c39685f30bde) (w 0x5fc4b34e2b9342 0x2644b34ecf8f86 0x115422b80869dff 0x347c4ca80db0c2a)))) (q (q (q (w 0x1dfc6e788d7101e 0x1ce437586d50d3e 0x11566a982e1125a 0x203c6a980850935) (w 0x21668f877f11ae 0x1e40428c1b1065 0x17842f8845308da 0x44203cc8951162)) (q (w 0x99402b87e30442 0x34940bc833516a6 0x2c1c20688b117d2 0x1dfc445840b11b2) (w 0xfc0a58174810b 0x398406e8221193e 0xdac042827b1aa6 0x1bd435b86a107be))) (q (q (w 0x180c33786150e86 0x22c436c80790bea 0x102c46c8b070282 0x161c3e1877f1116) (w 0x3c4447a8d1f112a 0x2ce45a3403f9172 0x3bfa042c8b90772 0x2984715445792ae)) (q (w 0x5fc22b8833056a 0x33142d383090f86 0x3d6c39686d9045a 0x22d44588b2d1342) (w 0x2364583840d0282 0x3c443bf888b0816 0x32b2350c8f51172 0x25e4596c61508a6))))) (q (q (q (q (w 0x5fc45883091a3e 0x22d460486b31426 0x327e3bf88950136 0x16aa656ca611ecd) (w 0x3aea6e7c587045a 0x327c6c486a1160e 0x21436c8dcf0f86 0x50444588d91ea6)) (q (w 0x22c465688f5056a 0x30e445846a19172 0x20bc3b24c399172 0x89c6628e6102fe) (w 0x6cc78185ad1a3e 0xb443e18141116a 0x236444589a3112a 0x22c445c8f8d11ea))) (q (q (w 0x5fc4ab8966905f 0x24b41c082c292af 0x213a161c2e108aa 0x1d0c37a838196aa) (w 0xa9c03c85f50c2a 0x89468f80798586 0x14342d689570fc6 0x23d441786d90366)) (q (w 0x178444a8f8d05a2 0x1f0c0a088b51162 0x222c45c89a30b06 0x5041c042d191b2) (w 0xdd45b78a2c8703 0x1bac49689b5109e 0x3692417c50d0702 0x28b658f8f9b169e)))) (q (q (q (w 0x23d44178c3d16b1 0xb6c0a08225145a 0x169c4d185ad1162 0x222c45c86d90366) (w 0x11045ac482f91b2 0x22547a984ab1c42 0x115c04a80a90efe 0x50445a817f12ae)) (q (w 0x236444589a30a1a 0x6cc2d385870f86 0x20bc16844579172 0x115c3f1897b1c42) (w 0x6cc2d385871346 0x1b6445c888b11b2 0x22c42f0807888af 0x22542868141116a))) (q (q (w 0x1bac18240799aa6 0xb8422a884f125a 0x1e43d1803f054e 0x1cb43bf88951aa6) (w 0x15fc4d187c31962 0x22c42f085870b06 0x22e445a888b11b2 0x23d436c850d0282)) (q (w 0x398222ac457095e 0x16a47d186b70442 0x185458384170e86 0x354c7c585f50c02) (w 0x22c47a9877f19b6 0x50445c888b11b2 0x225425788f50a1a 0xf0c09b83a0905f)))))) (q (q (q (q (q (w 0xb0c03c82a70f86 0x1aec20584e11aa6 0x22e445a88b10bc2 0x2254257850d0282) (w 0x13ac3008f8a80f3 0x22c445c877f1aa6 0x4de44a84af11ea 0x2a460c8711031d)) (q (w 0x50446b8889101e 0x4f469687e2831f 0x1e409b8cb1031e 0x1aec44a882f1c42) (w 0x50445c888b11b2 0x1e625788f50a1a 0x213c1ba8d090d1d 0x14340a082211c42))) (q (q (w 0x1cb409e899f095e 0x4de45c88d91116 0x30643a18d090c2d 0x1dfc09b8cc50132) (w 0x12bc22a807909aa 0x222440788f508ae 0x1b64286814111ae 0xe9c5d383dc80f3)) (q (w 0x250c44a877f1aa6 0x12bc26f84d309ca 0x22c42fd850d11b2 0x30451641379172) (w 0x169c2d689a31f1a 0x1e42fd81370366 0x222c46c88b10db2 0x1e616d81411172)))) (q (q (q (w 0xe7c66b8deb13f5 0xca4569825d1722 0x268c7c68d4f1552 0x2d742c385830afe) (w 0x222c46c8d170bf6 0x34842f140c18772 0x1acc4b386d3054e 0x3314730809902fe)) (q (w 0x1f0c1dc88b51162 0xc0445c8ab10b0e 0x2efc18f41378efe 0x35d418f425d844e) (w 0x353c12e81370476 0x4de45c83b91162 0x149c47d8d0912c5 0xfb42d682f306d6))) (q (q (w 0x23d41dc823b07de 0x22c416d80790182 0x2e0a12ec5f51172 0x2e7c5d642c391b2) (w 0x1f0c0bf8967054e 0x22e41dc8141116a 0x2641198455998a 0xc041618227198a)) (q (w 0x30447a825d0efe 0x22e445882db00f2 0x38841688c388587 0xa9c3f180851e42) (w 0x1a4c35b82e103aa 0x185438487430a8e 0xb0c44a8d1f1aa6 0x17d412e877f0602))))) (q (q (q (q (w 0x23d40a088b51116 0x22c416d80790182 0x23d40a081371172 0x22c416d80790182) (w 0x32841f640859172 0x1e41dc8ab10b4a 0xfba09bc0851172 0x15fc2d28cb1184e)) (q (w 0x8cc3568e6084bb 0x89c3bf83010c2a 0x97455f831f0476 0x12bc09b85f50c06) (w 0xee406088f5010a 0x236445882db00f2 0x3b3203cc8b91116 0x8cc113808594c2))) (q (q (w 0xc6418b830b138a 0xee44128d25180a 0x30615a888b11b2 0xcd209bc0851161) (w 0x76c5538a61055a 0x2fdc71042c3856a 0x4dc2c3822d003a 0x22e406086d90586)) (q (w 0x22c44458d2517d2 0x21209bc0791066 0x2c7c09b82250462 0x22c403c8833056a) (w 0x244442741379172 0x8947108cc502fe 0x22d444588d91ea6 0x1e441980c10db2)))) (q (q (q (w 0xf0c3e183a71162 0x1282161c8b9026e 0x298404185f314de 0x1baa168c2b514fa) (w 0xa4c1ee894f1d66 0x8f435082d105e6 0x1b640a088b5198a 0x22c403c88330182)) (q (w 0x315c1e187c3074e 0x22e409b83bd0782 0x32463f42c38586 0x315c1618aa7017a) (w 0xad409b83bd0782 0x22e445880791066 0x64c7708b72826f 0xb0e05e80c3024e))) (q (q (w 0x75a168c375109d 0x2541618cc502c2 0xb0e0a0888b1162 0xb44161890f1c89) (w 0x22c41ac81411116 0x236429e88268587 0x2fc41ce44579116 0xb0c10b84a1877a)) (q (w 0x28f42d484571c42 0x30436c82b51662 0x22e445880791066 0x3d5401f42c3826e) (w 0x16b44cf87a309c2 0x2c7c47a81b317ee 0x1b6409b82c31346 0x1e441982b50182))))))) (q (q (q (q (q (q (w 0x22e444588d91162 0x1e6013859a807f 0x3234563871711ea 0x302414b86b1121a) (w 0x1f0c6e1855f1422 0x349417583c30782 0x222c46c85e11172 0xad401f88c5116a)) (q (w 0x2d1a060c1cf1162 0x131450887c30786 0xc5418988f50efe 0x231445a88b918ae) (w 0x31e445882b5007e 0x22c415a88b90182 0x30601f88c503fe 0x5e41798377123d))) (q (q (w 0xe8469288fb109e 0x222c45c80c1077a 0x23140ff88b1056a 0xddc53940c1807e) (w 0x23ec4278337026f 0x7fc45c83bd073a 0xbb4179803f118a 0x2544a78271056a)) (q (w 0x2e1a0d9c8b10182 0x2541ac81b318f2 0x222c46c88b90182 0x31e2060c8b1056a) (w 0x32464041b3856a 0xb0e4588359017a 0x22c445c81b3042d 0x3043f182c30942)))) (q (q (q (w 0x30645888b9056a 0x9fa0d9c4a11171 0xf7453a82ef14ee 0x1c8438d86f51426) (w 0x6fc3e1855f1e9e 0x84c2628643125a 0x1f8c46b880f0efe 0xa9c15c806f037f)) (q (w 0x2de447a88fb0366 0x22d445888b90682 0x9ec286803f118a 0x23120d9c7e30182) (w 0x9fe060803f00de 0x263430a8f490b39 0x1bc437985d51426 0x9641bf89550d1e))) (q (q (w 0x1dfc0df8213098a 0x22e435d88fb04fe 0x231445a88890bc2 0x30413d850d007e) (w 0x22c415c82a70fc6 0x9662af8990837f 0x12bc1d383c30f86 0x23d42fd8f9b0cee)) (q (w 0x22e41588d49037e 0x231445a88d91162 0x30413d850d007e 0x12bc12c41bf8366) (w 0xe9c1e18f9b0f86 0x17ec598867718ae 0x231445a88b11172 0x30413d850d007e))))) (q (q (q (q (w 0xb0e1d38b4684b3 0x143439086f507ba 0x6cc0df80c104f6 0x131413f877e85df) (w 0x23d43f1803f118a 0xe820d9c1b304b2 0x167213fc3c3030e 0x157c10582ef0366)) (q (w 0x1f8c0df827f0f86 0xfc46288b51172 0x6fe30a88f48367 0x6842f88ea50bea) (w 0x22c41d08c051a42 0x17d42fd81be85df 0xf741d382ee837f 0x1c6c3bf86f51426))) (q (q (w 0x28442ce80990e42 0x118c0d181cf0a1a 0x22d4060827b0abe 0xfc46281b303fe) (w 0x13f408386f885df 0x6ac04f80a508fa 0x1aac60481d3035a 0x1bac3768431121a)) (q (w 0x157c0ff83dd13c2 0x2b2c39b410782fe 0xe9c1d08c051bd6 0x118c17784af020e) (w 0x222440781a30abe 0x9ec28688b511ae 0x6cc0ff81cf0182 0x2862083c03f118a)))) (q (q (q (w 0x24340ea81ab812a 0x1b4c14482e2835b 0x75415e86b30762 0xf7c1a381ab12ce) (w 0x203c35d81ad0dd6 0x7fc231850d11ae 0x1cdc01f88c5116a 0xf0c1d08c0502f2)) (q (w 0x12bc45c87c3051a 0x41c0d980c104f6 0x22c40df88b88357 0x1c6c5098677035b) (w 0x9ec28681ab0b3a 0x23140d981ff0182 0x41c3e183c3007e 0x4cc10b41ab9172))) (q (q (w 0x8a40ba817100a2 0x167c09d815b0f46 0x741b5877f03a6 0x3d5c7c886b7131a) (w 0x6b447a87430e82 0x2cc433b85f50bf6 0x30413d850d1162 0xfc46281b303fe)) (q (w 0x22e408387c30786 0x4d4099863c82b7 0x3a2c0788e7e837f 0x2ffc0e381cd0e6e) (w 0x3c61e18229037e 0x42404f80a50cf9 0x1bbc48686a503aa 0x388416883810dd6)))))) (q (q (q (q (q (w 0x743bf89d501e2 0x23d426284c3051a 0x2cc433b86750bf6 0x235c444880f1162) (w 0x7fc060827b07aa 0xf0c01f88c50366 0x165400ec4af1172 0x15142ae855b02b6)) (q (w 0x1f0c01f88c5116a 0x9c47a40a5820e 0x167433b85fb01e3 0x1bac3798729131a) (w 0x2940d583dd13c2 0x22e408387c30786 0x9ec28688b10bc2 0x23140d981ff0182))) (q (q (w 0x1bd47c140a5807e 0x17840138731020f 0x23d4458827b07aa 0x23140d981ff0182) (w 0x2546c34027807e 0x1c841d38c190cee 0x56e0ff859b13c2 0x156c2af801d0f85)) (q (w 0x2254013815b0a8a 0x22e447a84bf0972 0x235c444880f1162 0x30413d850d116a) (w 0x29401f88c50366 0x2de412c401d895e 0x74013c8b11172 0x157c2978676803b)))) (q (q (q (w 0x1c843a1859d035a 0x9ec28688b51172 0x23140d981ff0182 0x23d4083801d007e) (w 0x9ec0d981ff004e 0xfc46283d50182 0x74c04b852a803b 0x3314710877f03aa)) (q (w 0x1f0c72d822b045e 0x167c2a2855d0abe 0x6b43a0898d0b3a 0x236446b8889101e) (w 0x2ac401f88c5116a 0xee455f831f03d6 0x22c400e86d91662 0x39f442740279172))) (q (q (w 0x1f0c6628e21012f 0x1dfc1178223046a 0x231445a8027098a 0xc7c68b88f5007e) (w 0x1b6459883b9157e 0x9e45c88b1003a 0x8bc3e1855f00f1 0x1c5c30a84c50efe)) (q (w 0x1acc4868ac71426 0x22d42f080270d62 0x2ac42fa803f118a 0xc7c0f58d1711ea) (w 0x1b6459883b9157e 0x9e45c88b1003a 0x13143e1822f0efd 0x14c409889310abe))))) (q (q (q (q (w 0xdac0b18e2111f6 0x7ac01382f307d6 0x2cc447a862d063e 0x1b641dc8d17157e) (w 0x22d445888b9003a 0x213a00ec03f118a 0x38843e1817f1f12 0x58c1178cc504f6)) (q (w 0xfbc6b08d2506d6 0x22d444583b907d6 0x1dfc31b801d0ab2 0x12bc6d288f5098a) (w 0x22c401f88c51172 0x14345ea8832804f 0x1dfc44a80270db2 0x369447a84c50972))) (q (q (w 0x231445888b9095e 0x1b9a052c2f3007e 0x222c15a8d250cde 0x23d46848b348183) (w 0x34cc64685310bea 0x156413282a111f6 0xac40b18e21014a 0xfac01f88c51786)) (q (w 0x9ec28686d90772 0x22e4458801d0182 0x35843f1410785e6 0xc043e1877f1cfa) (w 0x3dac51b88f5035e 0xbcc1dc83ef07d6 0x56c0838c5682b7 0x2f0c15881631c42)))) (q (q (q (w 0x1b641dc83eb109e 0x1adc060827b0a1a 0xbcc052859d0e42 0x231445a88b11172) (w 0x29600e8559007e 0x41e38d8a130359 0x22e4013859d1a66 0x742ac803f118a)) (q (w 0x16720adc265014a 0x156401f88c5020e 0x3b3a083c0a5003a 0x25405c8cc500aa) (w 0x12bc262877f0952 0x23d46eb8895020e 0x22e42fa85fb0bd2 0xfc46288b51162))) (q (q (w 0x9ec052801d0ab2 0x2d5c4b341ab854e 0x16340bf8cb5090a 0x118c02a87c317a2) (w 0x22d444588d91162 0x2942ac803f118a 0x19cc28882a704f6 0x34ca0bfc01d1172)) (q (w 0x6b645c81ab04ca 0x74060815b0db2 0x3e0a0adc8b11172 0xfc46288b91b32) (w 0x1f8a0d9c3d5014a 0x13143bf817f00de 0x9ec01f88c50366 0x3c5c65a41b38356)))))))) (q (q (q (q (q (q (q (w 0x6ac0d988f51b4a 0x22e400e80c11116 0x36c20d5c8d91162 0x1b641f58027020e) (w 0x22e40ad8d490356 0x9e45882b111b2 0x16742578da501e1 0x1bac3798729131a)) (q (w 0x1b64078c3dd13c2 0x178401383a70772 0x2942ac803f118a 0x9e45c88b1003a) (w 0x178445c83a701e1 0x156401f88c51162 0x1e2078c0a5003a 0x1bac3798729131a))) (q (q (w 0x6e405a80fc80f3 0xe8402887370342 0x1e41c087a3180a 0x1dfc44a8e9b00de) (w 0x23d462b84c50972 0x17842578da50c6e 0x9ec2ac803f118a 0x22e4458801d0182)) (q (w 0xec2037c0f1004e 0x185430b82c5051e 0xd1c0d18f1711ea 0xf741ef858d082e) (w 0x1bd450984850a22 0x1c8438d85f10ce6 0x3c4037859d020e 0x203c45888b90d76)))) (q (q (q (w 0x231444588d911ae 0x29400e8559007e 0x41c7b2406f804e 0x9ea078c8b9004e) (w 0xf5400e80c11f06 0x3c403c88b11172 0xfc46288b10bc2 0x306037801d0ab2)) (q (w 0x3c66d28f171285 0x1bc1de80c111ea 0x1be46c88b11172 0x1b641dc8bc307d5) (w 0x9e45c802700de 0x88c0768d350951 0x131425c877f112a 0x41c0d788f5095e))) (q (q (w 0x2f0c7b283ed0bf6 0xfc46288b1168e 0x2eb41dc8027003a 0x34ca037c6d91172) (w 0xc8c3bf84c5020e 0x236416a8d4911ea 0xac445c83b9004e 0xfc46288b100de)) (q (w 0x14c409840c18db2 0x8d40adce2106fa 0x353c316831f11f6 0x22e41dc801d0ab2) (w 0x22c4037884f0562 0x6ae36c803f118a 0x2e422a80551989 0x12e444a84a9012a))))) (q (q (q (q (w 0x6ac2f48107095e 0x231445c860f065e 0x9c052801d007e 0xad413d82b10db2) (w 0x30413288b100de 0x18b410f815a80ab 0x353c47d83ed0fc6 0x23d42fd8f6b02fe)) (q (w 0xac442780c100aa 0x1b641dc806f056a 0xfc46288b11172 0x249a02ac01d0ab2) (w 0x144466788fb02ca 0x6b4339832b0c5a 0x9c00e888b11b2 0x22e42fd805507aa))) (q (q (w 0x263431a406f9162 0xf746a486f31f36 0x236403783a7077a 0x742ac803f118a) (w 0x22e44588055014a 0x1be45c88b1163e 0x22e403783c10bad 0x3064c6859c80df)) (q (w 0x3e0c03cc6f300f2 0x178413d806f11ea 0x156401f88c51162 0x1be02a83d5003a) (w 0x178403c816507bd 0x742ac803f118a 0x22c447d8055014a 0x17ec7b28d32820f)))) (q (q (q (w 0xad445c810711ea 0x23d2083c8b100de 0xf7462b8079062a 0x31a408383a7077a) (w 0x231445885e11172 0x29400e8559007e 0x760378055004e 0xc541878f65042d)) (q (w 0x22c415a88b90bf6 0x760a0801c804f 0x81c3eb827f0f6d 0x279c361403f83f6) (w 0x3d4c454405598ee 0x1dcc02a8efd00df 0x22b445c83d5007e 0xad400e865510ea))) (q (q (w 0x2e0201fc1eb1162 0x7ac01f86d90772 0xfe45882b51172 0x17d44548d271e9d) (w 0x2fc47b28b390ab2 0xbcc18b830b0ee6 0x318c6928c051166 0x21d445683b9104a)) (q (w 0x304c33a4055856a 0x3014609839c80f3 0x9945a340a5856a 0x2943398603066a) (w 0x22e401f805501ae 0x22c46928027056a 0x29600e865510ea 0x268c583805302ed)))))) (q (q (q (q (q (w 0x37146624107846e 0x8a44cd81b902da 0x22e45e8805304fe 0x1954454855902f2) (w 0x874042415b803a 0x105c2858b7f02ee 0x31d41a7810702b6 0x3ca4456803f17d2)) (q (w 0xc4c186821717e2 0x21d469280a50ee6 0xe7445c801d0caa 0x253a083c8b1056a) (w 0x41c0748047050a 0x349405287730626 0x22c400e865510ea 0x2ec0568c80814b))) (q (q (w 0x284c70740bb86b2 0x17d418483dd0de2 0x22bc64685ef1166 0xad4175829714c2) (w 0xe9c01f80550db2 0xf0410b80bb0ee6 0x22c445c80a5077a 0x383a074c01d0caa)) (q (w 0x56e2f781078bea 0x284c15a8a61115e 0x1b641d383dd0de2 0xbcc013803f00aa) (w 0x7432a80a501d2 0x126a013c8b91162 0x85a01fc4bd165a 0x15645c83bd0782)))) (q (q (q (w 0x32343b983091165 0x15414b86d90176 0xbcc69282eb0772 0x7432a88751172) (w 0x11b2052c8b1056a 0x17cc53787d70192 0x210453089bb0106 0x7432a82eb04e2)) (q (w 0x2940138e21056a 0xfa074c8b106b2 0x1bc450986eb0eba 0x33145dc8840807f) (w 0x25405282db1356 0x2ec3b9820d06b2 0x388400e86551162 0x254052803f004e))) (q (q (w 0x22c405d877306b2 0x195407483151166 0xe1445b403f803a 0x83401f80e987be) (w 0x7432a80bb0ee6 0x2940138e211162 0x1ffc0638c80807f 0x2fa400e865500e2)) (q (w 0xad401f8055180a 0x80c1ef40bb9162 0x26d413f86eb0f6e 0xdd44dd83630fae) (w 0x2ec4a782711082 0xfc02a839d066e 0xad400e86551172 0x2940138e211162))))) (q (q (q (q (w 0x22a464289fc807f 0x2140f588b3044e 0x2fc40d783170ee6 0x17d418c8ca3175a) (w 0x22b4602830b1eca 0x21d41dc8d25104a 0x29401f86d9056a 0x195445888b9004e)) (q (w 0x47c6ed4027803a 0x36b40a18840807f 0xcfa052c1ed010b 0x2ee2a185fb1c2e) (w 0x238466183ed046a 0x195435d80a51c42 0x254013827b003a 0x22c415388b90772))) (q (q (w 0x12dc11a8e2082cb 0x2419e891b014a 0x1d5c5d682a702ca 0x22b445887b7007e) (w 0x9c13d801d0caa 0x331445c83b9012a 0x5964708b04814b 0x12da042c1eb0109)) (q (w 0x2140bbc3ed0696 0x1d5c15381651c42 0x22b445886bb1e4e 0x9c13d801d0caa) (w 0x2f0a042c8b90772 0x1e20bfc8b90772 0xe640bf83ed035e 0x33140528085023e)))) (q (q (q (w 0x1e645c83b9012a 0x13147a78cd30c29 0x2ec19e8bf51166 0x1b54496898d0e72) (w 0x2eb445482a705c2 0x88c0ed82270ee6 0x22c466183ed03d6 0x9ec00e8655115a)) (q (w 0x22e41dc8095004e 0x17d465788b2810b 0xa8445b8d33191a 0x38843ab88a9042e) (w 0x76c1f382270ee6 0x19544588223043e 0x29645c83b9003a 0xd2c05284b702fd))) (q (q (w 0x19544568079010a 0x1e645c83b9003a 0x85c45982a11919 0x76c3b987570602) (w 0x7432a88b11ac2 0xfac1f7802704f6 0x21645c83b905e6 0x22e43a88f471c41)) (q (w 0x2961b5801d0caa 0x1d5c59881af007d 0xd2c0428cc5014a 0xbcc1f783eb03d6) (w 0x254458833700f2 0x289a03cc8b90772 0x9c13d801d0caa 0x75435986d305ca))))))) (q (q (q (q (q (q (w 0xa9c013827b03d6 0x20941dc839f02f2 0x26643db40859172 0x7e40f680e31152) (w 0x3dac1aa8967065e 0xfbc25b82f30532 0x7432a88ad010a 0xa9c04a802704f6)) (q (w 0x38841dc839f02f2 0x22e441282b10ea2 0x3dac19740e39162 0xfbc25b80d70532) (w 0x38c3eb81db1482 0x9c00e8655115a 0x209415883b9073e 0x3312071c8b11172))) (q (q (w 0xbcc0f581db12ce 0x5e40718cc307da 0x9ec412839f054e 0x22e41dc8095004e) (w 0x171c10b407980f2 0x16c2071c8b100aa 0x2894762417f83ee 0x22a20d6c8410357)) (q (w 0x6b40f58efd1352 0x3540bf84971c42 0x9c13d88b9198a 0x210403c86d9012a) (w 0x6aa0d9c01d0caa 0x1b644208095165e 0x22cc0d9827b00f2 0x38c14c82a1191a)))) (q (q (q (w 0x22c445c8027023e 0x3c08d801d0caa 0xdac1a5833f0012 0x173434740e3866e) (w 0x6ce64688b28357 0x1c44f380c518fd 0x19544588b690742 0x28944f741b9803a)) (q (w 0x31fc05c877305fa 0x46c6028b2f074e 0x22c40dc800f023e 0x1b6404a802704f6) (w 0x7432a884100f2 0x25d41af89ee8373 0x6b642082ff035a 0x38dc0d68dcb1165))) (q (q (w 0x3541d383c300aa 0x240078c050196 0x7432a88b11172 0x1b6404a802704f6) (w 0x32e0dc8cc500f2 0xbfc0b68bb91c41 0x22cc01880291dfa 0x161c2fd87ff1152)) (q (w 0x3d94038803f035e 0xcfc1d0834f17e2 0x6e466280cb16d2 0x9c13d88b11172) (w 0x38c03c86d9012a 0xfe00e86551082 0x7ac0fb816d1c41 0x5fe1ba817e8197))))) (q (q (q (q (w 0x5b40b8844d159d 0x5cc07381708373 0x120402f808681cf 0x1ce406d83050c2a) (w 0x1b54496869f0dd6 0x291c17084bd132a 0x1dcc4818895165e 0x2c406280311166)) (q (w 0x22e460982511996 0x1ff445588750bc2 0x1b6404a802704f6 0x7432a884100f2) (w 0xe4c45882b9054e 0x255202fc03f0732 0xb8449686eb1bf2 0x25413d808785fe))) (q (q (w 0x2cbc15388410db2 0xfc1cc805f0236 0x7432a802700f2 0x9662fd8d32837f) (w 0x17c19e81bf1166 0x22c400e86551172 0x166a02fc03f0726 0x30644b38721034e)) (q (w 0x22a445982ff035a 0x1edc07782371f36 0x149c0658e9d02da 0x5448d80e700a2) (w 0x2419e811b022a 0x21cc45588ad1172 0x38c013827b0ffa 0x22c401f82b1054e)))) (q (q (q (w 0x17c662817f1c42 0xcdc00e86551082 0x39e04a80790db2 0xa445980cb010d) (w 0x9441a78ccb0062 0x3314073833f1826 0xa9c15c839300be 0x22e40718841007e)) (q (w 0x7432a88751162 0x1b6404a802704f6 0x1bc3b9403f80f2 0x7ec77e8e2100bf) (w 0x21d445688b903ee 0x1e436c801d0caa 0xa9c4b3406f998a 0x21e74a839d02f2))) (q (q (w 0xbfc662803f012a 0x9c13d80790db2 0x5e474a40e380de 0x35a4375890d03aa) (w 0xbfc03780e3074e 0x1b6404a802704f6 0x38e662803f00f2 0x3e6c527807509fd)) (q (w 0x22e445885fb00aa 0x333c20e80d081cf 0x36941798086835b 0x19dc6658511035a) (w 0x9ec43a88ad01ce 0x1e436c8095004e 0x22cc2fd8cc5007e 0x22c400e865501c6)))))) (q (q (q (q (q (w 0x70a037c06f1172 0x3d040ea40e38316 0x3a540438179074e 0xbf474a41ad85fe) (w 0x64c7448b2f0ee6 0x37e436c41bf84f6 0xa2600e865500f2 0x167c2178f71003d)) (q (w 0xb8c24e80dd0b3a 0x24b43ae869d131a 0x12ec37586f10de6 0xf7c1448840803f) (w 0x21cc45588a9003e 0x1edc062889502b2 0x1dcc17e8e95030e 0x31040df87ff0162))) (q (q (w 0x9c13d88b10ade 0x1e436c803f012a 0xa2600e865500de 0x44c58385830ce9) (w 0x1340b6817500aa 0x7432a8875115a 0x209a146c8b9030e 0x31d42c2853d0a7e)) (q (w 0x1bac49682e1054e 0xa24146836b0722 0x22b445c8e9503b6 0x1dcc17e802910ea) (w 0x31040df87ff0162 0x22c401f856f012a 0x9ec00e865500de 0xa2603c86d9004e)))) (q (q (q (w 0x2cbc10381870f6d 0x1ffc05887730512 0x7432a8c41037e 0x1e436c8095004e) (w 0x22c4037803f0ade 0x22a469887b6837f 0xa2643a8c210406 0xb8449686eb01d1)) (q (w 0xe7452082a705fa 0x30c2074c095073e 0x284c0628895097a 0x279c52083970eba) (w 0x35a474a86eb0de2 0xe9c07388b305fe 0x6fc710828901d2 0x1e436c803f00de))) (q (q (w 0x195445888b9012a 0xfe013827b003a 0x22ca037cf9b1165 0x22e203cc2ff163e) (w 0x22c2073c8b1163e 0x298445781070bde 0xf743788a1301ce 0x1e41d38e210512)) (q (w 0x9ec1dc86d9072e 0x22c400e8655004e 0x131403740e79172 0x1a6406f406f895e) (w 0x10dc2db8de1058e 0x2c7c45986150c2e 0x1bc2cf859d09f6 0x1bcc509869d131a))))) (q (q (q (q (w 0x7ac3b983dd0de2 0x320c0f388a918ee 0x1e407381591882 0x1aec4f383970036) (w 0x21cc45588b10bc2 0xe9c01f802704f6 0x7432a83c30f6e 0xa1c45c83b90db2)) (q (w 0x307c0f4405580aa 0x22c42b780550caa 0x7a202ac03f003a 0x1541ca803f1892) (w 0x1e615c8c5e80ab 0x167206fca75116d 0x3d942ac85f5178a 0x332c45984c517e2))) (q (q (w 0x22e41ce833f1826 0xbf464188a903d6 0x31040f3821f0db2 0x1ffc63b877304f6) (w 0x31bc458805500f2 0x7432a8027007e 0x24b44a888ae81cf 0x1dcc17e80df0dd6)) (q (w 0x79c10f86d903d6 0x1ffc63b827b1882 0x1e407382a718de 0x9c01f88b100aa) (w 0x1954420801d0caa 0x30d45aa40df803a 0x39e1ea828906ea 0x330c1f68223065d)))) (q (q (q (w 0x1b6451280e681d3 0x9a466588b301d2 0x2d1c19b8c1304ca 0x22c445c839d180a) (w 0x388402a802704f6 0x7432a884101be 0x1564316813081cf 0x3e1a083cd171996)) (q (w 0x2eea0dfcb55122e 0x17b42888b750e66 0x1e42fd86771996 0x1b644b489488513) (w 0x7a40f58187037e 0x22c445c8a6308be 0x388401f802704f6 0x7432a884101be))) (q (q (w 0x24ba146c0e7054e 0x2dd433b42978972 0x15403c88b9051a 0x9c13d82771162) (w 0x17b400e86551082 0x22b402a82891166 0x7432a88b91162 0xaf60f581e6851b)) (q (w 0x1dcc49687391b3d 0x22a4179832305be 0x1b644b48cc301d2 0xa342fa82bd037e) (w 0x22bc13b82891166 0x9ec45688b914c2 0x37c710803f004e 0x39c15882a71082))))))))) (q (q (q (q (q (q (q (w 0x1e400e86550ffe 0x1e460f88b100aa 0x7432a88b100aa 0x64c68981e881cf) (w 0x39e02a803f01ce 0x3a607380df0719 0x28544cf8adf0ce9 0x17a425641bf844e)) (q (w 0x79c50a85230ce6 0x19d42f484f08513 0x24c2146cccb0ce6 0xe3c45b8c8500de) (w 0x1dcc146862d06ae 0x8145e182890446 0x22c444a81bf1152 0x388402a803f10ea))) (q (q (w 0x1edc073836b01be 0x22e445680e91cb6 0x24c2037c01d0caa 0x37c31688b7190a) (w 0x12ec0f580e706d6 0x89c45482230ee6 0x1bc00e865501d2 0xc046ea861481bf)) (q (w 0x19d445985f50ab2 0x12ec06f8ccb0ce6 0x89c11188a90ee6 0x7432a88b103d6) (w 0x3a402a802704f6 0x139a06fc06f1172 0x19d407d825d17a2 0x385c015860105b2)))) (q (q (q (w 0x279c7b58db106ae 0x79c0f283ef096e 0x9c43a82b101be 0x22c402a8079007e) (w 0x22b40748e5b01ce 0x125c45c801d0caa 0x1545e1406f80de 0x74a02ac06f01ce)) (q (w 0x7e4642859b126e 0x22bc2e6833280df 0x9c13d84ad0832 0x33144208143007e) (w 0x195445988b700aa 0xcdc05240df803a 0x37c44a80a9010a 0x7ac6468ca10bd2))) (q (q (w 0x85c25b82a10532 0x3314013827b115a 0x38841b583b900aa 0xac445c86bb11c2) (w 0x29600e86551162 0x16b422682d901f5 0x9744d185871706 0x1bc05488a9010a)) (q (w 0x5e406f8559112a 0xd5c51b85e90cea 0x2941a58f6b1b62 0x238471088410286) (w 0x21d445686bb06d6 0x9c13d801d0caa 0xee402a8cc5007e 0x22c415882b91172))))) (q (q (q (q (w 0x19dc7b4858c810b 0xee4254891d0bd2 0x8ec07b88951c46 0x1dcc05488370646) (w 0x19540a18f431b5a 0xfc013827b003a 0xac41538055198a 0x7ac66182f31162)) (q (w 0x22e41dc808507da 0x22cc19e8bf4814b 0x1ce41cf8a770176 0x259c457892d02f2) (w 0x1dcc454809905c2 0x29471082350472 0x9c13d88ad1162 0xbcc1538055198a))) (q (q (w 0x2141f681eb1986 0x195442088b90772 0x7432a88b7003a 0x9c05d88b0810b) (w 0xee40428c05073a 0x2145e140a59172 0x1ba06fc8b90772 0x2d1c0a18bf10ab2)) (q (w 0x8d44548e211082 0x330c1f680a50476 0xe741d0817901be 0x195445c83b9010a) (w 0x1be02a8cc5003a 0x304c042cccb1e5d 0x2961ce8c05168e 0x2166098085067d)))) (q (q (q (w 0x9e206fc1431371 0x3a740b682370a16 0xcc406f8e2102e6 0x22e466586751166) (w 0x9ec00e86551162 0x15466280cb004e 0x5ca073c06f0db2 0x22cc06f8e21152a)) (q (w 0x1954420802704f6 0x15466280cb003a 0x964065c06f0db2 0x454704829b01ce) (w 0xcdc0428d13067a 0x7432a8841115a 0x22c4013806f014a 0xddc49340859172))) (q (q (w 0x1dcc44a84d7116e 0x195404380990152 0x3314013827b003a 0xbcc03786d900aa) (w 0x22c4665862d0bf6 0x161c45440df9172 0x37c074cf811dfa 0x22c445c85fb0cee)) (q (w 0x1bc02a801d0caa 0x60e0d7818281bf 0x38820dfc91d0b19 0xeb44d189111e22) (w 0x368c19c825b037e 0x68468781050196 0x225426581830f6e 0x282c07480870152)))))) (q (q (q (q (q (w 0x22b433986770a22 0x1ff443988ab10ea 0x154662803f04f6 0x5e415c82f30db2) (w 0xa1c1988f2f073e 0x21406f832d0536 0xac400e86551082 0x22c445c8027014a)) (q (w 0xd847bf41bf80de 0xeb41ee8c330dd6 0x85e6d1833904b6 0x684687810501ce) (w 0x1ff443988ab0f6e 0x9c13d801d0caa 0x1bc36c8055198a 0x22c415c82a705e6))) (q (q (w 0x132c0c140e782f2 0x2a444a80e70b12 0x19a450580e9010e 0x195443a88ad1172) (w 0x331401f827b003a 0xe7c17986d900aa 0xa6c14383311e5e 0xac401380df065a)) (q (w 0x3d201fc06f1162 0x3034265851501ee 0x22a2073c875115a 0x7dc77e8e210bf2) (w 0x266c07388951436 0x21d445686bb0346 0x9c13d87fd1156 0x1bc36c8055198a)))) (q (q (q (w 0x19d40bc801d0caa 0x85c06540e79172 0x343c0898087020a 0x39c3db8e370342) (w 0xa6c0df803f0cea 0x3cbc198832d050e 0xe7c0bc80df1166 0x1ff443988ab010a)) (q (w 0x1b6402a8cc504f6 0xbcc00e86551082 0x29415882b9054e 0x22c445c802700de) (w 0x28747b58f0e807f 0x7432a803f1586 0x9c03780a50562 0x127a01fc8b11172))) (q (q (w 0x29ec0ad40858152 0x9ec4a88a61054e 0x1bac4968841004e 0x38dc1ee86f11426) (w 0x7432a88b90786 0xfc1d382f300aa 0x22bc458806f0db2 0xd9a01fc01d0caa)) (q (w 0x22ca043c14306ea 0x2b144aa88951bce 0x181c3b988b11172 0x154662802704f6) (w 0x7432a806f0db2 0x17d465f88b2814b 0xf0c454867716ba 0x2947c08efd01d2))))) (q (q (q (q (w 0x26d450986910dd6 0x22e41b386e10dc6 0x15443a88ad1162 0x9c13d8277007e) (w 0x210403786d906ee 0x17a052c01d0caa 0x21d445681fb1dfa 0x2644d6890080bf)) (q (w 0x22b47a9877305fa 0x26b41c840cb90ea 0x6ca06fc2fd0132 0x34a073c5cb0b9a) (w 0x17ec6d284dd0d36 0x14a423d8dc681a7 0x1cf4762868f0a5a 0x34c45982ff10f6))) (q (q (w 0x21cc45580cb1152 0xddc06f87730ffa 0x388402f80e704ee 0x298445b80a50286) (w 0x9c13d88b11172 0x1bc36c8055198a 0xfc00e86551082 0x7600e8655115e)) (q (w 0x9e398874d1ac5 0x103a01fc2350205 0xc3c3aa4055920e 0x1be5ed801c80bf) (w 0x3872052c9031e55 0x1e643ec80cb83ee 0x19343d140d39d0a 0xf0462140e78f4e)))) (q (q (q (w 0xbfc3e740e98b06 0x314445040f58fc2 0x60e05487dc82b7 0x21c20d0c2b50bdd) (w 0x243405341b39d7a 0x6fe21985b4814f 0x85e11d831707e1 0x2eb45f881af1a69)) (q (w 0x32d212cc3b9104a 0x96e48484a90b5e 0x9e61fd83fd0959 0x21a2144c6f51abd) (w 0xd9c043836b1986 0x75c17986b10d1a 0x31c557428d941e 0xe7c0ce8737057b))) (q (q (w 0x18f4554841706b6 0x265c66642c79116 0x5e40cd877f05df 0x2314223839f0636) (w 0x272c2b886691552 0x22c42ac85110086 0xc16479888b1ba6 0x14c4185c48916bd)) (q (w 0x1f0c1bb8f7d1d5e 0x23146bd8737199a 0x1dc63d81790322 0xe7c20b8cc913da) (w 0xd6c1ab8b0906ba 0x141c290851709ee 0x2d0465b8c0b0b66 0x374c4588dcd060a))))))) (q (q (q (q (q (q (w 0x23ec47981411116 0x2f2c5844077909e 0x222c31e841d058e 0x2a8c78e8b86858f) (w 0x2a6c5018737018e 0x2d0416386390a0e 0x15e416343059116 0x22c403b83050a22)) (q (w 0x315a03bc8f31ba6 0xe5c69e42c7862a 0xc3e0cd8eda860b 0x1cdc23780c71e39) (w 0xc147638c1b0aaa 0x315c5a0888b062a 0x23cc03b86750782 0x1dc33a431f9162))) (q (q (w 0xc7e479831f077a 0xef41e082c71b35 0x66c17742c79116 0x31cc19f839f02f2) (w 0x10743bf8dcd08de 0x17641598623199e 0x156462b8b47062a 0x15d444589cb0af2)) (q (w 0x175c0a08571118a 0x22c46e9831f058e 0x1b742cd42ef91e6 0x292c298816106ca) (w 0xd3c1a68f7d1d5e 0x31941cf8c9b066e 0x23ec66684250a4a 0x231444589cb0ab2)))) (q (q (q (w 0xc7c16381410ae2 0x213c45888f31ba6 0x1cdc6598c7b05de 0x3184159805518e6) (w 0x23cc6e9831f058e 0x94a0b0c88b1162 0x11bc1cf833d057a 0x3184159816108e2)) (q (w 0xb1c44589cb0af2 0x22c44798dd3063e 0x13dc54c416185de 0x322c3d182610842) (w 0x3904293853100fa 0x1bcc4c6859d1a9a 0x35ec049837707be 0xc6418d86190b5e))) (q (q (w 0x213c177816105e6 0x15e42ac88fb11de 0x23142be888b1396 0x19cc2eb81410ae2) (w 0x22c46e9831f058e 0xcfa03bc07711e6 0x1ec5d5807d97e2 0x13442cb8bb10127)) (q (w 0x24a0b0ca510336 0x24e2a985550b2e 0x67c1cb85d70575 0x37cc3bf42bd8126) (w 0x1e8c3758f53121a 0x504445891107b6 0x174c1a88b46858f 0x2ec2177cf9d0cea))))) (q (q (q (q (w 0xb1c0bc85530b2e 0x374c15e82ef074e 0x15c40b08ccd04f6 0xddc45888f300ee) (w 0x321a163c84f11f6 0xaf4177431f9b6a 0xb1c43483b9057b 0x1dc47988b10ae2)) (q (w 0x23cc03b82bc858f 0x38fc6e6432d9162 0x25405480991d52 0x67c48881d50122) (w 0x1dc13d88b102f2 0xaec7638bb08663 0x3aa2199c55508ce 0x1d43678d71095e))) (q (q (w 0x373423780a90936 0x15542298ce70666 0x1bac486875d0662 0x35ec62b837707b6) (w 0xee41de83c10786 0x584666832d074e 0x9ec47988b11682 0x23ec0a0884f00ee)) (q (w 0x107a03ac2c7118a 0xb940a4870304ee 0x179c5628f6d093a 0x35ac34986b70eba) (w 0x16743bf87210e2e 0x222440784af199e 0x2a40a0884f1116 0x174c7b58e48865b)))) (q (q (q (w 0x26fc09d81430f46 0xddc4718c5704ee 0x188c6bd85d9089e 0x9ec477832d198e) (w 0x23ec0a0884f00ee 0x15d42ac82c7118a 0x1f0c4e5842b00aa 0x1d46cd85d70afa)) (q (w 0x23cc458888b1ba6 0xcf405a8252858f 0x205406f83a30efe 0x12ac13b847108ce) (w 0xddc4718c5712ca 0x188c6bd85d90882 0xb1c6e684cf198e 0x504427807704f6))) (q (q (w 0x175c2ba89cb11f6 0x222c6e980751b36 0x3dca163c8f31162 0x66c64b82bb102a) (w 0x366c2eb82c70fc6 0x374c47988b100ea 0xfb203ac0771116 0xaf47b28f6b047e)) (q (w 0x383416a8329054e 0x50c4348dad0772 0x9ec458884f1772 0x1dc0ac81cf0282) (w 0x8fe479807505e6 0x26ec163c27711c5 0x1dfc1948d7b109e 0xbcc13d823f0132)))))) (q (q (q (q (q (w 0x33c211fc07700ea 0xef444588b10842 0xc9c2558c5711e6 0x37343bf84d70642) (w 0x9ec04a80a90132 0xb8a190c07700ea 0xf7c375892d058e 0xbcc0a0827b06ee)) (q (w 0x213c190807700ea 0x39042ce432d91f6 0x3ab47be898d13f6 0x283c171813b0daa) (w 0x16bc473892b04ee 0xd3c2ac88c50ce6 0xaf459c8cf106a2 0xb5419481630ba6))) (q (q (w 0xcb443483b91c1a 0x23cc4458dd31162 0x1d4179814104f6 0x8fc3d181cf00ee) (w 0x2d0211fc84f0642 0x22c411f82bd8af2 0x5843f1423f91e6 0x1dc47988b1047e)) (q (w 0x11bc03d8bb085ab 0xe9c791432183a2 0x2eb464b8a991af6 0x12ac7258737012a) (w 0x133c21084670a92 0x239c13b873314ae 0x213c13d819b0af2 0x222c6e982d51396)))) (q (q (q (w 0x8fc3f188f31162 0xcb603b807505e6 0xc845d88d9314c9 0x1f8c0cd832d03a2) (w 0x15e403b8075047e 0x1d647988b105aa 0x32da03bcadd1991 0x8fe4e58b411456)) (q (w 0xfaa03bc57100ed 0x21a43bf83b91eba 0xbcc17f83010f46 0x2e82146ca0f051a) (w 0x2a4c7ce8bb10c16 0x1e8c212892b0a4a 0x1c445813b0286 0xb56206840b0012))) (q (q (w 0x23d46dd82c70519 0x1d416d82d50282 0xa3645888f31ba6 0x1dfc21184cb0955) (w 0x25405480991b9a 0x10344458dd3051a 0xee465083ea851b 0x2cc2558dcc85ab)) (q (w 0x24bc3bf84af0972 0x50403a88f51912 0x33d4335839c8643 0x102c3fa8b7b1826) (w 0x3e74305432d881a 0xdf4190433199ea 0x34cc5c986728643 0x3cf412143339942))))) (q (q (w 0x70462b816f0502 0xccc1dc83bd0782 0x1e8c027892b02a6 0x15c42be88c50642) (w 0x374c45888fb065a 0xcc40e780091116 0x1d4205828d04f6 0x213c471842511e6)) (w 0x383 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,218),(15,3579405733429425312275255603168833065829146638),(17,100957333674368742474727496),(19,130568453148416927244681254),(25,128104917229738),(31,62871263855890825760309384),(32,76472860111860045643497586),(33,16443482301),(38,55616823422433217888854151),(42,8892357585753643434160),(45,70428083376767420421308561),(47,72846193157825370428661928),(49,454634856505781752285016908601761049657410),(53,544755279439118145865691332752),(55,14094516383),(58,16175153266),(59,626470506071762928445198794946),(60,129205234032779),(62,139102986330258),(63,16616688715103144019930474951534026758),(65,129207784546474),(66,12322780866295170981919),(67,11437274089914821238809),(73,76473192157764117593415834),(75,10552051070549243437081),(80,42039147841191108332791535121090207770),(81,1002755310541277317199544049670),(82,747788326878469900157426458666),(83,1860069661379649562),(91,554655172496268449266531500182),(93,626468691391554232666614284432),(96,1932097572630560800),(101,8265006119715432816665),(104,927837191354318991),(105,1008911880251703329),(111,19647110815764054913835025),(113,6936696433976766783628),(115,16912678936),(116,139103322087597),(117,114910240563337),(120,9335137998015148032176),(122,8855301933373747224606),(131,42041724009302600604600965231117008928),(132,708186330525489717430808944659),(135,69953158878997602074465058027009925167),(136,534854176828936409132123234440),(137,134700644655253),(144,7969939309027394764934),(146,64383048328715367900954771),(147,873791246241448070),(148,869298094256423064),(152,36574286124867380446691360),(155,36572404367797585294180384),(158,9335029899521811816495),(160,933921),(165,716156463526002802),(173,8855365002462174257199),(176,9335106464570815135903),(177,869296444452053106),(178,7121289983750369910908),(181,87971601694859),(187,8412584595705744941216),(191,2398324455051618361358),(192,222849155601896803509655912454),(193,711624821519540239),(194,96718677764131256539545629),(199,36556285185160523375292951469494755359),(202,986376289995923603),(208,129758144512175),(213,299615645461855742692017176608),(214,53801368229771473083162638),(217,13960241230),(218,66800567845489255233298568),(220,4624936620792319960538468557439124),(221,995393385593544859),(223,297137347494756763937762803746),(224,1053952822783918111),(229,2515301073221988173244702252400706),(232,1053962723153789075),(239,1080962878159519856),(267,1013416031379906705),(269,1139534415279677597),(287,626470506293137368128192839874),(293,526949196901974034),(294,194621209395299),(295,873790146729820294),(296,873792345753075846),(297,873796743799586950),(298,124804368777350),(300,76472048338013466672767134),(301,5132029054578667755141476052770958),(302,344405636788809801952244641251951434383532),(303,873793445264703622),(304,873797843311214726),(305,123705729720470),(311,107214464712872),(313,2089335797133173826439968242941962),(316,13893132430),(317,1425454),(318,10847144907794660253702),(319,139099630723229),(321,11678318759),(322,11275657350),(324,15975173134796753993745),(325,932325396946477086),(328,153824247165768652291024141555170449432590),(330,101716571013289),(331,299615645461932311582263738393),(337,15637733510),(340,1342130966025822218),(341,76473413581726354796568747),(342,1139539913509036205),(347,1058470171944280203),(349,1053937981860438154),(350,139104395944141),(353,12080988221),(355,128646551822375),(356,833264898989711474),(357,1053940181017772170),(360,62676525326361),(362,139104060186800),(364,130302598029450),(366,3288653839),(372,788223404620783751),(375,9335106464568734761130),(376,1058442130840756359),(386,8080547706528154902683),(389,2821343736203372702493222153671967717221154841),(391,120408470053023),(399,596756016009261034817843495081),(408,1139542663026786508),(409,76473265926708970082451592),(413,5132034006338898674631670427410600),(415,12081062034),(418,222109200965650),(420,869282149592932502),(422,1085473625216540847),(428,129204361699470),(440,123617129618052973334986786),(445,113810125070481),(454,12886417560),(456,11806208971939372072977),(469,11806479223652350337056),(472,307039355139001662269479469084),(484,129203958825006),(488,76472675437228434505547921),(489,9298023808193931870364),(492,11806425149670160793647),(496,299615948062281556619916738585),(513,122408351372412926619615298),(514,1085491218744606873),(525,8892357587951122882713),(526,8892357580805304344770),(527,1468229558448218118),(532,113263121064070),(543,1026942225639628999),(556,139102919409821),(557,12175328519691929477130),(564,1058460275534192779),(567,1053955576194228362),(570,122407429003676895716900930),(577,8707921672962785812686),(580,710654055225011279457386168352),(583,15101304989),(585,864778000343957537),(593,68916852324267943271751823),(601,123314603015258981840576578),(603,8412584595705812050080),(612,72846193333483350229901506),(613,8412670175645416308881),(616,120960977551519),(620,136126074233601554334350604022784301588486),(630,1080987069898670224),(631,1008923428546789520),(636,119860996235410),(640,16617236399593237087901235419493253126),(647,9335151511563211866284),(673,1139540461050290322),(688,123315045737123898500644930),(690,103366240977043),(693,2515266406971510306941989988876316),(699,8412710713539151020189),(701,9298240006267967611082),(709,7084234306634415071249),(715,128657021845651),(716,123708011520153),(720,299616551934913576221182001177),(727,130307833077937),(728,16926990841650492131713038),(731,307042076882487431396084695084),(732,3579064710499651502097),(734,16175112400),(744,2454431560583041301546289728946210),(745,1053945678844510380),(747,139104395690157),(749,16108036296),(750,16108036264),(751,15638003880),(763,111225787599529898527817745),(764,8412728714190879137937),(773,1080994218401956012),(774,1135039063399170220),(787,13208395741161340067878),(797,51684530623402246461054990),(798,16443408564),(799,87421711687819),(801,1020099166546597742856454406176),(812,1751968432419323994),(822,123709555318944),(828,9335115471769533120691),(830,14351864145614343323654),(831,986394431937814670),(832,14499438098204019736582),(833,14315123789751604543522),(834,282280554021248159845097685010),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,3449143),(839,34155991687204313848217632),(840,3514655),(841,3547439),(842,91582698169463164836765710),(845,1085497266461343889),(846,3481873),(847,3514641),(849,3350805),(851,3547417),(852,14206428078128464511811598),(853,3416349),(858,123158187999289),(859,3547423),(860,72846451628423431887118496),(862,1819522426829881434),(863,1837536825339363418),(864,96768768688296),(867,3186987),(870,3350827),(871,10551974489564368805902),(873,3481903),(875,34155991687194967395319822),(877,1008893188419747873),(879,1400655222267117600),(882,3547447),(884,80273610948675),(890,3547457),(891,3187043),(893,1085496717980950733),(894,4103505916690493054526937070523963172245274690),(895,15052993570294320398402),(896,3187015),(898,3187019),(902,3481935),(903,3514703),(905,1085473625417654417),(906,711649014735487006),(910,34156139369260889183739936),(911,986376289995956366),(913,24181431311140196295327761),(914,80273610948710),(916,3383655),(917,2941263),(918,8412728724089973891266),(922,96722736412619043062005792),(923,80273610948722),(927,1080944184179867760),(930,13208413754460270772294),(931,702641815480746012),(932,3088737),(933,80273610948728),(935,1053922586415644778),(937,153824247165833033334017361607349995044895),(938,1026919683100868776),(939,129205569691802),(940,3416445),(941,34156139261156903793066016),(942,3383631),(944,702640711069343775),(946,24181431311140196295327758),(947,7969714102104837218440),(952,7600923336367873310753),(960,684626312023171088),(964,684627416971264024),(980,711654512695713825),(981,23879015370781403396653070),(982,310374242490502703344517289643383903584392),(996,8412728721890614984864),(997,8043753310218397859986),(1007,8634085138376321482785),(1012,8892357587952868016288),(1013,123709823779017),(1015,80273610948662),(1017,864771402066083904),(1018,9335151511563212128460),(1019,106114483200145),(1021,927821796849270862),(1025,1008886590141939808),(1026,9335079445721964552386),(1028,1292595222710714416),(1030,1058466323519627465),(1032,123708816728209),(1034,1053937981860438159),(1036,1135006073687965820),(1041,596757225045801650684908077250),(1042,139101174382762),(1043,76473229087284363116740802),(1044,120960977158219),(1045,9335137992516986142927),(1046,9335133493863080427692),(1048,93700606240982004757176370),(1050,8412526041762085585035),(1051,1139516820946133137),(1087,596758433233301074223644999712),(1112,1917146),(1126,98967590600806),(1134,810742502201499705),(1136,869296444452053116),(1137,1917030),(1145,2064618),(1148,138554572169328),(1151,16912416883),(1153,1080969473349263407),(1154,12322934001327489499206),(1155,1026942225639678146),(1156,113813011112078),(1157,11142342353119804121105),(1158,3383583),(1160,2398346975798534291481),(1161,299601136580997818180438376462),(1162,123155503693913),(1163,2629935),(1164,1292568831210160160),(1165,6420237140058287759494),(1166,1058459725644046478),(1167,19647110820264355939172366),(1168,1139514072234361005),(1169,3449209),(1170,8412710712440176369806),(1172,36574286196933771584536624),(1173,1026940025743884441),(1174,3383599),(1176,36574286124865180886564896),(1177,12986944725439260139551),(1178,13872496542763753201752),(1180,279803768724178316658479456278),(1181,986402128519151755),(1182,9335151511563211866289),(1183,120408470012063),(1184,1058466873409683663),(1186,1026940026280878283),(1187,68916778559838786648817806),(1189,111526358554691710335696904),(1190,2515288693821595256373964144181282),(1191,129204361674894),(1192,11142297321521979711530),(1193,3023151),(1194,11806425149669892284448),(1196,932333094467477639),(1197,12987016787981636935697),(1198,1008911880251637793),(1199,1013406134097330321),(1200,11437526296992653131814),(1202,72846193301955953345216706),(1203,14508844018487257410519054),(1205,8154325639884241059904),(1206,1139543212648366288),(1207,76472675527300427052957836),(1208,68917073739262014017216666),(1209,1139543212648317130),(1210,19647258394216945615552526),(1211,864795040625983516),(1212,34155069322960886986653713),(1214,1085491219751624864),(1215,139100167577754),(1216,87971601793177),(1217,123705729687694),(1218,106115490054193),(1219,123705729695897),(1220,7416311780993062305928),(1221,6973580914923319853086),(1222,3514721),(1223,279803768724178326555694850080),(1225,76473450448213247899746464),(1226,24181431311148993462222862),(1227,29319845682366284873023505),(1229,86322065752154),(1230,1134987379708313724),(1232,76472970819346635487969433),(1233,9335079445721964413122),(1234,1139531664957218976),(1235,1139531116141191322),(1239,106113543651481),(1240,71635164107590728847581198),(1241,14765744323),(1242,3383607),(1243,36574286084320138514333728),(1246,1292563332980850710),(1247,195611453197918226425913270294),(1248,16980418780),(1249,1292563883072307222),(1251,869290946961080477),(1252,1139516820342284448),(1253,9335079443522806939842),(1254,932333094467485835),(1255,113810192195723),(1256,9298217484421070184602),(1257,932341891634380959),(1258,14315123807345938333762),(1259,87971601784979),(1260,16980418748),(1261,106115221569709),(1262,139101174382746),(1263,2892079),(1265,120407194779790),(1266,7084265876919165763648),(1267,87421577379930),(1268,129758144315567),(1269,932341340804694166),(1270,1085473625686343855),(1271,19647258394225192422604814),(1272,120407261962387),(1273,29319698112943136232964110),(1274,29319845682389374684241934),(1275,1693415588204314678),(1276,24181431293125797785845777),(1278,34156139337730741036646417),(1279,106114818744474),(1280,995414278193504406),(1282,13208413754460270542886),(1283,19647110820264355939139598),(1284,9298217483318471245978),(1286,116560246309013),(1287,14508844000472858901004302),(1288,3579078221848289452046),(1289,3481969),(1291,115462009700441),(1295,12416565415),(1296,7637749276568598986887),(1297,14497112214),(1300,68916520269388009625034902),(1302,76473450479729097831727248),(1303,93698687540876768562208806),(1304,113813010628743),(1305,65289669010057027776749704),(1306,29319845686895725909377038),(1307,12416622746),(1308,106113543643278),(1309,87971601694810),(1310,123709823721632),(1311,927828394320977935),(1313,13872496542762679066649),(1314,477900471655519808304731799688),(1315,19647258394225192691040270),(1316,76170591763467142023053466),(1317,105563317280823),(1318,1139541012685078682),(1319,15839617226),(1320,120960977617055),(1321,986402131606552718),(1322,118761349890119),(1323,132505044336841),(1324,594276508710496062912792690845),(1325,13872496542762075086873),(1326,9334921783996314689660),(1327,13208332681418425950255),(1328,227),(1330,986399379740115086),(1331,129207784136843),(1332,129207783759915),(1333,1058466322848465038),(1334,8264857500385557954656),(1335,129207784038539),(1336,120410080493719),(1338,96718529974000387191210001),(1340,1058466322848006279),(1341,1139543212648317098),(1342,129204428857486),(1343,564562320289099202343851966600),(1344,864778549764112448),(1345,1139544862318485724),(1346,7084261359569871495198),(1347,9335110971469111836861),(1348,34155991763780352463994912),(1349,76472970792326687528386754),(1350,120410080493715),(1351,14698496147),(1352,66196326485781251903070351),(1353,76473192193789066321682570),(1354,16443449524),(1355,19647258430258388293386262),(1356,8412661165696778182803),(1357,120960977617043),(1358,9335079442422489530507),(1359,76472970792325038260936846),(1360,139104060407989),(1362,96218878525582),(1363,96218677321870),(1364,16443408563),(1365,139104060145781),(1366,3732409077475763985571115783299186),(1367,1085481323139809415),(1368,139104060408001),(1369,7637740263871517638790),(1370,1080977169931051089),(1371,14698438810),(1372,1013416029702013078),(1373,1085491220020134095),(1374,7627097211314617322301904040624184),(1375,139104597278913),(1376,1080959577744744497),(1377,8855301948225745174700),(1378,10551893420373096783894),(1379,3449191),(1380,1058469622188712090),(1382,68008718901850589315121288),(1384,8670996659068286476482),(1385,76473450479740094625972418),(1386,120407194755214),(1387,1085497267870892232),(1388,9039931536143424225474),(1389,1103501219409182857),(1390,1026944424662892738),(1392,8412728729038447247554),(1393,72846451628440476129558735),(1394,34155991763778153507848224),(1395,95665162477607),(1396,1013397337668722827),(1397,12987016787981636993041),(1398,1139539913039519898),(1399,1058466322915647686),(1400,344403144303753732556274404127462789447832),(1401,1085496717980852429),(1402,14161445043),(1403,8634062630277010899082),(1404,1013430876196315281),(1405,70730278001252019864174786),(1406,87421510336647),(1407,11806479192865420607517),(1408,8892389116998885998797),(1409,120409141166239),(1411,8412728726838417309849),(1412,16443154602),(1413,29319698112917294823981078),(1414,34156139369251542462447686),(1415,68916557171886655438127242),(1416,711654513233231905),(1417,1139539913509396685),(1418,1139539913509298381),(1419,936862535235395729),(1420,87421443252366),(1421,29319845686869884500394006),(1422,13577312604388730871887),(1424,12987052816778052313120),(1425,869295894494912657),(1426,1139543212648243401),(1427,1139516820946149533),(1428,1058466323519676623),(1429,106115221397657),(1432,139103993299117),(1433,114363102478471),(1435,1085481872358973600),(1436,1013416031648391321),(1437,34156139369260888311283782),(1438,111225344855148633803726895),(1439,130307229155533),(1440,139104395952333),(1441,139104597278901),(1442,36574286156395326617550880),(1443,12617941162),(1444,3579082724901046706193),(1445,120410617757835),(1446,111229846392136172734906443),(1448,106114818760861),(1449,10551893412126692425745),(1453,1139531116543705242),(1455,10551785325185745502233),(1456,9298240006267967471818),(1457,1139544860908789941),(1458,716158662817660982),(1459,7158129430352400441490),(1460,12685041810),(1461,71032804604059206840500381),(1462,87971601719431),(1464,10201079865),(1465,129204563075226),(1467,76171182131347190535807180),(1468,1139543212648267957),(1469,139104060408020),(1470,1062978719844114637),(1471,9335079443521531822237),(1474,139104060408025),(1475,68915929865478614002499726),(1476,134704403021978),(1477,1085473625686147217),(1478,153824247165813226898073070772647151149090),(1479,34156139369260888915304480),(1480,132506990485703),(1482,1441249191900151840),(1483,720663361889706126),(1484,8080624277618901082254),(1485,29319845722916825407619104),(1486,9335115480016877224091),(1489,1058433333942435979),(1490,129207382007947),(1492,68916852324294334302339214),(1493,9335106441478050889866),(1494,139101174317210),(1495,120409141166237),(1496,11409768594),(1497,1067482317927432338),(1498,1139544862318100653),(1499,106115221553325),(1500,19647073926776208520060942),(1502,932325396946477102),(1503,139103993077933),(1504,1103511116020621519),(1505,12617982122),(1507,8412701696994047139994),(1508,87421510377614),(1510,4464548965583463874585),(1511,1445681871819456526),(1512,1008927827197239452),(1513,117269494144196338226946082),(1515,8412728729037172129949),(1516,122105197422654854925770786),(1517,120410617757855),(1518,12148097178),(1519,98967590600758),(1520,139102919147677),(1521,1085473624813813926),(1522,792729753027223687),(1523,1085463728873529489),(1524,129205234163866),(1525,15772237994),(1526,15772237999),(1527,96216798027910),(1528,139102986346675),(1529,120960977551507),(1530,8892357570357997478059),(1532,8670987648019868237962),(1533,106114214731921),(1534,106115020071065),(1536,869295895300276381),(1537,869295894964723857),(1538,12617859219),(1539,869296444452053046),(1540,10551947455322220896270),(1541,16443400372),(1542,114363102011527),(1543,76472970792326687394119834),(1544,9335119975916701565082),(1545,16443138194),(1546,873801692541608090),(1547,873796744135131270),(1548,71946493676246668789299004826024402958),(1549,11745312907),(1550,7158124910807975280774),(1553,106114281848978),(1554,1135039063399309484),(1556,10738720915),(1557,87421308977176),(1558,986376289995858059),(1559,1058470171944542378),(1561,19647258394225192691089440),(1563,9298240006267967193242),(1565,123151745146919),(1567,564568668145920500156685615261),(1570,34155733468823776722681870),(1571,13356040359),(1572,12685041815),(1573,12987070831177165439005),(1574,1085496717980573866),(1575,12322934001327489499150),(1577,7600923336362504347663),(1578,797233348962942992),(1579,98967590600818),(1580,8412584591307564245127),(1581,8412526042313250930856),(1582,788217906391621767),(1586,14832787611),(1587,810742502202261534),(1588,16980467885),(1589,864790096045736000),(1590,7084337941660231131200),(1591,87421443268750),(1592,864778550032515136),(1593,120410080772243),(1594,12416622762),(1595,87421443252359),(1597,120408268693663),(1598,139103993348269),(1606,1139543212648366256),(1607,87971601817747),(1608,8301958174457740894356),(1609,96217939001479),(1610,111612511076491),(1611,120409141100703),(1612,109412078534791),(1613,103366509412498),(1614,4178656753193337445729113929236614),(1616,139104060145849),(1617,9335133471322622255264),(1618,139100369076394),(1619,8670987648019868278922),(1620,129207784521903),(1621,1058466323049865370),(1624,8412728724089973784721),(1625,96768768532615),(1627,8634067138824709456076),(1628,12987016787981905813536),(1629,1013431425616298014),(1630,13577348635934797389872),(1631,111225640025577860217970735),(1632,65289410557456870878118033),(1633,139101174431920),(1636,72846193360509896266252482),(1637,1139544862318485692),(1638,15704768542),(1639,8892357580805304238225),(1640,120960977617053),(1642,1058466322915647630),(1644,5829855740962542395422),(1645,1080981022584717456),(1646,123709823844433),(1647,941344690761965702),(1648,12886147129),(1649,128104850071694),(1650,1080977166776803382),(1652,869293696008462390),(1653,8412728729038447386818),(1654,65288783476248604570755208),(1655,927828388281180175),(1657,716156463526002742),(1659,9298167905236373741599),(1660,71032804604059206437519502),(1661,9298086833846011830353),(1662,16175112368),(1663,7084252339176946802713),(1664,58336611359628461123166238),(1665,138546787524713),(1666,139104395993293),(1667,76171182140359338062487722),(1668,7651336297),(1669,68917073743775511530954897),(1670,1049457474527633558),(1672,72845492303137862524829848),(1673,12617703571),(1674,54408192786748712834834463),(1675,1139543212648267969),(1676,1139534415279661201),(1677,70730278001253669131616450),(1678,124806650757288),(1679,927820695726858321),(1681,13872496542763753201720),(1682,1058452577677869231),(1684,138554573152451),(1685,123615100178952994481725446),(1686,76472970819351583290286225),(1687,120960977551517),(1689,139104060145844),(1691,9298240006267967250602),(1692,8855148803289835233310),(1693,13208413754460270772262),(1694,8080547699381262172315),(1695,76473450488742895968469198),(1696,139100369076378),(1697,19647258430254539801411598),(1698,810742502202212376),(1699,1053941280395296874),(1700,1026919682631098536),(1701,113254932537383),(1702,12987516693038102151200),(1703,139104597409985),(1704,70730241049200031368896650),(1705,927820695726317583),(1706,1008905284121591904),(1707,702645114417979425),(1708,1008893188151312417),(1709,810742502202146832),(1710,8053448743),(1712,869298093987979409),(1714,747792257178849425033580109862),(1715,720663361889624199),(1716,11806425149670160719904),(1717,29319845682389375690997777),(1718,873792346222944394),(1719,8265069139324829949967),(1720,12322861933837510909966),(1721,869298093920878737),(1723,792729753027199111),(1724,1139539913039274141),(1725,15705047104),(1726,626470506330030859575153508546),(1727,1058466873409659027),(1728,12323339334091253866510),(1729,1058466322915647623),(1730,1950089428668399654),(1733,1085496716705767594),(1734,1062978719374221482),(1735,1013428677307007121),(1736,68917073725751215135105169),(1738,1085495067035623600),(1739,117570471175457090184601610),(1741,626470506071744914045481230512),(1742,76472970819353232557736089),(1744,8412728728487013326993),(1745,122406174417886809864421391),(1746,1139543212648169648),(1747,1085491220019667089),(1748,1085495068646301872),(1749,9335137998014611366099),(1750,14508844018487257410486286),(1751,71032804635591001771622539),(1753,1085495067035435153),(1755,66497856833787026402869393),(1756,85766269509660),(1757,1917053),(1758,6493907013966452818001),(1759,5350195369497797992497),(1760,129204361478183),(1764,8892357563211104788625),(1766,15705161806),(1767,1139534414742790297),(1768,130305953980587),(1769,1917157),(1772,747778050492341194612722188326),(1774,10551893412126692392977),(1775,2821354641690967975066603128347013027576668174),(1776,123314123386407213708361757),(1777,129205234204845),(1778,37783396393906147640672288),(1780,76472675473257231524511897),(1782,86748729565011464688320526),(1783,702630268997738589),(1784,1008892638596743264),(1785,10551749296938616569873),(1786,864776900026572833),(1787,8154420235271450837128),(1789,113254932684857),(1790,810742502202245148),(1791,626468692683038006252437831874),(1792,1396214294466838550),(1793,76473228997194226210832448),(1794,1008911880251736097),(1795,7084265881866364264481),(1796,1026919682966642856),(1797,1049464069583937707),(1798,139104395731117),(1800,8855148809893817745441),(1801,9335151511563211907253),(1802,9298167906338033598497),(1803,1080963428250927248),(1804,8670956114573656211590),(1805,106114483224721),(1807,711652310518341665),(1810,1067478468093370536),(1811,711654513232846881),(1812,927825092632322126),(1814,106114483216529),(1815,9335079428127026675880),(1816,1139516820207952017),(1817,864757656492777536),(1818,1134990677303369817),(1820,869295894763405457),(1821,1585388571379499040),(1822,529526884168629542562048714466003387629583),(1824,927820695726727249),(1825,279803768576604378913216659487),(1826,96722736412679516805595168),(1827,129207784521867),(1829,1053939631262097546),(1830,71032730740514567887077510),(1831,1135006073687965811),(1832,1058455325584441479),(1833,222849155933965218984551964678),(1834,927820696128970767),(1835,120409476710557),(1836,1139534415481471184),(1837,1139536063003615389),(1838,67705712670180088998838368),(1839,869290946692645017),(1841,9297870667660967288857),(1842,16913399920),(1843,106115557032050),(1844,68917073689727917956006041),(1845,113262583201849),(1846,13577312604387119996945),(1847,1139534415481405600),(1848,554650034045021749428909891719),(1849,9298240006265417105583),(1850,8117553791810533376114),(1851,2064504),(1852,8264843959342521901081),(1853,1080943082251624495),(1854,10551947467966604615705),(1856,134703060820136),(1857,299615645461891771488432029721),(1858,864778000075071521),(1859,1008911879848984609),(1862,788217356233130129),(1863,626466576730749234180510990490),(1864,873801692541608093),(1865,440758341246273838331061338126),(1867,68007981027584590993694753),(1868,7084261378266736893985),(1870,55616380669045303061651592),(1871,1139531116342124698),(1872,864777996719628321),(1873,58034269170230913495998497),(1874,1085496716705276043),(1875,114912791158918),(1877,626468389196970286512340025478),(1879,15704719384),(1880,40047374898444427758836872034806734993),(1882,581900130890490747562029564038),(1883,1008889889078911009),(1884,39880044870635198900265773264640671774),(1887,72846488553454369890631824),(1888,128106930692230),(1889,990912328505090187),(1890,34154552733070276633559054),(1891,14765744275),(1892,1950084479993561102),(1893,76472970819353783857455298),(1896,44131105699797613446176793),(1897,5132056291677862923232846442594336),(1898,986394983639810207),(1899,9298023790048297885727),(1900,9335110970919289036994),(1902,255035295351214087569393582094),(1903,72845344589573134576918664),(1905,8634062628074497925258),(1906,972892981723054215),(1907,515044717463179285298995609736),(1908,123709823377561),(1909,123705729622155),(1910,932332544376094855),(1911,113810125045895),(1912,9298240006267497734348),(1913,534854175943384603354314457224),(1914,76473450479738995181469900),(1915,1058470171273437386),(1916,120960977158295),(1917,66496823744058005826723980),(1920,79167991635984),(1921,1013428676904624273),(1922,995394484165582994),(1923,878307482668359705),(1925,113263121064073),(1926,8265123235304366096417),(1928,123708548259985),(1929,16175112241),(1930,16926990787607296603275286),(1931,1139543212648112304),(1932,44131105699797611298676765),(1933,1441235448004739104),(1934,1085463728806281351),(1935,10671595673),(1936,106665581207709),(1938,873794546454118534),(1939,106114281873562),(1942,131948911910951),(1944,1013428676904345745),(1945,279798327561762288056119066655),(1946,594269252609454745176567570470),(1947,8855446047466539458593),(1948,1008893186003181601),(1949,1008893182312103969),(1954,32237024477032272720320204814317641760),(1957,72846082662024456953004192),(1958,72846193360503297719795872),(1959,12987016787981905428497),(1960,37222278540424197716425408041853223048),(1961,9335079445720152088721),(1962,648581026087968817),(1963,5131915129334377353029298560565280),(1964,1855536378696826912),(1967,12987016787981637378080),(1968,1139539913039519919),(1969,9335133493863080419500),(1971,1139543212648317103),(1974,8296213649545309759541139105619982),(1975,67962582249264943892357097775792627729),(1978,9335137994166656057504),(1979,72846082644010058443522208),(1980,1139543212648267988),(1981,72846193360510446223368386),(1982,65289410679054060817121415),(1985,11806780960982314639392),(1986,15705309280),(1987,11142342363015744405542),(1991,626470506330030856275813327042),(1993,71032509456154577713250473),(1994,189337904956158272134139502579021241914072770907586698),(1995,5132014196578297730914743707975822),(1996,15771852939),(1997,1139543212648169641),(1998,16979959978),(1999,986373540344283250),(2000,120960977641674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eac15d8269067d 0x31ec140c009000e 0x7043f1819b1762 0x70600488f31162) (w 0xf041cb82e918ad 0x66c1408bb0851b 0x29c29242e98012 0x3e0c213813d0dd6)) (q (w 0x13cc5588cb71af6 0x1d447a84170662 0x374c0e089cb0282 0xba4666827b1116) (w 0x129a053c8b111e6 0x1dfc265842708ba 0x25405480991b9a 0x10444458dd31162))) (q (q (w 0x6b45b48676827b 0xc864798ab11af6 0xcb603a8f8311e9 0xaec19683b905dd) (w 0x243419086eb0c12 0x23d4053813d03aa 0x24003814100ea 0x222c6e981c11396)) (q (w 0x23cc1748ccd04f6 0xc82053c1791162 0x13cc20b813d090e 0x33340538c0f0aaa) (w 0x1d447a827b05d2 0x7044e580090282 0x222c47988b11ba6 0x304c6a0863c814f)))) (q (q (q (w 0x121c33880090822 0x374c0e089cb0aaa 0x4f644588f31162 0xc1c181814709b1) (w 0x1adc1ef81d303aa 0x18b4323874d0dea 0x23ec1bb86751a12 0x22244078341077a)) (q (w 0x50403a88f511ae 0x374c0e089cb0036 0x5e4427888b11e6 0x35ec458819b199a) (w 0x3d5405042ef9b9a 0x5e433a83a7051a 0x272c03a88f50c7a 0x222c4798dd30382))) (q (q (w 0x333420880a7109e 0x37346bd88b10336 0x294a050c13d05de 0x3dba146c0c7084e) (w 0x1d0c37f8c550d6e 0x2c7429685291986 0x18f46848b4506ae 0x18b446284b911f6)) (q (w 0x2ac455f80410bea 0xa346e680a107aa 0x66c0c88ccd0f86 0x203c2088473027a) (w 0x1d447a88d71112 0x374c0e089cb0282 0x213c44588f31162 0x35dc19d4041814e))))) (q (q (q (q (w 0x3424257868f05e6 0x31c21383770956 0x23ec5588cb71af6 0x10420b833109e6) (w 0x1d447a884f014e 0x374c0e089cb0282 0x10644588f31162 0x3e7a050c4f3196d)) (q (w 0xf0462b40a7833a 0x32fc2f28950827b 0x24b450988e305fe 0x23ec7c186eb0de2) (w 0x23d447783d5109e 0x2eda0e0c14100ea 0xaec725833d1242 0xe7c5d682db0e6e))) (q (q (w 0x23cc0e088690772 0xbbe4588041014e 0x155428786690a85 0xbbc007807b055e) (w 0x21a41dc8bad073e 0x29c03a88f30382 0x306a03dc8b10082 0x9ec4588041014e)) (q (w 0x3b1c45841c180f6 0xbbe02081c10e6e 0x14c432587491a99 0x213c7578a4b1a12) (w 0x2bdc2108a9911f6 0x272c2b888c509ee 0x23cc17785590af2 0x23d4477888b1ba6)))) (q (q (q (w 0x22c4053814100ea 0x70602081c10e6e 0xee45d682ab073d 0x29c03d827b0382) (w 0x1d447988b10082 0x1d60548c188083 0x1ee20684f3181d 0x15642b88bcd1181)) (q (w 0x230466488ec8383 0x290c13e85270b9a 0x18a436289b70c8e 0x2a5c010807b0d02) (w 0x75c0bc817d02f6 0x333404389110286 0x704763833f061e 0x374c45882db11e2))) (q (q (w 0xa1c4418881100e 0x24341de83c11a8e 0x1bbc49186eb136a 0x80c425837507b6) (w 0x10432983c30f7e 0x23cc1dc8d7b074e 0x32c426d80a0810f 0x169c0b0823d09aa)) (q (w 0x70429888c10b52 0x5644418dd31162 0xee46bd83a7010e 0x10432988f30786) (w 0x10432988f10a4e 0x58616389608143 0x28447889b70c52 0x1bac4da808704f6)))))) (q (q (q (q (q (w 0xe9c1ba820307b6 0xf0c3df83b91af6 0x104329884b11e6 0x165c64a8eaa810f) (w 0x66c1748a5109a2 0x1bac4da81608143 0x7c44db83db0c52 0xddc1e187bf074e)) (q (w 0x35ec02086531096 0x2e6a0b0c8f30772 0x15642b888c10416 0xee46bd83a71162) (w 0x194c47983c30f7e 0x284666417b8082 0x220c458827b02c2 0x212c1bb817b077a))) (q (q (w 0xee46bd80410ca6 0x35c4460416191e6 0x2543bd82211b9a 0x7a474681e313d6) (w 0x1bac54b875d0276 0xe9c4db83db0c52 0x66c0b080870f3e 0x5ec45884d108a6)) (q (w 0x104329884b06ee 0x70647983b91af6 0x7ac1058d9d1181 0xc1403d427d9106) (w 0x2cfc2d7860b00ee 0xf0429c86710b4e 0x4ac04081a88557 0x1a8c3458d2b0d12)))) (q (q (q (w 0x24cc2cd84331bc2 0x51c32582ab1182 0x1aac491898d0292 0x1bbc3798ccd152e) (w 0x18a431986310dda 0x26dc1ed81c10c5a 0xddc0bd816104fa 0x233c6e988b111e2)) (q (w 0xe9c4418881100e 0xf0c3df83b91af6 0xef41e08d47050e 0x21c3cf884b11e6) (w 0x3b72040c0410ca6 0x336a095c2fd0132 0xaac31e840d047e 0xef44418dd3092e))) (q (q (w 0x10432980870f3e 0x15c404085270b4e 0x6aa0a4c8b111e6 0x23b418488f106ee) (w 0x12bc0a4889f1056 0x35ec45885710b4e 0x149c42588f30772 0x104329877b0102)) (q (w 0x1bfc260859c8293 0x24344c68f6d1bc2 0x14a41ed86eb0de6 0x23c40b0c3770a5a) (w 0x233c3bd81491182 0x35ec1d38881100e 0x23cc1e187bf0772 0x20402086531096))))) (q (q (q (q (w 0x23b42108eb08293 0x12fc20b84af113e 0x1ec2ce84730962 0x3db40bc8de10dfe) (w 0x1bcc486898d03aa 0x14b429483db0dd6 0x22c446088f106ee 0x220440388cf1ba6)) (q (w 0xee46bd83a71106 0x149c42583c30f7e 0x194c1e08d470102 0x3d4c47983bd0082) (w 0x1e7c4418dd311e6 0x5ee0208653010e 0x5260bd814911c5 0x1fd40bdc5490a49))) (q (q (w 0x3e5c31e8e8f083a 0x2ea44d38d6d00f6 0x227c55383970566 0x351c4418dd31162) (w 0x1e7c47983bd0782 0x149c0208653010e 0x1bf465c41a98102 0x36cc11f41ab8972)) (q (w 0x263467181ab11da 0xf6c37886f31426 0x23c41bb852d0a52 0x374c6dd88b111c6) (w 0xe9c4418881119e 0x20442583b91af6 0x26c3bd8313092e 0x351c0a480950352)))) (q (q (q (w 0xef402086530782 0x302c2a941a991e6 0x2a9c26383970fea 0x1dec04d889f1056) (w 0x23042b885a71ea6 0x22c40a480950352 0xf046a388831ba6 0x21c3cf88f3077a)) (q (w 0x20429380410ca6 0x31bc0a781268293 0x3b8c3a7414f83d2 0x306c0a780c30192) (w 0x22c40a48ccd0336 0xef41e08d471106 0x194c043879f11e6 0x9f43df40c38082))) (q (q (w 0x333409588e28293 0x15c47a980a10ef6 0x9ec42583a71106 0x21c3cf81490186) (w 0xf0c1dc8d7b077a 0x23cc6e980410ca6 0x2640b040a19162 0x2541638d42829f)) (q (w 0x33340cd815103d2 0x201c46782fd029e 0x30c13d87bf1102 0x212c1bb80a11182) (w 0x21c3cf80810292 0x374c02086530786 0xee46bd83a71162 0x8740f1414f91e6))))))) (q (q (q (q (q (q (w 0x2eaa0b0c19b02a2 0x6a609c8a0d001e 0x165c4d38e8f1531 0x11420e0c07b03a2) (w 0xa6414e81730a3e 0x2d2c2ce84af01fa 0x1b464a85591396 0x2ec45d588150126)) (q (w 0x1ec0d481c1067e 0x28446080c31106 0xddc1ed86f3131a 0x20429381491096) (w 0xe9c4588dd30786 0x1dec02883b91af6 0xef41e08d47029e 0x194c043879f11e6))) (q (q (w 0x36f42ce406d8082 0x11cc2b38a210122 0x2a409d89d5113e 0x74c71e874f012a) (w 0x5e40ce819f03aa 0x1efc4408807119e 0x524061827b1096 0x374c1e183b91af6)) (q (w 0xf046a380511162 0x21c3cf88f3077a 0x333403680410ca6 0x26340a7877b02c2) (w 0xf6c37586f3121a 0xe9c1bb852d0a52 0x52405088c11096 0x35ec043879f0102)))) (q (q (q (w 0x10432983c30772 0x23c445888f31ba6 0x189a036c0410ca6 0x39ba040c9350b9a) (w 0x23c2043c5a91d96 0x24e7578ce10616 0x212c47985270a72 0x1efc0f8817907aa)) (q (w 0x333402086530322 0x346a050c8b10336 0x2bea061ccb109aa 0xcc20a4c525084e) (w 0x54c0a484f31992 0x2cfc2d380c3047a 0x6440cd83d50142 0x19dc0ce819f0e9e))) (q (q (w 0x194c441806d010e 0x22c44798dd30082 0x188c2648524810f 0x191c3cf85cb02a6) (w 0x220c6e988b11486 0x109c02086531096 0x2545cc85248143 0x5e40e981d50276)) (q (w 0x1bac5ca80a08187 0x30c358890d1246 0x33340c887bf03e2 0x1b433a862d0336) (w 0x109c04388c111e6 0x22c40ce819f0e9e 0x104329884b06ee 0x12245af8eae8143))))) (q (q (q (q (w 0xddc05085271256 0x220c6e988f311e2 0x1efc0f881791096 0x333402086530322) (w 0x24a050c8b10336 0x374c47985271256 0x5e41ea884b1106 0x194c0c887bf03e2)) (q (w 0x22c40cd8ccd0082 0x1e7c0a98f7c8127 0x23c431e8a4306ae 0x4ec7be40c38c5a) (w 0x1adc5af81d30f3e 0x18f406183570e9a 0x34fc27984170126 0x212c4418dd30142))) (q (q (w 0x6740cf874f02f2 0x66c66687bf03e2 0x1b433a81130cee 0x2304458819111e6) (w 0xcc40208653010e 0x24e479806d0cee 0x3fc07e80470481 0x30e4048b528143)) (q (w 0xddc47840ff8612 0x2cc05082f31eae 0x373425c80ff0ef6 0x181447685d3051a) (w 0x23040498609091a 0x17d416c8c13010e 0x1b447986770cea 0x1d3c0bc83d51096)))) (q (q (q (w 0x1efc0f8819d033e 0x333402086530322 0xcc2043c8b10336 0x22c404385790c1e) (w 0x2d4557409391e6 0x149c21284508143 0x9ec03a87210b36 0x233c17986190636)) (q (w 0x1043298881100e 0x285c2cd41138096 0xc40ea890d0e2e 0x44c7ca8095006a) (w 0x2ed466780a11b9a 0xf54036809311da 0x6740cf874f02f2 0x33340c887bf03e2))) (q (q (w 0x272c2bc85590336 0x31942ba88831ba6 0x194c45885711182 0x21c47986690082) (w 0x108c4b283308127 0x24c3bd8997113e 0x6740cf874f02f2 0x33340c887bf03e2)) (q (w 0x272c2bc85590336 0x15342ba88831ba6 0x22c404385711182 0x24e020865311e6) (w 0x50c3cf84251451 0x28642588830276 0x172c47883770c8d 0x212c50b802b08a2)))))) (q (q (q (q (q (w 0x1b404986730c5a 0x1ac44918b1b095e 0x243438b859b0a4e 0x272c63280a103a6) (w 0x67c3a785791106 0x7c40bc8dd3033a 0x66c66681910f7e 0x21c2b888c10ab2)) (q (w 0x10432988f31162 0x1d3c04389cb084a 0x23cc458819d033e 0x10432988831ba6) (w 0xc6c05b8f94810f 0x175c5068f7d0166 0xe841cf8c9b0502 0x1c2be85710af2))) (q (q (w 0x1dec28b89cb0012 0x12bc25c84bb11da 0x374c0368b5b07aa 0x23cc2b888c11106) (w 0x2bdc6e680410ca6 0x24e00380871162 0x2ce1748c7b192d 0x3abc78d82dd0b61)) (q (w 0x23c47be837712c2 0x326c19b8a0d0a2e 0x272c5ad884b073e 0x333457b88831ba6) (w 0x21c00380090166 0x1c8437286f500da 0x230410580930b3a 0x23cc2be87bf0ae2)))) (q (q (q (w 0x156402086531162 0x22c40438af70a42 0x304c3394093800e 0x2abc05bc39f0662) (w 0x44e4e580090af2 0x2ee41b58a7f0f3d 0x238c13b82fd01be 0x2d413d877b0486)) (q (w 0x25401480c70062 0x374c0598ccd0226 0x21c1ea884b1106 0x2304105857900da) (w 0x23cc2be87bf0ae2 0x24c02086531162 0x24244a3817a8127 0x2ce4e58b5b0842))) (q (q (w 0x24242338d130e9d 0x272c03680870166 0x220c47988b11ba6 0x2ce04980410ca6) (w 0x23b409583a90521 0x2fc4b2877b199a 0x233c6e98467015e 0x2d6c4418881100e)) (q (w 0x2304105806d010e 0x23cc2be87bf0ae2 0x9dc05980951162 0x2fe02086531096) (w 0x238c05f8a930741 0x1b40438b5b04f6 0x22c46e989cb0842 0x104329888311e6))))) (q (q (q (q (w 0x128c0bf8eae817f 0xe7c3a78ccd066e 0x22c405f8c1b0192 0x194c425806d1ba6) (w 0x25404980870082 0x35443a740b38166 0xe7a05fcc1b073e 0x3aba064c06d010e)) (q (w 0x26340b0859b0a62 0x2a4371877b199a 0x4dc489896105fa 0x15c4460820b0ab2) (w 0xcdc6e6857d0f7e 0x238c13b83a1054e 0x2fc13d80c911e6 0x1b404380930166))) (q (q (w 0x104329884b1162 0x24e020865311e2 0x154c1cf812300f9 0x23cc45880870126) (w 0x2bd42a9408780da 0x2bc47384093873e 0x2a541c48f1d0a0e 0x31641f5882d0c7a)) (q (w 0x67c1cc874f0576 0x24c0ce819b0322 0x2d1c25b82cd1c4a 0x30a049cabf1562) (w 0xa343bd8dcd097a 0xc5c0f58ccd0e9e 0x67c476833105e6 0xfb40bc819d0336)))) (q (q (q (w 0xe7c2e989ed1986 0x24c134835106ae 0x22c45588abf0bea 0x21940368dd311e6) (w 0x24e0208653010e 0xc643118cb31a19 0x12bc04388650662 0x1c5c2cd85271636)) (q (w 0x319405081d3121a 0x1d3c2bc88831396 0x5e46e9819d033e 0x1efc0cd8ccd03e6) (w 0x15c446085590afa 0x194c47988b10126 0x96c55a40b38082 0xb5418c82e7062e))) (q (q (w 0x1b441285d30166 0x2c6c2a6808710ca 0x220c4e58c650142 0x6740cf874f0af2) (w 0x33340f985591ba6 0x1efc2b888c10336 0x22c447980930afa 0x2ce0bc80410ca6)) (q (w 0x1dec59984bb1b99 0xd2c7098cc30652 0x2c6c25780b31826 0x33343a780a103e6) (w 0x66c0cf8c650a9a 0x21c4328179033a 0x374c4e585790ab2 0x1efc2b888c11106)))))))) (q (q (q (q (q (q (q (w 0x22c447980930afa 0x28613480410ca6 0x12ec4a889df0b39 0x205454e8dcd11c6) (w 0xd343bd827b0576 0x2dc179832903d6 0xa9c19e8cc307da 0x2845d6839f146e)) (q (w 0x2194425806d04d2 0x374c2bc8559010e 0x22c404985711182 0x286020865311e6) (w 0x2fd42ec841d0c45 0x11bc69983311c4a 0xe7c19f800f18e6 0x15d444189cb0af2))) (q (q (w 0x2d1c47988b10126 0x219403680a11ba6 0x24e0208653010e 0x2cc4ed82cd1941) (w 0x2845a380930732 0x194c479808710ca 0x3892020c06d0082 0x15c42d4406d8b7e)) (q (w 0x2b044f740878442 0x9ea049c27b0ec2 0xf0c5d740a192aa 0x1f3c0f7876a8167) (w 0x267205bc7a90f62 0x2c0205fc74f0c9e 0x56406540c38822 0x32e1588c4c8193)))) (q (q (q (w 0x2ee206fc3b702c9 0x33f402a411383ee 0x1ee20a807a80ab 0x2b8a0a4c5bd15ad) (w 0x7f44cb414f89a6 0x5fe0f58e9682cb 0x2e1a0d4c2150369 0x7ec09541b584de)) (q (w 0x7062068eb08257 0x20d2090c1510241 0x103452c423d832e 0x90e0078ba2847f) (w 0x248207fc4bd01fd 0x7fc3a9425b8782 0x7e04e801e84fb 0x12a2140c9cb1bbd))) (q (q (w 0x36ba05cc4d50172 0x138c0e0428d8026 0x8f605e823c8383 0x3fa11fc411047d) (w 0x168c76540ff83f6 0xa7615a8a088523 0x7a12dc26904b5 0x24640ea401f8412)) (q (w 0x9ea155c09905fa 0x195c3a742c78152 0x220a16ac19313ce 0x3472174c8750cae) (w 0x1f32177c3c1077a 0x7c1c84303950a 0x132c606430585fa 0x234495816e860f))))) (q (q (q (q (w 0x2ff411584b68617 0xc8611985a8861f 0x13a2196c4f300ed 0x2764717433181de) (w 0x18f449e43398772 0x26941e5857f07de 0x1f9c11187828677 0x1e621a6c0a9013a)) (q (w 0xd621adce271cf2 0x2fc43aa435d94de 0xd761ae8ca686bf 0x1872176cd3705d9) (w 0x17f424186211c16 0xa841c543618106 0xe0679c886a8543 0x23da1ccc3030fc9))) (q (q (w 0xf06426886706ee 0x1f921b0c3611de9 0x259a207c7dd1d72 0x53474e441d9206) (w 0x10be49587668847 0x1f62218c143137d 0x38a474144339ade 0x22744508795114a)) (q (w 0x1f8405488a0888f 0x115e1be829688ab 0x17ca02fc31500bd 0x342a036c5ed00da) (w 0x218442b885d12d6 0x117e38b859c88bb 0x208a02bc0570221 0x1dd2088c50b120e)))) (q (q (q (w 0x37d43dc885d040e 0x219c25c885888c7 0x227465e88a488cf 0x1582236c6150972) (w 0x11be2cd859f096a 0x16a2238c2391b39 0x6444b844739db2 0x120665887c888fb)) (q (w 0x38a241c1910039 0x139411f40e3825a 0x28f456c423f9962 0x8fa242c5871a32) (w 0x20443e48add09aa 0x1f4c78c8746847f 0x121e0068013002e 0x1eec0f8833910c1))) (q (q (w 0x9b4133826b0fb6 0x397c62d44898b0e 0x35cc1e389c9062e 0x40c05680908943) (w 0x3514658829f0202 0x27241e384a10f26 0x161c6b98317042e 0x1202056c5830afe)) (q (w 0x7c40f680ad10ae 0x2b624485830afe 0x2b4250c7b50901 0x12242c1857f0b0e) (w 0x2b43e98480815b 0x2b62c1857f0912 0x37f2240c3c71671 0x319c6ad848983de)))))) (q (q (q (q (q (w 0x2dc4e48e5f0902 0x2b62c380ad1622 0xfa2240c48918cd 0x12041f4c3c7070e) (w 0x120605b8b11065e 0xe2458380571345 0x15fc2c3826504ce 0xfa46ad40578b06)) (q (w 0x2dc588832f0902 0x9a45df833a865f 0x121c05b8057065e 0x15e05685871622) (w 0x2b60ba835502dd 0xcbe13483cb0251 0x1e3c3d08e450141 0x7c442b40a18f26))) (q (q (w 0xf34094433b8f6a 0x20e40fd87688797 0x1f840f887c087d3 0x121e25e8e6c8903) (w 0x2b72244c2ff0c29 0x240c2fb40c38186 0x2d8a251c8670ed6 0xff42f944a786ae)) (q (w 0x3914254c2b50802 0x15c456885a6896b 0x12ee21b85b6896f 0x10dc21c894b0c2d) (w 0x3d3c0d280da8873 0x1ec40ea84c5034b 0x1a4434f87cf10ce 0x26340d244bf931a)))) (q (q (q (w 0x1e3a0d2c4c50d3e 0x13063c287990416 0x169a264c2030f71 0x215c436896b1db2) (w 0x1934267c85d0a82 0x136643484af0972 0xa5a26ec2bd15a5 0x21ac431878f19c2)) (q (w 0x8144bb8ed489cf 0x215c27381eb1d0a 0x203420b44e78f1e 0x2546e044e99652) (w 0x13f64b6886689e3 0xd9c01080610301 0x1b9436781d30212 0x19243a686b70d4e))) (q (q (w 0x25b4436862f1896 0x1fc442a859f095e 0x50c2c980c90a62 0x1b3c278836680c3) (w 0x13c60a186b70dca 0x33543b58bf31779 0x219c233895b08ca 0x12bc2ac85cb00c2)) (q (w 0x1d342cf859b0c96 0x195442d84f10e42 0x20e4435853105b6 0x1e3c2c980c919c2) (w 0x335404a85b080c3 0x119c32a885b0c52 0x18bc2e5886d12da 0x14c43a68a430c96))))) (q (q (q (q (w 0x13c625785930192 0x8404f84350a01 0x74c0af815d06ce 0x1adc35386e50d9e) (w 0x167c2cd847909e2 0x14c43f8885510be 0x860a185930192 0xd945218da30689)) (q (w 0x1b9449186cf0212 0x1c8438c86b70d4e 0x50c030827b0042 0x164c3f888550192) (w 0x20e4435878f0a62 0x3e6c195402199c2 0xa9c76440619b4a 0x1b1c00182a8813f))) (q (q (w 0x2b82001c6830d0a 0x173427e40c99e22 0x2df477a41098b96 0x1014570415f8bf6) (w 0x2aac32241d38fd2 0x1b446a48923077a 0x359453d85fb1f36 0x189c322440598fa)) (q (w 0x2c7221ac923158e 0x1b4439d8dd914d2 0x3cd42738161086a 0x21b4084840510ce) (w 0x10400e864d099e 0x21a44358a6110c2 0x216441c886304ee 0x11e654089e2880b)))) (q (q (q (w 0xae41728dd9012a 0x18442fa85ef054e 0x20e4431827714c2 0x314a273c01d0082) (w 0xb9423cc09508f2 0x219c53d82a70572 0x10d4368873b09ce 0x218c13b886b14c2)) (q (w 0x10420284af1072 0x21a4326886d003a 0x114c23c8994886b 0xa9c15c85ed05e6) (w 0x219c53d85fb191a 0x21b421a85cb0b9a 0x2984020801d0c9a 0x2164434886310d6))) (q (q (w 0x33e2202c405095e 0x195442d80410336 0x10d6434885710c2 0x10223cc19b0039) (w 0x216c273ca8d08ca 0x3144f28c710caa 0x10d624b8869086a 0x1dac48184bf0da9)) (q (w 0x25ac5488e0505ca 0x15f42b882a70bf6 0x27442f985ed0aaa 0x1504020864d08ca) (w 0x21a4530885710c2 0x25441c886304ee 0x6ac70144bf803a 0x7ac07780ed0a52))))))) (q (q (q (q (q (q (w 0x33847a9817510ba 0x217c42b886106d6 0x149c436886b10aa 0x42466788668357) (w 0x1ce40d580270b9a 0x1b544968693131a 0x2ec421582a705ca 0x240188029082e)) (q (w 0x21b406a8aed00f6 0x74326840514de 0x216406880410ca6 0x298442b8861097e) (w 0x25413b82db10d2 0x34643588631072 0x13646ec89530c21 0x219c2fa82a70b9a))) (q (q (w 0x153c7bc8b7b0be6 0x149c29284f30a96 0x101401a803110da 0x354020801d0c9a) (w 0x21a44358a6110b2 0x20e4431827705b6 0x107206ac0d100e2 0xa9c2fd80b5016e)) (q (w 0x21b42f985ed0fe6 0x1934232819d0322 0x21a45308041003a 0x1c40bc87cf012a) (w 0x21b2038c0d501a2 0x19342328a6b153e 0x7443488610082 0x12bc267407180e2)))) (q (q (q (w 0x3563088b1d01a3 0x1d7462780d10935 0x219c2e680d50e72 0x29842f78a7b0bea) (w 0x346436886310d6 0x14946a485491541 0x842338d6d1f36 0x126c20c84af099e)) (q (w 0xb9436a870f093e 0x11ac06882a71ba2 0x9dc42b886108a6 0x1014293801d10b2) (w 0x21a4326886d18d2 0x218c62980410f9e 0x352010c0711072 0x219c49685cd0e72))) (q (q (w 0xa9c2fa85fb05ca 0x21b401085f30bda 0x314c020801d0c9a 0x21ac530807110b2) (w 0x20e4431827710d2 0x1e3c298845c8043 0x21b40cd816100f6 0x173479a864d080a)) (q (w 0x21a4435885710ce 0x8441c886304ee 0x5ea038c54110b2 0x2a0420b8f791722) (w 0x66c2f682b900f6 0x21845698a7b0bf6 0x298437d802110ae 0x1934436801d00e2))))) (q (q (q (q (w 0x8421a88690082 0x1c65a6849a8043 0x3462f689b10be5 0x219c3be81fb0fc1) (w 0x4261f487cc81ab 0x215c3b5841b0b15 0x1ddc20d41ab90c2 0x7dc0fd875f0ede)) (q (w 0x29f402041ab8356 0x6246b3871e87d3 0x107604c8c18880b 0x10d644487e30efe) (w 0x5ba20ec2fd0839 0x27041af445d8a06 0x177c225897c86bf 0x142422e444b8bba))) (q (q (w 0x119e17f8ae488bb 0x12fe3cb86510f4d 0x47608e81191955 0x124624584910c49) (w 0x133e3f981f10e8d 0xf4e5b983d317d1 0x323a26ccd070bdd 0x298417642198432)) (q (w 0xbb615a8a7d0632 0x378a11fc231047d 0x13c60b18387076a 0x5141a280a305c9) (w 0xd9c1b182a7027e 0x32a4419827717d6 0x1a4c0208889101e 0x28ec3f140a38dca)))) (q (q (q (w 0x236435c88330152 0x2f0a09fc0951116 0xf9c1f1861f0bd2 0x28c229849b027e) (w 0x239c5308d091cca 0x21a442784f101ce 0xdac32583db0b96 0x1bd433086510082)) (q (w 0x248c38b875d0e42 0x23f432f859b0e32 0x88c3f140a38282 0xbb44198d530152) (w 0x23f43288095027e 0x10c209fc041092e 0x5e4524414586fa 0x23146b5816508a6))) (q (q (w 0x2cac38982390efe 0x740a287a302c6 0x35aa1a2c141109e 0x1dfc52488c508a6) (w 0x3c84111819b044e 0x222c13b83450fc6 0xd160a0884f003a 0x154292843d0661)) (q (w 0x3b1c08d86230b4a 0x2ec41d2803309ee 0xad417683191a7a 0x125c445834504f6) (w 0x298437d80cb11ce 0x2faa176c041003a 0x16742298721013e 0x125c0208e4113ea)))))) (q (q (q (q (q (w 0x3dec3e4409f8efe 0x6440e443318fd2 0x2e943e1808f076e 0x10404f85590ad2) (w 0x28a047c141003a 0x12bc07385a10a62 0x1f0c59b83890ad2 0xca41db8e6707e2)) (q (w 0xcc4462808f1716 0x7447e888b11b2 0x23e09f8141109e 0x1f8c1be83370b61) (w 0x64479080e7073e 0x15a43e1822b076e 0x74445813f05da 0x23f447d8141109e))) (q (q (w 0x34440b183ea813f 0x6441cb8b330c36 0x30bc2f680a70336 0x27c451846513a2) (w 0x298400e88d90196 0x15346a0409f8082 0x353c68b8d3306a2 0x1042fd801d0772)) (q (w 0x27c051c5fb0bda 0x27e462804114c2 0xfba051c0a30081 0x29c1cb8b330c36) (w 0x11944e88c2f0bda 0x20cc13b808f1146 0x236405180cb0d72 0x23ec473884f1116)))) (q (q (q (w 0x10400e8a610df6 0x9dc04c86a8811f 0x2fac65482a71066 0x298447381410082) (w 0xbb46f68ddc8147 0x114c23288a3027e 0x2b4447d81410146 0x7446c888b0082)) (q (w 0x1e8c0a1823b0efe 0x89c3f1884f0472 0xa02051c08f013e 0x228c20684af0136) (w 0x20ac1968077096e 0x2b443f1877f0146 0x23c04f82270476 0x222c46c8a610df6))) (q (q (w 0x1de0a0801d0082 0x1acc4918a131579 0xdf40a181d70d62 0x15c425b87a3095e) (w 0x7444588d90472 0x342447d8141109e 0x16a4020807711ea 0x222c46c8ad10ae2)) (q (w 0x1cda047c01d0082 0x79c0f28157032e 0x28e23c81e2813f 0x1cc5d8413f844e) (w 0x774018873705db 0x89c614809f027e 0x136469b8e72813f 0x776530813f856a))))) (q (q (q (q (w 0x72196c2271829 0x239a1a2c0411956 0x3d3c462438984ee 0x26342aa832d0ab2) (w 0x2436a845316d2 0x327418082e1132a 0x222c3bf8d1f1aa6 0x90c419807711ea)) (q (w 0x740a080410336 0x31240f1432d9146 0xf8e00e819b182a 0xcb400482a71845) (w 0x740cd8243193a 0x222c1f182230082 0x48c0628736865b 0x90c196834519f2))) (q (q (w 0x2364020801d0336 0x1a7406d432d9116 0xdbc359827500fe 0x16c45628a0f06f2) (w 0x8e43e187a30286 0x235c444880f0466 0x1fe0f58099109e 0x24e42ac8a9b0039)) (q (w 0x15642298b4886df 0x284445a85530aae 0x50c3d1822b0f86 0x7ac04c884f06de) (w 0x228c68f807f118a 0xcdc4198301068a 0x48c08f81050fc6 0x23ea03fc32d0efe)))) (q (q (q (w 0xdbe2d8810586fa 0x1fc1bcc07711e9 0xdbe1b7884e80ff 0x113402c829b07e1) (w 0x10202cc16d02e2 0x1e8c02c81630eae 0x26403f814106de 0x1f8c19b88330efe)) (q (w 0x46c08f8009065a 0x386c0b14059822a 0x38e4556407f846a 0x2b1203fc23500fe) (w 0x50c1a288a30282 0x50c1b286e30d22 0x16403f87a3020a 0x46c19e8123022a))) (q (q (w 0xcdc4278833023e 0x10202cc32d0fc6 0x1f0c73e88b519f2 0x1a44451877f045e) (w 0x1b8c04a80a90132 0x222c46c83650b62 0x4140f5884f0286 0xcdc427883307da)) (q (w 0xd2c5b4832d0fc6 0x1b5203fc059067e 0xc044858967034a 0xa9c1bc81a58132) (w 0x8ac3bf87c31762 0xfb40a087e3046a 0x1fc3d18b39118a 0xd2c5b4832d1066))))))))) (q (q (q (q (q (q (q (w 0xd9203fc059067e 0x2d7c358868d020a 0x3902082c84f0286 0x1c5c2ce84af1b06) (w 0x37cc47e890d0ad2 0x8d4462877f0176 0xfb408287a31672 0xcb43f183371066)) (q (w 0x16419f834b16d2 0x1f0c053804102f2 0x50403f801d0322 0x2d7c1be89c280ff) (w 0x1fc1f540bb8286 0x1645b4833f0696 0x228c2578d8280b3 0x1fe2b48cb90b3a))) (q (q (w 0x8e41f685991ccd 0x740a0807f118a 0x1fe47e804109e2 0x23140d282350efd) (w 0xee423882a707da 0x29c0a0807f104a 0x2364020801d09e2 0x243438b80591116)) (q (w 0xc3c1ce407f9066 0x4161db805911b2 0x20cc153890b06f1 0x1fe03f83788457) (w 0x2c8c3bf822b074a 0x1641da8e6702c6 0x4143e186b30da6 0x8ac03f839e8457)))) (q (q (q (w 0x1fe08287c300b2 0x58c1f68b231ccd 0x37ca082c2351c36 0x5046f9422b83de) (w 0x20cc03f81050efe 0xedc187839a845f 0x9345638d3a8537 0x1dc32786d111ea)) (q (w 0x213c473827705ca 0x1c9c3bf809911f6 0x1fc1d28f6d054e 0x2640a0829b0f86) (w 0x222440781050efe 0x23f4427883311b2 0x164117817913ba 0x61c2788a4480ff))) (q (q (w 0x1cdc0a581e70052 0x87c4eb89af032e 0xfba082c07f0fc6 0x8be02c839d1c96) (w 0xed473381630099 0x1cdc082822f043e 0x275c4d78187032e 0x13603f87e3043e)) (q (w 0xbdc17d83430005 0x283c354836906ce 0x1ac434688d7101e 0x1042f0838903ae) (w 0xe3d1884f0286 0x20cc001809f0fc5 0x42c125407f809a 0xb840ae836505ee))))) (q (q (q (q (w 0x4c434986a70dca 0xa1c62585690e42 0xe9473388fd054e 0x66c58187c313ba) (w 0x2314298801d16a2 0x213c47d837d00fe 0xc3f187a300b2 0x1fe47a8833009a)) (q (w 0x18b432e8d4f11f9 0x13144fe89310bea 0x28c111877f0602 0x231447d837d0a62) (w 0x1f8c03f813b013e 0x1343d1884f0006 0xe0a0883311ea 0x79467c82231aa5))) (q (q (w 0x2364020801d0336 0xc41980951116 0x10448e8ef0809b 0x29c53c804080ff) (w 0x228c00e807f13ba 0x1f8c04c80a90efe 0x20cc0018095009a 0xc7a001c07700b2)) (q (w 0x65439b404d864a 0x1cdc0cc89cc80b3 0x39d203fc959032a 0x27e6c18ec308ca) (w 0x21a410883e11065 0x39d2051c5310006 0x2a0a082c4651b06 0x379447e85fb1da6)))) (q (q (q (w 0x23f2085c0410ab2 0x18b41d386611996 0x1040858131179a 0xe1429880a311ea) (w 0xc43487a30422 0x42e0a18ac48147 0xb8a051c0a311f5 0x2b820aec0950712)) (q (w 0x740b1c46514ae 0x222c46c85270b4e 0x65605188c509a6 0xcac00e81631f25) (w 0x21fc2e585ff1b52 0x248c47d81950c96 0x222c46c83910dde 0x1e8c3bf820d1066))) (q (q (w 0x2314269800310d2 0x21a43d182d10146 0xb4443441638006 0x6662fa8a4e832b) (w 0x7450984650912 0x23d40ca83910de2 0x1dfc106883302c6 0x58e00188690f46)) (q (w 0x116c38386cd0551 0x36c0338477057e 0x1a742a082e10936 0x1bc400e892d0eba) (w 0xbf42f083910dd6 0xb44419800310d2 0x20cc0b188a31aa6 0x21a43d1877f041a)))))) (q (q (q (q (q (w 0xb443d140678006 0x213a06dc00310d2 0xbf400e8cd502ba 0x1bac4968067095e) (w 0x1e8c10680db0722 0x1dfc419800310d2 0xb8c573884e80cf 0x1bac49680671aa6)) (q (w 0xbf410680db0722 0xc43488330efe 0x66c7a240678f46 0x213c08587e3044a) (w 0xf7c00e86eb121a 0x1e8c00188691116 0x20cc03380a3118a 0x369c21f897c81b7))) (q (q (w 0x139411280b9162e 0x254089884e82bb 0x13944be85ab124a 0x23640ae87e310d2) (w 0x1e8c04b88b482c7 0x36a204bc7e3121a 0x2bbc57080ed0882 0x1394445809719aa)) (q (w 0x8c43e188d902ba 0x25e03380a3118a 0x228c3758163029e 0x50446c80db07be) (w 0x19c00188690f46 0x7206dc0a3118a 0x2bfc3758097020a 0x21a40a082310f86)))) (q (q (q (w 0xbcc6d288fd0006 0x231475284e501b6 0x25f204bc0670146 0x139444580971eee) (w 0xbcc05188c500ce 0x3d2c2d5409781b6 0x222c46c8f4c82bb 0x213a0b1c0a3118a)) (q (w 0x42e375890d0216 0x8c43f187c315fe 0x25c4518163044a 0x36c1798da511fa) (w 0x23140a0883309ca 0xc43487a30146 0x42c4aa409780ce 0x504419809711ea))) (q (q (w 0x36e00188690f46 0x30b44f88b6d0e6d 0x19c06d87e3044a 0x36e05188c5003a) (w 0x2e404a81130fc5 0x13542328cd5109e 0xbfc00e80db1146 0x2314419809711ea)) (q (w 0xc43487a30146 0x21a43d182d100ce 0x3e82033c0410006 0x228c257849b08a6) (w 0x14e455d85a71992 0x1f8c20e87110132 0x203c44488d70442 0x8dc3bf800310d2))))) (q (q (q (q (w 0x19c46c888b03a6 0x25e419801d0282 0x95c15f804501b1 0x1a0436486970552) (w 0x5f434e8005800a 0x27bc3788025021a 0xf744ba8a470556 0x15c421588fd075e)) (q (w 0x26417e809715c2 0x8dc3e187e30efe 0x203c0e9841b0442 0x20cc44588d91112) (w 0x19c0ac800310d2 0x740a080410bc2 0x4340be8004808b 0x25d41558093004a))) (q (q (w 0x1617f80991216 0x143f1819b130d 0x1bac378892d0d3a 0x1f0c3bf8185075e) (w 0x2b842b9842b1e22 0x222c46c8889101e 0x1042f0806702b2 0x11447a801d0282)) (q (w 0x23f4419800310d2 0x1421d80dc8127 0x1bac378892d0d3a 0x1d0c0c283af0c2e) (w 0x1f8c21a87c30132 0x1dfc110822d095e 0x24c6d085a90b4e 0x235c444880f11fa)))) (q (q (q (w 0x50402085e102b2 0x236444580670a72 0x21a402288f505fe 0x19c2002c8330006) (w 0x228c2fa872d1782 0x12bc3a1818f0912 0x21c2d387e3086a 0x1432d8f530ae2)) (q (w 0x203c02288f505fe 0xc434883311ae 0x14e400e81410082 0x1646c888b00ce) (w 0x9f42ac8569031d 0x235c444880f0972 0x21a417f8005118a 0x29aa022c8330006))) (q (q (w 0x11c05a845d0072 0x2fcc08287370996 0x222c46c8ba51282 0x10400e846500ce) (w 0x29c2738736810f 0x33e421380a68127 0x7444588d914d6 0x25e02288a30082)) (q (w 0x25c05a80af0125 0x11600e80451146 0x102c2be8a6116c1 0x23642328b6b010e) (w 0x8a400e80411116 0x20a4627408780ce 0x1d413e87110ab2 0x64404388a30152))))))) (q (q (q (q (q (q (w 0x203c00e80450f86 0x50446288d71112 0x21a417f860f000a 0x712022c8330006) (w 0x5bc66080e10aee 0x315a043c229025a 0x105c01a808b0382 0x11c76f81010206)) (q (w 0xd6114888b11b2 0x13a42fd80871491 0x298457985ed014e 0x11946c18737023a) (w 0x222c46c8ea519aa 0x10400e8067000a 0x72043c04511ea 0xb2401a4093951e))) (q (q (w 0x8a44958175015a 0x155c52485550a0a 0x11c002888b11b2 0x19042cd403580ce) (w 0x1bac38b866707b6 0x24342b483af0eb2 0x6440ea87c30d5e 0x24c39b803502f2)) (q (w 0x391c2f985ed0bea 0x21a40028141118a 0x21c45180a90006 0x10453086fb1066) (w 0x23f402288f5003a 0x1eac20c8a28806b 0x222c46c81790a9e 0x20cc05480670282)))) (q (q (q (w 0x740208a610df6 0x24e229804511ea 0x172c172810f0da1 0x9dc5d88451054e) (w 0x14944278b0f06ee 0x24ac00188691066 0x25e445806711b2 0x109456b8dd11761)) (q (w 0x1cdc47388d9012e 0x12c42e885c2812f 0x11bc2ce824d0a52 0x2c8434584030dee) (w 0xbd417c8bd917a6 0x1bd403a87170756 0x203c24f87110eba 0x50446288d71112))) (q (q (w 0x17840018869000a 0x28e41980a90082 0x2c3c27b8053012d 0x28a04bc06711b2) (w 0x149420c849f0e56 0x11ac049892b012e 0x236447e803508a6 0x2a42f080671116)) (q (w 0x239c41980871146 0x740208a610df6 0xcca01ac04511ea 0x38240a4844f077a) (w 0x2b4c2fd896d14f6 0x236401a8da51f36 0x298437d80671116 0x11447a801d0082))))) (q (q (q (q (w 0x1cdc2358e46806b 0x298401a8153029a 0xd6020801d00ce 0x21e14085751b55) (w 0x236466784f30039 0x11447a80351116 0x114c2ac8a348127 0x117a04bc5570aa6)) (q (w 0x7543e1890d0ad2 0x24c04b81790322 0x228c054808711fa 0x12bc26b8ccf09c6) (w 0x20cc44588d9006a 0x23d40028141118a 0xd600e8041008a 0x114c38b8e3b0aa1))) (q (q (w 0x5e40ea8765121a 0x158c0e54045812e 0x178446b88890ad2 0x21e00e85410082) (w 0x11d201ac03511f5 0x167435e842d09f6 0x1c846b8849d0b3e 0x3e3c451841d0e22)) (q (w 0x235c444880f0cb6 0x504462888b11b2 0x2640018869000a 0x150441980350efe) (w 0x394a049c5e1095e 0x25d41558a47004a 0x16742b4866513de 0x26417e841d0e42)))) (q (q (q (w 0x203c049802591fa 0x231441988d71112 0x1400188690282 0x12bc2a080350efe) (w 0x119453080d08127 0x12bc04988f509da 0xc43482fd000a 0x20cc01a877f0132)) (q (w 0xb040d240938082 0x198c23f85b70ad6 0x3d3c244843909f6 0x26417e84c515d6) (w 0x1841678676812f 0x156401285fb1b4a 0x25c47a80930b3a 0x203c20e87210e86))) (q (q (w 0x1dfc02085e10a82 0x144628141006a 0x235c419800310d2 0x246c5f540259112) (w 0x390466a84651b06 0x73c00288c5004a 0x740498041006a 0xd62a0801c804b)) (q (w 0x87463b8c2d00b1 0x16601287e300ce 0x1f8c033819b1301 0x18601a88b5004a) (w 0x23ec42783ad06e1 0x7c2f083dd0d7e 0x22244078041060a 0x504462815911ae)))))) (q (q (q (q (q (w 0x1dfc17e8067000a 0xc43488b500b2 0x1f0c01a88a31066 0x943f18061042a) (w 0x3bb439b406180ce 0x1e4639819b0296 0x943f18067074e 0x6643ad407988ca)) (q (w 0x3e3c23288f500f2 0x222c46c80610082 0xbf447e84af0282 0xd445a80590efe) (w 0xd6419800310d2 0xebc3e182151d21 0xc434888b074e 0x18601287e300ce))) (q (q (w 0x943f18f1f00cd 0x1c84144877e80f3 0x15a400e859d00b2 0x231441980790f86) (w 0xc43480050282 0xd40308035095e 0x24e27b8caa806b 0x33546c181db0e6e)) (q (w 0x1674720846900fe 0xf74379898d0082 0x20cc02c877f05fa 0x19c00188690282) (w 0x18401a80250fc6 0x231403c87c30ad2 0x228a012c01d000a 0x10dc2b5801f013e)))) (q (q (q (w 0x2bac23f855909f6 0x13143ad8f4f0c2e 0x26340208a2d11ea 0xf7437886f31426) (w 0x150402c877f05fa 0x20cc46b8889003a 0x504462806702b2 0xd40018869000a)) (q (w 0x12ea00fc02511fa 0x122430b84fb058a 0x1c843a18f4f15d6 0x3e0a030c4c505fa) (w 0x1bd441980030282 0x178451688f500c2 0x140a088c51112 0x9447e801f006a))) (q (q (w 0xc43480590efe 0xe00e80411066 0x2fa2002c64311f5 0x7e1d3800308f2) (w 0x1d0c13883731b09 0x1dfc30982f1109e 0x228c34180ff0b9e 0x17d423283a9075a)) (q (w 0x5e405387c3066e 0x684654865905e6 0x34945f48be1073a 0x222c46b880f056a) (w 0xc32d83a70bc2 0x328a012c01d0a82 0xad46548b4704b2 0xe9c0128869006b))))) (q (q (q (q (w 0x239c00f87e311ea 0x253200fc00314c2 0x3c5d8402588f6 0x18660d800280b3) (w 0x23d2033c3dd10d1 0xc44a740798636 0x4645b9407f806e 0x1fc4458737182e)) (q (w 0x3e6403080978006 0x19a030c041012e 0x2c22033c2f30632 0xef409e4097856a) (w 0x28e6cd8a82813f 0x315a033c0670005 0x2be001830d0626 0x222c0ee83b91a49))) (q (q (w 0x1de02080770006 0x107c011800108b5 0x275403187010e0a 0x2c8429485670dfa) (w 0x284c4c6859f0b3a 0x1bac37886f30eba 0x2bd465540018972 0x1b7a011c01d0082)) (q (w 0xcdc427896106ee 0xe9c1758b7304e2 0x222c69282b51a7a 0xc020801d0282) (w 0x18e03b886911f6 0xc72084b900f1 0x198c0604077892e 0xf743ad88fd0de6)))) (q (q (q (w 0x2bc62a88f5077a 0x50400180d70636 0x1e61d3806305e6 0xb3c13283b30669) (w 0x1d746c089e8815f 0x2543ad80050bea 0x315c188835910d2 0x504001860f015e)) (q (w 0xb3c1d382f30082 0x16031807700f2 0xeec47e8def0b39 0x1bcc62b809f131a) (w 0x1447a8067062a 0xe9c0a0800300ee 0x2fb2002c063059e 0x7400288a308ca))) (q (q (w 0x21a002c0030082 0x27e42dc8567085a 0x1f8c0bc814102ca 0x6443e182b5192e) (w 0xc020800517d2 0x19e0318077003a 0xbc4138813711f5 0x504001877f18aa)) (w 0x3bc2f30082 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3579438404525023410699940886058037714115362845),(1,1425522),(2,12684509281),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,218),(15,1139542662891585597),(16,12885426223),(17,113811534536858),(18,2515288693821595278891962281033762),(19,130568453148416927244681254),(25,128104917229738),(26,626470204098566931124204200094),(31,62871263855890825760309384),(32,234),(33,16443482301),(34,542281209391555010140188172302),(38,596756016009261034817843634345),(42,1085489020795371696),(43,626470203729609513507920936993),(44,11409768587),(45,70428083376767420421308561),(47,8892357563211104788655),(48,1237106),(49,1441906),(51,62678672990225),(53,544755279439118145865691332752),(54,1058470170803470504),(55,14094516383),(56,7464753749122787689680939686420494),(58,71946493708433412669367604883407241247),(59,6530755450718730469392),(61,1139531116543754394),(62,139102986330258),(63,129204361552007),(64,931039112868091517959456620582),(65,129207784546474),(66,12322780866295170981919),(71,9335065917323714224142),(73,1058466322848104595),(75,134705946468527),(80,792354169362654743024508338200),(81,5132053817309495511269981197672624),(82,747788326878469900157426458666),(83,120406926213234),(86,7969808679346279465096),(89,139102919213213),(91,864778000343892001),(93,36572035410387666330664985),(95,1135035758756839558),(97,72846451646456524242100418),(100,68917073748282959448973457),(101,132506923581613),(104,581900130225930512271197724686),(105,1008911880251703329),(106,8855301933380123099169),(111,869289296619839612),(113,6936696433977102327948),(115,16912678936),(116,139103322087597),(117,114910240563337),(120,9335137998015148032176),(122,8855301933373747224606),(130,71032509456154577712791666),(131,42041724009302600604600965231117008928),(132,864777999537848353),(136,72846340947973834647601346),(137,2398324453952106733582),(142,1058466322848080019),(144,65289742819552418518474886),(146,64383048328715367900954771),(147,873791246241448070),(148,869298094256423064),(149,31132238202052500856758289),(152,36574286124867380446691360),(159,1135039063265132719),(160,933921),(162,299605367821352953635194265625),(164,132506990543048),(167,8892389114799862808783),(173,8855365002462174257199),(174,8892344067806392090784),(175,76473450479738995382894798),(176,120407194804369),(181,87971601694859),(187,8412584595705744941216),(189,8154447287658896474262),(191,8301750991282158182433),(192,222849155601896803509655912454),(193,711624821519540239),(208,129758144512175),(210,279803767063804708592002768913),(212,8154366191526435037320),(213,72846082531392026856136735),(214,53801368229771473083162638),(217,13960241230),(218,8412526041763293757582),(220,4624936620792319960538468557439124),(221,995393385593544859),(223,297137347494756763937762803746),(224,596752388456989396940082192529),(232,1053962723153789075),(239,1080962878159519856),(267,1013416031379906705),(268,106113543676051),(269,1139534415279677597),(277,10551749296388726538257),(286,1026919682832326795),(287,1026944423119003793),(289,129203287834763),(295,873790146729820294),(296,873792345753075846),(297,873796743799586950),(298,124804368777350),(301,16980058285),(302,344405636788809801952244641251951434383532),(303,873793445264703622),(304,873797843311214726),(305,123705729720470),(311,107214464712872),(313,2089335797133173826439968242941962),(316,13893132430),(317,1425454),(318,18777373921610477701906416211834716191),(319,139099630723229),(320,344403642764237293596977221545534171635726),(321,11678318759),(322,11275657350),(325,932325396946477086),(326,8670996659618042208395),(328,9335079445721696051394),(330,101716571013289),(331,299615645461932311582263738393),(334,9298217483318605488282),(336,128105991053492),(337,15637733510),(340,1342130966025822218),(342,1139539913509036205),(347,1058470171944280203),(349,1053937981860438154),(350,139104395944141),(353,12080988221),(355,95662813470735),(357,1053940181017772170),(362,1053929734382108806),(364,130302598029450),(366,3288653839),(372,15705260227),(374,84672194404491),(375,139103456174248),(385,864777997994369054),(387,8412670174545031864455),(389,37886933063521479356941617020387041416),(399,596756016009261034817843495081),(400,1013430876934512797),(407,1139516820207960216),(408,72846193360509345704984736),(412,1139516820677820584),(413,878307490922766367),(415,12081062034),(418,14094557338),(420,869282149592932502),(422,76169447804081804922970127),(428,129204361699470),(429,8264852999535111446559),(430,8670987648019868278953),(431,1139531664017686696),(432,626470506330030860124707995828),(445,113810125070481),(448,1008911880251441185),(454,12886417560),(460,105563719933982),(472,307039355139001662269479469084),(480,131954281152569),(484,129203958825006),(485,9334921794991900827800),(488,76472675437228434505547921),(489,76170997470223628762316954),(492,11806425149670160793647),(500,11812593806),(514,986376289995956359),(519,594258977035063860716175097886),(525,8892357587951122882713),(529,6789108968389117878408),(532,113263121064070),(535,564562320288991114303527608456),(537,8265069173412978876431),(547,594273484144939775810951569440),(549,1049462422128361632),(554,8855364983772758269967),(555,299615645461932311582196629529),(556,139102919409821),(558,7859263322892843270280),(561,1008911880117420065),(563,279805884528870633537433624608),(564,1058460275534192779),(566,13577731441903123832880),(569,9335110970919288848544),(572,1302683),(574,8412728727937257570461),(576,8855148809891133005857),(577,1286299),(578,5132056289260196125301374752891025),(579,13577312604387052888081),(583,15101304989),(584,1085495068377850032),(585,864778000343957537),(592,564568667813825037793311727644),(593,7464521003396424265348751385165871),(595,139102986379445),(596,15772180655),(601,123314603015258981840576578),(602,11806974649298175066144),(603,76473229087284363586568386),(607,138553096077336),(608,8265006121922442043416),(612,8264843959344669401113),(615,58034195383254618657267743),(616,120960977551519),(620,9298240006267967348906),(622,76473450479740094760296642),(627,120410416038035),(628,71032804604064704868483266),(631,1008923428546789520),(636,119860996235410),(673,1139540461050290322),(690,103366240977043),(699,8412710713539151020189),(701,9298240006267967611082),(745,1053945678844510380),(749,16108036296),(750,16108036264),(764,8412728714190879137937),(774,1135039063399170220),(797,51684530623402246461054990),(799,87421711687819),(822,123709555318944),(828,9335115471769533120691),(830,14351864145614343323654),(831,986394431937814670),(833,14315123789751604543522),(835,14942159955973048975366),(838,3449143),(839,34155991687204313848217632),(840,3514655),(841,3547439),(842,91582698169463164836765710),(845,1085497266461343889),(852,14206428078128464511811598),(858,123158187999289),(859,3547423),(860,72846451628423431887118496),(864,96768768688296),(871,10551974489564368805902),(873,3481903),(875,34155991687194967395319822),(877,1008893188419747873),(882,3547447),(884,80273610948675),(890,3547457),(893,1085496717980950733),(902,3481935),(903,3514703),(905,1085473625417654417),(906,711649014735487006),(910,34156139369260889183739936),(913,24181431311140196295327761),(914,80273610948710),(916,3383655),(922,96722736412619043062005792),(927,1080944184179867760),(930,13208413754460270772294),(931,702641815480746012),(933,80273610948728),(938,1026919683100868776),(941,34156139261156903793066016),(942,3383631),(947,7969714102104837218440),(952,7600923336367873310753),(960,684626312023171088),(964,684627416971264024),(981,23879015370781403396653070),(982,310374242490502703344517289643383903584392),(996,8412728721890614984864),(997,8043753310218397859986),(1007,8634085138376321482785),(1012,8892357587952868016288),(1013,123709823779017),(1015,80273610948662),(1017,864771402066083904),(1019,106114483200145),(1021,927821796849270862),(1025,1008886590141939808),(1026,9335079445721964552386),(1030,1058466323519627465),(1032,123708816728209),(1036,1135006073687965820),(1042,139101174382762),(1043,76473229087284363116740802),(1048,93700606240982004757176370),(1051,1139516820946133137),(1126,98967590600806),(1134,810742502201499705),(1136,869296444452053116),(1148,138554572169328),(1151,16912416883),(1153,1080969473349263407),(1154,12322934001327489499206),(1155,1026942225639678146),(1157,11142342353119804121105),(1158,3383583),(1160,2398346975798534291481),(1161,299601136580997818180438376462),(1162,123155503693913),(1163,2629935),(1167,19647110820264355939172366),(1169,3449209),(1172,36574286196933771584536624),(1173,1026940025743884441),(1174,3383599),(1181,986402128519151755),(1183,120408470012063),(1184,1058466873409683663),(1186,1026940026280878283),(1191,129204361674894),(1192,11142297321521979711530),(1193,3023151),(1194,11806425149669892284448),(1196,932333094467477639),(1198,1008911880251637793),(1199,1013406134097330321),(1202,72846193301955953345216706),(1203,14508844018487257410519054),(1206,1139543212648366288),(1207,76472675527300427052957836),(1208,68917073739262014017216666),(1209,1139543212648317130),(1212,34155069322960886986653713),(1214,1085491219751624864),(1215,139100167577754),(1216,87971601793177),(1217,123705729687694),(1218,106115490054193),(1220,7416311780993062305928),(1221,6973580914923319853086),(1222,3514721),(1223,279803768724178326555694850080),(1225,76473450448213247899746464),(1229,86322065752154),(1230,1134987379708313724),(1232,76472970819346635487969433),(1233,9335079445721964413122),(1234,1139531664957218976),(1241,14765744323),(1246,1292563332980850710),(1247,195611453197918226425913270294),(1248,16980418780),(1251,869290946961080477),(1253,9335079443522806939842),(1255,113810192195723),(1256,9298217484421070184602),(1257,932341891634380959),(1258,14315123807345938333762),(1259,87971601784979),(1262,139101174382746),(1265,120407194779790),(1267,87421577379930),(1271,19647258394225192422604814),(1272,120407261962387),(1273,29319698112943136232964110),(1275,1693415588204314678),(1279,106114818744474),(1280,995414278193504406),(1282,13208413754460270542886),(1283,19647110820264355939139598),(1286,116560246309013),(1289,3481969),(1295,12416565415),(1297,14497112214),(1303,93698687540876768562208806),(1304,113813010628743),(1305,65289669010057027776749704),(1307,12416622746),(1308,106113543643278),(1310,123709823721632),(1311,927828394320977935),(1315,19647258394225192691040270),(1316,76170591763467142023053466),(1317,105563317280823),(1318,1139541012685078682),(1320,120960977617055),(1322,118761349890119),(1325,13872496542762075086873),(1326,9334921783996314689660),(1327,13208332681418425950255),(1328,227),(1330,986399379740115086),(1331,129207784136843),(1333,1058466322848465038),(1334,8264857500385557954656),(1336,120410080493719),(1338,96718529974000387191210001),(1340,1058466322848006279),(1341,1139543212648317098),(1347,9335110971469111836861),(1348,34155991763780352463994912),(1349,76472970792326687528386754),(1351,14698496147),(1354,16443449524),(1355,19647258430258388293386262),(1356,8412661165696778182803),(1357,120960977617043),(1362,96218878525582),(1364,16443408563),(1368,139104060408001),(1369,7637740263871517638790),(1371,14698438810),(1372,1013416029702013078),(1373,1085491220020134095),(1375,139104597278913),(1377,8855301948225745174700),(1379,3449191),(1380,1058469622188712090),(1382,68008718901850589315121288),(1384,8670996659068286476482),(1385,76473450479740094625972418),(1386,120407194755214),(1388,9039931536143424225474),(1389,1103501219409182857),(1390,1026944424662892738),(1392,8412728729038447247554),(1394,34155991763778153507848224),(1396,1013397337668722827),(1398,1139539913039519898),(1402,14161445043),(1403,8634062630277010899082),(1404,1013430876196315281),(1406,87421510336647),(1409,120409141166239),(1411,8412728726838417309849),(1413,29319698112917294823981078),(1414,34156139369251542462447686),(1415,68916557171886655438127242),(1416,711654513233231905),(1417,1139539913509396685),(1418,1139539913509298381),(1420,87421443252366),(1421,29319845686869884500394006),(1422,13577312604388730871887),(1426,1139543212648243401),(1427,1139516820946149533),(1429,106115221397657),(1432,139103993299117),(1437,34156139369260888311283782),(1438,111225344855148633803726895),(1440,139104395952333),(1441,139104597278901),(1443,12617941162),(1455,10551785325185745502233),(1456,9298240006267967471818),(1458,716158662817660982),(1459,7158129430352400441490),(1460,12685041810),(1461,71032804604059206840500381),(1462,87971601719431),(1464,10201079865),(1465,129204563075226),(1467,76171182131347190535807180),(1468,1139543212648267957),(1469,139104060408020),(1471,9335079443521531822237),(1474,139104060408025),(1476,134704403021978),(1478,153824247165813226898073070772647151149090),(1479,34156139369260888915304480),(1480,132506990485703),(1483,720663361889706126),(1486,9335115480016877224091),(1490,129207382007947),(1494,139101174317210),(1496,11409768594),(1497,1067482317927432338),(1505,12617982122),(1507,8412701696994047139994),(1508,87421510377614),(1510,4464548965583463874585),(1511,1445681871819456526),(1512,1008927827197239452),(1515,8412728729037172129949),(1517,120410617757855),(1518,12148097178),(1519,98967590600758),(1520,139102919147677),(1521,1085473624813813926),(1522,792729753027223687),(1523,1085463728873529489),(1524,129205234163866),(1525,15772237994),(1526,15772237999),(1527,96216798027910),(1529,120960977551507),(1530,8892357570357997478059),(1532,8670987648019868237962),(1533,106114214731921),(1534,106115020071065),(1536,869295895300276381),(1537,869295894964723857),(1538,12617859219),(1539,869296444452053046),(1540,10551947455322220896270),(1541,16443400372),(1543,76472970792326687394119834),(1544,9335119975916701565082),(1545,16443138194),(1547,873796744135131270),(1548,71946493676246668789299004826024402958),(1549,11745312907),(1550,7158124910807975280774),(1553,106114281848978),(1554,1135039063399309484),(1556,10738720915),(1557,87421308977176),(1558,986376289995858059),(1559,1058470171944542378),(1561,19647258394225192691089440),(1563,9298240006267967193242),(1565,123151745146919),(1567,564568668145920500156685615261),(1570,34155733468823776722681870),(1571,13356040359),(1575,12322934001327489499150),(1577,7600923336362504347663),(1582,788217906391621767),(1587,810742502202261534),(1588,16980467885),(1589,864790096045736000),(1590,7084337941660231131200),(1593,120410080772243),(1594,12416622762),(1595,87421443252359),(1598,139103993348269),(1607,87971601817747),(1608,8301958174457740894356),(1609,96217939001479),(1611,120409141100703),(1612,109412078534791),(1613,103366509412498),(1614,4178656753193337445729113929236614),(1617,9335133471322622255264),(1618,139100369076394),(1619,8670987648019868278922),(1620,129207784521903),(1621,1058466323049865370),(1624,8412728724089973784721),(1629,1013431425616298014),(1630,13577348635934797389872),(1631,111225640025577860217970735),(1632,65289410557456870878118033),(1633,139101174431920),(1636,72846193360509896266252482),(1637,1139544862318485692),(1639,8892357580805304238225),(1640,120960977617053),(1642,1058466322915647630),(1644,5829855740962542395422),(1646,123709823844433),(1647,941344690761965702),(1648,12886147129),(1650,1080977166776803382),(1652,869293696008462390),(1653,8412728729038447386818),(1654,65288783476248604570755208),(1655,927828388281180175),(1657,716156463526002742),(1659,9298167905236373741599),(1660,71032804604059206437519502),(1661,9298086833846011830353),(1663,7084252339176946802713),(1664,58336611359628461123166238),(1665,138546787524713),(1666,139104395993293),(1673,12617703571),(1674,54408192786748712834834463),(1675,1139543212648267969),(1676,1139534415279661201),(1679,927820695726858321),(1681,13872496542763753201720),(1682,1058452577677869231),(1684,138554573152451),(1686,76472970819351583290286225),(1687,120960977551517),(1689,139104060145844),(1692,8855148803289835233310),(1694,8080547699381262172315),(1696,139100369076378),(1698,810742502202212376),(1700,1026919682631098536),(1701,113254932537383),(1703,139104597409985),(1706,1008905284121591904),(1707,702645114417979425),(1708,1008893188151312417),(1709,810742502202146832),(1710,8053448743),(1712,869298093987979409),(1716,11806425149670160719904),(1717,29319845682389375690997777),(1718,873792346222944394),(1720,12322861933837510909966),(1721,869298093920878737),(1724,1139539913039274141),(1726,626470506330030859575153508546),(1727,1058466873409659027),(1729,1058466322915647623),(1733,1085496716705767594),(1734,1062978719374221482),(1735,1013428677307007121),(1736,68917073725751215135105169),(1738,1085495067035623600),(1739,117570471175457090184601610),(1744,8412728728487013326993),(1746,1139543212648169648),(1747,1085491220019667089),(1750,14508844018487257410486286),(1755,66497856833787026402869393),(1756,85766269509660),(1759,5350195369497797992497),(1764,8892357563211104788625),(1767,1139534414742790297),(1768,130305953980587),(1776,123314123386407213708361757),(1780,76472675473257231524511897),(1784,1008892638596743264),(1787,8154420235271450837128),(1789,113254932684857),(1791,626468692683038006252437831874),(1792,1396214294466838550),(1794,1008911880251736097),(1795,7084265881866364264481),(1798,139104395731117),(1800,8855148809893817745441),(1802,9298167906338033598497),(1803,1080963428250927248),(1804,8670956114573656211590),(1807,711652310518341665),(1811,711654513232846881),(1812,927825092632322126),(1814,106114483216529),(1816,1139516820207952017),(1817,864757656492777536),(1818,1134990677303369817),(1825,279803768576604378913216659487),(1826,96722736412679516805595168),(1830,71032730740514567887077510),(1831,1135006073687965811),(1832,1058455325584441479),(1834,927820696128970767),(1835,120409476710557),(1836,1139534415481471184),(1837,1139536063003615389),(1838,67705712670180088998838368),(1841,9297870667660967288857),(1844,68917073689727917956006041),(1845,113262583201849),(1851,2064504),(1853,1080943082251624495),(1856,134703060820136),(1857,299615645461891771488432029721),(1859,1008911879848984609),(1865,440758341246273838331061338126),(1868,7084261378266736893985),(1871,1139531116342124698),(1872,864777996719628321),(1873,58034269170230913495998497),(1875,114912791158918),(1882,581900130890490747562029564038),(1883,1008889889078911009),(1887,72846488553454369890631824),(1888,128106930692230),(1890,34154552733070276633559054),(1891,14765744275),(1896,44131105699797613446176793),(1899,9298023790048297885727),(1900,9335110970919289036994),(1905,8634062628074497925258),(1906,972892981723054215),(1907,515044717463179285298995609736),(1908,123709823377561),(1909,123705729622155),(1910,932332544376094855),(1911,113810125045895),(1913,534854175943384603354314457224),(1915,1058470171273437386),(1916,120960977158295),(1917,66496823744058005826723980),(1920,79167991635984),(1921,1013428676904624273),(1922,995394484165582994),(1923,878307482668359705),(1925,113263121064073),(1926,8265123235304366096417),(1928,123708548259985),(1929,16175112241),(1930,16926990787607296603275286),(1931,1139543212648112304),(1933,1441235448004739104),(1935,10671595673),(1936,106665581207709),(1938,873794546454118534),(1939,106114281873562),(1942,131948911910951),(1944,1013428676904345745),(1945,279798327561762288056119066655),(1947,8855446047466539458593),(1949,1008893182312103969),(1960,37222278540424197716425408041853223048),(1961,9335079445720152088721),(1964,1855536378696826912),(1967,12987016787981637378080),(1968,1139539913039519919),(1969,9335133493863080419500),(1971,1139543212648317103),(1974,8296213649545309759541139105619982),(1978,9335137994166656057504),(1986,15705309280),(1987,11142342363015744405542),(1997,1139543212648169641),(1998,16979959978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119421380c70959 0x19c03b884e80f3 0x29c19b80791146 0xad40028be9073a) (w 0x18c00e80410006 0x18e11c8e68800b 0x15c42bd806102f5 0x10f42228a61003a)) (q (w 0x28f400288c509be 0xa033c005118a 0x2dea03bca61027e 0x7c184875b0bea) (w 0x1e647a814110d2 0x89c3f1809b011d 0x228c00288c500f2 0x1e6020877f00ee))) (q (q (w 0x21e11383b90069 0x138403385a500f1 0x231425784df099a 0x19e2068041000a) (w 0x347c15b85710209 0x1dfc184875b003a 0x1446281410006 0xcdc5b9407994c2)) (q (w 0x50c4888a9702f2 0x257c3d187e306ea 0x21a400f80791e22 0x1840d080870bea) (w 0x19c53081410006 0x2314020807711ea 0x12ac6be401f800a 0x2c9417384411992)))) (q (q (q (w 0x10346d28a7b12da 0xc6402686c080c3 0xf4a026c40d0816 0x1034205858f0a9a) (w 0x6f40d78be880ef 0x32c02687eb00ee 0x7c03082b51952 0x14462888b11b2)) (q (w 0x19c001804114c2 0x222c46c87c8803f 0x19c2058005118a 0x3bc1f4401f803e) (w 0x16a44a084eb01ee 0x2c4c29984f3096e 0x2b840018a61104e 0x231446c888b003a))) (q (q (w 0x2984001813f000a 0x1c8c0cd87e28007 0x13940bc84530efe 0x154c2a888a3095e) (w 0x14cc279814f0b4e 0x2b8400186fb082e 0x50444588d9003a 0x1045308005118a)) (q (w 0x18640194003803e 0xe001884e800b 0x1e4c3cd882701cd 0x7e02085330a6e) (w 0x3324019c5710039 0x39c3c9879b003e 0x742798280809b 0x264c0f587870136))))) (q (q (q (q (w 0x12bc20687930f36 0x13943af8abb0f2a 0x39c026857f0b4e 0x13cc5284061803e) (w 0x184073804d0afe 0x2f45f7404d803a 0x15c47634061800e 0xc32687a7003a)) (q (w 0x11e40308c930f12 0x9dc5258ec480c3 0x7ac04a878d0f3a 0x1e8423c81e303d2) (w 0x1843c5878f009a 0x1a3470040619856 0x19e17186d1074a 0x16403bc2b90081))) (q (q (w 0x10202cc061032e 0x18648686eb0142 0x1bd434782dd004d 0x39c25b80a1095e) (w 0x1840ea8041003a 0x1e6c0bc84830926 0x1643c3878f0f26 0x17343c68a4b0006)) (q (w 0x1343d0879d0f4a 0x15545d98b7a80b3 0x39c2b8807b1d8e 0x1643c98041003a) (w 0x1862c385a880b3 0x1b5c3cb84af096d 0x26418082770caa 0x1e6c1dc80350f16)))) (q (q (q (w 0x73c02c878d0f26 0x1e742e6800314c2 0x10402687a10f4a 0x268c25f403581ce) (w 0x8ec78185a915c2 0x16400f87930f36 0x4a4651825c80f3 0x16b407383b9065e)) (q (w 0xd43c382270b52 0x1e4c3cd80790ebe 0xd602c804d003e 0x18fc5b68c8f0f11) (w 0x387c1ea84c1009b 0x1e60f58eb70f32 0x3452043c57d12dd 0xfbc33a83570646))) (q (q (w 0x7ac2be83cd106e 0x1e64026878701ce 0x13603c878f03d6 0x1e24034808701cd) (w 0x10144f8867f0312 0x1e43c7804d1ab2 0x27c43c4404d83d6 0x389c6ab8c2d16da)) (q (w 0x1363cc81eb009a 0x2db43c480ab02d5 0x1e640f58e271852 0x21e01a879880d3) (w 0x23e1f78e170251 0xaec12981231955 0x325c55b893b1dda 0x174a04fc19b1606)))))) (q (q (q (q (q (w 0x50c01a40a19ec6 0x2be2b88552814f 0x26ca05cc3b90ba5 0x2be456e40bd8ae2) (w 0x17bc229863a8183 0xca460140c78bda 0x3661ab867481af 0x2da206dc5710ced)) (q (w 0x1d2a06ec3a10012 0x3b1a070c0dd180a 0x10473b85ef0cde 0x3743a58a61003a) (w 0x3761d28c1b01c2 0x1e3a070c23308f9 0x7dc3af407980f2 0x7ec3c340ff8ec6))) (q (q (w 0x21c207fc0ff041a 0x792082c7d30152 0x7451f80950336 0x1e0c08380408217) (w 0x1e043af85310c9a 0xc04e87690eea 0x193408388a6821f 0x1e541be80030082)) (q (w 0x43c41f88971c52 0x7ac1f2821f044e 0x28fc70b8e550216 0x1b94013410785b6) (w 0x22741b385cd0217 0x1e540a1837d1a96 0xc45087d5114a 0x1e1c22b87dc821f)))) (q (q (q (w 0x43c05487e10fca 0x1f92087c43319de 0x8d4087411999b2 0xca40f582230476) (w 0x3246d04107820e 0xbfc78b88f68193 0x24a4426410f85e6 0x4de23c8c928253)) (q (w 0x95418c8825027d 0x64c0cb8b6704a6 0x164209ec4a9056a 0x329c3118ec709de) (w 0x274c113824f0546 0x1ae45f38be3047a 0x20c09f85bf0632 0x2eb45ee8a610342))) (q (q (w 0xad42548f21027a 0x232209ec041026e 0x329c16a41419c6a 0x65c12a819b1566) (w 0x2ec209bc1370326 0x3b046ca414b856a 0xf4a0a7c5250852 0x29840d0866f05ae)) (q (w 0x2fa400e8ec7037a 0x4dc09e8c290082 0x52e0a58040827b 0x76209bc137027a) (w 0x8e4053413d937a 0x18540df861282c7 0x5ae2618b8c82cb 0x301a0bdcb6d1cb9))))) (q (q (q (q (w 0x214a0c2c3cd1b6e 0x263c39a41898c9a 0x63e41e883919c2 0x17341b589851511) (w 0x63c1dc884913ee 0x14ec406884d107e 0x248c4e5857915a6 0x1c6400e80410dea)) (q (w 0x149c2ac859b0e42 0x211c402884310a2 0x29743b4418f907a 0x82c104878d1072) (w 0x210c0c781eb040a 0x20f4423865b100a 0x1020c7c7af0312 0x62455f8a95012e))) (q (q (w 0x3d840204097831e 0x20f4423892b003a 0x20fa0c9c64d10a6 0x213442184e90002) (w 0x137476c8f611c8a 0x7402086550ca6 0x20f4423883b108a 0x19344298851031e)) (q (w 0x1ebc09b87cd03e2 0x25c41c819316e2 0x1da457c8838812f 0x214a0c9c2010406) (w 0x3a0c326884d1a0a 0x214404b827b0a4e 0x14e401a81931092 0x63c41e884715ba)))) (q (q (q (w 0x341405041938f5e 0x62441380e90772 0x14dc29981931072 0x25c41e884715ba) (w 0x180430480b88143 0xbcc56981288173 0x2e41348cc30ba6 0x2a541a885f506ae)) (q (w 0xee455f8ab10c5a 0x20f4423864d10a6 0x10205cc8510a4e 0x1e34741884d15a6) (w 0x149c41e88471256 0x102074c83910a2 0x2b9425c883f1bfe 0x2d0442682ff0b9a))) (q (q (w 0x214c074840b0822 0x2e441c820b0c9a 0x212453080a11086 0x63c04b827b10a2) (w 0x1ebc293883d108e 0x2867a98768812f 0x20f42c38ed90081 0x2e604b864d10a6)) (q (w 0x1da2074c7390c2d 0x14e400f84db03ea 0x20f442385a915ba 0x1fdc603401f83d6) (w 0x4a63b483cd07da 0x7f441c87af0f1a 0x210c79d81f303f2 0x7e0f587cd003e))))))) (q (q (q (q (q (q (w 0x7f441c81290f5d 0x7ac4218f3b03e6 0x3d4c02b41298f9a 0x20f40f581291eea) (w 0x45c7794057908e 0x10f422489890a4a 0x241c10d89a30afe 0x28044c0411782a2)) (q (w 0x211c41e8907087a 0x28e441c412982a2 0x82c0b8829f01d6 0x105c3d785131bee) (w 0x45c421812916fe 0x241c0f5805702a2 0x15e2458847107a 0x268c3d782051085))) (q (q (w 0x3ae41e884716fe 0x2db410c863f0fdd 0x1f3441c87690f5e 0x7e4108820f040a) (w 0x2014798411783d6 0x8040f687690f9a 0x45c42185870f5e 0x20f4423878d01d6)) (q (w 0xfb41e38ce881d7 0x45e7188c071806 0x81c050c0a11085 0x4a641e88470416) (w 0x211c0f981ef0141 0x160c3e440a1907a 0x1da402b82091086 0x20e405087cd022e)))) (q (q (q (w 0x7ac41e88470252 0x396c41c418981d6 0x211c0fe82130f9a 0x6243d785871086) (w 0x64e02981a8831f 0x78407d808919e5 0x20f40c98b7e832b 0x15c01f4193908e)) (q (w 0xe1c6038ce90116 0x3cec41c83cd07da 0x63c3b480530326 0x6243d78b7f0b0e) (w 0x7ac41e884701d6 0x22c00f803e80af 0x6146038ce902ce 0x20e41e683ed070e))) (q (q (w 0x3d4c02b81eb1e76 0x1fba00fc83d108e 0x2ac0588b651df6 0x2d9201fcb9701ca) (w 0x3a0201fc03f18ee 0x33cc0b686750532 0x65404481b1036e 0xfc08b810101f6)) (q (w 0x4b418581c4807f 0x2c46798b650fde 0x20f4423803f0156 0xf446f48bde807f) (w 0xfc023805116ca 0x7e02b81eb003e 0x28441c81170f99 0x7ac00f87af0252))))) (q (q (q (q (w 0x210c0608d2c803f 0x7b410288390f9a 0x20f442387af0406 0xfe00f878d00ae) (w 0x2c9c6b080d919d1 0x2e400140a1879a 0x20e410888431a32 0x7c3c680570142)) (q (w 0x121433a40a1807e 0x210c41c8811079a 0x2843e681f903ee 0x211c00f878d007e) (w 0x7e02b81eb107a 0xfb458381691921 0xf343c688430b52 0x1f3408481f503fa))) (q (q (w 0x15c0f5883d108e 0xf2a01fc01f0ed2 0x19d4648835702d2 0x301a050c3cd0642) (w 0x210a055c78d134a 0x7ac055820f0142 0x2c9c00f876900ae 0x2b6433a40a1807e)) (q (w 0x3061e68a3d0642 0x304421820f0155 0x20f44238b270142 0x7c3b4805703d6) (w 0x14e410d40a1807e 0x84c10688430f1a 0x1da401f80a11072 0x3ba4421403f803e)))) (q (q (q (w 0x7bc104878d0f9a 0x1da401f87af0402 0xa00fc057003e 0x7c429803f8c9a) (w 0x104428981b8803f 0xe2c14c810280af 0x2ae0f585aa8143 0x16a2060c2311b21)) (q (w 0x123433b40d9987e 0x34ba072c3c31b9e 0x81c00c40eb88c2 0x4c751887881f7) (w 0x5c2174101801a 0x200c0f987468207 0x45e2be801c8213 0xfb414c83550021))) (q (q (w 0x7b43dd401187de 0x7b425041298f36 0x15fc2c18129006a 0x73c0f58b1106b6) (w 0x2db43f94129822e 0x29b20b3cc8f0c7e 0x844264416982aa 0x61467f885c830b)) (q (w 0x389c3ec418580f2 0x2db44f887468313 0x7ac5e8818f985a 0x4a408b80330312) (w 0x272c00e4193840a 0x8143dd87b50326 0x27c44014193822e 0x65600e8b6d185a)))))) (q (q (q (q (q (w 0xcc0c481eb0326 0xcc0348129022e 0x8043dc4069822e 0x1a46ab87750f32) (w 0x2382034c1170066 0x196c1dc83ed04b6 0x118c034811783d6 0x196c52e41938066)) (q (w 0x7ac0198e050333 0x2072019c19300d2 0x2a6a0c9cc6d0042 0x13a400e41a98cde) (w 0xd1c1d841af8082 0x35a423382c5051e 0x1bd425c8b3d12aa 0x3d7c38d8a130e42))) (q (q (w 0x2afc7638c128363 0x206c0d888391cae 0x15f45698d79109a 0x740d78853107e) (w 0x211429380410c9a 0x211c41e801f0fda 0x2e442180970346 0x6442308bc68173)) (q (w 0x25c4238041003a 0xcfa04bc0b90816 0xe7c0e3834f022a 0xd740d481a08173) (w 0x68e1bb83da822b 0x27020d4c4a91a49 0x3c4c46a41af8ae2 0x99c01f88188363)))) (q (q (q (w 0x720dbc26d04d6 0xa0d7c1b7035e 0x6c461941b78ca6 0x211c46e8277131e) (w 0x82c2ac83a7119a 0xce463588bd0f76 0x9ec2f782a704d6 0x1b4232889b0342)) (q (w 0x99c13681b711a2 0x19cc1e1858d0b76 0x27040d785bf0b82 0x99c7278413082a) (w 0x1b6001826d04d6 0x33420d7c2c10551 0x1a4c01341b18ae6 0xfba0dbc5cd12a2))) (q (q (w 0x3a8c40141b9876e 0x6fe177839c837b 0x71e12882550be5 0x22fa0e5c06d047d) (w 0x74e48a87dd1616 0x75e02086fb0039 0x25120edc06d082d 0x1b44d041dd80da)) (q (w 0x7c603689a283c3 0x2742101c06d1255 0x1b44e5420780da 0x8560368a98841f) (w 0x2c3a10cc06d15b9 0x1b400a421b80da 0x2e036800a802b 0x1fa2113c06d15a5))))) (q (q (q (q (w 0x1b4483422980da 0x8c60368576845f 0x1d52119c06d16fd 0x1b4545423780da) (w 0x8fe0368c0e847b 0x3682125c06d1961 0x1b42fc424d80da 0x95e0368d4884a7)) (q (w 0x259212cc06d15a1 0x1b4148425b80da 0x99e036880484bb 0x2b82135c06d1b91) (w 0x1b45fa426d80da 0xa060368bd684e3 0x1eb2143c06d199d 0x1b40da428980da))) (q (q (w 0xa3e0368d2c836b 0x2daa148c06d0835 0x1b43e4429b80da 0xaa60368f528547) (w 0xc7a146c06d0519 0x1b418342ab80da 0xafe0368970856f 0x30a088c06d0221)) (q (w 0x1b402f40c380da 0xb060368cf880bf 0x28a164c06d06c1 0x1b40bb40a380da) (w 0xb3e03684e882ef 0x3dd2168c06d0661 0x1b406442d580da 0x3c603680f08193)))) (q (q (q (w 0x18a070c06d01c1 0x1b402b406380da 0x30603680c080af 0x40a06cc06d01b1) (w 0x1b4008410380da 0x1b60368cea8023 0x68c17983a701e1 0x224216bc37707be)) (q (w 0xc5308f670c9a 0x66c04c87d085bb 0x21bc26b82c10eda 0xfdc1fa84af0932) (w 0x1f42173c09507e6 0x3354437808513c6 0xfdc1fa809505ce 0xa9c2328bea85d7))) (q (q (w 0xbac24f82e510de 0x4ec397870f07ee 0x1cc434986e506ce 0x9dc1fa83f90b92) (w 0xbae43e82dd103e 0x1db43e8837b0f65 0x21dc10981ff0416 0x223416b81eb12fa)) (q (w 0x1bd41f98d8b044e 0x1944448882510aa 0xd8c19b82eb10e6 0xfe42e487310dca) (w 0xb7440f827707ea 0x3e6c0df420b90fa 0x82c4378499095e 0x1cbc38783f714f6)))))))) (q (q (q (q (q (q (q (w 0x1cc43728363066e 0xbac43986511122 0xfd41fc82770b92 0x6fe43e82dd103e) (w 0x21bc17e869b0ed9 0x12bc1dc849910aa 0xb7c1798da501e2 0x22442fd81bf054e)) (q (w 0x1c3c17588730ca2 0x1724398872f0d26 0xfd416e881f04ee 0x6fe43e83f907ee) (w 0x1a6c42a82fd0ed9 0x82e17985fb1986 0x194443982e719a9 0x254404a820b1122))) (q (q (w 0x1cbc349870f05ca 0xfd413b85c90e62 0x6fc1b5887d07f2 0x21541bb888c844f) (w 0x89c16e881e85af 0x1db460182d6844f 0x21404e82f30fa2 0x1a4c38782e512a2)) (q (w 0x9dc2e487310e5e 0x89c43782dd103e 0x21f41fc83f707ea 0x1e42113c1bf06d6) (w 0xddc1be88550e26 0x35c42a42d786d6 0x1db458c879106ea 0x21404a809d0fa2)))) (q (q (q (w 0x1c3c1b583f7093e 0x207c13b85c90e5e 0x35e43e83f507f2 0x87c4eb89590dd1) (w 0xddc1be88550f22 0xb7e4378469111a 0x82c0bc820710e5 0x1ecc17181d51812)) (q (w 0x18c59580990db6 0xb5c42a87910eda 0xfcc446837706fa 0x1cc435b869306d6) (w 0x21bc6c582df0fa2 0x172406b8227054e 0x207c1fa83f904ee 0x224204cc1bf10fa))) (q (q (w 0x16742ac85691a2e 0x1e4459587b30412 0x22341bb837d10aa 0x135c269876d10ee) (w 0x26341b58099095e 0x172406b886f0e5e 0x207c1fa83f904ee 0x10416e81bf10fa)) (q (w 0x35e3a2888c8133 0x6fe1fc83f514bd 0xf644a883a7145d 0x1cc437a86930dca) (w 0xfe41fa82770e8a 0xddc04c888505fe 0x207c42a888d10fa 0xa3c13385aa8413))))) (q (q (q (q (w 0x21dc257876d0476 0x127c4828499013a 0xfdc1fa80850fa2 0x25453c420b87e6) (w 0xa9c63982e50dd2 0x741468c2f08ca 0x1cc432986931102 0x298443e874504ee)) (q (w 0xfd41dc8003111a 0x89e04c888507f2 0x89c133c03f1121 0x6fa113c209103e) (w 0x82c43e870b158e 0x21bc1338099110a 0x6fe40f8209044e 0x10400e84651951))) (q (q (w 0x35e56380d68413 0x82e5308209037d 0x223425785cd1619 0x15c42fa82190b4e) (w 0x7409f81a11ec2 0xfdc1fa8a610082 0x21f404c888507e6 0x1c2a0dfc1bf10de)) (q (w 0x6fc43b890501ae 0x21f41fc83f707ea 0x82c4378099110a 0xa4427540999076) (w 0xaa40f080e50b56 0x159206bc587147a 0x19444ce40e58776 0x6fe0c6818b1336)))) (q (q (q (w 0xd9a0f0c37710a5 0x35b4073837d0216 0x224c61b88ff1a06 0x4fc13d827711f2) (w 0x1934475804114c2 0x42e32688530276 0x21404a81e90fcd 0x1cbc349870f05ca)) (q (w 0x23fc1538a050e62 0x229c20c8c3708a6 0x741a285250aae 0x23e432688eb0a4e) (w 0x104530813f04f6 0x12f418080e88417 0xb943c18d03125a 0x7a415380950162))) (q (q (w 0x82c27b88f91762 0x298409f827b04ee 0x193442988eb0082 0x32446440e9803a) (w 0x12f425c87a70f06 0x1ce4013807106fa 0x1b5449686930e1e 0x23fc68182a705ca)) (q (w 0x23e4449801d186e 0x298409f827b04ee 0x1c632688eb0082 0x9ec07487e70152) (w 0x214c0208a61027e 0x81c45340e98c9a 0x82c27b899d01d2 0x9ec13b801d0216)))))) (q (q (q (q (q (w 0x23ac0208a61027e 0x360a074c64d10a6 0x42e5bb84651dee 0x7ac3c180471de5) (w 0x2d7c0ea822b0f4e 0xa9c041420b8f8e 0x82c35986d305ca 0x298429380410822)) (q (w 0x2d8432688eb04ee 0x7408588a70152 0x298409f827b0c9a 0x16a467b420b8082) (w 0x149420c87ab03d6 0x82c229854f0a9a 0x6740c881790a4e 0x9ec08588a70152))) (q (q (w 0x1f9c0208a61027e 0x82e326801d0336 0x18ac5638d030b89 0x4ec0ec813d0d62) (w 0x42c45380a90416 0x6740cd899d0fce 0x9ec13b80e902f2 0x10400e88f9027e)) (q (w 0x193442988eb14c2 0x398c0a288fe81d3 0x29ac0738277114e 0xe4018815304f6) (w 0x644475804100fe 0x193400e819b0fce 0x153c52a87aa8217 0xb9415385f308a6)))) (q (q (q (w 0x2a40ea86b30da6 0x394209ec17904ee 0x153c18a8525188e 0x76615a8ca916ce) (w 0x224c0f582d119ed 0x1494279825a8417 0x229c2138465044f 0x76413d820b027a)) (q (w 0x6440cd87e70216 0x214c47585271126 0x7402086fb0c9a 0x29d43c1410b94c2) (w 0x224c11c80c910da 0x2754258859c8457 0x8ac46485291bc2 0x3bcc7b6817d0cfa))) (q (q (w 0x149c46f88170f8e 0x1a5211cc0990152 0x7844898267866e 0x13c11c80df10da) (w 0x514354810d0f4e 0x1a44215801b03aa 0x24b437586d5131a 0x21b200dc0a905ca)) (q (w 0x504027c1ff01be 0x7ac10582bf1192 0x2ec447f82a70036 0x224c29284f303b6) (w 0x229c53086fb0196 0x104293810b040e 0x214c4758277003a 0x12bc022401b8c9a))))) (q (q (q (q (w 0x374410588c90292 0x155c118826d1762 0x10940ed84f30aa6 0x1bec44980a90036) (w 0x42c10388a714c2 0x6e326801d0082 0x21b455c821f0281 0x23fc49686eb14ea)) (q (w 0x25405882e50f06 0x2ec40f481eb054e 0x9dc00d87e703c6 0x42c326885311d6) (w 0x7dc1ba89be8037 0x1aa40f582d081bf 0x21b461182a70282 0x1f9c45380a901be))) (q (q (w 0x54c0ab82c101ce 0x9dc00d813b0062 0x2674085814b04f6 0x193442988eb1126) (w 0x7402080e90df6 0x82c0a2401b94c2 0x37c43689ff11fe 0x55408d80e70fce)) (q (w 0xd14453813b029a 0x193400e819d09ee 0x21b409587e68217 0x9ac1928783193a) (w 0x2f741d38e4f0257 0x188c6e883a50742 0x10a4760843d1722 0xb6c13b810b0a4a)))) (q (q (q (w 0x193447585271126 0x298402086fb0196 0x13dc2ab83450012 0x332085c01d033a) (w 0xd64311842909c6 0x14727805f0a4a 0x2dcc0d08bdd0236 0x42c13d8137056a)) (q (w 0x240ce84f7068a 0x7407480cb0036 0x214c53085270082 0x67c5d8401b8c9a) (w 0x7400d800f0572 0x3a9c292401b8082 0x1402f80550c46 0x13dc53085ef027e))) (q (q (w 0x2f7408d80091d8e 0x19344498b730296 0x17e020801d08ca 0x20640958055029d) (w 0x3b1c53088eb0196 0x2ec408d8af50012 0x214c44983a517ba 0x74232846b0c9a)) (q (w 0x15602f827b0082 0x10402a8a6109b1 0x54c09e4055874e 0x9dc0a287a70406) (w 0x119445384611126 0x26c5b8891e80bf 0x7643c1886d0406 0x1fc18d82f30632))))))) (q (q (q (q (q (q (w 0x82c02f827b1a7a 0x298447584d911fe 0x6740cd899d0fce 0x224c02a81790322) (w 0x229c235846110a6 0x1934020801d08ca 0x54c0ec827a80ab 0x82c3d3805f0406)) (q (w 0x9a419b860d0176 0xe7447585ef11fe 0x214c4498a61168e 0x15464b87e708c2) (w 0x26740c887c702f2 0x10400e846b033a 0x248c52d409b8c9a 0xe82065c6b10c52))) (q (q (w 0x2ea02ac0550136 0x1f1c3f38b5f0196 0x740bc81910336 0x1545f5409b8c9a) (w 0x109c11340558082 0x80c0a9813d114e 0x64404d820b0f4e 0xad413d88530036)) (q (w 0x224c00e8a8f04a2 0x193447580550572 0x23fc0208a6116c2 0x51411587a68137) (w 0x224c524820b05a2 0x166c02787a68197 0x32c2b988c90d9e 0x24b4348898d0dd6)))) (q (q (q (w 0x229c05482e50daa 0x26c2aa82070ab2 0xac4153801b003a 0x9dc47f8a6116c2) (w 0x15415a827b11d6 0x13e32688530082 0x29d44648ab910d9 0x24b44c686eb0b36)) (q (w 0x7ac17287830daa 0x78c04a80b10ab2 0x66c53284d102ae 0x23fc13b804f0fce) (w 0xa9c429801b11d6 0x2a3c12882b504f6 0xae43268893003a 0x23e2027c0550082))) (q (q (w 0x248c53081d70102 0x193400d88eb158e 0x20636888ff009e 0x20404dc27711d5) (w 0x193415a827b10a6 0x1f9a040c0550082 0x26c42940cb834a 0x10432682b504f6)) (q (w 0x2db43f340e980aa 0x274054834d0f06 0xb9404a8a31114e 0x9ec153808101d2) (w 0x745478251056a 0x10415c864d1126 0x18a4489408180aa 0x23240f580950262))))) (q (q (q (q (w 0x2b240f181e90ab2 0x6c0cd84d102ae 0x94415a827b054e 0xae4449801d151e) (w 0xddc02780550082 0x1934429808110da 0x248c324409d91fe 0xb9448986d10c52)) (q (w 0x2743f340e986ee 0x214c00d80e90152 0x15415a827b054e 0x20443688ff0082) (w 0x2c40f4409d8c9a 0x9ec04d809c8217 0x214c02a8041056a 0x32c464409d8c9a))) (q (q (w 0x1e0c4ae87c711f2 0xa6c12d84c7018a 0x109c6c184ad056e 0x1044040809d114e) (w 0x2a3c128804f0816 0xa9c3268893003a 0x15415a827b0572 0x3afc47c404f8082)) (q (w 0xbf406384af097a 0x2a46e885eb10da 0x229c02a82b504f6 0x10400e804f08ca) (w 0xb42040c64d0f06 0x9dc03886a902c6 0x1f1c0f788eb00be 0xa9c429889301c2)))) (q (q (q (w 0x9ec05485eb08c2 0x7423288a7056a 0x20447f864d0f06 0x17e02a8041009e) (w 0x33ec0fe875d1eb1 0x1e0c02f88c91ae2 0x9ec05484530036 0x11944538055056a)) (q (w 0x1934020801d009e 0xca4074886c80bf 0x12bc04d862111fe 0x6c72188f913e6) (w 0x374422982a710a6 0x15415a827b0152 0x740278465114e 0x20602f864d0082))) (q (q (w 0x54c02380ad067d 0x21b40c889ff0406 0x7e40ff8cf70f4e 0x224c2c9808103d6) (w 0x7402784610c9a 0x20602f80090082 0x7dc73180e110d9 0x1aa204ec1cf1126)) (q (w 0x29c04e809b8136 0x20446480c901ce 0xa9c429889300be 0x15415a827b0152) (w 0x740278465114e 0x26a02fc64d0082 0x27446440818152 0x2060a1808103f2)))))) (q (q (q (q (q (w 0x10a421e861d00e1 0x2043d382151d82 0x17c4ce819d09ee 0xae415388530152) (w 0x374423082b504f6 0x13c23288a700aa 0x17e3268041003a 0xbf44648cfb018d)) (q (w 0x1e0c4368221012a 0x5841a481e303d2 0x66c45387a71856 0x33ec076862080e3) (w 0x31144f988f9095e 0x1546e884530036 0x1040278465114e 0x66c0f181eb03d2))) (q (q (w 0x193402f87e7003a 0xb8448b8f1a8037 0x894436878305fa 0x7ac00d88c91572) (w 0x5640cd82a703c6 0x374402f87e700e2 0x9ec02784650bd6 0x193402a82b9056a)) (q (w 0x267200dc01d0082 0x6a027c15702aa 0x66c02781e9012a 0x15415c805f0fce) (w 0x6e3268041003a 0x15604a89e30039 0x1fec38a8c1d058d 0x153c5d8405f812a)))) (q (q (q (w 0x10945bd85251ba2 0x104232801b081a 0x1842038c01d1d8e 0x1ca439c86131b7e) (w 0x22846a585cd140a 0x1f62040c8a5113a 0x173459d8b0d19ba 0x2a43ee87e10fca)) (q (w 0x2542fa85fb0102 0x253c13d8b9d147e 0x24420c803b005e 0x86c11f8cd10a4a) (w 0x1184229809500e2 0x17c00d8a6118fa 0x10400e84651d8e 0x3d42017c05507fa))) (q (q (w 0x287c14182931986 0x2d0c0054071807a 0x28fc038804915b6 0x3292024c09504f6) (w 0xd640da808186be 0x33446e880910092 0x80c28c8517170a 0x3b1c02f802f04b2)) (q (w 0x11841fe8055012a 0x298463e801d08ca 0x28fa017c01b0082 0x240a5827b00e2) (w 0x41c19c405f812a 0x3b9c07e82410646 0x26e0488095147e 0x2764a783590509))))) (q (q (q (q (w 0x113402f809b04f6 0x2542928203045e 0x15c42a6846500aa 0x2442a483fd041e) (w 0x298463e802f0afa 0x10400e84610036 0x29e0c18d4a80bf 0xa9c1d38c3304ee)) (q (w 0x5cc50683a5073e 0x8d41798ac30042 0x33bc04d8ee701fa 0x25b404e827b147e) (w 0x1094221843d0882 0xcc048805f0a32 0x15c42be820f0aea 0x298463e802f0a9a))) (q (q (w 0xff402a80950036 0x10400e846508c2 0x111c054840e805f 0x80c117804880bf) (w 0x1c2024c00d04b2 0x13cc09c824b02e6 0xb6407e80490a4a 0x994149833f0166)) (q (w 0x17b463e8a1f0506 0x3400d8a611626 0x9ec02a8a31147e 0xbc00e8a8f17da) (w 0xb401d8041012a 0x1474212823c805b 0x13cc11e403b801a 0xec01e804b03b6)))) (q (q (q (w 0x6c0168a611626 0x1545188a3f001a 0xbc00e8bed04f6 0x3932016c041012a) (w 0x1c5405487fb04f2 0x2fb413d802d04aa 0x7402a802f151e 0x71a016c0950082)) (q (w 0x253c163402f951e 0x25438a824f0ff6 0x12660885ee8077 0x111c02f80a90231) (w 0x95c28d85230382 0x83c1dc83bd18a6 0x15651f85710866 0x53463e80491a26))) (q (q (w 0x9ec5308ec7033a 0x3b1c5b9857d0066 0x1184232803b033a 0x10400e8c17005e) (w 0x1fea017c02d0036 0x12a413c88210152 0x10401780170fa6 0x9445d8402f812a)) (q (w 0x5544f38ab70077 0xb432a801d005e 0xa94040800a805f 0x1394270838d0bb6) (w 0x169c59880f70476 0x1260068ed90b52 0x338402f8f150231 0x74c13b8cef18a6))))))))) (q (q (q (q (q (q (q (q (w 0x5e409d843319de 0xe453584331c4e 0x10403f827b012a 0x54c00e819102ae) (w 0x17e257802d005e 0x17c5bc83270015 0x1f4412824101f2 0x9ec51f80490012)) (q (w 0x25401c8a6b00fe 0x55c015803702a6 0x10400d802f005a 0x2cc400e81910122) (w 0x26a02fc0410036 0x1240c8805f1f3a 0x29ac03f827b147e 0xdc0a980950072))) (q (q (w 0xbc01681570056 0xde00e80410036 0x10400e86011b19 0xdc2a68bea8093) (w 0x74020801b0092 0x1e1c22b87e4806f 0x2c6c0e987d50fc2 0x10cc04d84af09c6)) (q (w 0x15c42bc820f0066 0x3409d801b0ab2 0x28fc67781530056 0x29ac0ab807f04f6) (w 0x254016802f0072 0xac400e819102f2 0x1542015c041006e 0xac33b85211ba2)))) (q (q (q (w 0x29ac00d8037072e 0x104016802f0072 0x3be4015c095003a 0x29c201bc02d003a) (w 0xb40048bb10bd2 0x7401780410056 0x1545c486728093 0x54c0048bb10562)) (q (w 0x9ec04a803914d6 0x2bb4006807b00fe 0x15f401980410056 0x55c00d801d006e) (w 0xae024802d005e 0x67c5d28a4d0be1 0x74015846b0572 0x353a015c01b0082))) (q (q (w 0x2f740da402d9552 0xbe15a8359154a 0x19da016c02d13b9 0x2f3c1ef40378a9a) (w 0x244c13382e48073 0x43c3f0884d1e5a 0xb4010803905fe 0x124c0e580fe805b)) (q (w 0x13d4092403981a6 0x1dac0fa87ce8093 0x1e4a02ac0ff0f1e 0x40202fc7d31e0e) (w 0x2fec40c4071802e 0x86203fc7f717fa 0x72c3c1408195f2 0x398c0fc81f51192))))) (q (q (q (q (w 0xa048c8930fce 0x57c5bc409b8036 0x3166e88b7a813b 0x20c204ec09d0591) (w 0x50c06f40c78d1a 0x1d9c14f81708197 0x37e0968539045a 0x2134796802b1225)) (q (w 0x3243be40e184f6 0x38440f981ef1186 0x291a064c7c10fc2 0x6c446140e785e6) (w 0x78c3f080c903fe 0xcf401140c983d6 0x4545f44023833a 0x2d1c1d381a281d3))) (q (q (w 0x38406382a70dde 0x23e463481df01d2 0x2bdc42680170192 0x23dc001800f14c2) (w 0x37446a740c7833a 0x219c00d80c9975a 0x305c19b8003018e 0x155c19e8009002e)) (q (w 0x674091800f0046 0xb40b087a08047 0xa9c6e883a7179a 0xf041d2839f11ee) (w 0x219c6b5877d0056 0x230c2ac857508a6 0x155c11f88a10192 0x23e41a280af1536)))) (q (q (q (w 0x1045b9827b0006 0xb60ce8023002e 0x15546bf8dd10ce1 0x13dc01640c78ae2) (w 0x31c79b8866805b 0xb41d289dd0166 0x23e40208023033a 0x1444554402d8006)) (q (w 0x6741cf80231d8e 0xb40218ec68047 0xb600e80238046 0x10e15185830b55) (w 0x9ca063c0990d0d 0x2646cb40c98132 0x3a604c8de081c3 0x306207cc0990301))) (q (q (w 0x2647b640fd8132 0x40604c827c81ff 0x1d2083c0990965 0x2640b540758132) (w 0x604c8000821f 0xd6a04cc1571571 0x3a6208ac189039e 0x1b476c41199c0e)) (q (w 0x48e156829c8237 0x496530828d0081 0x9540928d7f1d69 0x19b2095cbf3024a) (w 0x7ac04887a70a72 0x21b403f87a68263 0x7f40ff81f90f06 0x1f9c09888c91c2a)))))) (q (q (q (q (q (w 0x1fe03f8e148263 0x14146fb8f0b0a49 0x3c0c2d481db1b1e 0x7ac449820300fe) (w 0x304464407f8262 0x1fc4368ed703fe 0x2443d382030fce 0x1f2a03fc8930262)) (q (w 0x1604224843d0ece 0xc8403185730502 0x7f43e3886d1192 0x1fc3c181ef03f6) (w 0x4c404887a70406 0x18e3f381eb1126 0x7dc46182530f41 0x221c24080d503fe))) (q (q (w 0x11203fc8670fc2 0x19344ce40458972 0x3061fe825512e6 0xff41ff806f0209) (w 0x1734447406f84f6 0x2f439c8803163a 0x1bc172801d125a 0x17d413d82770ff6)) (q (w 0x3045b0873f0bda 0x1be1fe840704aa 0x1a4438a803303a9 0x2f6c09581791336) (w 0x7432a83450daa 0x12b206ac27705ca 0x2d8403780d5012a 0xa9c3f780410182)))) (q (q (q (w 0x1c9420383fb07fe 0x95412883fd04f6 0x12a4020406f8006 0x2b2060c06f04a2) (w 0x2e206ac153008e 0x262c034801d0322 0xf540f5864d0122 0x2e60018e2703f2)) (q (w 0x1a459384a70795 0xc05c801b03d6 0x355c0c7801c8257 0x8140f580b90256) (w 0x2e4026801c8173 0x323c0bd404d8b26 0x5a40398f268173 0x7ac0c381e303ca))) (q (q (w 0x7ac0ca412b809a 0x4ac3dc82010eea 0x2ec2095c04d010e 0x30a416d806f1852) (w 0xfc4ce413196da 0x30a416d806f104a 0xd2c11b413996da 0xe546b083ed0646)) (q (w 0x7ac71681310272 0x112a098c12b1dd6 0x57429b8111064a 0x446269897d0452) (w 0x4e63b782010f69 0x1f1a027c64d009d 0xfc09ec7830402 0x7ac04783b70772))))) (q (q (q (q (w 0x134043813105b6 0x4c16a809a811f 0x33c0f2414183d6 0x193409e40998132) (w 0x7ac16d8099030e 0x44426981b2827b 0x4f40014111892e 0x2640c3813905aa)) (q (w 0x21c04781410222 0x4ac09882db009a 0x4dc13d408f83d6 0x242047c08f0133) (w 0x23c0268087007e 0x8640f885a88123 0x24402184db09c2 0xa541c7404383d6))) (q (q (w 0x3400980170182 0x85c6b983530086 0x7d43b7404383d6 0x4a400d40918fa6) (w 0xd54648806b0006 0xfbc1f683111ab6 0x7ac4e381f5076e 0x10c588804d010e)) (q (w 0x123c0354111811e 0xc4463383551922 0x1ae4e383ef07da 0x444035803f1315) (w 0xf540f580431622 0xedc0d4403f811e 0x356408a8f85062e 0xfe047804d007e)))) (q (q (q (w 0x3002021c1eb0371 0x5c13780c118ea 0x1ae0e5800d0026 0xf1404480110385) (w 0x4407288028023 0xc741918d551be2 0x39632a88a88023 0x64464d88370035)) (q (w 0x44001800901ca 0xc8c0358d55078a 0x7ac0268043063a 0x1b9401380028023) (w 0x1ef413b85cd06ce 0x7c0f681430f8a 0x9ec008804d010e 0x32ec57c403f807e))) (q (q (w 0x10e3e985370432 0x10c2d48f031975 0x4540f5803f0087 0x16a201fc08f0022) (w 0xdf401f406b8102 0x10c0f6801f0f8a 0x21c008811503d6 0x124201fc08f009a)) (q (w 0xca427282a300b6 0x1ed4035803f1c22 0x4408a804303da 0x23c026808703d6) (w 0x35642478b108023 0x26a01fc08f0022 0xfc2d485ab04ba 0x23c0088d590122))))))) (q (q (q (q (q (q (w 0x45c0f5804d010e 0x84c46440118136 0x44010864d0f06 0x2c40f58c5d04f6) (w 0x3c7c231403f8006 0xa40588011159a 0x10e0f5815703c6 0x3a040e684950cf5)) (q (w 0x4cc1e7823302da 0x80c29c8463007e 0x10c13280ad0a76 0x55c006801103d6) (w 0x7ac0f380290162 0x1a4239403f82ae 0x3a1c00681eb0036 0xfc05880410022))) (q (q (w 0xc0ab81eb03ce 0x5d41508450807f 0x11c29d842501aa 0x38144ae81530462) (w 0x3400881eb01a6 0x1b42d64043807e 0x10e00681eb0086 0x644702404d8156)) (q (w 0x16e01f804d0022 0xf0c3ef864f00c5 0x34c0a98e0501d6 0x16c0e48011007e) (w 0x340f58203011a 0x34c4ae8e050086 0x10e008803f009a 0x76c00584251465)))) (q (q (q (w 0x284006808d0116 0x3540b78175026a 0x25740a980470086 0x7ac02680d31c0a) (w 0x22fa005c03f0022 0x2c00e40439d42 0x124c0e580548017 0x14e414085a8809b)) (q (w 0x7ac02a895d016e 0x112401f800d0022 0x72c24940558016 0x4402a804701a6) (w 0x132023c03f001a 0x15601f800d0022 0x15cc14084f91dc9 0x3400481350b52))) (q (q (w 0x15429c815302de 0x16a202dc04703d6 0x2b40b7805b1e0a 0x7ac02a81530a72) (w 0x1b5a02ac0470012 0x8413b82ff0056 0x173414c8be504f6 0xc00f83810716)) (q (w 0x10c0ba80d5095e 0x34c02381eb02a6 0x4401f805512ba 0x4d4143807f0016) (w 0x11c0f5815302de 0x1544ae8e0501a6 0x2c0068011007e 0x18c3288f0c8087))))) (q (q (q (q (w 0x381469783c3008f 0x14d40ee822f02a6 0x3402a80d30086 0x16e008803f0016) (w 0x54c33b8d2f008d 0x16c29a848d03ba 0x2c0068203045e 0x15406980431c0a)) (q (w 0x82005c011007e 0x14e4511403f85fe 0x1dbc10680591856 0x10e008801310ae) (w 0x5c402882610715 0x484284845d09ea 0x4426a84e10496 0x14e451181eb0016))) (q (q (w 0x7ac29c85ad02a2 0x1d9c06f8cde808f 0x14e400581eb029a 0x640fd87f280ab) (w 0x17c026405b8e2a 0x4cc1dd81c280bf 0x63415783a080c7 0x22c1df80e3037a)) (q (w 0x3814069800b03d6 0x6a034c01112ba 0x63400183a10786 0x1ae03b80111c0a) (w 0x14421182990511 0x4b403181c5002a 0x1ac0de818b029a 0x3814069800b03d6)))) (q (q (q (w 0x1a4008807112ba 0x5419e804880d7 0x4b4660805103b6 0x80c081818b029a) (w 0x1ac044808d037a 0x38144ae807100d2 0x2c00881eb01a6 0x14e407985ac8093)) (q (w 0x33b40608bc280d3 0x7ac04680690206 0xeec02485390016 0x1a40df806280d3) (w 0x14e400581eb00c2 0xcec3e940618092 0x16a42148a0080c7 0x2c0f58a371b1e))) (q (q (w 0x4bc056817100a6 0x1840318261029a 0x14e4005801103d6 0x6ec26740618092) (w 0x18e060833f1762 0x5c0a680570495 0x16b41c58cbb00c6 0x440f58f110b52)) (q (w 0x18402485390016 0x5346fb824a80af 0x16b465d8063002e 0x2c0088f110b52) (w 0x14e402b805100c2 0x16b2028c1eb0092 0x14405b805b00aa 0x2c00881eb0a72)))))) (q (q (q (q (q (w 0x124008805f0092 0x1240ac804c80a3 0x13600880510026 0x14400982a90035) (w 0x12402680590006 0x254c25140558022 0xae413d8865014a 0x1dc45d882a70566)) (q (w 0x6343e781ab001e 0x15405b80d710da 0x4c024804d00b2 0x36400881eb00a2) (w 0x16429c8055016e 0x12400881eb009a 0x2da026c0510026 0x7ac01c80d70552))) (q (q (w 0x14400980490022 0x19a01cc09b009a 0x25409b827b1e02 0x78c00f813b03ca) (w 0x64c106803903d6 0x240c0398151006a 0x65c57481e503c6 0x9ec0f58c290022)) (q (w 0x351200fc039026e 0x49c12f820d1306 0x10c00c80cf04c2 0xe461487f3026e) (w 0x66005801103d6 0x26a01ac0470071 0x6401a817f04fe 0x4400f87f30182)))) (q (q (q (w 0xe40f58c290016 0xc0278262803f 0xd46d3817f0b0e 0x2c00887f30032) (w 0x7c01c81eb1852 0x65c17681e48033 0x7ac01c8c290032 0xdec7688c2a8033)) (q (w 0x644e787f304c6 0x440f580391852 0xd407d401f8016 0x1fcc00f817f0e8e) (w 0x2c0088019139e 0x660f580391852 0x5440ca811903c5 0x440f5818508c6))) (q (q (w 0x2e00c80390016 0x3a1c05c821102cd 0x640058f1f00f2 0x2e0f580110072) (w 0x9ea008c02f04f5 0x32a413d4019896a 0xff406085f2803f 0x91c172402f802e)) (q (w 0xe9c07340358492 0x28c283823e8073 0xaf40788f1703b6 0x185c16280248087) (w 0xdfc1c183d7197a 0xaa43bc40258b9a 0x231a023c8bf0f3a 0x3f2024c8f7008a))))) (q (q (q (q (w 0x9b2026c693006a 0x13e11d85a91e06 0x10040068013005d 0x14616d8282805f) (w 0x33a02ac2b504f5 0xb6c15d405785b6 0x16e16d832a80b3 0x9ea02fc31304f5)) (q (w 0x34f413d40619836 0x19e16d8e1680c7 0x9ea034c2db0595 0x68413d406b8246) (w 0x1c67b3827a80db 0x9ea039c2db03a1 0x1413d4077827e 0x1e606e827a800b))) (q (q (w 0x27a03fc4a904f5 0x3c9413d408185b6 0x226104827a810f 0x9a037c2db00dd) (w 0x22e2e689550dea 0x1f2046c5f502c9 0x2eb4412811f0a9a 0x1adc01580fe80fb)) (q (w 0x1c74296874301d2 0x217c3f88b8f163a 0x38143d88e3310b2 0x1f3c435885d1072) (w 0x2f84232807d10ce 0x1b403b85f30bea 0x23e001805514c2 0x18443198631021d)))) (q (q (q (w 0x248c5098d2308da 0x642e686ef0de2 0x22943fc8899112e 0x1b42fa8dfb1142) (w 0xac627409194c2 0x173458e87390eba 0xbcc015891e8137 0xf045d8817900c6)) (q (w 0xf5402a80230fc2 0x348c3188106813f 0x1d7449180ff0936 0x1bac377802b121a) (w 0x20043dc86b50032 0x26c42187d91176 0x11204dc3d51c0a 0x1f94463854f0056))) (q (q (w 0x27c048809b00f2 0x17d42f9845308ca 0x1dc5f08e0500da 0x23c1ea805514c2) (w 0xddc000801880f3 0x232c44e88bf0f7a 0x27c03c884911d2 0x196c5f084651c0a)) (q (w 0x150453080770be6 0x23c1ea80550bc2 0x298400f40198006 0x374433c401f88ca) (w 0x1164059857d1d3e 0x10203cc1910786 0x2bd457b40198032 0x23e5ee83a500c2)))))))) (q (q (q (q (q (w 0x6a048c0550081 0xc00c8a6100e2 0x6604c801d0082 0x21a044ca610111) (w 0xaaa02ac0551dc6 0x2bc2b68c2500be 0x13dc7638015019a 0x44041806d00d6)) (q (w 0x1540478bb117ba 0x224530801900c2 0x15c406285548023 0x240488bb0802b) (w 0xd2c1f540118022 0x7202acb69067e 0xc429240118022 0xcd421e83c91c32))) (q (q (w 0x169c2d480f709d6 0x64038807d0236 0xb4c04185f3003e 0x169a00fca6100da) (w 0x1dc002861b0186 0x18c2a6854f003e 0x298400c85f300da 0x2440088041033a)) (q (w 0x2da002c099003a 0x25fc0198493049a 0x219c0d188f68023 0x2f7411b4019909a) (w 0x7200fc3a51f3a 0xb3402c85e918e6 0x3c1dc80051a66 0xce00d89dd067e)))) (q (q (q (w 0xcc5d68a61186d 0x4470240338082 0xac17f8a468023 0xf0c00880050042) (w 0x17e15383a70726 0x1bac496802b05c9 0x4402f8f2d0032 0x141d383930786)) (q (w 0x37446994011854e 0xcfc57a8c731956 0x740198011073e 0x254405340118082) (w 0x17e17f8f8705c2 0x12008c0110035 0x2bc02440618042 0xddc1d180a915ea))) (q (q (w 0x35a44aa83a71cd6 0x30bc02f892d0dd6 0x92024ca61003a 0x1d47998a470e86) (w 0x2124428883f19de 0x196c02487ed108a 0x298400e8c2f0bc2 0x9dc0db404985fe)) (q (w 0x1f743e687e50606 0xcc03082ff0092 0x62024c011000a 0xe8449683a70dd6) (w 0x124796845505ca 0x14019801d185e 0x18200cca610022 0x6bc24340498066))))) (q (w 0x31c00086cb008e 0x19407c8a131196 0x352c13b8275028e 0x3b14503891f0de2) (w 0x92432d837712aa 0x600282ff0226 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,23112291881129574644538594800661197783061256986638),(1,114),(2,1589294),(5,33),(8,72542707324320301563723891),(10,76472860111863345050902682),(12,42041703726893298889404204285912498208),(13,2064499),(14,218),(15,139099630796954),(16,12885426223),(17,131956093378672),(18,500916249596007452945182747851300016693282),(19,130568453148416927244681254),(21,942095),(22,16107331696),(23,1925315),(25,8855310959823247589491),(26,166029410197518),(27,9335115471219240435867),(28,57128275416953138807308302),(29,873782999904239750),(31,105560699969583),(32,234),(33,76473450479735145279914138),(34,542281209981927381692559122446),(36,8855310952674676858944),(38,1072086299564922611997035716622),(39,8302021240247968866449),(40,11275657263),(42,106114886008978),(43,7600707155339020124207),(44,1053936882281431087),(45,7084346956007787855919),(47,747778049237759909229498851370),(48,13020692544),(51,1080963428250681391),(52,1053940179675463727),(55,770195809891303471),(57,1053962723153567791),(60,1139531116073803933),(61,1139531116543754394),(62,1139531115872657578),(63,15772180526),(64,66196326422718761686712367),(66,12322780866295170981919),(69,2454456322406842484918067816349728),(70,61149295034321960945753504327458455586),(73,1058466322848104595),(75,14563565622),(78,9335137998015014060238),(86,7969808679346279465096),(93,36572035410387666330664985),(94,139103322202307),(95,1135035758756839558),(96,94018043199622),(100,255045873156951779398740230154),(101,23878683261842329021177881),(104,581900130225930512271197724686),(109,1139540463198101692),(112,14351814606019314769930),(120,1139543212648005808),(122,8855301933373747224606),(126,8782530966035846037480816169443342),(128,2292159902540341516345447108853791),(130,927848736225615887),(132,67705601940171652054917151),(133,716157013214765191),(142,1058466322848080019),(146,14698537099),(173,8855365002462174257199),(187,869298094189404320),(201,864778549428609088),(204,1139516819335487633),(214,53801368229771473083162638),(237,116561924391106),(257,119310703411353),(268,123709622419650),(289,129203287834763),(312,1085473625149415595),(325,932325396946477086),(326,1058470171944542347),(331,299615645461932311582263738393),(347,954876933476327559),(352,8670956116774357254286),(353,12080988221),(359,8670956122272788218050),(372,15705260227),(385,864777997994369054),(415,12081062034),(460,105563719933982),(480,131954281152569),(556,139102919409821),(572,1302683),(627,120410416038035),(673,1139540461050290322),(750,16108036264),(833,14315123789751604543522),(840,3514655),(841,3547439),(858,123158187999289),(873,3481903),(902,3481935),(906,711649014735487006),(927,1080944184179867760),(1042,139101174382762),(1153,1080969473349263407),(1157,11142342353119804121105),(1158,3383583),(1162,123155503693913),(1169,3449209),(1174,3383599),(1183,120408470012063),(1194,11806425149669892284448),(1203,14508844018487257410519054),(1209,1139543212648317130),(1212,34155069322960886986653713),(1223,279803768724178326555694850080),(1241,14765744323),(1247,195611453197918226425913270294),(1262,139101174382746),(1271,19647258394225192422604814),(1272,120407261962387),(1280,995414278193504406),(1286,116560246309013),(1289,3481969),(1304,113813010628743),(1307,12416622746),(1315,19647258394225192691040270),(1325,13872496542762075086873),(1328,227),(1331,129207784136843),(1341,1139543212648317098),(1347,9335110971469111836861),(1351,14698496147),(1375,139104597278913),(1380,1058469622188712090),(1386,120407194755214),(1398,1139539913039519898),(1406,87421510336647),(1417,1139539913509396685),(1418,1139539913509298381),(1460,12685041810),(1494,139101174317210),(1496,11409768594),(1508,87421510377614),(1517,120410617757855),(1520,139102919147677),(1525,15772237994),(1532,8670987648019868237962),(1541,16443400372),(1556,10738720915),(1559,1058470171944542378),(1565,123151745146919),(1612,109412078534791),(1613,103366509412498),(1630,13577348635934797389872),(1631,111225640025577860217970735),(1633,139101174431920),(1637,1139544862318485692),(1648,12886147129),(1650,1080977166776803382),(1655,927828388281180175),(1664,58336611359628461123166238),(1675,1139543212648267969),(1684,138554573152451),(1689,139104060145844),(1692,8855148803289835233310),(1696,139100369076378),(1701,113254932537383),(1703,139104597409985),(1710,8053448743),(1716,11806425149670160719904),(1727,1058466873409659027),(1729,1058466322915647623),(1746,1139543212648169648),(1750,14508844018487257410486286),(1756,85766269509660),(1789,113254932684857),(1798,139104395731117),(1836,1139534415481471184),(1853,1080943082251624495),(1865,440758341246273838331061338126),(1890,34154552733070276633559054),(1891,14765744275),(1911,113810125045895),(1930,16926990787607296603275286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x46ae82c313dd 0xbfc5308c2f0bc2 0x7432a802b000a 0x11e02480190022) (w 0x12bc6728e591085 0x3f42e687430c2e 0x212404b885119de 0x746178047108a)) (q (w 0x641248a610022 0x66002804905fe 0x1f9418182770115 0x12400c87dd0f9a) (w 0x2ec200cc0050066 0x4400e80190046 0x4600d800b0082 0xcfc078800f00b1))) (q (q (w 0x27741dc8e0d04e2 0x8200cc01b175a 0x10c1538d330072 0x29840028a7b0bf6) (w 0x10400e801b0067 0x4400280190056 0x9442840118016 0x6642287ed0cb6)) (q (w 0xef466583511a81 0x4ec076803c804b 0x36b403384250096 0xae41f581db0182) (w 0x1ec19e8177054e 0x144ee8bad146e 0x201ccaed077a 0x24b417082a7185e)))) (q (q (q (w 0x218c1bb89550dd6 0x99402888e90072 0x2272023c8e5000a 0x1404a80a90582) (w 0x12401280468093 0x28dc66140478fba 0x239417f88630093 0xef402382f301e2)) (q (w 0x6a023c00511d6 0x1292025c041004a 0x119421080d1095e 0x36e40d3810080c7) (w 0x7400a80790d6a 0x99400f40659bf6 0x204c47b806300ca 0xf7c1ee837711b6))) (q (q (w 0x75403d81db00c2 0x1b5449686910dd6 0x6c57682e30072 0x10400e800504ee) (w 0x9940288a610056 0x17d46a7401f800a 0x27743f28351197a 0xe6476240638fc2)) (q (w 0x1ce403187cf00cb 0x1413b82e3125a 0x7c3f3802b0fc2 0x194c32680470096) (w 0x4400e86550082 0xef4078401f94c2 0x182025c0410036 0x302030c2f30092))))) (q (q (q (q (w 0x18e617828d056e 0x109401e80ef08a1 0x14c056805d0e7e 0x1e8409d80e10a76) (w 0x18c45080cb137e 0x17741e0807b03b6 0x202c46980230d06 0x18417f82f905ea)) (q (w 0x9dc13280510682 0x1244818aed008e 0x12c00d800505e6 0x195402086530c9a) (w 0xbcc5308011003a 0x3c407a4023803e 0x8c3f383bd0092 0x44002801f05e6))) (q (q (w 0xe200fc64d0082 0x8e020801d0056 0x4340be83ad0191 0x259c5238dad0f5e) (w 0x30bc23282a708b2 0x36c4214039908a 0x32fc30b85f519ca 0x21341de88510b9a)) (q (w 0x27bc00c8ec4807b 0x1343a1803d0072 0x6642688450682 0x1404a82c119dd) (w 0x8c00c88388073 0x194c020801d000a 0x20e2011c64d10a6 0x8c17982ff0092)))) (q (q (q (w 0x214c012884d0072 0x193400f88490f9a 0x144530801d0082 0x2c002801104ca) (w 0x30bc518806e8023 0x7e533819d08ca 0x302a011c2350331 0xbcc55f8cc306ae)) (q (w 0x259c0188a010a4a 0x5e4015801f084e 0x674617806f054e 0x7a012c01d033e) (w 0x5e44b38903016a 0x1bc153846512e6 0x140cf819d185e 0x2c5416780250056))) (q (q (w 0xc600e8a61000a 0xe64b9854d1a2d 0x296c293804f1229 0x8c3ce80bb0c52) (w 0x114c068403d803a 0x39ec3bc84bd12f2 0x22743de88e9007a 0x248c530800511ca)) (q (w 0xf601581d50d62 0xbcc15380551049 0xf2023c2e305ca 0x1b4c01c804704ee) (w 0x1401581d50d66 0x6740c8817914c2 0xda01cc031003a 0x29ec2fd8973072e)))))) (q (q (q (q (q (w 0xeb404685ee806f 0xbfc153800106da 0x1ef402f89551ad2 0x178400288e510c6) (w 0x1bac35986d31426 0x80c2924001921a 0x32c78a87a10276 0xfc00288670782)) (q (w 0x153c0ad80850832 0xb9415385f308a6 0xd4000827705c6 0x75435986d30e1a) (w 0x5e40028b130056 0xe401881910caa 0x4400d801d006e 0xdc04e400194c2))) (q (q (w 0x12bc69c80d08063 0x119400f8d830516 0x1f840cf819d0e2a 0xbcc6808616803f) (w 0x9c1b58cc307da 0x1f543f283b90b9a 0x24b43498739003e 0x67401b80470fc2)) (q (w 0x44530801d0056 0x43ee82770036 0x9dc032401f800a 0x1f8401580050f9e) (w 0x1f7400f801d006e 0x6c0088a610002 0x298401b801c8003 0x9e03e8bea803f)))) (q (q (q (w 0x1e34421829710a1 0x330c011804f06d6 0xb8448582f30ed2 0x1acc3698027054e) (w 0x94015883f03aa 0x74002809702f2 0x6419f81ac8047 0x7442485e114c2)) (q (w 0xac002884d05fe 0x740ce80231072 0x21243e6801f109a 0x44530801b0002) (w 0x1e45f040018082 0x600580008023 0x24fa00cc1570215 0x263c6a5401f9d26))) (q (q (w 0x9a402c40239876 0x960348bb1067e 0x1402b8bc90075 0x202013c0010486) (w 0xac42328d7f150e 0x740208c2f023a 0xec1218040806b 0x8c76240378002)) (q (w 0x87404a802119c2 0x27c456a80270ab2 0x400280731d8e 0x8601b802d003a) (w 0x8e004819315f9 0x2da45068c9b02e5 0x7c01482450406 0x78c0088aed00f6))))) (q (q (q (q (w 0x6400d802b03d2 0x24000800502ae 0x1400c89030082 0x7400080210046) (w 0x494273803a8023 0x447778011003a 0x2c00084790002 0x4121803a8023)) (q (w 0x6c6d28040803f 0x7a402b80ef01da 0xdc00781551852 0x3e0088001000a) (w 0x10c019826500b5 0x40f48095000a 0xac40ab80190036 0x3c00080091762))) (q (q (w 0x14012801d0022 0x3e0078009000e 0x3c00f80930039 0x10400780011dde) (w 0x2e005800108f2 0x401382231851 0x3e020800b003e 0x326c1f58067067d)) (q (w 0x6400d83b913ba 0x400780050012 0x150c4ee40118016 0x94008801b0bf6) (w 0x24003800b000a 0x2e0008479001e 0x2a3a007ca610069 0x3c00d401188ca)))) (q (q (q (w 0x2c7778005003e 0x423c80410002 0x9c1128c288017 0x3e0058001003e) (w 0x7c00780110039 0x5400d400f8082 0x2b2410c852509e6 0x9464c8eef003a)) (q (w 0x245d88005000e 0x3c005800102ae 0x6001800108f2 0xffc0004003801a) (w 0x1e2048000800b 0x2004c0130001 0xff4000400b802e 0x3e2038000801b))) (q (q (w 0x24001800b0181 0x21e408480448023 0xc00285570322 0x3400080090016) (w 0x565fc82e88027 0x440048a610002 0x1cfc4388013002f 0x2c00180090002)) (q (w 0x2f469480be8027 0x2c00180090002 0x1f4c0828013002e 0x1fc02040138002) (w 0x52009c0130002 0x2984000801317b6 0x340088009000a 0x164401880408027))))))) (q (q (w 0x4c2ab89b30322 0x4007800714c2 0x2002c005001a 0x141744007805e) (w 0xba405e8001000e 0xc0008007017e 0x102001c0090016 0xc0088a61185e)) (w 0xc00382e88007 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h61 h93 h95 h107 h123
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2577073 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3999,(R u1 Z8 1),(R u1 Z8 1)⟩,Z788,(R u98 (R u65 Z1695 65) 98),Z2787⟩,⟨⟨Z255,Z4093,Z255,Z255⟩,Z949,(R u34 Z1924 34),Z3319⟩,⟨Z404,Z1192,(R u34 Z2135 34),Z3642⟩,⟨(R Z643 u29 29),Z1411,Z2368,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4021,(R u1 Z100 1),(R u1 Z100 1)⟩,Z810,(R u107 Z1777 107),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z315,Z4110,Z315,Z315⟩,(R u82 Z1011 82),Z1988,Z3399⟩,⟨(R u65 Z450 65),Z1224,(R u123 (R u107 Z2212 107) 123),Z3764⟩,⟨Z666,(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2461 u64 64),Z3936⟩⟩,⟨⟨⟨Z146,(R Z4040 u91 91),Z146,Z146⟩,Z826,(R u98 Z1828 98),Z3087⟩,⟨⟨Z342,Z4136,Z342,Z342⟩,(R u18 Z1083 18),Z2026,Z3496⟩,⟨Z517,Z1288,Z2276,Z3831⟩,⟨Z716,(R u93 Z1535 93),(R u98 (R u82 Z2587 82) 98),Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4072,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z903 82),Z1886,(R u61 Z3184 61)⟩,⟨⟨Z380,Z4152,Z380,Z380⟩,(R (R Z1153 u31 31) u55 55),Z2055,Z3577⟩,⟨Z593,Z1355,Z2341,Z3896⟩,⟨(R Z772 u111 111),Z1643,Z2700,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z792,(R u98 Z1732 98),Z2799⟩,⟨⟨Z275,(R Z4097 u121 121),Z275,Z275⟩,(R u18 Z972 18),(R u98 Z1938 98),Z3327⟩,⟨(R u1 Z411 1),Z1202,(R u98 Z2152 98),Z3680⟩,⟨Z648,Z1437,Z2374,Z3921⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,Z814,(R Z1795 u115 115),(R u61 Z2919 61)⟩,⟨⟨Z320,Z4124,Z320,Z320⟩,(R Z1048 u29 29),(R (R Z2008 u111 111) u119 119),Z3445⟩,⟨Z472,Z1228,Z2235,Z3784⟩,⟨Z692,Z1512,(R (R Z2484 u111 111) u128 128),Z3940⟩⟩,⟨⟨⟨Z173,(R (R Z4044 u91 91) u115 115),Z173,Z173⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z346,Z4140,Z346,Z346⟩,(R u82 Z1103 82),Z2040,Z3521⟩,⟨Z529,(R u18 Z1308 18),Z2307,Z3860⟩,⟨Z721,Z1540,(R (R Z2620 u55 55) u59 59),Z3962⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4076 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z910 82),Z1894,Z3220⟩,⟨⟨Z385,(R (R Z4156 u115 115) u124 124),Z385,Z385⟩,(R Z1176 u95 95),Z2059,Z3613⟩,⟨Z607,(R (R Z1367 u31 31) u59 59),Z2345,(R Z3901 u91 91)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1653 u95 95),Z2736,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4012 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,Z796,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z298 u66 66),Z4101,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z986 18),(R u98 Z1948 98),Z3337⟩,⟨(R u65 Z434 65),Z1213,(R u98 Z2160 98),Z3688⟩,⟨(R u93 Z654 93),(R (R Z1445 u91 91) u124 124),Z2381,Z3926⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,Z818,(R u34 Z1810 34),Z2968⟩,⟨⟨Z331,Z4128,Z331,Z331⟩,(R u93 Z1058 93),Z2013,Z3463⟩,⟨Z489,Z1232,Z2242,Z3792⟩,⟨Z702,(R Z1525 u29 29),(R (R Z2538 u115 115) u121 121),Z3946⟩⟩,⟨⟨⟨Z184,(R (R Z4048 u91 91) u124 124),Z184,Z184⟩,(R u82 (R u65 Z862 65) 82),Z1850,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z350,Z4144,Z350,Z350⟩,(R u82 Z1114 82),Z2044,Z3539⟩,⟨(R u107 Z545 107),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3866⟩,⟨(R Z745 u31 31),Z1546,Z2655,Z3967⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4080,(R u65 Z231 65),(R u65 Z231 65)⟩,Z917,Z1903,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z391,(R Z4160 u124 124),Z391,Z391⟩,(R (R Z1181 u95 95) u119 119),Z2063,Z3617⟩,⟨Z614,Z1398,Z2358,Z3906⟩,⟨Z780,(R (R Z1657 u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4016,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z806,Z1746,Z2898⟩,⟨⟨Z308,Z4106,Z308,Z308⟩,(R u82 Z1007 82),(R (R Z1979 u47 47) u55 55),Z3359⟩,⟨(R u65 Z443 65),Z1217,(R u123 (R u107 Z2204 107) 123),Z3760⟩,⟨Z659,(R u93 Z1490 93),(R (R Z2456 u47 47) u64 64),Z3931⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4035 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,Z822,(R u34 Z1814 34),Z3010⟩,⟨⟨Z335,Z4132,Z335,Z335⟩,(R u93 Z1069 93),Z2019,Z3488⟩,⟨(R Z510 u66 66),Z1239,(R u107 Z2256 107),Z3826⟩,⟨Z706,(R u93 Z1530 93),(R u34 (R u18 Z2561 18) 34),Z3952⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4067,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z894 18),Z1868,(R u61 (R Z3149 u29 29) 61)⟩,⟨⟨Z374,(R Z4148 u121 121),Z374,Z374⟩,(R u82 Z1121 82),Z2051,Z3559⟩,⟨Z565,(R u82 Z1331 82),Z2329,Z3874⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2692,Z3972⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4086,(R u65 Z238 65),(R u65 Z238 65)⟩,Z936,(R u34 Z1916 34),(R Z3228 u125 125)⟩,⟨⟨Z400,Z4164,Z400,Z400⟩,Z1187,(R Z2115 u121 121),Z3632⟩,⟨Z618,Z1402,Z2363,(R Z3912 u115 115)⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2778,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4000,(R u1 Z12 1),(R u1 Z12 1)⟩,Z789,(R u34 (R Z1729 u2 2) 34),Z2788⟩,⟨⟨Z261,Z4094,Z261,Z261⟩,(R (R Z965 u91 91) u115 115),(R u98 Z1932 98),Z3321⟩,⟨Z405,Z1197,(R u98 Z2145 98),Z3651⟩,⟨Z645,Z1412,Z2369,Z3917⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4022,(R u1 Z101 1),(R u1 Z101 1)⟩,Z811,Z1779,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z316,(R Z4111 u121 121),Z316,Z316⟩,(R u82 Z1012 82),Z1997,Z3420⟩,⟨(R u65 Z452 65),Z1225,(R u123 (R u107 Z2216 107) 123),Z3765⟩,⟨Z671,(R (R u93 Z1498 93) u125 125),Z2472,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z159,(R Z4041 u91 91),Z159,Z159⟩,Z827,(R u98 Z1829 98),Z3091⟩,⟨⟨Z343,Z4137,Z343,Z343⟩,(R u18 Z1089 18),Z2028,Z3498⟩,⟨Z518,(R u18 Z1290 18),(R u61 Z2284 61),Z3832⟩,⟨Z718,(R u93 Z1536 93),(R (R Z2615 u55 55) u59 59),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4073 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z906 82),Z1887,(R u61 Z3185 61)⟩,⟨⟨Z382,(R Z4153 u115 115),Z382,Z382⟩,(R (R Z1154 u31 31) u55 55),Z2056,Z3578⟩,⟨Z594,(R (R Z1363 u31 31) u59 59),Z2342,Z3897⟩,⟨(R (R Z773 u95 95) u111 111),Z1644,(R u61 Z2708 61),(R Z3978 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z793,(R u98 Z1735 98),Z2802⟩,⟨⟨Z287,(R Z4098 u121 121),Z287,Z287⟩,(R u18 Z973 18),(R u98 Z1942 98),Z3328⟩,⟨(R u1 Z414 1),Z1210,(R u98 Z2154 98),Z3683⟩,⟨(R u93 Z650 93),(R (R Z1442 u91 91) u124 124),Z2375,Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4027,(R u65 Z116 65),(R u65 Z116 65)⟩,Z815,Z1799,(R u61 Z2930 61)⟩,⟨⟨Z328,Z4125,Z328,Z328⟩,(R u93 Z1051 93),(R (R Z2009 u111 111) u119 119),Z3452⟩,⟨(R Z483 u2 2),Z1229,Z2236,Z3787⟩,⟨Z694,Z1513,(R (R Z2485 u111 111) u128 128),Z3942⟩⟩,⟨⟨⟨Z174,(R Z4045 u91 91),Z174,Z174⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z347,(R Z4141 u115 115),Z347,Z347⟩,(R u82 Z1107 82),Z2041,Z3524⟩,⟨Z539,(R u82 Z1316 82),Z2309,Z3861⟩,⟨Z722,Z1541,Z2647,Z3963⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4077 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z912 82),Z1898,Z3221⟩,⟨⟨Z386,(R Z4157 u115 115),Z386,Z386⟩,(R (R Z1177 u95 95) u119 119),Z2060,Z3614⟩,⟨Z611,Z1394,Z2354,Z3903⟩,⟨Z777,(R (R Z1654 u95 95) u128 128),Z2745,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4013 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z797,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z299 u66 66),Z4102,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z997 82),(R u98 Z1949 98),Z3339⟩,⟨(R u65 Z437 65),Z1214,(R u98 Z2161 98),Z3745⟩,⟨(R u93 Z656 93),(R u93 Z1478 93),Z2435,Z3927⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,Z819,(R u34 Z1811 34),Z2969⟩,⟨⟨Z332,Z4129,Z332,Z332⟩,(R u93 Z1063 93),Z2014,Z3464⟩,⟨Z497,Z1233,(R u107 Z2250 107),Z3800⟩,⟨Z703,(R u93 Z1527 93),(R u34 (R u18 Z2551 18) 34),Z3947⟩⟩,⟨⟨⟨Z185,(R Z4049 u91 91),Z185,Z185⟩,(R u82 (R u65 Z864 65) 82),Z1852,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z351,Z4145,Z351,Z351⟩,(R u82 Z1115 82),Z2045,Z3540⟩,⟨(R u107 Z547 107),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3868⟩,⟨(R (R Z747 u31 31) u47 47),Z1552,Z2656,Z3968⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4083,(R u65 Z232 65),(R u65 Z232 65)⟩,Z924,Z1905,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z392,Z4161,Z392,Z392⟩,Z1182,(R u107 Z2091 107),Z3618⟩,⟨Z615,Z1399,Z2359,Z3908⟩,⟨Z781,Z1659,(R (R Z2752 u119 119) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4017 u91 91),Z88,Z88⟩,Z807,Z1765,Z2901⟩,⟨⟨Z309,Z4107,Z309,Z309⟩,(R u82 Z1008 82),(R (R Z1982 u47 47) u55 55),Z3378⟩,⟨(R u65 Z446 65),Z1218,(R u123 (R u107 Z2206 107) 123),Z3761⟩,⟨(R u93 Z660 93),(R (R u93 Z1494 93) u95 95),(R (R Z2458 u47 47) u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,Z823,(R u34 Z1815 34),(R (R Z3013 u121 121) u124 124)⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,Z1072,Z2020,Z3491⟩,⟨Z512,(R Z1260 u29 29),(R u107 Z2258 107),Z3828⟩,⟨Z707,(R u93 Z1532 93),(R u98 (R u82 Z2577 82) 98),Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4069,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R Z900 u2 2) 18),Z1877,Z3177⟩,⟨⟨Z377,(R Z4149 u124 124),Z377,Z377⟩,Z1129,Z2052,Z3560⟩,⟨Z575,(R u82 Z1332 82),Z2330,Z3875⟩,⟨Z752,(R (R Z1629 u31 31) u64 64),(R (R Z2694 u115 115) u124 124),Z3974⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,Z938,(R u34 Z1917 34),(R Z3229 u128 128)⟩,⟨⟨Z401,(R (R Z4165 u121 121) u124 124),Z401,Z401⟩,Z1189,(R u34 Z2128 34),Z3635⟩,⟨Z619,Z1403,Z2364,Z3913⟩,⟨Z785,(R u98 (R u65 Z1689 65) 98),Z2781,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4006 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z790,(R u98 Z1730 98),Z2793⟩,⟨⟨Z262,Z4095,Z262,Z262⟩,(R (R Z967 u91 91) u115 115),(R u98 Z1936 98),Z3324⟩,⟨Z406,Z1199,(R u98 Z2148 98),Z3661⟩,⟨Z646,Z1413,Z2370,Z3918⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,Z812,(R u107 Z1781 107),(R Z2911 u128 128)⟩,⟨⟨Z317,(R Z4112 u124 124),Z317,Z317⟩,Z1021,(R (R Z2005 u111 111) u119 119),Z3434⟩,⟨Z455,Z1226,(R (R u107 Z2218 107) u111 111),Z3771⟩,⟨Z680,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2476,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4042 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,Z829,(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z344,(R Z4138 u121 121),Z344,Z344⟩,(R u18 Z1094 18),Z2031,Z3500⟩,⟨Z520,(R u18 Z1297 18),(R u61 Z2286 61),Z3848⟩,⟨Z719,Z1538,(R (R Z2616 u55 55) u59 59),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4074,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z907 82),Z1892,(R u61 Z3187 61)⟩,⟨⟨Z383,(R Z4154 u115 115),Z383,Z383⟩,(R (R Z1155 u31 31) u55 55),Z2057,Z3579⟩,⟨Z601,(R (R Z1364 u31 31) u59 59),Z2343,Z3899⟩,⟨(R (R Z774 u95 95) u111 111),Z1646,(R u61 Z2709 61),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,Z794,(R u98 Z1736 98),Z2805⟩,⟨⟨Z288,(R Z4099 u124 124),Z288,Z288⟩,(R u18 Z981 18),(R u98 Z1943 98),Z3333⟩,⟨(R u1 Z417 1),Z1211,(R u98 Z2157 98),Z3684⟩,⟨(R u93 Z652 93),(R (R Z1443 u91 91) u124 124),Z2377,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4028 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z816,(R u34 Z1801 34),Z2965⟩,⟨⟨Z329,Z4126,Z329,Z329⟩,Z1053,(R (R Z2010 u111 111) u119 119),Z3460⟩,⟨Z486,Z1230,Z2240,Z3789⟩,⟨Z695,Z1514,(R (R Z2486 u111 111) u128 128),Z3943⟩⟩,⟨⟨⟨Z175,(R Z4046 u91 91),Z175,Z175⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z348,(R Z4142 u115 115),Z348,Z348⟩,(R u82 Z1109 82),Z2042,Z3525⟩,⟨(R u107 Z542 107),(R u82 Z1319 82),Z2311,Z3864⟩,⟨Z723,Z1542,Z2652,(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z914 82),Z1900,Z3222⟩,⟨⟨Z387,Z4158,Z387,Z387⟩,(R (R Z1179 u95 95) u119 119),Z2061,Z3615⟩,⟨Z612,Z1395,Z2356,Z3904⟩,⟨Z778,(R (R Z1655 u95 95) u128 128),(R (R Z2747 u119 119) u125 125),(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4014 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,(R u82 Z998 82),(R u98 Z1950 98),Z3341⟩,⟨(R u65 Z440 65),Z1215,(R u98 Z2163 98),Z3756⟩,⟨Z657,(R u93 Z1479 93),Z2446,Z3928⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z820,(R u34 Z1812 34),Z2978⟩,⟨⟨Z333,(R Z4130 u121 121),Z333,Z333⟩,(R u93 Z1064 93),Z2016,Z3465⟩,⟨Z498,Z1234,(R u107 Z2253 107),Z3813⟩,⟨Z704,(R u93 Z1528 93),(R u34 (R u18 Z2557 18) 34),Z3948⟩⟩,⟨⟨⟨Z186,Z4065,Z186,Z186⟩,(R u82 (R u65 Z866 65) 82),Z1854,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z352,Z4146,Z352,Z352⟩,(R u82 Z1119 82),Z2046,Z3542⟩,⟨(R u107 Z551 107),(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3871⟩,⟨(R (R Z748 u31 31) u47 47),Z1606,Z2664,Z3969⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4084,(R u65 Z233 65),(R u65 Z233 65)⟩,Z934,(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z395,(R Z4162 u121 121),Z395,Z395⟩,Z1184,(R u107 Z2094 107),Z3619⟩,⟨Z616,Z1400,Z2361,Z3909⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),Z2753,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4019,(R u1 Z89 1),(R u1 Z89 1)⟩,Z808,(R Z1768 u43 43),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z310,(R Z4108 u115 115),Z310,Z310⟩,(R u82 Z1009 82),(R (R Z1983 u47 47) u55 55),Z3395⟩,⟨(R u65 Z447 65),Z1222,(R u123 (R u107 Z2210 107) 123),Z3762⟩,⟨(R u93 Z663 93),(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2459 u47 47) u64 64),(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z139,(R Z4037 u91 91),Z139,Z139⟩,Z824,(R u98 Z1826 98),(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z340,Z4134,Z340,Z340⟩,(R u18 Z1081 18),Z2021,Z3493⟩,⟨Z513,(R u93 Z1267 93),Z2262,Z3829⟩,⟨Z713,(R u93 Z1533 93),(R u98 (R u82 Z2583 82) 98),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,(R u82 Z901 82),Z1880,(R u61 Z3182 61)⟩,⟨⟨Z378,(R Z4150 u124 124),Z378,Z378⟩,Z1135,Z2053,Z3572⟩,⟨Z588,(R u82 Z1334 82),Z2331,Z3881⟩,⟨Z761,(R (R Z1630 u31 31) u64 64),(R (R Z2695 u115 115) u124 124),(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z244,(R Z4091 u115 115),Z244,Z244⟩,Z940,(R u34 Z1918 34),Z3317⟩,⟨⟨Z402,(R Z4166 u121 121),Z402,Z402⟩,Z1190,(R u34 Z2132 34),Z3639⟩,⟨Z620,Z1404,Z2365,Z3914⟩,⟨Z786,(R u98 (R u65 Z1692 65) 98),Z2782,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4007,(R u65 Z24 65),(R u65 Z24 65)⟩,Z791,(R u98 Z1731 98),Z2794⟩,⟨⟨(R Z272 u2 2),Z4096,(R Z272 u2 2),(R Z272 u2 2)⟩,Z970,(R u98 Z1937 98),Z3325⟩,⟨(R u1 Z408 1),Z1200,(R u98 Z2151 98),Z3670⟩,⟨(R u93 Z647 93),Z1432,Z2371,Z3919⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,Z813,(R u107 Z1790 107),(R u61 Z2917 61)⟩,⟨⟨Z318,Z4113,Z318,Z318⟩,Z1023,(R Z2006 u111 111),Z3439⟩,⟨Z460,Z1227,Z2223,Z3774⟩,⟨Z681,Z1500,(R (R Z2482 u111 111) u128 128),Z3939⟩⟩,⟨⟨⟨Z172,(R Z4043 u91 91),Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z345,(R Z4139 u124 124),Z345,Z345⟩,(R u18 Z1095 18),Z2039,Z3517⟩,⟨Z524,(R u18 Z1299 18),(R u61 Z2296 61),Z3854⟩,⟨Z720,Z1539,(R (R Z2619 u55 55) u59 59),Z3960⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4075,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z909 82),Z1893,(R Z3203 u64 64)⟩,⟨⟨Z384,(R (R Z4155 u115 115) u121 121),Z384,Z384⟩,Z1158,Z2058,Z3602⟩,⟨Z605,(R (R Z1366 u31 31) u59 59),Z2344,Z3900⟩,⟨(R (R Z775 u95 95) u111 111),Z1649,(R u61 Z2720 61),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4011 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,Z795,(R u98 Z1737 98),Z2859⟩,⟨⟨(R Z296 u66 66),(R Z4100 u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z3335⟩,⟨(R u1 Z420 1),Z1212,(R u98 Z2158 98),Z3686⟩,⟨Z653,(R (R Z1444 u91 91) u124 124),Z2380,Z3925⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4029,(R u65 Z118 65),(R u65 Z118 65)⟩,Z817,(R u34 Z1803 34),Z2966⟩,⟨⟨Z330,(R Z4127 u115 115),Z330,Z330⟩,(R u93 Z1057 93),Z2011,Z3462⟩,⟨Z488,Z1231,Z2241,Z3791⟩,⟨Z701,Z1516,Z2513,(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z176,(R (R Z4047 u91 91) u121 121),Z176,Z176⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z349,Z4143,Z349,Z349⟩,(R u82 Z1113 82),Z2043,Z3536⟩,⟨Z543,(R u82 Z1322 82),Z2320,Z3865⟩,⟨Z724,Z1545,Z2654,Z3966⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4079,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 (R Z916 u66 66) 82),Z1901,Z3223⟩,⟨⟨Z388,(R Z4159 u121 121),Z388,Z388⟩,(R (R Z1180 u95 95) u119 119),Z2062,Z3616⟩,⟨Z613,Z1397,Z2357,Z3905⟩,⟨Z779,(R (R Z1656 u95 95) u128 128),(R (R Z2748 u119 119) u125 125),(R Z3984 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,Z805,(R u98 (R Z1745 u66 66) 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z302,Z4105,Z302,Z302⟩,(R u82 Z1000 82),Z1958,Z3352⟩,⟨(R u65 Z441 65),Z1216,(R u123 (R u107 Z2199 107) 123),Z3758⟩,⟨(R u93 Z658 93),(R u93 Z1481 93),Z2448,Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,Z821,(R u34 Z1813 34),Z2990⟩,⟨⟨Z334,(R Z4131 u124 124),Z334,Z334⟩,Z1065,Z2017,Z3467⟩,⟨(R Z509 u66 66),Z1235,(R u107 Z2254 107),Z3823⟩,⟨Z705,(R u93 Z1529 93),(R u34 (R u18 Z2560 18) 34),Z3951⟩⟩,⟨⟨⟨Z187,Z4066,Z187,Z187⟩,(R u18 Z890 18),Z1867,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z353,(R Z4147 u121 121),Z353,Z353⟩,(R u82 Z1120 82),Z2047,Z3543⟩,⟨(R u107 Z556 107),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3872⟩,⟨(R (R Z749 u31 31) u47 47),Z1617,Z2671,Z3971⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4085,(R u65 Z237 65),(R u65 Z237 65)⟩,Z935,(R u34 Z1912 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z399,(R Z4163 u124 124),Z399,Z399⟩,Z1186,(R u107 Z2103 107),Z3620⟩,⟨Z617,Z1401,Z2362,Z3911⟩,⟨Z783,(R u34 (R u1 Z1666 1) 34),Z2755,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,Z809,(R Z1770 u43 43),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z314,Z4109,Z314,Z314⟩,(R u82 Z1010 82),(R (R Z1984 u47 47) u55 55),Z3397⟩,⟨(R u65 Z449 65),Z1223,(R u107 Z2211 107),Z3763⟩,⟨(R u93 Z664 93),(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3935⟩⟩,⟨⟨⟨Z141,(R Z4038 u91 91),Z141,Z141⟩,Z825,(R u98 Z1827 98),(R Z3017 u124 124)⟩,⟨⟨Z341,(R Z4135 u115 115),Z341,Z341⟩,(R u18 Z1082 18),Z2025,Z3495⟩,⟨Z515,(R (R Z1285 u91 91) u121 121),Z2267,Z3830⟩,⟨Z714,(R u93 Z1534 93),(R u98 (R u82 Z2586 82) 98),Z3956⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4071,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z902 82),Z1881,(R u61 Z3183 61)⟩,⟨⟨Z379,Z4151,Z379,Z379⟩,(R (R Z1151 u31 31) u55 55),Z2054,Z3575⟩,⟨Z590,Z1349,Z2333,Z3895⟩,⟨(R Z771 u95 95),(R (R Z1631 u31 31) u64 64),(R (R Z2697 u115 115) u124 124),Z3976⟩⟩,⟨⟨⟨Z249,(R Z4092 u115 115),Z249,Z249⟩,Z941,(R u34 Z1922 34),Z3318⟩,⟨⟨Z403,(R Z4167 u124 124),Z403,Z403⟩,Z1191,(R u34 Z2134 34),Z3641⟩,⟨Z622,Z1407,Z2367,(R Z3915 u121 121)⟩,⟨Z787,(R u98 (R u65 Z1694 65) 98),Z2783,Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
