import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 119861129461846) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288719399) (lf 14564368595) (lf 3522841)) (node (lf 7600842271574581174410) (lf 12416639155) (lf 120960977617098) (lf 3309929)) (node (lf 7895918115861830975622) (lf 125358554317000) (lf 1044962122311188646) (lf 13825704014)) (node (lf 123705863905425) (lf 12322785372643846045710) (lf 64329148424243) (lf 15369355310))) (node (node (node (lf 10134560903) (lf 136354072559706) (lf 10134560903) (lf 10134560903)) (lf 62126769446929) (lf 119311441748167) (lf 3309875)) (node (lf 3422724115) (lf 136901614297269) (lf 14832853149) (lf 3187075)) (node (lf 6789122479188201341064) (lf 1035941177416278150) (lf 9150666052579048063144) (lf 10603749406)) (node (lf 1417385) (lf 53331750395921) (lf 1675405039932047444) (lf 128655075131446))) (node (node (node (lf 756688309946753158) (lf 16644874360) (lf 756688309946753158) (lf 756688309946753158)) (lf 132504104607889) (lf 66526426882073) (lf 3227973)) (node (lf 117108525670547) (lf 12550815914) (lf 123709890961617) (lf 123154966773776)) (node (lf 1302559) (lf 15638012041) (lf 132507057873101) (lf 12482723875)) (node (lf 127005875364007) (lf 132506252353737) (lf 136905641238745) (lf 136351925076026))) (node (node (lf 96216999387275) (lf 6863008549520194945170) (lf 123709622493337) (lf 3391835)) (node (lf 47832446984199) (lf 12953526449) (lf 958565) (lf 117657945423896)) (node (lf 53330676293657) (lf 1053962173263995018) (lf 843823) (lf 15704342563)) (node (lf 129204361732267) (lf 133604958691475) (lf 3195139) (lf 15033172035)))) (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 97318524510351) (lf 14832836821) (lf 3473695)) (node (lf 44533509398537) (lf 12416639127) (lf 1810525) (lf 3391859)) (node (lf 48932092911641) (lf 118211393167559) (lf 66528037642343) (lf 1876124)) (node (lf 8265006124671624741008) (lf 113813078204559) (lf 1666395090623021106) (lf 133052584837166))) (node (node (node (lf 11208351879) (lf 128657893703776) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 118761685926086) (lf 3506487)) (node (lf 10134659219) (lf 106115288703129) (lf 123709890863261) (lf 83572547584016)) (node (lf 7969822190145161576584) (lf 7047028807) (lf 1925227) (lf 123155906297886)) (node (lf 1876141) (lf 123709085573325) (lf 16443662549) (lf 105565599039546))) (node (node (node (lf 13624270987) (lf 136354877866086) (lf 13624270987) (lf 13624270987)) (lf 8855301943827497320592) (lf 66526963769369) (lf 3162439)) (node (lf 954862087519248530) (lf 1581239) (lf 123709823844512) (lf 131951059927056)) (node (lf 10805829775) (lf 12175328513094859710530) (lf 16175177933) (lf 548899)) (node (lf 8486285992611741450374) (lf 8855446076609906966728) (lf 136905573990584) (lf 119859653066816))) (node (node (lf 113809185431687) (lf 8929061901273685835922) (lf 136904298930329) (lf 3244381)) (node (lf 87421443301511) (lf 614467) (lf 2007269) (lf 126454038577176)) (node (lf 123705863954589) (lf 14027432139) (lf 7584161841) (lf 16241279011)) (node (lf 102816082649227) (lf 133605361344659) (lf 3293443) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 14832803989) (lf 3195173)) (node (lf 114910844690577) (lf 100617327796375) (lf 123709890978005) (lf 3277173)) (node (lf 101715094462613) (lf 118210990497927) (lf 132506789404873) (lf 16241623154)) (node (lf 1368227) (lf 114363102445710) (lf 133605898215603) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 15436914790) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 118761685827734) (lf 3350935)) (node (lf 14161207443) (lf 136902151184553) (lf 8265136760400524181660) (lf 95667175669776)) (node (lf 6107389983) (lf 14564270279) (lf 130307900137643) (lf 128653464518686)) (node (lf 30239724199943) (lf 132505178595529) (lf 16443416757) (lf 119859250413626))) (node (node (node (lf 17043571204103) (lf 133057014022256) (lf 17043571204103) (lf 17043571204103)) (lf 11289668611578869858322) (lf 119311441764505) (lf 3342667)) (node (lf 47830836387863) (lf 1532079) (lf 1859683) (lf 86871619387416)) (node (lf 18144022437905) (lf 129207314784459) (lf 925803) (lf 14362001443)) (node (lf 11342766217) (lf 1728595) (lf 16376496348) (lf 126456722931776))) (node (node (lf 113810124955787) (lf 12416622741) (lf 9150593986187843240088) (lf 3440993)) (node (lf 118207768879239) (lf 630857) (lf 6913024039) (lf 136349643374616)) (node (lf 123708011454623) (lf 15906513101) (lf 132507057660081) (lf 102266258800686)) (node (lf 6862972516324592599178) (lf 1089990970954113170) (lf 3514795) (lf 123159127523406)))) (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 1540279456911474758) (lf 3326245)) (node (lf 7674638256168252850312) (lf 35737953558553) (lf 14832853205) (lf 3375481)) (node (lf 119307817394325) (lf 127007486173319) (lf 136905372803273) (lf 95668115193886)) (node (lf 19596607522) (lf 53331750412361) (lf 133605831098546) (lf 123157516910646))) (node (node (node (lf 110511187370119) (lf 16108003440) (lf 110511187370119) (lf 110511187370119)) (lf 132503030833297) (lf 53332287348809) (lf 3522881)) (node (lf 86321931657363) (lf 9150449853405433594024) (lf 1585320401323098192) (lf 9664225296)) (node (lf 120957017759892) (lf 15638077641) (lf 1062978719843958954) (lf 11677319203)) (node (lf 127005338443943) (lf 132505178595473) (lf 1693419988130267224) (lf 126456320278586))) (node (node (lf 43432789794823) (lf 133602810945683) (lf 136903762043081) (lf 3424599)) (node (lf 47832446984211) (lf 1433759) (lf 1089997568963535010) (lf 102264782405656)) (node (lf 53328528793617) (lf 129207314768011) (lf 876647) (lf 15033172003)) (node (lf 15637815465) (lf 133605092925651) (lf 16376496348) (lf 136352327729216))) (node (node (lf 113811198697607) (lf 1396146674501828646) (lf 1794139) (lf 3162467)) (node (lf 118208171532423) (lf 1876169) (lf 127008828350631) (lf 12215091254)) (node (lf 106113677893777) (lf 5436465223) (lf 132506990543024) (lf 117659421818926)) (node (lf 15906218155) (lf 7852466261) (lf 3277077) (lf 128656685744206))))) (node (node (node (node (node (lf 1138823) (lf 123159664394326) (lf 1138823) (lf 1138823)) (lf 3288719375) (lf 14832804051) (lf 3359007)) (node (lf 7600842271574581174406) (lf 101717107957927) (lf 14765744338) (lf 3285391)) (node (lf 7896026202252887867526) (lf 1630279) (lf 127558852591782) (lf 14362574934)) (node (lf 123708011454617) (lf 114912858300615) (lf 1666395641519816786) (lf 126455514972206))) (node (node (node (lf 11208302727) (lf 15033213024) (lf 11208302727) (lf 11208302727)) (lf 106114751783085) (lf 119311441748119) (lf 3359031)) (node (lf 188435) (lf 136902151184567) (lf 15101305045) (lf 3219847)) (node (lf 7969714099905612644488) (lf 1035945575462789254) (lf 8855486620552901755048) (lf 113260301500446)) (node (lf 1482921) (lf 62128917192777) (lf 16712114419) (lf 131953610063926))) (node (node (node (lf 900812294115631238) (lf 128658296356966) (lf 900812294115631238) (lf 900812294115631238)) (lf 7084346957107568115856) (lf 66526963769429) (lf 3260741)) (node (lf 99516339658901) (lf 2588730) (lf 123709890896033) (lf 15369109520)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 132507057873069) (lf 12483584058)) (node (lf 127005338427527) (lf 123709085524113) (lf 136905641238713) (lf 12885450816))) (node (node (lf 113809185431691) (lf 8929061901273753084066) (lf 136903762026649) (lf 3440987)) (node (lf 87421443301523) (lf 12953460897) (lf 1876195) (lf 119856968712216)) (node (lf 53330676293649) (lf 1679437) (lf 647215) (lf 15704809578)) (node (lf 102815948431499) (lf 133605361377491) (lf 3219847) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 128657222615126) (lf 1335435) (lf 1335435)) (lf 11879702695) (lf 16443449557) (lf 3490079)) (node (lf 88520417992841) (lf 101717107859607) (lf 53332555817045) (lf 3424627)) (node (lf 84628054252200188107210772) (lf 127007486189767) (lf 66528037642313) (lf 15436316774)) (node (lf 319523) (lf 114363102478534) (lf 134706483716307) (lf 136351119769646))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 972895731106496662) (lf 3522871)) (node (lf 12013707411) (lf 136902151184565) (lf 15101304989) (lf 10470162448)) (node (lf 7969822190145161560200) (lf 7047094345) (lf 7181459531) (lf 10604027934)) (node (lf 1876149) (lf 132505178595533) (lf 16443662517) (lf 12482797626))) (node (node (node (lf 13624500363) (lf 131957099724906) (lf 13624500363) (lf 13624500363)) (lf 8855301943827497287824) (lf 66526426767385) (lf 3211591)) (node (lf 1237015) (lf 1581231) (lf 123709823778976) (lf 133050571571216)) (node (lf 10671546511) (lf 120410416455883) (lf 16175177901) (lf 1335363)) (node (lf 8486322021408760414342) (lf 8265082710607389065360) (lf 136904768684216) (lf 123158187999296))) (node (node (lf 96217938927759) (lf 12416622771) (lf 136903761928345) (lf 3318163)) (node (lf 100615985504407) (lf 680003) (lf 1892455) (lf 128653061865496)) (node (lf 88521357598865) (lf 14832738507) (lf 7583965233) (lf 16241680498)) (node (lf 129205167055019) (lf 981902380739747986) (lf 3326211) (lf 16643981379)))) (node (node (node (node (lf 1006706695) (lf 123159932829786) (lf 1006706695) (lf 1006706695)) (lf 11745452175) (lf 16443416725) (lf 3227941)) (node (lf 792721505079378056) (lf 12282290327) (lf 123709890977997) (lf 3309941)) (node (lf 119307280507029) (lf 127007083520135) (lf 132506789404841) (lf 16644276344)) (node (lf 1400995) (lf 113813011087502) (lf 134156727894226) (lf 113261912113206))) (node (node (node (lf 7305658333200028598407) (lf 15704342629) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 118211594469526) (lf 3375425)) (node (lf 14161436819) (lf 136902151184537) (lf 1843297) (lf 100065222246416)) (node (lf 6107389971) (lf 15638012103) (lf 129207851638955) (lf 131951999451166)) (node (lf 56628540203047) (lf 114912858284177) (lf 9150688575524852891828) (lf 123157785346106))) (node (node (node (lf 25840603766799) (lf 136355548954736) (lf 25840603766799) (lf 25840603766799)) (lf 11289920815357025861650) (lf 123709622509769) (lf 3457359)) (node (lf 47832447000599) (lf 1532063) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 35736342749209) (lf 129207314800843) (lf 925799) (lf 14362632278)) (node (lf 15637749927) (lf 63227757764691) (lf 1999084) (lf 128655746220096))) (node (node (lf 113811198697611) (lf 16443187381) (lf 9150562459341049888920) (lf 3490145)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 128108608643271) (lf 10604478494)) (node (lf 88521223381137) (lf 15906611405) (lf 132506789224625) (lf 105564793733166)) (node (lf 8633913990596238000266) (lf 1744981) (lf 3547567) (lf 13825253454)))) (node (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 1540279456911474710) (lf 3162407)) (node (lf 936845490254913672) (lf 66524816023607) (lf 121510733455517) (lf 3424633)) (node (lf 101715094446217) (lf 127008023044231) (lf 136905372803241) (lf 100066161770526)) (node (lf 1384611) (lf 62128917192783) (lf 2007157) (lf 12214640694))) (node (node (node (lf 92919001391241) (lf 16241279077) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 66526963769431) (lf 3547567)) (node (lf 99516071190675) (lf 1531963) (lf 1585320401323098144) (lf 113259361976336)) (node (lf 14765260957) (lf 14027399305) (lf 129758144315562) (lf 11678277678)) (node (lf 100616656707719) (lf 132506252353741) (lf 1693419988130267192) (lf 128655343566906))) (node (node (lf 43433863667727) (lf 133603213631667) (lf 119311441666201) (lf 3490135)) (node (lf 30238650327047) (lf 864793395251757214) (lf 1089999767986790562) (lf 105563317338136)) (node (lf 53330676293663) (lf 1053962173398221003) (lf 876623) (lf 15033720928)) (node (lf 12416524425) (lf 118211795902611) (lf 16376496348) (lf 13825065027))) (node (node (lf 113811198828687) (lf 1396146674501828630) (lf 1558296054712647754) (lf 3309923)) (node (lf 118209782210711) (lf 1745101) (lf 127558852821190) (lf 12483526714)) (node (lf 123705863938193) (lf 5436465167) (lf 132506722107568) (lf 119858445107246)) (node (lf 15906250925) (lf 7852499029) (lf 3375385) (lf 131955220676686))))) (node (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 16443416787) (lf 3408159)) (node (lf 7600842271574514024582) (lf 101717107957911) (lf 14765744330) (lf 3482023)) (node (lf 7896026205551422750854) (lf 56630687948871) (lf 127008761233574) (lf 14631010394)) (node (lf 123708011454609) (lf 114912858300559) (lf 1666395641519816754) (lf 128654538260526))) (node (node (node (lf 13355786375) (lf 15369764960) (lf 13355786375) (lf 13355786375)) (lf 97318524526737) (lf 119311441649815) (lf 3408183)) (node (lf 417811) (lf 136901614297257) (lf 123709890928797) (lf 3416479)) (node (lf 7969822190145161576596) (lf 1646665) (lf 9150634525732254580904) (lf 117658348077086)) (node (lf 1876137) (lf 53331750363153) (lf 136905641320661) (lf 133053121708086))) (node (node (node (lf 900812294652502150) (lf 131956831289446) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855301943827497320616) (lf 66526426865689) (lf 3293509)) (node (lf 117108525703317) (lf 2588736) (lf 123709622460577) (lf 126453501706256)) (node (lf 1288047087694561294) (lf 1663051) (lf 15906726093) (lf 12885426211)) (node (lf 127005875298439) (lf 132505178546321) (lf 136905574121688) (lf 113262583201856))) (node (node (lf 87420906365063) (lf 8929043885775664726162) (lf 136904298930377) (lf 3490139)) (node (lf 100615582834835) (lf 106115221553312) (lf 1908965) (lf 123155503644696)) (node (lf 88521357631641) (lf 5436448843) (lf 1974385) (lf 16107044899)) (node (lf 129205167038635) (lf 120410953375891) (lf 3227907) (lf 15704342595)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 14564368533) (lf 3522847)) (node (lf 97317584773263) (lf 12282388647) (lf 53332555817037) (lf 3506547)) (node (lf 84628054252200188107210760) (lf 113812943986823) (lf 13282160193960349040712) (lf 15704752234)) (node (lf 417827) (lf 936862535504150670) (lf 134706483716275) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 133055940280416) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 118761685926038) (lf 3244349)) (node (lf 14161191059) (lf 136901614280857) (lf 14832803997) (lf 86871082516496)) (node (lf 3959676947) (lf 5436416009) (lf 130307900334283) (lf 15369224222)) (node (lf 1026919682631073954) (lf 114912858316945) (lf 16712114389) (lf 113262180548666))) (node (node (node (lf 111062084075659) (lf 133056611369066) (lf 111062084075659) (lf 111062084075659)) (lf 1466419) (lf 123709622509781) (lf 3342663)) (node (lf 17044108140563) (lf 1581215) (lf 123709555343520) (lf 136349106503696)) (node (lf 87971601760398) (lf 129206509478091) (lf 132507057627309) (lf 13825064995)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 1121530463204868280) (lf 12885729344))) (node (node (lf 113810124972175) (lf 12148170901) (lf 9150593986187843240136) (lf 3375457)) (node (lf 118208171548823) (lf 811075) (lf 7047274535) (lf 131951596797976)) (node (lf 123705863954585) (lf 15906480331) (lf 132507057856721) (lf 16644333688)) (node (lf 129204361715851) (lf 1089988771796639890) (lf 3350935) (lf 117661569302606)))) (node (node (node (node (lf 2617368583) (lf 14630559834) (lf 2617368583) (lf 2617368583)) (lf 11745419407) (lf 9003002018649834406036) (lf 3260709)) (node (lf 936836693155233928) (lf 828762948696850582) (lf 15101305051) (lf 3342709)) (node (lf 101715631349911) (lf 127008023109831) (lf 136904835915977) (lf 10603487262)) (node (lf 1466531) (lf 1712209) (lf 134156727894194) (lf 117659958689846))) (node (node (node (lf 40133852274697) (lf 15705350250) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766673) (lf 1777753) (lf 3440961)) (node (lf 945853788350218387) (lf 136901614182553) (lf 53332555800657) (lf 102264245534736)) (node (lf 10738704532) (lf 13490512009) (lf 129758144512202) (lf 133051511095326)) (node (lf 56628540137479) (lf 132506252353743) (lf 2039929) (lf 12483076154))) (node (node (node (lf 43432789811215) (lf 136355683172466) (lf 43432789811215) (lf 43432789811215)) (lf 133602945179827) (lf 136904298930391) (lf 3359063)) (node (lf 30238650327059) (lf 1499311) (lf 133606435250403) (lf 95667712540696)) (node (lf 53328528793625) (lf 120410416439435) (lf 925775) (lf 14630469667)) (node (lf 12416589993) (lf 63228026216531) (lf 1999068) (lf 131954281152576))) (node (node (lf 96217938911367) (lf 16443154581) (lf 9150593986187843141784) (lf 3514795)) (node (lf 118208171532435) (lf 1679561) (lf 128108608643239) (lf 1335452)) (node (lf 106113677893785) (lf 1695823) (lf 132506990739664) (lf 11677491246)) (node (lf 8633913991695749628042) (lf 6241820755) (lf 3383707) (lf 15369617486)))) (node (node (node (node (lf 4765048839) (lf 131956025983066) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 1540279456911376406) (lf 3211559)) (node (lf 1204243) (lf 66524279136281) (lf 14832853197) (lf 3449251)) (node (lf 119309428007061) (lf 1035945575865450695) (lf 132506789159081) (lf 102265185058846)) (node (lf 1417379) (lf 53331750412305) (lf 66528306159701) (lf 15369420854))) (node (node (node (lf 110511187435657) (lf 16242221170) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607913) (lf 53332287348761) (lf 3178821)) (node (lf 117108257235091) (lf 483379) (lf 1585320401323032608) (lf 117657408552976)) (node (lf 14765236372) (lf 15638143177) (lf 129207784521898) (lf 12214255651)) (node (lf 127005875314855) (lf 123709085556881) (lf 1693419988130136120) (lf 131953878499386))) (node (node (lf 9961593105863934074886) (lf 133602945163411) (lf 136903762043033) (lf 3539287)) (node (lf 47830836371463) (lf 1581121) (lf 827491) (lf 10201096216)) (node (lf 35736342700049) (lf 981897982156300426) (lf 876591) (lf 1876131)) (node (lf 15637881001) (lf 133605361361107) (lf 3162371) (lf 14362001475))) (node (node (lf 6420178585566483398790) (lf 1396146674501730326) (lf 121510733439179) (lf 3342691)) (node (lf 118209782145159) (lf 1876173) (lf 127558852821158) (lf 12886179904)) (node (lf 123708011454621) (lf 5302214727) (lf 1085497268139327664) (lf 123156980039726)) (node (lf 129754184655018) (lf 6241820693) (lf 3424537) (lf 133054732320846))))) (node (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 14295916693) (lf 3440927)) (node (lf 44533509398543) (lf 12416639143) (lf 14698561738) (lf 3359091)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 1908841) (lf 15033663584)) (node (lf 7084274890716363292816) (lf 114912858267791) (lf 1666395641519685682) (lf 131953073193006))) (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 132503030849709) (lf 118211661586583) (lf 3424567)) (node (lf 679955) (lf 136901614297241) (lf 15101305037) (lf 3383707)) (node (lf 7969822186296669536392) (lf 5436416071) (lf 9150666052578913616040) (lf 119857371365406)) (node (lf 1482925) (lf 62128917192721) (lf 136905641320629) (lf 136351656640566))) (node (node (node (lf 11476787339) (lf 133056342933606) (lf 11476787339) (lf 11476787339)) (lf 8855234388183685070992) (lf 66526963769417) (lf 3342661)) (node (lf 954862087250813074) (lf 1581243) (lf 123709823844560) (lf 128652524994576)) (node (lf 10805829783) (lf 50033081294923) (lf 15906726061) (lf 12886237248)) (node (lf 6715398561535624495238) (lf 132506252353681) (lf 136905574121656) (lf 117660629778496))) (node (node (lf 96216999387271) (lf 8929061900174174208146) (lf 123709622395033) (lf 3539291)) (node (lf 118207768879251) (lf 581699) (lf 1941733) (lf 15369175064)) (node (lf 88521357631633) (lf 6241787981) (lf 7584161873) (lf 16107462768)) (node (lf 129204227498123) (lf 133605092909203) (lf 3252619) (lf 16107044931)))) (node (node (node (node (lf 89070240874630) (lf 133055269191766) (lf 89070240874630) (lf 89070240874630)) (lf 11879702671) (lf 16443482325) (lf 3178789)) (node (lf 97317584773257) (lf 12282388631) (lf 1567303803656110156) (lf 3539315)) (node (lf 84122774184073) (lf 127008023060679) (lf 136905372803303) (lf 16107405424)) (node (lf 811043) (lf 114363102478478) (lf 134706483585203) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 972895731106496662) (lf 3277117)) (node (lf 12013723795) (lf 106115288604825) (lf 14832738461) (lf 10939924496)) (node (lf 6107160595) (lf 14027399367) (lf 130307900334251) (lf 126454441230366)) (node (lf 1368103) (lf 123709085573321) (lf 16712114357) (lf 117660227125306))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 136903762043093) (lf 3162443)) (node (lf 30238650343447) (lf 1532087) (lf 1013430876934635680) (lf 10470227992)) (node (lf 1318945) (lf 113813212455051) (lf 8855504637150434525356) (lf 13825761358)) (node (lf 12416524455) (lf 8855446076609772716176) (lf 16443613405) (lf 15369502784))) (node (node (lf 113811198713999) (lf 16443154611) (lf 8265118743802991411352) (lf 3408225)) (node (lf 100615582834823) (lf 598083) (lf 6913024071) (lf 133051108442136)) (node (lf 123705863954577) (lf 14832771277) (lf 132507057856689) (lf 100067235512366)) (node (lf 129205167022219) (lf 1089990970819895442) (lf 3449251) (lf 119860592590926)))) (node (node (node (node (lf 4764852231) (lf 15369715802) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 1761367) (lf 3309861)) (node (lf 936845490254913678) (lf 1515577) (lf 123709890977949) (lf 3252619)) (node (lf 119307817394327) (lf 118211393151111) (lf 136904835915945) (lf 10940039198)) (node (lf 1859747) (lf 53331750412365) (lf 134156727763122) (lf 119858981978166))) (node (node (node (lf 84122371432583) (lf 16107044965) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607917) (lf 53332287348821) (lf 3506497)) (node (lf 151738241949714) (lf 7084382990303170461848) (lf 53332555800609) (lf 105562780467216)) (node (lf 120957017759892) (lf 14564335817) (lf 129758144512170) (lf 136350046027806)) (node (lf 10847144907794593103878) (lf 123709085573265) (lf 66528305946681) (lf 15369453626))) (node (node (lf 43433863553039) (lf 133603213615283) (lf 123709622509721) (lf 3408215)) (node (lf 47830836371475) (lf 1499295) (lf 1053968771944571042) (lf 100065759117336)) (node (lf 35736342749201) (lf 129206509461643) (lf 925743) (lf 14631067738)) (node (lf 11879653513) (lf 120410953392339) (lf 1933532) (lf 133053792796736))) (node (node (lf 113810124955783) (lf 1499191) (lf 9150593986187708924056) (lf 3539297)) (node (lf 118209782145171) (lf 1745097) (lf 128108608413863) (lf 11678220334)) (node (lf 123705863938201) (lf 5436465227) (lf 132506990739632) (lf 113261375242286)) (node (lf 11879686315) (lf 7852433491) (lf 3244303) (lf 126457662455886)))) (node (node (node (node (lf 9597689991) (lf 133055537627226) (lf 9597689991) (lf 9597689991)) (lf 62125695688721) (lf 1540278906820018198) (lf 3309863)) (node (lf 172051) (lf 66524816023577) (lf 121510733389981) (lf 3539321)) (node (lf 101715631349897) (lf 963883583378350214) (lf 136904835670185) (lf 105563719991326)) (node (lf 1482915) (lf 62128917192781) (lf 1675403390463279188) (lf 126456051843126))) (node (node (node (lf 110512261243017) (lf 16643981413) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 66526426882121) (lf 3195205)) (node (lf 99516339626131) (lf 12550824107) (lf 1585320401054597152) (lf 119856431841296)) (node (lf 120957017759892) (lf 14564270217) (lf 16175177963) (lf 12215148598)) (node (lf 127004935774343) (lf 132505178579089) (lf 1693419987324829752) (lf 133053390143546))) (node (node (lf 87420906365067) (lf 133603213598867) (lf 136904298930389) (lf 3359067)) (node (lf 47832447049751) (lf 1441187618644951072) (lf 860261) (lf 113259898847256)) (node (lf 53328528744465) (lf 1053955576194228362) (lf 843855) (lf 15436374118)) (node (lf 15637749897) (lf 120410819158163) (lf 3187075) (lf 14630469699))) (node (node (lf 7600842263877932630150) (lf 1396146124410372118) (lf 120960977617098) (lf 3211625)) (node (lf 6715326495144419672198) (lf 1876181) (lf 1044962122311188646) (lf 1278019)) (node (lf 106113677861009) (lf 5302181903) (lf 1990771) (lf 11677769774)) (node (lf 1433647) (lf 7852433429) (lf 3490073) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dca42bc3e30851 0x1ada10fc21f0442 0x87e10f86b1043a 0x21662a985550fed) (w 0xe3a42dc3370601 0xcbc1c7485d872a 0x155c3c1485f8726 0x15843c34861908a)) (q (w 0x180a430c8610aa6 0x4c43dc46038d4e 0x219622486e890c7 0x1f02433c6a70c65) (w 0x11c03e48698262 0x21b61d6838e90d7 0xb7c31cc5f30c71 0x2124432882690df))) (q (q (w 0xb7c2f8863690cb 0x1a7434d48718c16 0x16ec43ac63510e7 0xcdc23b487785be) (w 0x21ee26a84fa90f3 0x19c243ec45b0601 0x1a6e34d887f8d3a 0x220e2de8881897e)) (q (w 0x2062442c15b097d 0x180c336486390c6 0x22263538698910f 0x1cca445c6a70cd9) (w 0x223640e87bd0262 0x11fa444c8890c45 0x74c293488f86a6 0x224e01383909123)))) (q (q (q (w 0xe4444ac36910b5 0xeb41d98300912f 0x185e30b81989133 0x183244dc34f0601) (w 0x18b416145f38be6 0xb0e0cc86130bce 0xe422f3c21d05bd 0x4c4394460d8606)) (q (w 0x18b6098872e8c27 0x211244ec0f10861 0xe4a44fc5510ab2 0x55c3604897912e) (w 0x97c00748a182b6 0xedc1c848a3832a 0x229e14d8278914b 0x22a619783370861))) (q (q (w 0x22ae0aa80cf0289 0x174a456c26b04c1 0x12543e548af83f2 0x14fc2ba48b18f92) (w 0x22d629f853a9167 0x132c45bc4011129 0x22e624284830992 0x165a45dc45d0b95)) (q (w 0x14fc29a48bd8b46 0x230623384cc917f 0x1712461c3b50999 0xb2c38c48c58a32) (w 0x1d4c00748c7859a 0x1dbc03d87929193 0x19ce33a86729197 0x1a1432948cd8c6e))))) (q (q (q (q (w 0x1a161e084cc8ca7 0x9f42f7c5ef0c4d 0x197e353865e8c4f 0x1d5c00748cf8cda) (w 0x1d1e3a3800e8eaf 0x3a3adc75b001d 0xebc18047438e86 0x132426684a70946)) (q (w 0x234e18a838a91a3 0xc0425383a90995 0x2356468846708c2 0x129c46bc4a30601) (w 0x236e1a5848491b3 0x114443e48dd893a 0x205c46a87ee90fb 0x139c27485d291bf))) (q (q (w 0x238e1d4830091c3 0x1d76180875d001d 0x18cc472c6a70c45 0x18a2474c27d11cf) (w 0x13a42e848eb8be2 0x1a7432c48ed89ce 0x1074478c60711df 0x23d6353865491e7)) (q (w 0x17bc30348f78d32 0x1cfe39f800e91f3 0x1f1c3ca829b1021 0x23f624e830091f7) (w 0x1e643ca843b0f4d 0x240647a866c91ff 0x17222f8c5f10c15 0x219c32a460b88ba)))) (q (q (q (w 0x1f2c14d882e8cab 0x23b445c48678f32 0x201c3a981ac9207 0x241631e82f28ea7) (w 0x1ccc483c5550e45 0x155c2b0850c9213 0x24362aa87c49217 0x17b60cc85ed0c31)) (q (w 0x1d1a30cc5a30b91 0x15242ba490f80e2 0x243e48787c49223 0x1652489c1eb0a75) (w 0x135429b49158b46 0x246624a8482922f 0x195c330c6a50cc1 0x24762d185c49237))) (q (q (w 0x247e406850f1011 0x140a490c5490af1 0x1e1a491c1b90a26 0x1f2492c7830a1e) (w 0x249e1c8838b0092 0x132479c8f30289 0x1544398492986d6 0x157c391492b8e66)) (q (w 0x156c398492d8e5e 0x158c3e2492f8e46 0x512499c7731263 0x1cec007487190e2) (w 0x1fb42af8808926b 0x1d3e3a7800e926f 0x24e627184e90b25 0x15ea0e4c1910391)))))) (q (q (q (q (q (w 0x149249dc1cd03a6 0x24f62bc85770672 0x24fe2ac85531095 0x250627284e90b8d) (w 0x250e19b833d0af5 0xe4c19b8369079d 0x15743c349458722 0x15443c249479096)) (q (w 0x1e2a4a3c9470aae 0x20a24a4c7790876 0x25363be894b8aba 0x253e1d885110685) (w 0x254617b82fb079d 0xb7a4a9c3190721 0xf4424349558436 0x1a2e34e868a92af))) (q (q (w 0x1a1a4acc0470125 0x161431986a78d4e 0x6840d382b892b7 0x257e0ea824292bb) (w 0x258634486a50c49 0x3a4b1c3170725 0x17724b2c0f901ea 0x430789678d42)) (q (w 0x178400049698332 0x11242de45e18bc6 0x1a2635286888bc7 0x1612352c96104f5) (w 0x10a2fac5f50d0e 0xa6c3e94687867e 0x1774000496b909e 0xcbc19145dd8bbe)))) (q (q (q (w 0x25b601783908bbf 0x25be13e88890b7d 0x177e1c985df071d 0x25c614c829b0de1) (w 0x25ce3b7829b0ee5 0x178a4bac3b10601 0x138c26c45e3853a 0xd4c1c944d9832e)) (q (w 0x11c024853c92ef 0x25ee14d82de92f3 0x174a4bec53f0a6d 0x166c2c2497f8b36) (w 0x260e2cd85d09303 0x17424c2c59b0ba9 0xa6c38f49878a7e 0x262e12785889313))) (q (q (w 0x11fc47ec49911f9 0x263e1f28486931b 0x120a4c8c40b0b65 0x39c21549938942) (w 0x9bc2ea499590fa 0x26662448984932f 0x17524cdc8fd0909 0x10141f6499d880a)) (q (w 0x26861d88390933f 0x15ea4d1c5110ae9 0x103c2eb49a58432 0x193e350864e934f) (w 0x24d24d4c3b5098d 0x121a4d5c07700f6 0x16b42ea49ad86a6 0x1e1c10d86c8935f))))) (q (q (q (q (w 0x1f624d8c1ff043a 0xc2c1c849b3853a 0xc242268300936b 0x121a4dbc433085a) (w 0xc541c949b987c6 0x26f624983009377 0x26fe01680310865 0xe2a4e0c4090601)) (q (w 0x1dc48749c38612 0x1254242490f8f8a 0x271e2498484938b 0xc844e4c3310859) (w 0x27361b584829397 0x10c24e7c339098d 0x76429248b7916e 0xc024e8c5750af2))) (q (q (w 0x114c18049d38816 0xc5c21949d5889a 0x27660b484ca93af 0x10c41b4832f0601) (w 0x102424149db898e 0xc024efc30113bb 0xcc418049e188ca 0x2796201830093c7)) (q (w 0x16f24f3c4911379 0x68412449e98882 0xf8c24142498496 0x27ae0a384c88497) (w 0x148a4f6c26b056d 0x27be2e285c903ba 0xe2a471c3af11c5 0x1b4c00749f1876a)))) (q (q (q (w 0x44b3863c8da7 0x66c007463d85e6 0x259e1e083008337 0x27ce266836f0991) (w 0x27d617a82fb08e6 0x27de26583370991 0x135a4fcc40b0ba1 0xcc418f44d789c6)) (q (w 0x27f61d384be93f7 0x12124ffc0710299 0x280e24e8a0186a2 0x164a44ec87d1139) (w 0xf742418a05881e 0x28261a9838a940f 0x1722505c4950ba9 0x10ca506c5c503ba))) (q (q (w 0x14c35949c99392 0x221e44384ba941f 0x132a4e6c9cd090d 0x140a508c185077a) (w 0x164a509c339065e 0x23e40a24a1589aa 0x5ec1e648f984f6 0xbec17b84c70992)) (q (w 0x141c2cd85b8942f 0x286e11e85769433 0x287601283350089 0x12fa50fc50f0af5) (w 0x288e20e8a219202 0x289623384610601 0x864513c5070af5 0x28a614f82df0b7e))))))) (q (q (q (q (q (q (w 0x259a4f0c45f13c1 0xdc429c49678776 0x28ae19b88950602 0x142422488810b7d) (w 0xc041eb835c9103 0x25c00f8044945b 0xc542194a2f8136 0xe4401489269463)) (q (w 0x160c33a868c9467 0x18c43284a358cca 0x194600083490bd6 0xd3451bc5450a69) (w 0x96e12d85949473 0x196a51dc1310ee1 0x28f613d88eb91d6 0x1e1a51fc0c50241))) (q (q (w 0x21fc25d4a418a7e 0x23c40a246598cb2 0x13f2521c41b10ff 0x1b52522c1bd0a26) (w 0x16a42c94a4782aa 0x292e24485d49493 0x188a323c64705e5 0x14fc43046239116)) (q (w 0x29362b685c49117 0x196a527c55f0f05 0x23642ea465b8cea 0x18ae31d862a94a3) (w 0x294e214802f0859 0x29561c7802b0715 0x275c18b80270725 0x29463c08a5094af)))) (q (q (q (w 0x9fa52cc3b514a9 0x13545244a5b8c56 0xc84214488b9116 0x1b438c4a5d94a6) (w 0x29541914a5f8d62 0xb243b94a618716 0x299622a84c694c7 0x222c533c5450601)) (q (w 0x233c25e488b8f02 0x29a620185d4919f 0x15141808a6b880a 0x106a445c88b0f02) (w 0x172a536c67111de 0x29be28b84fd039e 0x13f2538c2810b29 0xbca539c517037a))) (q (q (w 0xc418f46418c82 0x141253ac4fb09fa 0x22442824a778632 0x143c2e2489189f6) (w 0x29ee014839094f3 0x174253ec5a30ba5 0x291c38c4a7f8b46 0x3c4b280e7148f)) (q (w 0xd1429d473b8e76 0x2a0625786f692cb 0x564541c8c70ee5 0x2a1e3588a8582c6) (w 0x1b52544c34d14c1 0x3cc23b4a8b81a2 0xbca546c4290866 0x23642eb46458c8a))))) (q (q (q (q (w 0x2a4634d85b8951f 0x1e041808a810bad 0x58c52f4a819116 0x9043584a5f82b6) (w 0x2a4e0ad81590ee6 0x174a332c6750cc9 0x37c13d4a959116 0x2a062d48a80952f)) (q (w 0x2a660aa81611505 0x2a5254dc0c50829 0x12642e84a819502 0x14d4025835c952b) (w 0x128c2e84a9d8a6e 0x37c3b74a9f8b52 0x2a8e1a285349543 0x2a9626584090999))) (q (q (w 0x10a2553c8d90ba1 0x143c2ba4aa9862a 0x222c3c08a8e9557 0x2abe0be86f6955b) (w 0x271a558c29905bd 0x65c26b49c786a2 0x99e0ca826689af 0x16ca0e3c191038d)) (q (w 0x65c26d45b389d2 0x9960ca826489b7 0x7ca0f8c19303e1 0x6440e541f38326) (w 0x9a60ca82688397 0x982131c19504c5 0x64c0fa4261832a 0x153e273854e83eb)))) (q (q (q (w 0x148a290c4e50a41 0x1394293452389ca 0x149627285248a4f 0x26aa456c1951159) (w 0x13a44c849ab80e2 0x143626f850c9323 0xd222cfc4e10b3d 0x13842d0434985d2)) (q (w 0x94e0c682528b43 0x6da128c18d04a1 0xb9c18341b78316 0x134e0c784d2860f) (w 0x253a485c4df1215 0x129450b494f8616 0x19461748650942f 0x22f4c5e90001))) (q (q (w 0x179400045eb8bd6 0x179630781988003 0x662307c6110331 0x18fc17941998c2a) (w 0xbce32182f28c23 0x17fa2fec69d0bf9 0x18ec30045ff8cea 0x185635086788c03)) (q (w 0x186a31dc6a10c91 0x1a8c307461b8d42 0x184635186108c1f 0x1902000c6970001) (w 0x1a0c0cc463f8d2e 0xbce34182f28333 0x19122f4c66b0bd1 0x18c42f546418cd6)))))) (q (q (q (q (q (w 0x6460c8800e8bd7 0x3a0cfc19f001d 0x64c0074197832e 0x6560ca800e8327) (w 0x3a0cec19d001d 0x1c5c00746318e96 0x19163af800e8c87 0x3a324c76b001d)) (q (w 0x1bd4007466b8ece 0x19e63b6800e8ceb 0x3a341c763001d 0x1c0d6400f8d5e) (w 0x2e00581ac800f 0x134a006c00d0359 0x136a0d6c4dd05da 0x11c49a44d389c6))) (q (q (w 0xc0c1c544db871e 0x1a760bb86f68d2f 0x652350c2851159 0x132a351c00b000e) (w 0x15643c246af86e2 0xfac05985948deb 0x1d2e1b985788e2f 0x1e143afc5590f05)) (q (w 0x1d9e2a485d68ec7 0x1dba3b5c2d70e31 0x1db6069871905ae 0x1d9a559c41b01a2) (w 0x17a43104ab5894e 0x2ae651e841a956f 0x2aee2de88f70835 0x235a55ec34b14c1)))) (q (q (q (w 0x16a42ea48d78f02 0x2b06315827a957f 0x2812561c54913a1 0x10142cc4a058806) (w 0x1241b04ac58b2a 0x2b261c8838b158f 0x1e0418085a914a1 0x2b2e50b86f694a3)) (q (w 0x51406e80d70bd5 0x2b36181889081af 0x2aa2567c5a514f1 0x2c41f54ad187b2) (w 0x2b560bd84ca95a7 0x16fa56bc4a9077a 0x141c43ac2df10ea 0x2b662bc85750432))) (q (q (w 0x2c00680071269 0x2b761b885d695b7 0x175a56fc5a30ba9 0x2ab44a34ae1894e) (w 0x294652884a70ece 0x2a8250cca190ae9 0x175a550c8c70592 0x3f449a4aad86da)) (q (w 0xf442414ae381ee 0x2b9e1ee848295cb 0x2b6a55dc0d31575 0x2ba63c082ab0562) (w 0x12400183230721 0x106c32a82de95d7 0x1c64220829f01a2 0x5a410f87730daa))))) (q (q (q (q (w 0x53c0bd817d02ee 0x104c09c46558dee 0x1954576c5d50dee 0x1e2c46b87810602) (w 0x29443c483d50f0e 0x1e0456583008cab 0x21844ce8aa89597 0x235c3c083011596)) (q (w 0x106a32ac6550ef2 0xa40c84acb81a6 0x102c46b85d495df 0x195632a87810602) (w 0x160a55dc29d1575 0x1a02578c4d10b36 0x54452146818c82 0xc02579c44101a2))) (q (q (w 0x2bd646b878115da 0x1b5257bc53f1539 0x16f257cc4410d3a 0x23d434c8afb930a) (w 0x1b5414f8ab315fb 0x2abc3b98af90d3a 0xd1c3404ab387aa 0x194c2dd83810a1a)) (q (w 0x514303860910e6 0x13ac4f5871900aa 0x10b452e83030196 0xfcc3ba877f0852) (w 0x1ddc2b287810602 0xf1c35883951352 0x53c4c288d7098e 0x1b545578773053e)))) (q (q (q (w 0x235c55987790d3a 0x5121a3ca510f12 0x180c38c8af980aa 0x32c08685fb13d6) (w 0x1ac44d48777085a 0x143257fc4c7078e 0xd1a307c60f0cfe 0x235c3c08301133a)) (q (w 0x112c4ce8afe868f 0x1b5414f8347006a 0x1ac455787730d3a 0x2acc3bc84c7078e) (w 0x1e2446b87810602 0x175201ac14f14a2 0x2bd401a83478816 0x235c3c083010caa))) (q (q (w 0x12449a40358f16 0x19561a984848897 0xc0424184051415 0x120a34ec8d70f02) (w 0x1a743bd4aaf8802 0x13c3064035806a 0x120a34ec41d0c1b 0x1545794ab387ae)) (q (w 0x21cc3198a2895e7 0x26ba57ac6070c06 0xd43c0830111ae 0x235e3268306806b) (w 0x176a57fc5ad0ba1 0xf5c2164b01949a 0x1ac457986d49607 0x11ea579c17b02ee)))))))) (q (q (q (q (q (q (q (w 0xac2194a35946a 0x16e42838574960b 0x2c1e23d866310e6 0x175c01a84a70d5d) (w 0x1e1a357c035094e 0xdac29a4b098aaa 0x2c3624485d69617 0x156c3c24b0f8a92)) (q (w 0xd141b48b069623 0x2b6e3c08ada960f 0x174a589cabf0601 0xdac2eb4b158a92) (w 0x2c3429f8b10962f 0x10641bc84b89633 0x198c33088ef0cde 0x12e448084188cdf))) (q (q (w 0x19bc23d837706fa 0x2c6e0d784fc8cdf 0x1e1458ec53f0bad 0x143628685b8963f) (w 0xb5c3b8824f0edd 0x1a9c4bf85829643 0x14d425c84d10cda 0x1e1423d834506ee)) (q (w 0xf5433743778ab6 0x156c58f87868cdf 0x3b4216497f8aaa 0x12b42578300963f) (w 0x1bdc592c5d71647 0x1e1429f8b278f02 0x2ca62aa87870ab6 0x1dda595c4d10b11)))) (q (q (q (w 0xf6454d4b2d9652 0x10244fc4a9b8b52 0x2cbe20485d493f3 0x4e2598c23915b5) (w 0x58436a4b33880e 0x10a405883ee966b 0x2ce61878b378862 0xc3c59dc51109f5)) (q (w 0x2ce617b8b38967b 0x10d423c8375165a 0x157c3c1857f1292 0x2d0607981c6967f) (w 0x284c21781cd005a 0x15dc2ba8b29061e 0x1e0c2ad87850a7e 0x1444594442f8abe))) (q (q (w 0x10be2af8783085e 0xf44217845b1651 0x14fc336865f06ee 0x1e1459f85550f0e) (w 0x2ce43c143778ab6 0x10be23c8b290abe 0x27e423b88791345 0x15fc2598377085e)) (q (w 0x1e142aa87870a7e 0xdde2af87830ab6 0xe542ba85111659 0xdd41bb853f0972) (w 0x157c3c185550f0e 0x19bc3bc855b0f0a 0x15543c38b19167e 0x10be18784fa86ef))))) (q (q (q (q (w 0x10c2337c58b0ba5 0xcbc2ba4879861e 0xce42bb4b198666 0x3b42184b298af2) (w 0x2cfe120857a965b 0x29025a1c5490601 0x2d165888a418aaa 0x2a742af84d50f05)) (q (w 0x11e41ba8a8105ea 0xddc5a28b110f12 0x2d1626a853486ef 0x164a5a3c4890275) (w 0x6f42814b4987b2 0x2d262d48b48837b 0xb925a5c59f0b71 0xc3c2814b4d8482))) (q (q (w 0x2d462d58594969f 0x19a42474b5384aa 0x2b9c180448f8c7e 0x19a62448b1c8c7f) (w 0x1436308867f0a19 0x19fe2a083510a69 0x1cec07c80f1148d 0x291e2898b308e77)) (q (w 0x1dec5aac4a10ded 0x2c621bbc97f06ee 0x1dac4b9497f8a7e 0x2d5e5aa84828ed7) (w 0x15d25acc53f0ba5 0x233425d4b5b8b9e 0x2724149850296bb 0x120a5afc30f0a22)))) (q (q (q (w 0xcf42144b6191fa 0x2d8e540830f10f6 0x12125b2c4a10275 0x1940a64b6786b2) (w 0x13f25b5c0e916d3 0x12ea5b6c5050666 0xdac54e4a6d94da 0x10c25b7c4d5168a)) (q (w 0x2c642144b718636 0xcdc19e88b296e7 0x2dde126827a96eb 0x2dce29f8b7516e5) (w 0x16525bcc29d04f5 0x2a725bdc5ab04ae 0x24d2337cb730cde 0x1c625bec0f101ce))) (q (q (w 0x132a579c16915e6 0x13ec3c14b7f92ce 0x2e0e068841c9703 0x2e165bf844d0991) (w 0x131c1e083bb0069 0xbdc1978b36970f 0x1abe4fb86ae9713 0x1bda5c5cb750d09)) (q (w 0x1df43578b8d8956 0x1d9c58446af86ee 0x2e3e1bb877d006a 0x12125c3cb871611) (w 0x120c1f6800906be 0xdd42eb8a4106bf 0x29065c782f705ea 0x1dec1ea8af30ded)))))) (q (q (q (q (q (w 0xddc3be87791482 0x1abe357878b0f12 0x2e3c3578453170d 0x1362357c3770efa) (w 0x14fc4598a9d0a22 0x1df45c686ae9483 0x2a2c20d46af86ee 0x22ca545c43508ce)) (q (w 0x156c3c187850a22 0x2a40644af38abe 0x2bca054c1290256 0x1df43578a510782) (w 0x1e1a1bbcb0906ee 0x2b62357c55515e6 0x126c1804af38a7e 0x3e45b8449b893e))) (q (q (w 0x2d5458e8b08970f 0xc40e34b8f8ef6 0x13ec16b893b1723 0x17425c9c50f09fa) (w 0x2b942c44b958a92 0x2c861698b20972f 0x2e4627e8b9109f5 0x120c1e889850b0d)) (q (w 0x2e3e5c78b109733 0x13ec5c8833114dd 0x10c25cdc51505ae 0x24d25cec30f08b2) (w 0x14fc5514b9f81ea 0x172c1438b909547 0xf2a5d0c4fd14de 0x15dc2ba81d51662)))) (q (q (q (w 0x2e8e2a085349663 0xc025d2c5190601 0x13ea5d3c459089e 0x14542174ba98a2a) (w 0x13ec1988a74885f 0x11ac23183009757 0x10241b7885a975b 0x2ebe2a0857490b7)) (q (w 0x175a5d8c1d515b5 0x299c2eb4bb38a8e 0x2ede15985ca976b 0xb7c56d82370ee5) (w 0xa5c594821903aa 0x16bc15085c69773 0x2ef61a88a369777 0x6da5dfc5af0ba9))) (q (q (w 0xb3c3b7461d8c3a 0x28d40fb89649783 0x16bc0ea84d115b6 0x12242e58ba10b36) (w 0x2c742878a790aee 0x299a4b2c3d50a7e 0x166c26885d11736 0x1e0459085870b12)) (q (w 0x14ec1a28a3494cf 0x2b6c54e81f709a2 0x166c2d781d506de 0x15dc24485cb1166) (w 0x14fc58e850f14f2 0xdd458483d508f2 0x2e6e3c48b8f06ee 0x58c25e88cd1771))))) (q (q (q (q (w 0xf1411b86b10ee6 0xe541b78b3115b6 0x12242e585af03aa 0x143c53c85770aea) (w 0x1df41ba853f163a 0x15142eb4b3186ee 0x2c265988b089773 0x146c2bb81d50b95)) (q (w 0x16bc56d4b318a7e 0x2cd659a87729787 0x90a584cb09149d 0xbec01a4bc583ee) (w 0x15544924bc785ee 0x23645dc49258abe 0x293a5e4c781006a 0x259c4594a4f9736))) (q (q (w 0x2e245c68a649737 0x1de45c784791792 0x2c445848377149e 0x29962a285d2949f) (w 0x4ea584c545164d 0x12245d94b8f829e 0x2f2e49283769793 0x1e1c459885b1639)) (q (w 0x2f2c52787810aaa 0x2a6425d4a4f9622 0x2ebe4b38bae9797 0x2f3643d83311501) (w 0x12e454983950af1 0x29bc5c84a938976 0x2f461f48598979f 0x29fa5e9c5470ba5)))) (q (q (q (w 0x1e044458bd591fa 0x15f611c857c97af 0x2f661b9836d08fd 0x12fa5edc49d14fd) (w 0x2f645d34bdd82c2 0xdbc1804bd987c6 0x2f8615385c897bf 0x1b543b9843d17b9)) (q (w 0x17525eec2a70546 0x95c2cb4be391fa 0x2f343c14be58b4e 0x293c1bb855f124a) (w 0x2e9c5ec8bda979b 0x2f6e169871897b3 0x2cd2588cbcd1621 0x2ba656d8ae9055a))) (q (q (w 0x15d42bd85431761 0x168c49285c4966b 0xdde1bb8a4f1622 0x29fa492c54b0ba5) (w 0x23f4527c3010a92 0x1c5c2c94b1187ba 0x2ec626a842e8e2f 0x1a5a5c6cb8d098d)) (q (w 0x2e8c4304697868a 0x2f361a688d309b2 0x197c20c869708f5 0x143c3c1469791ea) (w 0x2f9e3c28559128e 0x10625f4c49f0ded 0x12ec33688f512ae 0xc045f4848497d7))))))) (q (q (q (q (q (q (w 0x2fac54c86d508c6 0x1e041c583030662 0x1de421a83770eee 0x2fae18a84fa97d3) (w 0x2fb61c5833114c1 0x17425f7c401111d 0x2f342a28bf190b6 0xddc3bb85c117ce)) (q (w 0x1dda5f9c781174e 0x251a5fac377179a 0x2b72488cbf51222 0x2e9c5f9891110b6) (w 0x299418049118f02 0x12ec54c86d508c6 0x10d43c086970cda 0x2fd642d85d497e7))) (q (q (w 0xcf42e08be717e6 0x2c241804bf38f02 0x1b5423584631613 0x2eb25fbc7811532) (w 0x2a642ba86d50a92 0x19b425d8bf7128e 0x2fcc21a87810d2e 0x2fe64c3886097ef)) (q (w 0xc04183840b09d6 0x14a4328836305e2 0x134c2ac8b8097f7 0x17ac3268bfb0f0a) (w 0x11ec181801b0146 0x23d432f84190836 0xcdc42d84b90cda 0xf545f98bf7072a)))) (q (q (q (w 0x1dd43c089110ef2 0x1df41bb87770e72 0x2e9a488c4350f12 0xddc3bb878111ba) (w 0x1ddc1a98be89703 0x236c1804be986ee 0x11ac2318bf391fa 0xc0c5c1871897ef)) (q (w 0x15643c184fb1726 0x1e142698be7128e 0x19b447a877917d2 0x2e0e21a8a990976) (w 0xcdc42d834708dd 0x2e045fb86d51706 0x1ddc3c089110ef6 0xc02488c77d06ee))) (q (q (w 0xbc41834b81869a 0x28c2f586510c9a 0x106423d82f18036 0x23d432f8b838836) (w 0x7c25c9c4b90cda 0x2e7c38c4be983f2 0x2df457180fe973f 0xe441ed80270296)) (q (w 0x2ce418a83010862 0x10c2571c7811552 0x27ba449c3171126 0x14fc1808bf78b5a) (w 0xc2426c85350a8a 0x26ba5fdc38b11a6 0x2ffe1808bfd895a 0x174a5fbc2f717ed))))) (q (q (q (q (w 0x14641808c018b5a 0x2b8c43088b30a7e 0x1e045e68bfb06ae 0x15645f5878295c7) (w 0x2f363c284d317ce 0x11e41bb877715c6 0x2fee202830095c7 0xc5459b8403135d)) (q (w 0xe0c51b4c039552 0x28de5c48b370602 0x24d2602cb210e31 0x233a603c06900c6) (w 0xd141ab847b0e76 0x29e44a88c070726 0x2cdc218840507b6 0x1df4554831507a2))) (q (q (w 0x21aa39dc39508f2 0xe4c29c80271356 0xf441ed847b068a 0x300229cc4290862) (w 0x13644308a370a7e 0x1e045718bcd0e76 0xddc3bb891108f2 0x241432783488e77)) (q (w 0x50c52f8a828693 0xe2c1c78303083e 0x193e26c85348287 0xc02467c5a10b05) (w 0x2f6c3b84a378b5a 0x1dbc3b9824f02b6 0x166c2e48bdd0566 0x2ffa541c5830b12)))) (q (q (q (w 0xd2437b830b06c6 0x10dc571c3450716 0x197c34b847b0872 0x1ddc3ba877f0f02) (w 0x2b8c23d4bdb8a52 0x1ddc3ba877f0f02 0x2f4c5744ae38a52 0xc042d685c915d3)) (q (w 0x2e840a18515069a 0x1a2c54184d114de 0x1b54571866311de 0x12e454c8439086e) (w 0x19b43bb8781097a 0x2c220a1c3d517b6 0xd141f9838b0616 0x1ddc3c0847b15c6))) (q (q (w 0x2c2621e8bca95c7 0x1a4433d81ad119d 0x1dca179c2f30c82 0x2a841c8867b94be) (w 0x12ec20c841b0606 0x23bc34582f3086e 0xe7c1d18ae30cc6 0x1e1c5ed866d0286)) (q (w 0x1ddc3ba877f12ca 0x14a41ea85b506ee 0xbc420d414389d6 0x5cc09a42f18832) (w 0x17145788ba092cb 0xd8c5fe83010a2a 0x10e421b86f705e6 0x197c353847b05e2)))))) (q (q (q (q (q (w 0x1dd43bf878111ea 0x14a41ea85b50e72 0x2edc33d4ae389d6 0xc0418585150726) (w 0xd2437b836317fa 0x1dfc3c0847b068a 0xd2629487770eea 0xce41808bfd0ded)) (q (w 0x2a0c1b184d11742 0xd24331868b05e6 0x2c2421c84370daa 0x2b8c33684bd0972) (w 0x1e042758143072a 0xf542da87750efe 0xddc39d87790f12 0x50e294877d1222))) (q (q (w 0x2b6c1a4c5af0ba5 0x2cc429b857903ee 0x10de43084d90a7e 0x19b432f8aa308f5) (w 0xee43588a85097a 0x13644308437072a 0x1de43c483d50286 0x24441bb87770e76)) (q (w 0x196420c41438efa 0x1b543b9843d02c2 0x2f3c18182a70546 0x15642e5878309f6) (w 0x50c3c284d317ce 0x1df439d877907aa 0x266a0a1c9110f12 0x101444742a38f02)))) (q (q (q (w 0xc2c1514437881e 0x19ee1a984398716 0x71a39dc43d1595 0x172c01481cf050e) (w 0xc2c50985150726 0x1ddc1a9867b0546 0x24440a1877b06ee 0x172c1538bce8cf7)) (q (w 0x26be4d783009337 0x2e8428a88fd11b6 0x1e0433d8a8389a6 0x1dec48883770eee) (w 0x263c49a467b8286 0x263e449838f008e 0x2a8e2e783390b89 0x14f44c7848511fa))) (q (q (w 0x2f343c083530a6a 0x1dec1bb87770ef2 0x12142e785c4931f 0x14d4530838b0666) (w 0xa8a565c4d906a6 0x14d456584851546 0xc02151c4d906a6 0x1212551c8fd15fe)) (q (w 0xa8c37a4acb96aa 0x1e0c26c898f082e 0x1ddc0a1877b0cf6 0xe420a1c91106ee) (w 0xc5446988930896 0x112e0a287188547 0x2e7a33dc49b0909 0x10cc0658027028a))))) (q (q (q (q (w 0x17cc32f847b07a2 0x2a6425d86770cda 0xd5c027887d0daa 0x234c1c88345069a) (w 0xddc3bb8781062a 0x10245764911886a 0x53c1c5833108da 0x106400d8306931f)) (q (w 0x198c4778ae38836 0x263c576c34508f6 0x16e42ce86110c96 0x12e41d1839f0ace) (w 0x1a5c33686990976 0x10d4488877907aa 0x1e2c3be87750efe 0x1e241bb87770286))) (q (q (w 0x2c4218498f89d6 0xa8e55483150546 0x1dcc38c82c71475 0x28ee1c78a5f00da) (w 0x1674308864b15da 0xe7c2b386b10b72 0x12ec25c83a70746 0xf5434b866d0d32)) (q (w 0x263c15187791292 0x1e2c3be87750efe 0x1e241bb87770286 0x52c225439f89d6) (w 0xe4c225c04f0196 0x1b54219852d1532 0x1e0418a889108a2 0xf545c1498f8802)))) (q (q (q (w 0x27e44c7877915db 0x17cc47a865f176a 0x216c25c86770cda 0x1dd43c08435066e) (w 0xddc3bb85290e72 0x263e1ca84eb0f12 0xd1429689831469 0xf6c2688c070726)) (q (w 0x2cdc44889510806 0x2aa418a8b3907a2 0x28d63bd87890f02 0x1de44a483d51725) (w 0xe7c1ca898f146a 0x1ddc39c877509d6 0x14a40a1877d06ee 0x21843c387890ef6))) (q (q (w 0xc042058986873f 0xcdc4c7c85b0756 0x1ddc3c08911146b 0x10144c3491186ee) (w 0x2aa459b840315e3 0xddc3bb83151222 0x2dd44e849118ef6 0x1e0451a87810a7e)) (q (w 0x2cda57fc3770eee 0xe3a5aac2f70612 0xd5c29e8b83808e 0x1e0429f89d09727) (w 0x14d41c18538973f 0x12f4336865f0a7e 0xeac3588301150a 0x2d545cf83950772))))))))) (q (q (q (q (q (q (q (q (w 0x1e0448884d915fe 0x14e63bd83770eee 0x14fc5ba89f908d9 0x231c16b89729223) (w 0x141c54985bf0e32 0x1a5c459866d0d32 0x13ac32749738a7e 0x197c23d82f1068a)) (q (w 0xe5425c866d11ea 0x25241ea853f12e6 0x1dec1cf85390ef2 0x1e2c3be87390eea) (w 0x1ddc29487890286 0x10245f742f186ee 0x14e624d86f6873f 0x10e61bb84390eed))) (q (q (w 0x1ddc17883531595 0x301c4a842f186ee 0xc545548b3707b6 0x28c406581448c9f) (w 0x1b418083db0e32 0x13c3c083ad180e 0x10c45be86d492e7 0xb7a549c4350892)) (q (w 0x2e8a565c5bf0ad2 0x224c49a4aff869a 0x260c5834b7d9726 0xdb41b58a8d07a2) (w 0x22441b081c705f6 0x10d419e80490052 0x1e0415188d30722 0x14140e981430f16)))) (q (q (q (w 0xbc42698beb062a 0x2c1e3bd83770eee 0xc54448856d164d 0x2fac58383390286) (w 0xddc3bb82f109a6 0xc5a04b078f02 0x112454984310daa 0x3dc5184b41886a)) (q (w 0xc0449a81c707ae 0xcf41a583550052 0x1e0415188d30722 0x2aa25cfc1d3062a) (w 0xeac18083d713f2 0x2e7c19c88910ada 0xc545f58505160e 0xbc426981430f02))) (q (q (w 0x1842583c3770eee 0x16e41b0859d06c6 0xc1c28380490c96 0xc9c00d84fb0722) (w 0x23bc20c841b0606 0x13ac1a2847b0cc6 0xd8e1ea86970d32 0xd8c2ceca3b150d)) (q (w 0x1a5c33684bb0972 0xddc3bb87750efe 0x30121b1c77b07aa 0x71c13b82510262) (w 0x17a40e980290c42 0x141427d83930b12 0x6c1a2852b0146 0x106420d847b0606))))) (q (q (q (q (w 0x19b447a865f0d4e 0xf541b183950972 0x1e1439c87750ef6 0x10e4051c3770eee) (w 0x9463c484d30ef2 0xa452f8a63038d 0x141427d839103a6 0x1b5405e80b486c7)) (q (w 0x18e443987731452 0xf7c149828d0592 0x24d40e386770ce2 0x144401484bb0602) (w 0x13ec1c8836303a6 0xddc3bb87810a0a 0xc041ef8b60817b 0x2f418c830b126a))) (q (q (w 0x9441a58355128e 0x28c1bb87770f02 0x2f63c484d30ef2 0x15b42dc85391305) (w 0x14e2128c7810a0e 0xe0c23f44398f02 0xc0c20c83d10872 0x251c1d8825109f6)) (q (w 0x19b433888f510e6 0x28c05e83950972 0x1df458387791292 0xbc426981430f16) (w 0x28e1bb87770f12 0x1d8a05ec69b0975 0x12c2051c2f10146 0x160413d414385ee)))) (q (q (q (w 0x10e606f814485e3 0x2a02295c3951165 0xc2c54045398612 0x184601481c68b03) (w 0x222c180834d1689 0x13543c08bb11692 0x1c5c5028a7e8c43 0x21ec28a8bd71116)) (q (w 0x18843bc84190606 0x168c26a8a1507a2 0x1ddc33688f510c2 0x2834574469786ee) (w 0xd342ce469b8b92 0x118c5eb83010ef6 0xe5436a869b08d6 0x1a5c25d84b91532))) (q (q (w 0x168c1bb87770f02 0x113c22588968b3b 0xc543c08aa91462 0x1a6e1b589c08d2f) (w 0x251a3b1c47d0ba9 0x28c3be878b0b3a 0xce419e8b7c8b3b 0x2d8c43d889107ce)) (q (w 0x28ee18a878109aa 0x16742da8a63928e 0x2ba61bb87770146 0xf4417b8acd0831) (w 0x21ea566c5930e2e 0x166c2dc85070b02 0x19c447a8873159a 0xddc3bb87810cda)))))) (q (q (q (q (q (w 0x135423c85b50ef2 0xe542c08362959b 0x135456684bb0972 0xd8e4a383770eee) (w 0xc2c43d83390715 0x2d5a2c0c3531502 0x18fa566cc0707d2 0x16044a3463f91fa)) (q (w 0x2ba41b1877b160f 0x16743be83770eee 0xe3a1b1c8610146 0x16942c9459d86ae) (w 0x14e629c842895d3 0x222c38b840314fd 0x13543108581142a 0x1ddc43085a30a2a))) (q (q (w 0x28c2d185c506ee 0x251c3c58363086a 0x16d453189488b03 0x21b250ac3770eee) (w 0x2854430486d869a 0x28c3be83630b02 0x234c1b6857486c7 0xe2a2c0c3ab0a1e)) (q (w 0xeac4ba4a15869a 0xeac44984da92eb 0x1e0444583010a76 0x136e29c83e707b2) (w 0x10b24e1c3b11385 0xbd45444a6387ce 0x172c2d38b349513 0xd5c26d4b358b8a)))) (q (q (q (w 0x224c59a89350a32 0xf644ba853907ce 0x2e9a26dc7810a72 0xc0229cc781162a) (w 0x2cd629f8b7513f2 0x1dcc5abc86f0ced 0xa5c1708a991612 0x11ac2e382190daa)) (q (w 0x15ea584c5191286 0x2cbc1804b6383aa 0x2c242d18781162a 0x14e62d185390ef2) (w 0xddc3bb84db17cd 0x164a26dc5a30b8a 0x2a0426b83611622 0x1e0458a8a6115d6))) (q (q (w 0x135c5024aeb8b46 0x29341808a7f1502 0x146453c87810756 0x2baa584c5a30b8a) (w 0x171428c8a7909b6 0x1ddc29c8b090b46 0x28c3be878b06ee 0x2b1c1c844db86c6)) (q (w 0x1dba29cc31511a6 0xbec2364ac796f2 0x2cfc5434aeb85ea 0xcf41c88a5f0ee6) (w 0xf644ba4a878662 0x2c263c08aa90546 0x2c4617a83091591 0x51250dc5131435))))) (q (q (q (q (w 0x1a764638aa10d3a 0x37c3b8cbc10ee1 0xd4c0a2877b0262 0x2a861c8838b009e) (w 0xf641808549164d 0x19dc2f9844b0866 0xe2c0248a930976 0xddc3bb87810722)) (q (w 0x135c5a48300964f 0xc544e8888b0a92 0xddc3bb8781164e 0x2b1c36a4b278b6a) (w 0x28c443e80cb051e 0x165c26b824d1552 0x16a41ec8b490c56 0x12f41808a810cee))) (q (q (w 0x1e0459383950756 0x2c52563c3770eee 0x16d44a485491432 0x1bdc25685d49433) (w 0x2864593c3010b52 0x12ec33888730f02 0x28662da8ac71292 0x1e0450c83ab164d)) (q (w 0x291a50cc3770eee 0x15d42bc89d10b56 0xee43c08549162a 0x286454286b1164e) (w 0xddc3bb85b50f02 0x2cd41f18ac89433 0x17cc22584311392 0x12454984bb0cee)))) (q (q (q (w 0x1e0418483910716 0x1ddc50c83b105ea 0x2a843b5444b86ee 0x1dcc1bb877715e6) (w 0x16ac12c85968ed7 0x24ec0148adb126a 0x14442ba85030a96 0xe2c024875f148f)) (q (w 0xddc3bb83b10722 0x156446b4aa18f0a 0x26ac00d871901ae 0xf441f484190836) (w 0x1dac3c28ac91542 0x1ce43ba8391009e 0x23d434e832505ea 0x12ec33b85f30cda))) (q (q (w 0x16d44a48a190762 0xddc3bb844b0ef2 0x35e45986f48037 0x6c18583330f06) (w 0xddc3bb8a190762 0x112e29f8b288037 0x2b343b98ac90482 0xec417a839114be)) (q (w 0x1a7419980d68d3b 0x1ac401e894f0f06 0x2a645438a850daa 0x136c50c83b10036) (w 0x1df41bb877706c6 0xdac4f2401b8146 0x23d432f8aec8147 0x194206bc4bb0cda))))))) (q (q (q (q (q (q (w 0x143c5f5436386ca 0x14142898b4086cb 0x195226dc31517d6 0x1ddc00d86518912) (w 0x136c3c5465f86ee 0xcac28644db86ca 0x19b434c84bf0b72 0x24d41ef84828a1b)) (q (w 0x141428880290602 0x1a763c084fb0722 0x120a39cc1c514ed 0xc64281476b87d2) (w 0x10041f748d7838a 0x24d40138a31129f 0x234c15183910092 0x113c1f749ab862a))) (q (q (w 0x11da4f2cc030d2e 0x254409e813b0232 0xe4c3278c07066e 0x4664d5831506ae) (w 0x102c2ecc52d0bb1 0x1e0419b88971122 0x286618a83930912 0x2cdc44884050bb1)) (q (w 0xe4c50c8b5514a6 0x17cc4f289ab0f02 0x6c24483150cee 0x295a52fc3770eee) (w 0x301c1c2895107de 0x26ac08c893514be 0x1bdc33b85f313ca 0xddc3bb801b0912)))) (q (q (q (w 0x4c445587708233 0x14b44c185828ee3 0xc0419e8beb09a2 0x3d451883d10802) (w 0x13c36a87710e32 0xa8c1c8834d10fa 0x12243be878111a6 0x1ddc18a87890036)) (q (w 0x299c03e493586ee 0x2e9c1e88897075a 0x1e046018697089e 0x2aa234bc3150f12) (w 0x279618a84310162 0x28644b989511769 0x24d434b89e5066e 0x1a9c08c80050012))) (q (q (w 0x1e0433b866d0be6 0x1ddc3bc801b0912 0x1dba08cc77b06ee 0xa7c14e87730592) (w 0x181c43985670b7e 0x21f43c586d50ee2 0xd340278719174e 0x234c151839100da)) (q (w 0x12fc4fe83950d62 0xc543c387810232 0x1dec1bb87770ef2 0x2a3208cc9470efa) (w 0xbec09e81c7015a 0xe4429c89ab0052 0x134c27d850503a6 0x102c5544697862a))))) (q (q (q (q (w 0x15b418085db080a 0xd9459e86970756 0x46458e84d309f6 0x6c37b84890f02) (w 0x1de41bb8777062a 0x1a5e0b981388233 0x1c643b886d50172 0x1bd2358c04f00da)) (q (w 0x4643c188610cd2 0xd5c54941198036 0x193c5fe83930f16 0xc541518b37163a) (w 0x2182151c4350efa 0x1bdc151864f8cd2 0xddc3bb801b0912 0xa2e14585c88547))) (q (q (w 0x22440e9802d038e 0x136c59b8431080a 0x2aa459c850509f6 0x136e21a8781062a) (w 0x1d7a3b8c5ad1601 0xa8c3c284d309b6 0xddc3bb87790232 0x170452541198efa)) (q (w 0x136e29685d68547 0xa8e24482a309f6 0xd0c56d81d10a05 0x175418085af0a2a) (w 0x1e045e482a317fa 0x22420e8c6f70912 0x16e2151c4fb067a 0x292c47a859b0d32)))) (q (q (q (w 0x13ec31d850715c6 0x175c192852d120a 0x1dd43bf8781176a 0xf54245848d0912) (w 0x24d63c584eb0f12 0x24d417b84db1121 0x1df400d84890f02 0x136e1bb877b0232)) (q (w 0x1ddc1c5834d03a2 0x12fa0e8c01b06ee 0xe8c28589359522 0x2c342a289ae8a17) (w 0xbcc19284890f02 0x12343ba877f0b6a 0x14a43be801b0916 0x1ac4603497389d6))) (q (q (w 0x241431d8ae28d63 0x1ac426d83928c77 0x12243c08bb512a2 0x18ec19287770dee) (w 0x123424584eb11ea 0x1dfc3ba83770036 0x17cc33686a712e6 0x1dec08c83d50cee)) (q (w 0x7441ca84bf0f12 0x26142dc41d18efa 0x12fc1d1856705e6 0x23d434486710d32) (w 0xc0c20c865711de 0x12243ba877f03a2 0x1df400d848b091a 0x1dec3c4811907aa)))))) (q (q (q (q (q (w 0x7463c384eb0a52 0x742179c65b0d19 0x193c00d8489163a 0x2eec0e341d18036) (w 0x15d40e681fb15b6 0x19c425f83950af6 0xc0c18c841911de 0xe8e28784fb09fa)) (q (w 0x23d426dc9850a19 0x1d9c56483030832 0x159424487750efe 0x13ac4a383a30f16) (w 0x134c00d848d0916 0x1e243bd83d503a2 0xddc3bb877d0232 0x1ac62b685da8a1b))) (q (q (w 0xca42dc859b09f6 0x21cc20c863b0606 0x12fc336867111ea 0x13ac3ba877f072a) (w 0x14343bb83a30f16 0x12342448377128e 0xf543be801b0916 0x134c3bd87890232)) (q (w 0x7443c2875f03a2 0x145c15a85ca83a3 0x2f245e18a4a8653 0x266c28789468a1b) (w 0x6c194850d09a6 0x1bd4327801a8a1b 0x10f436a850d0f06 0x105c0e884351292)))) (q (q (q (w 0x2fca08cc77d0232 0xce43c0848307ae 0x134c5f58505173e 0x6c24483150cbe) (w 0x7461bb87770232 0x2ea2286c65f0231 0x1224572464f8616 0x251a4a8c1190036)) (q (w 0x134c00d84890d3a 0xe2c1a583550a1a 0x1a7608c83770eee 0x136a4b9c1cd038d) (w 0x1e2c3b3830107e6 0x251c2a883670746 0x23bc47a8671097e 0x1a74181830b0832))) (q (q (w 0x1df43ba877f0f02 0x1ddc275801b0912 0x134c0e8877906ee 0xfce4a8850d0f0a) (w 0xec43c5825109f5 0x10644a383030746 0x19b433888f510e6 0x1df41f98395097e)) (q (w 0x1de41bb87770232 0x254428684d303a2 0x10d4541894884a3 0x1e040e8850d04a2) (w 0xddc3bb81190efa 0x122432a86f483a3 0xddc3bb81190036 0xc0208cc1d10f06))))) (q (q (q (q (w 0x188451d41d186e2 0x13ec0e98ada84a3 0x164c1858b6d04de 0xe8e26a8a810b32) (w 0x135453f864f1115 0x2d2c2b384be87e7 0x23d434986710d32 0x136e31d864111de)) (q (w 0xc94285888b1305 0xf441f9878b09b6 0x1e1c12887790746 0x1dd43bf84eb0cd2) (w 0x15fc24483770eee 0x6c5e4848b091a 0xe8e08c877d0ef6 0x2182245c0ad026d))) (q (q (w 0xe8e00d86690746 0xa9628b82a50b8d 0x2c4a26dc5a31495 0x1ddc3c08ac90616) (w 0x251c587848906ee 0x142e00d81190746 0x2c3c28583b11625 0xddc3bb8781128e)) (q (w 0xe8c00d81190912 0x152453f89d08a17 0x135c5a48b110602 0x1e14285875e8a1b) (w 0x9444a443a38746 0x4641d1894707e6 0x1ddc3be801b0912 0x136c4a48b0906ee)))) (q (q (q (w 0xe8c00d8119086a 0x9461bb87770efa 0x218433489750a19 0x112412886d51536) (w 0x1e0426d878b1292 0x46424483770eee 0x10d43be801b0dee 0x2c1c08c42518746)) (q (w 0xe8e1bb877704a2 0x13ec1aa858b148d 0xc2c288838b0722 0x16a43c088dd0602) (w 0x17542d4897507e7 0x6c24487810746 0x4641bb877704a2 0x94432f86f48233))) (q (q (w 0x106a08cc1190f06 0x31409c425187aa 0x136e43e8b2c8747 0x2d1a285c3d50831) (w 0x46400d86f7029e 0x4660a7813e8037 0xf9c214450d818a 0xf54521458b8612)) (q (w 0x246c20f462181a2 0xc24214463b88f6 0x197e46c8bb48c83 0x53c31081490e31) (w 0x119c36a84350996 0xe4402784530ef2 0x6c5e388e30662 0x5263c083770eee)))))))) (q (q (q (q (q (q (q (w 0x23bc20d8a8b0ed9 0x524244847b0cc6 0x1b541c583d5068a 0x114c23383310ef2) (w 0x1ddc5e388e30cbe 0x10d400d878106ee 0xcc456441498f12 0x1dec0a489468c43)) (q (w 0x15d42e085da8293 0x23643b346938a92 0x1a7600d8781006a 0xbd41988b751591) (w 0x238c0a4869d0deb 0xddc3bb801b178e 0x2f1c4718b8d0f02 0x6c3c083770eee))) (q (q (w 0x2b2443d88608293 0xddc3bb8bc711c6 0xcc419e82f50f02 0x2e3400d814914a2) (w 0xddc3bb8bc711c6 0x188234ec01b0f02 0x1a745c682f5166a 0x2f1c471814914a2)) (q (w 0x6c1bb87770f02 0x69c2d98a0a8293 0x12544f085d70a9e 0x125432a84c711ba) (w 0x1e045e388e30292 0x1a761bb87770036 0x28cc37bc4ff0ebd 0xcf432a878509a6)))) (q (q (q (w 0x250c1988391011a 0x131c34e88dd006a 0x238c0a484950996 0xddc3bb8781178e) (w 0x73437b475f8036 0x2343af81710486 0xcf419889430722 0x23742eb80350a96)) (q (w 0x132c26384d30d3a 0x52424a86550f0a 0x6c3c08bc711c6 0x175201ac3770eee) (w 0x251c2ac878307e6 0x125401a86550f0a 0x1e045e388e30292 0x6e1bb87770036))) (q (q (w 0x175201ac5af0b91 0xdcc2e941498b82 0x17542a48a3682e3 0xfce2d785da86ef) (w 0x1a762e8885b0b89 0x1334265846511b1 0x1d7e06788f88def 0x174a3b6c5ab0ba9)) (q (w 0x128c1a3477b8b56 0xdcc2ba477d92ce 0x2abc180477f8602 0x1e0e1d489e08f03) (w 0x26a23c2c3470601 0x9cc2e94787892a 0x222e26a88908f17 0x246e01680b10321))))) (q (q (q (q (w 0x1e4a4a4c3170861 0x10c24a8c7a10ab6 0x155c465498388ae 0xa7c3d348cb8aaa) (w 0x112407686d69337 0x26ae25987a711fe 0x225a50cc4d50a79 0xc5c2188a378802)) (q (w 0x4b42f54a3b93ae 0x12a425283008bd7 0x2482525c4c7148f 0x2c39f4921877e) (w 0x1be2528c79d001a 0x22cc3d14a578952 0x156c2aa8a5f8f42 0x1dba533c337067a))) (q (q (w 0x25ca540c557042a 0x1e8a4b9c029041a 0x140c4b9857b1502 0x1e4c19b83910f3e) (w 0x299e198833d14ce 0x297a540c1310f19 0xcf453385530ab2 0x120c5644a5f866e)) (q (w 0x299e17d84090802 0xc041b6820f0af1 0x1e741c5839114ce 0x1e8c2ae876f14be) (w 0x1e842ad87930aa2 0x2a0e204834694cf 0x1c5284a858602 0x2a1e103876e94a3)))) (q (q (q (w 0x2a1a545c53f14cd 0xe2c29d87930ac6 0x15e459a876706d6 0x2a1e533879d1516) (w 0x140a545c55f0f25 0x10042c94a8d8416 0xbec59a4a918816 0x28543c94a938f3a)) (q (w 0x1e7452f8a850aaa 0x299e54387a314ce 0x1d9a543c2d11501 0x15543d1879d10b6) (w 0x261c3d14a9994ce 0x2a64180840b0aaa 0x1e74533885b14be 0x297c4c78a669533))) (q (q (w 0x2a8654c87930f3a 0x1e8c4658a83112d 0x2a643c9879d1542 0x2a8626a8a909197) (w 0x155c3b789131501 0x22541d583710f46 0x299c52f879d0602 0x232c38d8a990f26)) (q (w 0x216c32a48959506 0x2a643c9879d14ce 0x155c543876e9197 0x1e5a489c3b50f46) (w 0x2fd244ac8cb112a 0x297c1d583010816 0x156c3c988cb8f3a 0x1e842a887a314ce)))))) (q (q (q (q (q (w 0xb6438d4895912a 0x2a06039839294cf 0xeac18084010901 0x1cc1c7885b14be) (w 0x135451544818f3a 0x7b41cf888f07da 0x15443cf87a1062a 0x216c24087a30aa6)) (q (w 0x2444a879d071e 0x10041f5448180e6 0x1e643368884911f 0x1c6c489878f11ea) (w 0x1e9416c82cb0a16 0xe54181843509aa 0x14f444a83150f2a 0x15443cf87a103da))) (q (q (w 0x12043cb87a30aa6 0x1206039838f1196 0x1e74240834f1509 0xd5c45a448194be) (w 0x15742ab87a30f42 0x1e5a45ac4810ede 0x244e3c688cb8262 0x1e841ab8b831169)) (q (w 0x263c240876f0aba 0x15742ab87a10f46 0x297c3ce84810ede 0x14ec10385788903) (w 0x1e8c3b783ab0a82 0xd343cf85530ac2 0x15042798574916b 0xe3a4c7caff0756)))) (q (q (q (w 0xd342a2853b0426 0x263c3d185570ede 0x2212515c895116a 0x1e3c2858a839202) (w 0xb6416587970e36 0x1e645a287a5090a 0xe5442d88e306e2 0x1e8c2ab876f1456)) (q (w 0x22d418a8795131e 0x10d43ce82fb069a 0x297c54288950606 0x10244de48b58f3a) (w 0x297c1a58780931f 0x1e7447e84850f3a 0x295c236478194be 0x216c18083731556))) (q (q (w 0x1e8c52f879d0812 0x15643cf83150aa2 0x11b644a88b50f42 0x11cc5bf81770df1) (w 0x297c3ce82fb15d6 0x1e7c18a85510f46 0x225445a87a10ab2 0x11b42ea49bd88da)) (q (w 0x1e7452f83010816 0x85a4dec9bd1457 0x2a4416884f903e6 0x102c2e885710a96) (w 0x295e166871a89f3 0x58c0ac8a878f1e 0x23d433684bf1533 0x1acc27c87a50a16))))) (q (q (q (q (w 0xed41dc83010f32 0x1e741ca83870756 0x12041818a5f086a 0x15443d1855d0ede) (w 0x15643cf83150f2a 0x1e5c44a88b50f42 0x28aa236c46d0f02 0x15643cf8aab0a92)) (q (w 0x15443d1846d137a 0x23ca236c8b50f42 0x6e427e448181a2 0x1e74549830089f3) (w 0x1e8c2ad87a114be 0x1e0623687930aaa 0x1e8c45ac5410af1 0x23ce2ad87a10aaa))) (q (q (w 0x22cc27982070a6d 0x1dbc2af879f11e6 0x15543d185410ac6 0x2ed2479c55b0f42) (w 0x23cc3ce885b0f3a 0x1e843c082fb112a 0x297c23687930ab6 0x1e0603d839088db)) (q (w 0xd8244ac40115a5 0xbdc23a48f386d2 0x1e74528447188e2 0x26f61db84ca88eb) (w 0x25404b81d71439 0x294605f81389457 0x297e10e850910e9 0x26c0ef8341145d)))) (q (q (q (w 0x72e0e981ca945f 0x1652549c33d0601 0x2742563c2570b4e 0xc2c1804acd86e6) (w 0x2fca575c8dd15a7 0x1a41c84aed8612 0x23f45594b01862e 0x2c1e12785849567)) (q (w 0x9f2584c3b10715 0x166c14b858312c2 0x10c24b0c5c50b96 0x25ba587c4291236) (w 0x13ec2828507035e 0x684113893c9623 0x2c5625087069627 0xb7a593c3690795))) (q (q (w 0x253c2184b2d91d2 0x2d0607c875a965f 0x2f7a5a3c0af0329 0x2d2e24384850806) (w 0x164c5bcc26f04c1 0x23cc1c84b7d8b32 0x22de45b839091e7 0x16624e5c9cb0865)) (q (w 0x9bc2cc4b8d87c6 0x16625cfc3e30b26 0x2e7e1f18b9f04c2 0x2cb24efc9cd13bd) (w 0x74c0e34b2d8532 0xc3c5d0c4fb0a0a 0x14f45f485349747 0x2ec619e85029753))))))) (q (q (q (q (q (q (w 0x2ede21689c913bd 0x2f0637080f50da5 0x2d2a5e1c3150a09 0x2f1e1c9838f065e) (w 0x2e825e4c30f0601 0xd4c29e4bcb862a 0x174c1b984b0979b 0x9bc2e34bcf8baa)) (q (w 0x93c2c34bd784ce 0x2f764a0884097b7 0x9e25f3c21d1659 0x2fac4184be9849e) (w 0x2ac25f7c4e309ca 0x22dc5184ab1843a 0x225a45bc3151376 0xe3a5f9c4010842))) (q (q (w 0x13744b44bf5869e 0xc5428144dd85da 0xcf4199843097ff 0x18cc47282789803) (w 0x301624e87669807 0x3026014802b0a09 0x10cc216830f13bd 0x302e1c48ba893bf)) (q (w 0x1212606c4a10909 0x303e24383ed0806 0x304600180090205 0x4f2609c1b3104d) (w 0xc344d04c15815a 0x12644ce8b609343 0x143c27e4c1785ee 0x289e1ca8a269833)))) (q (q (q (w 0x132426684a511c5 0x307603b89529837 0x236260fc30b1761 0x12ac3824c218616) (w 0x309619983229847 0x15d2613c3310645 0x151c3514c298a32 0x9ac27282bf0a6e)) (q (w 0x172450685c5115a 0x11f45d387169857 0x14dc29e85d509ce 0x168c2c98595057e) (w 0x6ac54985c6985b 0x30ac6168261115a 0x168c2ca85930166 0x13945e986a29527))) (q (q (w 0x172450685c504d6 0x30ac5488a929857 0x16542c980b314ca 0xdb429e4a938b46) (w 0x16c3564c2b8a6e 0x14c35d405780ae 0x1e6202bc0570e46 0x37c20d4c139826)) (q (w 0x1c7c0ac86b6985b 0x33c4384c2f8f96 0x30ce2a185369863 0x53c04d88a1185d) (w 0x30de06f88f8986b 0x20f400580070c91 0x2c00387429873 0x190a61dc00d0f6e))))) (q (q (q (q (w 0x3439680070016 0x343a34c3d8e5a 0x30fe3e780070016 0xae205ec0bd0b79) (w 0xa0e0e7826b0506 0x1412620cb6d063d 0x135427e4c4389aa 0x311e20183ea988b)) (q (w 0x2c4a4d3c9a70b65 0x151c29b4c498a96 0x1b3a626c1e11897 0x15ea627c7130892) (w 0x14fc2bb4c5192ce 0x3156254813e98a7 0x153a32cc65904a1 0x30c09a454f86e6))) (q (q (w 0x174c2a785d498af 0xef41e183008a9f 0x8b41138c3c98b3 0x2f7e2078bde98b7) (w 0x15da619c1e11865 0xe6c25e4c5d83aa 0x318639688d898bf 0x318e5488a05098d)) (q (w 0x13f427d832f1275 0x8fc61e4c658a3a 0xf40914c678472 0x30f2635c17f18d3) (w 0x15d42bd854b039a 0x73c0e682e498db 0x174c5ef85d698df 0x31c6287857697bf)))) (q (q (q (w 0x1bca639c72d17bd 0x158c38c4c759646 0x2ca41d88723044e 0x152c3968bdf0a96) (w 0x5845ab84ba98ef 0xa5c15586d10e3e 0x17142e38435175a 0x31e624485af0e5a)) (q (w 0x28342e585cf18b9 0x146c5b14c7b8a36 0x31f6396885b16c7 0x216c63e8b5b0b8d) (w 0x2d6e28d872d18f6 0x1cba63dc967098d 0x73c63ec4fd0ab2 0x2cc42e5873109a6))) (q (q (w 0x31fe50685a30a36 0x1712640c5ad1419 0x31d42ea4c838b5e 0x320c28c85af0e5a) (w 0x52263fcc7f187a 0x31fc396851918ea 0x15ec10c8c788293 0x216c2a489e10e52)) (q (w 0x1cb442d85750e5a 0x31d45ad8c3c98eb 0x31f25adc14918fe 0x17542d184d318da) (w 0x31ca636c8b30e62 0x15c66368571066e 0x1cb42b883770aed 0x52463f8c6d066e)))))) (q (q (q (q (w 0x5265ad8bbf16b6 0x21ba1bbc3c50601 0x29c454945718432 0x28c4397486f89aa) (w 0x29c639989090aa6 0x2d6e19e833110f5 0x31b61a685451689 0x1bca639c51709f9)) (q (w 0x13545028407027a 0xc2c63683011492 0xc7a524c4d50e5a 0x13f45b6851314e2) (w 0x135461e81f10372 0x175a538c04b1492 0xc7c4ef8c6d96de 0x6840f08b910666))) (q (q (w 0x96412e80af14e2 0x135439680050166 0x31b24efc5311492 0xc02538ca490a62) (w 0xc4c5388351140e 0x135439689df0c86 0xfaa4efc2bf0096 0x190a18fc31f000a)) (q (w 0xc7a538c31b07ce 0x190a18fc30106a2 0xbd41898a9d07d2 0x16645628a71063e) (w 0x1cb4298804b13be 0x2422189ca4909aa 0x14dc18fca490a7e 0x2d12189c4d50626)))) (q (q (w 0x2aea189c313063e 0x22bc48b431f8882 0x9545398c3d0a8e 0x13542d18a930b2a) (w 0x2e845a98c3c93bf 0x74c00181ed03ce 0xc4c43d84d50a0a 0x190c0e181f083cf)) (w 0x164c2ca80b304ae 0x7e461e8a498b56 0x21ec26a850503a6 0x538c1e70626)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,1425454),(26,136903694680245),(43,927828394320977935),(81,1026942225236975816),(84,534854176828936409132123234440),(94,36574286124867380446691360),(107,1282437145588709876344517400990511179273355296),(140,120956816359457),(161,8265136760399987286172),(164,1121528809910419486),(184,16376373453),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,26911473698),(205,92918531571846),(206,95117554827398),(207,99515601338502),(214,194620672491619),(219,1324114368627269638),(222,1044962120432017577),(227,819750800968704134),(228,1035923583082487942),(229,1049465169229701254),(232,1067478470241165512),(243,73450914551728898623758366),(248,837765199746654346),(249,1053944578930204810),(250,1053944579064422538),(271,864786795631353905),(292,1080969475564880016),(293,133605428519127),(296,12618090910408166268950),(297,1378164162030886930),(301,1099011914909311159),(304,837769598330101906),(305,1089973376620331187),(306,1089971177462849682),(307,1089973376486105234),(308,1089973376620322962),(321,1116998273120755879),(325,9187577545775973195927),(337,74962256293719262833090758),(338,1121530463137489065),(353,6711361570),(376,93696068076206599713513494),(377,3039575),(387,12027736546106405347334),(393,8966176092742223118366),(399,4464634531228745654297),(404,1121523315305160857),(419,14765727957),(420,16712040629),(431,599233709292125307270466224332),(433,32039522943649618979864582),(434,9187564043226314367183),(443,8892357580805304320145),(463,1058466323519676623),(465,990909026748571801),(505,136905037152437),(535,1121523315976626377),(539,1103511116020621519),(540,10551929453568162258958),(549,132506923376816),(566,14564114486),(568,1117015867454570648),(570,819754099772031030),(576,26599578080260235488075790),(581,990907927236944019),(583,30226576990133590396829762),(589,1026942225773822109),(617,16242262243),(619,15705358563),(620,16242229475),(621,8412683683694915084441),(622,54428107423750),(636,1044962122311000233),(645,12618090910408166268998),(646,990909026547212321),(656,1117024664621465768),(657,1080992019110232232),(658,1117020816129196200),(659,1117024664621220008),(661,132506923630673),(668,70730683825120790760251596),(679,134156526633132),(696,1950155949793017888),(702,8892393620597372199057),(704,9187564043225576104141),(709,8966090515553747280019),(718,1058460275534053515),(719,204517015437396),(720,204517216788564),(729,1117027414004367540),(748,1099007516930179275),(750,1751936541212688390),(751,8486466158039661658246),(752,1769950939722170374),(753,13872496542762679066649),(754,26039058466),(755,11806425149669892284448),(756,1823994135250616326),(757,15089733922307694649350),(758,27448344610),(759,3449143),(760,3514655),(761,3547423),(762,1860050425496748082),(766,3449113),(767,3514649),(768,3547417),(769,3383583),(773,1121530462063755417),(774,114363101405199),(775,4132543606553617956898),(776,819750800968704143),(777,1008893184392781883),(778,3187043),(779,27112800290),(780,136905506881720),(781,3186983),(782,1765467132109578246),(784,70730204205267426326708425),(785,2892087),(787,1896046233139855382),(789,3547447),(790,1035914782559658043),(792,80273610948675),(796,3547457),(797,27808651550416138681237526),(798,247613398103517356855681761286),(799,1094500068475109576),(800,972895731106570441),(801,711649014735487006),(802,1035908187906162790),(803,15052993570294320398402),(804,1089951383434608754),(807,1121523315976560841),(808,129207314800733),(809,3481935),(810,129207382008015),(812,284755528881373903497283764246),(813,3514711),(815,1058471271858864328),(816,3416411),(818,3514715),(820,16175161437),(821,1080944184179867760),(823,4929222292121585775192378330153161),(825,3514721),(826,85771705991302),(828,1116972981198831736),(829,1026941125121343645),(831,1085496717980950733),(832,13318999627365622546498),(833,1053922586415644778),(834,1085491219751575712),(835,977373487780929670),(836,3416435),(837,3449203),(841,9187564037178396377293),(843,990878239953158289),(845,1026942225639629000),(846,9187577556774378307793),(848,837771247530205330),(849,8412526043962317013138),(850,1670866251771428886),(851,3383667),(855,936859235089244206),(856,1099010815867715793),(873,684627416971264024),(890,8892312547557742600393),(891,1121521666642018464),(907,9003105606939157643476),(924,1040455772629557383),(925,12618009843415447429145),(927,819735405792378934),(929,837749804301860922),(931,864771402066083904),(933,1085489020191482032),(935,927821796849270862),(937,963869287847886934),(939,981864992377716826),(941,1008886590141939808),(942,7822338331537795268742),(943,16926990841650492131713038),(945,134155117158603),(947,16175038669),(949,133605428519059),(950,16309256373),(952,9187564037178329309393),(957,16309387445),(958,1085492869623128273),(959,72846340947973834312122568),(960,936862535235526815),(961,9187505493132019638479),(962,1026941675883823304),(963,1085491219953025231),(965,15839207605),(1067,1094495120471548102),(1068,15436726385),(1069,125359158403281),(1070,113813010628689),(1071,113813011112078),(1072,16108011694),(1073,1035947773545725983),(1074,9150621011629736509529),(1075,9150593972441799458873),(1076,1116994970223075359),(1077,6420237140058287759494),(1078,1058459725644046478),(1079,9187577560622870356153),(1080,19647110820264355939139598),(1081,3449209),(1082,36573843362462369216593952),(1083,36574286156377732283760672),(1084,1040450275608436886),(1085,1094503917638443206),(1086,1026940026482163865),(1087,1544752266454679566),(1088,299615645461932312132019552281),(1089,36574286124865180886564896),(1090,12986944725439260139551),(1091,1292586425544015904),(1092,3088695),(1093,614091710584585833374241325254),(1094,1080983769819889776),(1095,981904030141407378),(1096,74962256293719262832951494),(1097,972895730972352647),(1098,981904030141407383),(1099,8412692695292820635790),(1100,1026937277300465809),(1101,8412670174545636294795),(1102,8412683683694915035271),(1103,16108011627),(1104,1008885485730537503),(1105,1094477525801844870),(1106,1013423728900579470),(1107,11437526296992653131814),(1108,118211527385238),(1109,10551974489564368805902),(1110,837771247731761298),(1111,16375980203),(1112,995401077208334400),(1113,132506923630800),(1114,1085496716772876464),(1115,8523422700980246069390),(1116,1026944424864342176),(1117,1121523864993988761),(1118,136905506832562),(1119,132506923581642),(1120,1013424278857842841),(1121,1085491219751624864),(1122,1121530463808848073),(1123,12952387614),(1124,963850593868234838),(1125,981884778284761119),(1126,2892097),(1127,112443752355270242096283730),(1128,1026944424595808416),(1129,1040449725382910154),(1130,1026944423991443609),(1131,1044962121035997319),(1132,125359426871496),(1133,120960977592525),(1134,14698537165),(1135,8302016705859263610958),(1136,229),(1137,1026944424327389391),(1138,3383607),(1139,2629943),(1140,1445686270402805782),(1141,2810167),(1142,1876188),(1143,3449175),(1144,2810143),(1145,70730204160228680669446282),(1146,3383639),(1147,3088727),(1148,16926990841650492131688462),(1149,9150548936445525671993),(1150,125359158419656),(1151,9150593984536427307062),(1152,2892119),(1153,123709823869088),(1154,14315123807345938333762),(1155,113260301787166),(1156,131955221053470),(1157,197919140020271),(1158,113262583488576),(1159,7084265876919165763648),(1160,9150670557277784318166),(1161,981886985562406943),(1162,136905506963634),(1163,1094504467595583658),(1164,15101288658),(1165,116009685147786),(1166,136905507012824),(1167,9187528005075795230806),(1168,132504909906065),(1169,1085494517078286505),(1170,16376537261),(1171,62871780463815627174445190),(1172,995408229000396939),(1173,131957100101662),(1174,126457662914590),(1175,128656686170142),(1176,113262583087151),(1177,113262583988288),(1178,36574286156395326617550880),(1179,126458200178774),(1180,16309330130),(1181,132505111175335),(1182,74962293209726508034556072),(1183,16108044391),(1184,16711983288),(1185,132505715417264),(1186,72543814295617704243101838),(1187,16108044462),(1188,972895730904776839),(1189,128657893621807),(1190,128657894260832),(1191,1089990971155439762),(1192,128656686366774),(1193,1040445877024571527),(1194,11806208971939372072977),(1195,14698496083),(1196,6494024117452704669832),(1197,1445719259778662450),(1198,1116998273120780461),(1199,7084382987553988771984),(1200,5050894460773731803735194545209366),(1201,968387732895285383),(1202,86321931649169),(1203,1085492869623087313),(1204,450396248902615046),(1205,9150639008432972570679),(1206,936862532081139847),(1207,36573843362457421347078166),(1208,1116976274834137143),(1209,100067437764751),(1210,1085492868750647503),(1211,1058466322848465038),(1212,129207784038539),(1213,11806461178466844147744),(1214,132506923581610),(1215,132506923376839),(1216,1666466560019808306),(1217,1013428126947156118),(1218,1802357),(1219,134156593750236),(1220,7084261359569871495198),(1221,13651108582383788974135),(1222,1026941125658230984),(1223,8412728729038447386824),(1224,1117027414004408500),(1225,14698561693),(1226,68916704763853643288092819),(1227,14765433011),(1228,958557),(1229,9150404751430072582169),(1230,14765695187),(1231,1103514963975757970),(1232,1085481323139809415),(1233,1085497268072218825),(1234,132506722107441),(1235,1117027414004564148),(1236,1085491220020134095),(1237,74960116147105199498666038),(1238,129207314825423),(1239,1121521666306441416),(1240,1080943079768596527),(1241,9150449786876590481433),(1242,1040445877025054862),(1243,68917073721256414755258518),(1244,133605361377482),(1245,1040449725315760270),(1246,1013430876330262673),(1247,118211594215559),(1248,1026942225639637192),(1249,1085485721589465289),(1250,15101288650),(1251,129207717552333),(1252,118211594494102),(1253,8486470663288824971398),(1254,14698561741),(1255,1049462423001170121),(1256,74962293209726508034818248),(1257,1103507267595632840),(1258,1026944424662982860),(1259,968389382498336903),(1260,1013430876397363357),(1261,564568668109027016408521334934),(1262,120411087610066),(1263,9187573052624927440926),(1264,1121521666642092236),(1265,1026940026280837319),(1266,1040450275608486035),(1267,1026944424931451080),(1268,13872496542762007986201),(1269,1013430876934234263),(1270,7084382990303103352984),(1271,75264635363109006095352008),(1272,1085491219147604166),(1273,123709555318944),(1274,9150598488137598763160),(1275,123709823721632),(1276,15839469781),(1277,977398780709625990),(1278,12987016787981636993041),(1279,932333094467453067),(1280,129207382008013),(1281,15772377293),(1282,133605831188693),(1283,133605831172309),(1284,1058466322915647686),(1285,16376406235),(1286,136905573990569),(1287,6715263390866586460175),(1288,1013430876196315281),(1289,127007620407462),(1290,1058460275534569670),(1291,8855450584058294812829),(1292,1094503917571096746),(1293,1085497268072095913),(1294,109412682498185),(1295,1121528813870252208),(1296,1544788004408262688),(1297,29319698144468883111936022),(1298,1026944424662892697),(1299,132502963167313),(1300,7626978365443625745080110658355225),(1301,7674741838960152158350),(1302,564565645462391544464620978314),(1303,8597119583838906024081),(1304,1040449725517127830),(1305,62871780463815627778539664),(1306,8892389114799325847759),(1307,8412692694743064821902),(1308,129207784562893),(1309,8412683685340961161351),(1310,1544765462205054998),(1311,64382089016960390979043464),(1312,599235825465707448184243585225),(1313,26599578134303431016497166),(1314,1085494518957400233),(1315,1026944424931295389),(1316,40379986168188871172100686207813500958),(1317,8412728726288929980573),(1318,9187577559523492823249),(1319,75264598474123358255087816),(1320,990891434562527379),(1321,118761685926023),(1322,114363102478471),(1323,106115086336030),(1324,1085491219147604103),(1325,1950088878576943126),(1326,8486475169637500305608),(1327,299615645461891771489036132384),(1328,8486466158589753508040),(1329,1094493471136465043),(1330,16376488141),(1331,100067302621214),(1332,16376307923),(1333,1745107),(1334,29319845722928921511723030),(1335,1121523315976634537),(1336,73450988356752578192850974),(1337,1121523315976364201),(1338,8560329705974331457736),(1339,1040455772629418119),(1340,1121530463808970968),(1341,936862535235461255),(1342,16712098028),(1343,136905507045596),(1344,932356186829086859),(1345,12654903332112488210463),(1346,125358889861320),(1347,100059853537310),(1348,8671005660219488985293),(1349,113261912318006),(1350,1044962120431968431),(1351,129757674741960),(1352,133605831155925),(1353,1121529913650462902),(1354,134156258074837),(1355,11437373169657520209951),(1356,819708462119526417),(1357,73450361081876885873598617),(1358,8707921672962785788108),(1359,133606502310101),(1360,1094503917571219669),(1361,9187541523578440220872),(1362,123709354016928),(1363,1099008066753142984),(1364,1040450275608510671),(1365,1121528814205984976),(1366,14765629643),(1367,120960977674453),(1368,96718234826095207838384153),(1369,1026941125993865416),(1370,16175079629),(1371,1382641371768307718),(1372,26599578134316626766872598),(1374,69521315265630145689002184),(1375,16309256405),(1376,1950089428668399638),(1377,74962293182703809416765640),(1378,133605831123122),(1379,1121529913046163637),(1380,8634058125577939419334),(1381,931027628072796158036596424736),(1382,614091105752709613889171071176),(1383,9187573055923462799573),(1384,8966158070098450620623),(1385,8523422699330979070151),(1386,1013430876397346961),(1387,123708816728209),(1388,596758433233301074223644999712),(1389,810743601982406702),(1390,14765662413),(1391,16712098012),(1392,15839535309),(1393,846849518089030855946956030024),(1394,14765744211),(1395,133605428519125),(1396,1121529913046376658),(1397,8523422703179605336263),(1398,8412701704141678436551),(1399,91819019985034),(1400,1085496717578248403),(1401,596758131001846170566351323168),(1402,710650428004830577800832614425),(1403,8892389113699881304268),(1404,10551893412126692392977),(1405,1693474414291255352),(1406,1544855626588028984),(1407,1085496717980852429),(1408,968388282986668167),(1409,986407080080089238),(1410,968389378673074311),(1411,13651113095330338922551),(1412,1085481323207401670),(1413,1062978719844114637),(1414,1933405),(1415,972895730300936330),(1416,571996609764109550677930729494),(1417,74962293209726508034547885),(1418,123160135164000),(1419,15839371467),(1420,132506990485703),(1421,127558852821031),(1422,16175161564),(1423,972895731106177177),(1424,783713754054811694),(1425,125359158263965),(1426,129757674537117),(1427,8265082710607321956496),(1428,132506990485680),(1429,1666456664415027250),(1430,19647073926779507122053142),(1431,73148055835491134084399250),(1432,1121528814138753193),(1433,990909030171148445),(1434,1085496718115152076),(1435,8929206035155875692742),(1436,8929264583050610270409),(1437,1085494518957547718),(1438,1085494518957662409),(1439,1085495067505336465),(1440,67707778714526292569571424),(1441,1085497817626738888),(1442,1094504467595583690),(1443,98416425255046),(1444,133605831139541),(1445,1026941125591122120),(1446,1085473625417711761),(1447,1044962121573015718),(1448,133605830860978),(1449,133605830877365),(1450,8929206035155875651785),(1451,1589806406348177440),(1452,16376537323),(1453,1094503917571219657),(1454,1445708812874612768),(1455,8892371093253520957623),(1456,125359024128200),(1457,1121528812326559913),(1458,14698152093),(1459,129207382007947),(1460,720663361621205127),(1461,720663361822531719),(1462,127008761258150),(1463,73450951463264434129682638),(1464,1040450275608019079),(1465,1085496717242679497),(1466,132506923507913),(1467,1396214294534086678),(1468,1103484175502434450),(1469,133605830910133),(1470,8966135548799832473746),(1471,8892357587952868163744),(1472,8670996651920655474888),(1473,936862535503929483),(1474,8892357587952868188320),(1475,1040450275608092807),(1476,8929206035155875668169),(1477,1085496717913694368),(1478,1094498968963571890),(1479,14765236257),(1480,8560329705972183711912),(1481,1058470171206344843),(1482,134156593627341),(1483,13651581526867331268658),(1484,1666452823103922226),(1485,8892389116999087431892),(1486,1121523315238314134),(1487,73450582456316567458594962),(1488,8523413684433464967302),(1489,69823804979450584575099014),(1490,9187564044325960188108),(1491,1121521666105204940),(1492,8670987639222433071242),(1493,8560329705974532849870),(1494,1121521666105114777),(1495,72846451646456524242059469),(1496,1040450824424702118),(1497,15772385453),(1498,1058471271523320008),(1499,1026941125993840790),(1500,15772385485),(1501,136904768413877),(1502,129207784661197),(1503,16711909557),(1504,48060409819999336426815512),(1505,1040455773166624934),(1506,7084346957107501006992),(1507,1026941125456904334),(1508,8523422700980582056135),(1509,69823804979453883109982342),(1510,1058470171944542378),(1511,1099001469012181148),(1512,1094498968963268755),(1513,16376488109),(1514,9187573053174482428104),(1515,75264561540079722029277330),(1516,9187573048775831920855),(1517,13651113095329265180727),(1518,15369437304),(1519,129757674610888),(1520,1121530462130856089),(1521,134155721203912),(1522,1121529911972421813),(1523,279794095952418218034696757270),(1524,11437499272096421175334),(1525,1044962122311327951),(1526,8486479672687237652682),(1527,125908511481958),(1528,1099008066753077457),(1529,8412692696942356586638),(1530,936862535705018507),(1531,9187559539077065408725),(1532,1099007517131505838),(1533,1103507267192979656),(1534,16711852189),(1535,1044962121573064870),(1536,128107534688406),(1537,1445686270402904102),(1538,16175030477),(1539,7637735753124997619758),(1540,127008760782983),(1541,581900130410785320858819879050),(1542,14698496157),(1543,1089991520709853330),(1544,963870386017198219),(1545,8486511180284925698087),(1546,120960440311955),(1547,15302615253),(1548,1121528813870399654),(1549,8412728726288862544029),(1550,1040445877024710791),(1551,1040450824827379878),(1552,8523422706478744199367),(1553,123709890969690),(1554,1049465171377447046),(1555,1035947225669755014),(1556,1121528814205796553),(1557,129207784546474),(1558,12617969311018801094687),(1559,8265006123021417054241),(1560,160949132097932079029763121166),(1561,1085496717980590253),(1562,554660008826812768581323071519),(1563,26296202859679909463449614),(1564,8929034874177625145458),(1565,8412553066109837049914),(1566,810742502202261534),(1567,864790096045736000),(1568,69823804974949734867583110),(1569,1094503917571063974),(1570,1094503917638443174),(1571,995415378779332754),(1572,9150670554529273340077),(1573,129207784284330),(1574,129207784300717),(1575,1116978479696191577),(1576,8892375604000980631728),(1577,132506923630768),(1578,1013422626838913172),(1579,99516541018265),(1580,1026944424327389329),(1581,8892141388779454971934),(1582,1085497268139139241),(1583,12987016787981905813536),(1584,1013431425616298014),(1585,1094498969366208720),(1586,1085494518957547689),(1587,8892141388778314014750),(1588,65289410570967669760229521),(1589,65289410719586457463455889),(1591,106114214846624),(1592,1121528814205984944),(1593,1121523315976249510),(1595,1085482420772519966),(1597,8892357587952868196564),(1600,136903694917801),(1601,136904768684213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x135428281a71491 0x1cca0f3c1e70626 0x31dc2bc4a498aae 0x7dc0f087191492) (w 0x74c53881e7187a 0xc4c43d84d50a0a 0x111434a859e83cf 0x1a642df85bb0bda)) (q (w 0x1b4414e827911ca 0x7fc5d0802d024e 0x14140d7872b0e2a 0xd5c48444458e36) (w 0x111438c81c30c86 0x93412a826b04da 0x30f41a085ab0b2a 0x151c39b85270546))) (q (q (w 0x15fc39689df0a7e 0x21ec28281d30a0e 0x79c29b853d0626 0x151c61e425589aa) (w 0x14140e9825904db 0x79c29b831310f6 0x9b212ac25509aa 0x14dc12a85950b56)) (q (w 0x21ec28281d303ce 0x10c20f3c4d50626 0xd4c1c742558526 0xedc037838e84b3) (w 0xa4e59185da84db 0xc4e3e084410db1 0x11163d384410dad 0x1b9238cc3390a4d)))) (q (q (q (w 0x20ba4efc43b0882 0x277e4ef86f1087a 0x29c640184490dc1 0x9bc2c780b304cd) (w 0x277c53888109577 0x1b7c21e87ec94e3 0x31d60be86f298db 0x31de214833314b9)) (q (w 0x31e6377843d1059 0x1a1263ec33b0085 0x1c8a63fc2f5144a 0x8dc61e4c858ac6) (w 0xa3c5bc4c87847a 0xf642168593015e 0x1cd2147cac51522 0xbcc2c44b7983ce))) (q (q (w 0x1712644c3d504a2 0x13a417f84e508de 0xcd40214c8b85f2 0x1ab40b18728991b) (w 0x8ec23a48a19142 0xdc429d4c8f846a 0x132c22688e29923 0x32564ea84cc9927)) (q (w 0x4aa010c0210085 0x16c3c94c978186 0x326e25086f89933 0xb1c3c681310f2e) (w 0x4fa64ec2cd0e36 0x16c42ea4c9f8186 0xb8c64e813a9943 0x16c41804c9d8df2))))) (q (q (q (q (w 0x32961b885d51947 0x2f7c2ea837113a5 0x263a4e9c33710b6 0x3a439f498f88a6) (w 0x5bc2654ca781c6 0xbd417d846e9953 0x225621188949957 0x301a64ec2c91939)) (q (w 0xb645904c0780de 0x22864508c2e9643 0x2a52617c0eb194d 0x158c3574a958b52) (w 0x1a8e00686a28d5f 0x3122653c3b11851 0x114454d4c498352 0x2e2619b8b889537))) (q (q (w 0x137237ac3370de9 0xbfc5fb418f831e 0x2fde0a08c3489bb 0xa4a60bc2ff182d) (w 0xbd455e42938352 0x30d624c8abe957b 0x20a652c4e71949 0x2a6a040c0810006)) (q (w 0x11645aa4083895a 0x2c4e0d48b129537 0x172520c2f51481 0x30ea000c0010bee) (w 0x9c582405d8f6e 0x2c161a98bc68bef 0x72e01884f70395 0x13de355839d0e01)))) (q (q (q (w 0x2a7261dc36906b9 0x138c17e8cad89ce 0x13942738576995f 0xc8619084309963) (w 0x32ce27e8b6d0a4d 0x7c265ac69b0995 0x32de29b85350096 0x2d1402581f703e1)) (q (w 0x1cc3214cb9922e 0x3433c4cbb80f2 0x210642080070016 0x177a620cc410a09) (w 0x200a2efc00306ae 0x10b265ec81304a2 0x152c2eb4cbf880a 0x152c4d389249983))) (q (q (w 0x330e25489d4924b 0x1c005800d032d 0x340c84cc589c6 0x11162228794998f) (w 0x121a664c3e314a5 0x269c2e94ccb86b2 0x10cc19889c0999b 0x11041284ccf885a)) (q (w 0x16b420485c899a3 0xce419b85ca99a7 0x1154234810099ab 0x336607986d099af) (w 0x1cba66dc6890b09 0xd4c5304cdd8aa6 0x1cd40f3873099bf 0x1104069896e99c3)))))) (q (q (q (q (q (w 0x93c13d496f853a 0x105c07c8bc099c7 0x2c00386829783 0x64a672c835001a) (w 0x1d3a673c00d000e 0x1fd4006800b000e 0x172c4e9857a99d3 0x69411e851b19d7)) (q (w 0x16d45ee8cea99db 0x7d60fa81fc99d7 0xc042a48bdf0af1 0x334c1804cef8b5a) (w 0x33bc2e985d50a92 0x16d45ee8ceb0a32 0x174c2b785c697bb 0x15842ae884299a7))) (q (q (w 0x33be098870499d7 0x2e42669ccd317b9 0x157456d4cf18a1e 0x64c4be8ce5046e) (w 0x3314006800b000e 0xb2c66984e90b5e 0x2f765ee823719da 0x171a669c68b0c0d)) (q (w 0x170c2e94ced8b46 0x170c17085768b87 0xb2c56d45c397ba 0x2f7415882ab0a96) (w 0x14fc2a58ce50aba 0x170c5ee82b10556 0x37c06786e08557 0x170e098881e8563)))) (q (q (q (w 0x2c00680070ce9 0x34003875a95b7 0x4c43794bdd8016 0x1e5267ac6fb19e7) (w 0x33de15886d701a2 0x33e6255870911b1 0x33ee0a881550d81 0x2f7267ec00b001d)) (q (w 0x1c3224bdd904a 0x33fe418800b001a 0x212261cc00d1871 0x1cd2680c7a70366) (w 0xee42bd4d038262 0x341e1f18bb69a0b 0x3426199833d10ad 0x342e197833710ad))) (q (q (w 0x2bc0ca835518ed 0x332442b859709e6 0xc0434d840f140a 0x273468389b91a12) (w 0x9f2664c3e30906 0x7946254d0d81be 0x39c07881929897 0x34462a8882a9a1f)) (q (w 0x4c44094d139052 0x86c02988709a2b 0x2f6e1ea8bda9a2f 0x175268cc9751165) (w 0x13942e24d1b8942 0x87c3ea4d1d89d2 0x15743fc421f9362 0x5b446049b18ac6))))) (q (q (q (q (w 0x202c2a8880c9183 0x34865d9854b1a3f 0x6da53bc1c314ed 0x4c44004d238032) (w 0x349e03489529a4b 0x642f2861b036d 0x34a60f089168033 0x246a695c1cd1721)) (q (w 0xd4c52a4d2d86aa 0x18c1aa838e9a5f 0x34ce1a98a589a63 0x172269ac50f0b8d) (w 0x6e46394d3788d2 0x34e61a6853a98e7 0xedc2664d3b8a82 0x13242528c589a7b))) (q (q (w 0x2b5c5128d3f899a 0x200c35e87031a83 0x201c0a7815b02ae 0xfaa6a1c1530dc2) (w 0x22e26a2c599158a 0x2af245cc49702fa 0x36c2ee4d478752 0x352e1d48a249a93)) (q (w 0x154c4058c451011 0x7640e6880d0aa2 0x144c6294d4d845a 0x175c5948b229a9f) (w 0x151c6944d518a96 0x15442a9880b1012 0x34a64038d51101a 0x1754692c4a11a49)))) (q (q (q (w 0x353411387530b56 0x355605c81349aa7 0x20240dc84d516d9 0x135448a8cb29aaf) (w 0x15442a9880b1012 0x82c6a68d53101a 0x202a6a6c7250f5e 0x154c4068c530ab2)) (q (w 0x354e0dc81d31012 0x15642bd8a131011 0x14fc180880b0a3a 0x2ed26acc8070a92) (w 0x15442a9880b1aae 0x1d4c6a98d59101a 0x17542eb85a90b56 0x2ed66948d25100e))) (q (q (w 0x34a609884851001 0x2ed26abc3711449 0x2ed639287af1a9a 0x132a6a6c8e3098d) (w 0x1c0a6adc4c913a6 0xfdc2d04d5d976a 0x338c276801887ef 0x204447d85bb114e)) (q (w 0x203c1278751100a 0x202a276c7c70f2a 0x247c3a985511766 0x13c440484fd03b2) (w 0x63a2d0c4d1035e 0x168413f80d501b6 0x161427685af031f 0x1a9c43985d50b36))))))) (q (q (q (q (q (q (w 0x93c319863511ca 0x16122d0c795101e 0x93c47286a7031e 0x10d44fe418f901e) (w 0x8ac40685cb0d7a 0x1af6401822d03b2 0x247e1138bb31a3d 0x19b448f86bd0ea5)) (q (w 0x17542cd85af031e 0x168416f829711f6 0x1f1c10c81ff0f2a 0x203458e880a831f) (w 0x23543f685550ab6 0x1c94403818f02ee 0x16860bb88d4831f 0x17d235ec5591011))) (q (q (w 0x16ec33e8699035a 0x23ec16f85690bda 0x1f1c3a888051022 0x6b22b4c5530aa2) (w 0x185440685510aa6 0x1d4c6a985e51ab2 0x161427685af0b5a 0x18d447286a710e6)) (q (w 0x7fc3a888050c66 0x166c3ca880f049e 0x229c00c8ce289db 0xe0c6944019849e) (w 0x16ec283857b09f6 0x202400c88e50d32 0x134c2ad85590fda 0x15a4406853f1016)))) (q (q (q (w 0x1d44402881111f6 0x1f1c3ca880f049e 0x662ea859b0bae 0x20245dc8bad0651) (w 0x20342a885531016 0x16b43a98d531ab2 0x348427680190b5e 0x1ebc40385d50bae)) (q (w 0x1c943d7818f03fe 0x4f200cc7031aba 0x63e13480ab8156 0x163455d80ab16f9) (w 0x1c0c0c780ab8baa 0x357440740198032 0x1e543d7824d049e 0x1c0c0558bb4831f))) (q (q (w 0x4c45cc88008157 0x203c67186250d12 0x1b8467b82990156 0x1f1c3ca87af0032) (w 0x314200cc18f0e4a 0x349438140ab8a32 0x350c39287af0032 0x132200cc7c70e4a)) (q (w 0x620c7cb7f08be 0x118462c401985b2 0x29f2134c4c90996 0xb2c00c44ed8a8e) (w 0x15a64bc8bc68033 0x15e44a183730601 0x17d62cd8b068b1b 0x1772370c2411a09))))) (q (q (q (q (w 0x1e562f285dd825a 0x12e206ac0d51a91 0x27842664447888e 0x129425488e30973) (w 0x133425489e09023 0x2ca45ef48fb8996 0x2aee65c8579123f 0x1622583c5ad12e9)) (q (w 0x1a540d6858507ee 0xfde2f285ed0c2a 0x34622f6c4d51525 0x175c2568b230a22) (w 0x203440587ed0a7e 0x201c2ab855d0ac6 0x643bc85611012 0x157440540198e06))) (q (q (w 0x128438b84d50d2b 0x20242d18adf095a 0x2ed650989a29733 0xb12059c0b304c1) (w 0x1d4440281990c5e 0x18be29f8578858b 0x5bc628c3c70995 0x346667b87249973)) (q (w 0x175a2c6c4090b19 0x125426584c91aae 0x34861da857a9a3f 0x2b7a692c8d90991) (w 0x3102694c9e1094e 0x7ec29d4d4989aa 0x15345d24d5383ee 0xdda2a6c5790af6)))) (q (q (q (w 0x15362a68377877e 0x1c0a5d2c9250ea5 0x19fc5514d579646 0x247e48f862e9ab3) (w 0x33b456f833d1645 0xb543bc4d5d8c32 0x15844044d5f8032 0x358e2ab880c9ac3)) (q (w 0x2d4a6b2cd611abd 0x201c6ab4d6789aa 0x35a61e289a29aaf 0x247c29f82431aae) (w 0x201c0d181a7163a 0x355e29f8d5f03fe 0x2aee29f88071575 0x7344598a1317bd))) (q (q (w 0x2e9429f88070a26 0x355c48f81ff1576 0x357c403853f1aca 0x1c9248fcd5f1ac6) (w 0xfe42cf4abb85ae 0x15ea2cfc5bb0b7e 0x1a522ddc511078a 0x2d5a48fcd5f123e)) (q (w 0x122466a84bd052e 0xe5410c85d717be 0x201c29f88b318a6 0xa4a5d2cd610a1e) (w 0x2aac58c8a75160e 0x29cc27d87530a96 0x2e943818b9909a6 0x3584275850f1776)))))) (q (q (q (q (q (w 0x358c00c8803100e 0xa4e3e38d5f123e 0x2aea381cd691649 0x200c00c829302b6) (w 0x125c56a42938f8e 0x201e16a80189007 0x1ebc00c81311575 0x2aee28e8300923f)) (q (w 0x12542ab8b1d1019 0x2c9612e8bd095ab 0xa4a5ccc4951639 0x1de448f880115aa) (w 0x201c3bc8695100e 0x1a5624a86548527 0x9a23bcc9e10991 0x24fc42142698302))) (q (q (w 0x156c3fe4807913e 0x2adc129489f909a 0x247e2898d0484a7 0x2ade17382eb083d) (w 0x2960c680a504a5 0x24ac39981e719b9 0x24bc0f3892c831b 0x2b5647a8c2c84a7)) (q (w 0x10e25d2c5911525 0x158c3f84887910e 0x33762a8881c97a3 0x1fea6abc5630e01) (w 0x10a6afc55b0aa2 0x15843fb40438682 0x145c2814d618ac6 0x102419e846e9ac7)))) (q (q (q (w 0x15ea6b2c5c90b8e 0x35ae1dc851b047e 0x1b5a64ccc990e35 0x1b6a4cdc9711336) (w 0x1b424b8c9711366 0x26ce20b8cf701a6 0x339a6b6c05b0289 0xab42e44ce78016)) (q (w 0x151469c4d6f8b5e 0x2e065c085349a73 0x35c659187670601 0x1f4a6b9c64b060d) (w 0x155c2ae87d50a7e 0x1ccc29f87309aeb 0x142a6bbc5570aba 0x15743864d798606))) (q (q (w 0x35f647884389af7 0x1fea61cc83d1871 0x1aca6bfc5630aae 0x123a6c0c6cd0536) (w 0x221c2364d83902a 0x1a241fb4887886a 0x36407089689b0b 0x361e67786fa81b3)) (q (w 0x1afa6c4c1310df5 0x33843974d8b8262 0x86e10d86aa9b1b 0x363e3da87410585) (w 0x2c7268acd150f65 0x137c2dc4d918942 0x4c43e444e189c2 0x364e28785ca8b73))))) (q (q (q (q (w 0x200640080df0f2d 0xb0a473c8e71a19 0x8e404b4d958576 0x56c47382de9b2f) (w 0x181c100862691cf 0x36661dc862e8c4f 0x1d4640287510585 0x33f2402c3570099)) (q (w 0x251a67ec007001a 0x365a6cdc86109aa 0x4c43a14d9d8772 0x4da6d0c7571b3f) (w 0x16b42e44da39646 0x369e289857a9b4b 0x365639e879b1b29 0x247a6d4c1311b1d))) (q (q (w 0xe546d3491f847e 0x7942a181fc9b57 0x36be0b186aa9b5b 0x111a6d8c0e50c85) (w 0x169c2e443998732 0x10ec2df4447855a 0x10440914db38536 0xce45ef4db58812)) (q (w 0x36de629862f0a7e 0x36e63c9829b0ffd 0x36ee15a85170b8d 0x4d26dec5411555) (w 0x343354dbf818a 0x16226e0c00b000e 0x2526e1c24f07aa 0x4cc2f44dc5807a)))) (q (q (q (w 0x372615a8cc49b8f 0x2e0618085451701 0x13626e5c1310f51 0x35e26e6c53f14fa) (w 0x15245554d79886a 0x2eb44ba8dbc9b9f 0xa9c28785cb08c6 0x36f60fb8ce688c7)) (q (w 0x374642582ab109d 0x4d26e9c1310e45 0x5643554dd58222 0x37663518d449baf) (w 0x376e0d181a7048d 0x1bca6ebcdd70de5 0x1bee37d8ddd99de 0x153a6efc3ab0af1))) (q (q (w 0x17522a7c1a70b56 0x5843ea4de19aca 0x55436d4de38dda 0x4c436c4de582b6) (w 0x56c0b086d09bcf 0x346628dd89bd3 0x2c00387569bb3 0x5543674deb801a)) (q (w 0x14fc50d4ded8de6 0x370641c8dc09437 0x37be36f84490ffd 0x20726c5cd8b0d69) (w 0x37aa6f8c7bd0262 0x1740988deb902e 0x1eb409887ee9be7 0x372e6e587c89beb)))))))) (q (q (q (q (q (q (q (w 0x370267ec6c319f9 0x1b426fbc2350482 0x1aa26fcc15902be 0x37e66fc86ad02aa) (w 0x31a56dc70915b5 0x31e09a813b0822 0x5e60bc823505c9 0x24526fdc3531751)) (q (w 0x147c2374dfd8d46 0x147e67686191522 0x24926ffc3050901 0x14fc65b4925834e) (w 0x380e09887ba9c03 0x16c6ff4e059036 0x381e09e8d869bff 0x362e0a280531b15))) (q (q (w 0x11da704c2a30861 0x374c3f74e0b85f6 0x2fbc7044dd38f5a 0x34b44694e09862a) (w 0x224438c8aa91672 0xc545f78beb0546 0x3822448ccb309d6 0x139427d4d2d89d6)) (q (w 0x2aa42028b369c13 0xc542184e0d862a 0x38460f7853c9c1f 0x331a709c1311031) (w 0x11da663c00b000e 0x385621684330662 0x24e61f189391a0d 0xc0270bc315112d)))) (q (q (q (w 0x32fc2d94e198686 0xdb456445b39322 0x32fe18a88d30af2 0xb9270dc17505c9) (w 0x4c43714e1d8476 0x388601881c89c3f 0x388e376843d1019 0x389636c843d0f5d)) (q (w 0x389e38785550e01 0x24c04b833b0089 0x32ee03d8cba9c53 0x2f0210fc1ff043d) (w 0x13946644bc181da 0x26ce13b89b29993 0x24926fbc23b1bed 0xbf45d74e2b8556))) (q (q (w 0x36b611c8dac975f 0x175249eccb11279 0xbdc0554e2d8946 0x35060b98d408157) (w 0x345a6c1c7df1b05 0x6a42a64d1782ae 0x35460d48d508a9b 0x38b263fc2f918fd)) (q (w 0x32c42c64e2d8b52 0x153611c854c8b1b 0x2cba717c05f0ce9 0x339a597c5f70056) (w 0x1d9c6514e3183f2 0x6ac47e8ca38baa 0x133455284729c67 0x38d60a886aa954b))))) (q (q (q (q (w 0x1b3a71bca250999 0x11845bf4e359c6a 0x12544814e398992 0x13343108aa49207) (w 0x2adc3ee462193ea 0x202c22086ea93eb 0x38f624a84ca9c77 0x1ebe3d7843b0f65)) (q (w 0x2164422855f0ff5 0x38fe2a9870a90b3 0x39064268559108d 0x1fc235ec6bd1015) (w 0x1c1a721c8270abe 0x31f40954e459bae 0x15643dc4c7d899a 0x15643864e478f76))) (q (q (w 0x156440d4e498e16 0x14c3634e4b9032 0x14ec104838e9c9b 0x34b40e988909c9f) (w 0x11fa448cbeb1786 0x156c3fb4d2d87c6 0x139c35185949ca3 0x2f4e5e985d3198a)) (q (w 0x1ee271ace350de5 0x209a729c7bd0aa6 0x2f7272ac82b0aa6 0x1d4e3a988410876) (w 0x20aa72bce3f0e1d 0x3966429880d0876 0x1c9a3d7c7af0f81 0xdc44ea4e5b99e6)))) (q (q (q (w 0x5644fe4e5d8bae 0x214c2a9884893fb 0x297e14f8a5e9cbf 0x39866f28de90e3d) (w 0x1b620afc15f0d6d 0x1912731c7a902c2 0x36c2732c66b0aa6 0x128437e4db181d6)) (q (w 0x12245364e67890a 0x29b6243848507a2 0xc02734c0630b39 0x1b6a735cb230746) (w 0xf46d14e6d82be 0x2e40b981209b47 0x368e05c8da29cdf 0x1c3a738c1650e1d))) (q (q (w 0xfa4739c4830942 0xf642cb4e7590a2 0x18e44398aca9cef 0x21d2565c6770ce2) (w 0x2b2c25f856b0ace 0x1bf40ad86f28ad7 0x1f140ad872290eb 0x1f440ad872e9597)) (q (w 0x49434381209cf3 0x1d1c0ad86428d0f 0x39f616a88609cf7 0xc8273fc4a10e25) (w 0xc861f782f70802 0x3a063e885590fa5 0x1a0a5c1c04b1705 0x6a741c6450ab2)))))) (q (q (q (q (q (w 0xc844e54e8599d6 0x272e56183008643 0x3a12561c5590dd5 0x15843dc4e8785aa) (w 0x15843164e898036 0xb3c744801b05ae 0x1574375462d85aa 0x1d0c09886429d13)) (q (w 0x3a364928e009d17 0x3a141678e8f89b2 0x64c4be4e919cfa 0xdb44e84e93832e) (w 0x2b241c582f505fa 0x3a5e2b088189d2b 0x6a74cc5431625 0x18b474b8e9b85aa))) (q (q (w 0x3a5e2b0801a8c5b 0x1eb274ec5611d35 0x3a4274fc7b90abe 0xcd40934e9185aa) (w 0x39444214ea18662 0xec458c838a9ca3 0x14fc501863f06a6 0x158c67588310fee)) (q (w 0x18b4748801b0ac2 0xe2a316c2d51cfa 0x157c3fc4e9192ea 0x39467288ea38ab2) (w 0x3a963e8855f0f89 0x3a9e39785590e61 0x1aa22b8c5710ced 0x30fa754c16302c2)))) (q (q (q (w 0x53c09a4eab82b6 0x3abe1dc8e689d5b 0x3032758c3550715 0x10041804eb386b2) (w 0x36be6d786fc9d6b 0x3ade396815b0f9d 0x34c275cc3b90721 0xd2c4f04d318772)) (q (w 0xd4c5a58a089d77 0x2ea418c84d89d7b 0x3afe001835312ee 0x1b7a760ce2d11c5) (w 0x4f40c34ec382a6 0x14ec6a981f09d8b 0x145974ec78af2 0xbd42a28aa6965f))) (q (q (w 0x39de2d48e76954f 0x26da764c0490721 0x26de1d488e307b2 0x26460d389911415) (w 0x115422684531395 0x139c2ba4a0b876a 0x38241514ecb89ca 0x1676038859c8547)) (q (w 0x279458781971785 0xf5c47149e5862a 0x14060d785009c13 0x3462766c34b13a9) (w 0x84c29e49b39366 0x234c1ab89e49a33 0x8c0e34ecf9126 0x140c1a1893b0416))))) (q (q (q (q (w 0xe32768c5110af6 0xdac29c4ed388fa 0x45430c4ed591a6 0x1134476865e9daf) (w 0x1aac0ae86ce9db3 0x298e07a8a629db7 0x3b76364815d0dd9 0x3b7e24b870913cd)) (q (w 0x11ca770c00306c1 0x66c6594347868e 0x30740cb8c1d0322 0x10ae188842a9dc7) (w 0x165242bcbc910ad 0x27b62e48a0d13da 0x13225e4c52d0715 0x27544684ee582da))) (q (q (w 0x3ba616c8bca9dcf 0x2d82775c32f0851 0x12542644b61880a 0x3bbe18c89769ddb) (w 0xd6a4b8c9710f1d 0x1554425435b86d6 0xa743754ef19abe 0xac01384309de7)) (q (w 0x1aae0ab86aa9deb 0x1cb640b81310e59 0x37e43728cfb0e51 0x2b2e56587f099f7) (w 0x37e6414815b0fa5 0x1aea77bc15b0f91 0x3be63f887c502c6 0x3bee35f81630f91)))) (q (q (q (w 0x1c9a77ec1630d8d 0x37e43984ef79dee 0x3bfe0a986ce9bf3 0x3c063e981610dd5) (w 0x3c0e52381690d09 0x20a2656c4e31959 0x5743604efd9dfa 0x1f4a360cea90dca)) (q (w 0x1fba754c7c50ab6 0x204a782c81b0ab6 0xdbc3a54f079dee 0x1fbc2af88188e97) (w 0x3c2e165801a9e13 0x1d2a566c36f1599 0x1fe23a5c36b1aa6 0x357e6af87f99de2))) (q (q (w 0x27ba778c3c30999 0x13cc2c949ef9a3a 0x2162786c4290b8a 0x26c47854f0f93a2) (w 0x1c042ad870c9e23 0x3c5616c801a9e27 0x3c5e460832f09b5 0x133278cc4ab1bb9)) (q (w 0x227278dc3c30302 0x3c0441443118622 0x3c764d8801a9e03 0x21d43834f1f85b2) (w 0x3c8e1b785749e43 0x10b45be80af0b31 0x3c7c09882529e4b 0x3ca612a8a129e4f))))))) (q (q (q (q (q (q (w 0x20a2793cf271e09 0x48a795c7f10ab6 0x2e8a796c0b901ce 0x2d2416c830105ae) (w 0x13545c384e706e6 0x358400d4ba396de 0x2e8c798c2d91e5f 0x4c40f34f339e4e)) (q (w 0x3cd629f866e83cf 0x390a79bcf3319e5 0x184c2558f271746 0x12c279bcf370956) (w 0x2dbc26a83731692 0x308e61188129e73 0xdcc7874f379e6e 0x100c25882fd06de))) (q (q (w 0x50a787c4b314ba 0x3ce4787814385ea 0x3c3e79b84b31e4e 0x138c27482610b29) (w 0x3cee16b8b230356 0x19dc0658a5b0f2d 0x93421881af04aa 0x16541878b6d18be)) (q (w 0x173c3f78b23103a 0x13540f384e70a7e 0x21620f3c48916de 0x12bc3968b231e6a) (w 0x3cdc7878f3303ce 0x1dec66241e79e4e 0xce4197887a8ef7 0x3ce427384cd11b2)))) (q (q (q (w 0x33e43834a5b96de 0x3c3e76d86fc98bf 0xbdc62c82f51e2e 0x33cc0a784cd05f2) (w 0x317e0f38c5f0286 0x12ac7218ba30c25 0x308e6118f2718be 0x53c43a8a5b1e61)) (q (w 0x296e6118f2703ce 0x14fc656866f0601 0x317e25684af0cdf 0x2c8c75b8a631e75) (w 0x1a8c01e8c9694c7 0x398443d81d30506 0x151c2e785951142 0x13545d1830f0a0a))) (q (q (w 0xbe4259814f16de 0x317c15d8a6310b2 0x3c9c0f38c2314b6 0x1860308e7a83cf) (w 0x3b5c2ca828513d9 0xce460084d70dee 0x347430c88d90a2a 0x2f3a141c5a30b8a)) (q (w 0xa0c2d18f0d0806 0x2d245e7428583ce 0xa0c2d1828509ae 0xf9c350428383ce) (w 0x300426b8c770b2a 0xaec1418b230a2a 0x168c2e28d1d0c32 0x168c437428383ce))))) (q (q (q (q (w 0x1bdc0a38ddc850b 0x347446c83391802 0x168c5e785a30b8a 0x39b43e546a18806) (w 0x146442c486f8d82 0xa1463b86a11646 0x171468e86190506 0x37720f3c1e70b46)) (q (w 0x79a141c1e7059a 0xb45d042859e22 0x13541878b6d0862 0x6160c28ef08d43) (w 0x6ac0d284e917a5 0x12b43378d7e93db 0xb2c00d8283095e 0x27420f3c1e7050a))) (q (q (w 0x2362141c53f17be 0xa6c56c428588a6 0x33cc41087c90f2e 0x10d416c82d51e42) (w 0x12c41b988e110b6 0x23841428f1d0812 0x3ce4566466f83ce 0x12c43378a5b8286)) (q (w 0x79c20488e1050a 0x1fd42ad88348cdf 0x140c105801a906b 0x216c72889b10b1a) (w 0x20d4591833d0662 0x2cd241ac66f03ce 0x12bc41a8a63995a 0x389c337c1e70cde)))) (q (q (q (w 0x2b363378d5e906b 0x11dc5d1cb5b10b1 0x1fd42aa883888ef 0x1024566847710fa) (w 0x12bc255866f03ce 0x155440e4477906a 0xb7a41ac7ef0cdf 0x12bc52d48399336)) (q (w 0xb346794a5b966a 0x3c4423b4acd88ee 0x27b45d18b2288ef 0x11dc56684af14c6) (w 0x296c33749ed83ce 0x205c3f7828508ee 0x2f3a23bc1e713da 0x168c0f384550812))) (q (q (w 0x2384591466f88ee 0x11dc22c866f102f 0x3bfc37941e783ce 0x115c26644778dfa) (w 0x6e60dc8d628cdf 0x27b618d81c30a09 0x1b7c0b08b5d1561 0x1fc43e287fb0f26)) (q (w 0x21140d987a294b7 0x79e0f38d8e94c7 0x3c72350cb5b0d41 0x1332558c1e705a2) (w 0x21c2566c3c302de 0xc025aec0550442 0x129c27382d10d42 0x135479c8b6f1692)))))) (q (q (q (q (q (w 0x15543d14ba383ce 0x79c1688f2e979f 0x35825d1cf131746 0x2ac4168801b0d42) (w 0x2e8c0f388e11646 0x1e640ad871a8d43 0xa0e47082829563 0x29f25d1ccc51bf9)) (q (w 0xb3c0f34bd386e6 0x1aac37941e78d42 0x1ffc2ad884e8d43 0x291c6618b388d57) (w 0x13c0d782169847 0xb7c0a2827d0432 0x317e31c85f30c56 0x1c6a527c8ed149d))) (q (q (w 0x3aea4d9ccf71366 0x11541da8bed1d96 0x22b614088ac995b 0x376267bc4e312cd) (w 0x17142e585a703aa 0x2ac614851903f6 0x354c2bc40ab9a3a 0x23c420f4d638a86)) (q (w 0x23644f080aa91e3 0x125438b84e319ee 0x2ae2d184a3094e 0x34742e2851911b1) (w 0x2ae2d180ab08aa 0x1fb43c98c370e45 0x1cbc61b879e8fdb 0x15b454e4cf79012)))) (q (q (q (w 0xd1423d4a9d8776 0x37f602981449a3b 0x2792713c34b11a5 0xeb40318e6d974e) (w 0x2cba75dc9bb11a6 0x3bd44f24b2f804e 0x3bc625087109daf 0x308a77fcb230e21)) (q (w 0x9cc15b4c23892e 0x3c4646684be9e1b 0x1c4278bc3bb1b9d 0x5a43884f2782f6) (w 0x3cce03183909e63 0x252279ac58d0999 0x14645fd494981fa 0x12f25fdc5cb0b92))) (q (q (w 0x148a1cbc397091a 0x24080448d9802 0x29c31e45238006 0x27c31e40a787ea) (w 0xf9451843fd87fa 0x3cde28c857a8c7b 0x287a79cc5ad14f1 0x255279dcaab03f6)) (q (w 0x27c0854f119e22 0x158c3fe409f819a 0xb643c4814d00da 0x1cd40a781630d96) (w 0x17c32440cd82b6 0xddc04a4f3d80ca 0x3d062ab88509e7f 0x31479f4f438f12))))) (q (q (q (q (w 0xddc6e24f3f821e 0x4d27a2c4ad1646 0x3cf416c8f431e7e 0x1c4436580cd01c6) (w 0x5840b187350dde 0x3360a7883d02b6 0x30e279ec5570f11 0x4aa7a3c2af0552)) (q (w 0x1ff27a4c13710b6 0x21441d98f4b8aaa 0x26c1b783770602 0x4ec09a84110236) (w 0x3d3641e823502f2 0x3d1c0618e1d1871 0x1b2c38881351e9a 0x53c166873502b2))) (q (q (w 0x26a70ec0cd0fae 0x1cd27a3c12310b6 0x38743778155059a 0x132a066c0cd0fae) (w 0x53c066882d0956 0x387442d8b8e9c3b 0x12ac2644e1d907a 0x20b40a78e1d1e9b)) (q (w 0x356a066c711019a 0x18c04a4d5b8956 0x3d3e5728c2c9c3b 0x4ea7a8c5f30289) (w 0x1b40a64f5382ce 0x3d5e767880e9eab 0x3bfa542c83d1509 0xe2a77fc2f5107a)))) (q (q (q (w 0x2a1419b8f598662 0x3bfc7ac8a849eb7 0x2a1641e85d710b6 0x3d6630385ef1a19) (w 0x2a1654285451eb5 0x28d629f8a351555 0x3d6e19b83311411 0x307c1c882151e79)) (q (w 0x28d442883370662 0x1a6c3c24a35907a 0x1e1641e8a85146a 0x1e142a28eff0bad) (w 0x28d612887c88f0b 0x1b6a542c6a70b11 0x23cc1c94eff82a2 0x2a16542866c9ebb))) (q (q (w 0x1d1a7afc1c10a09 0x2a3a7b0c0f901ea 0x272a547c53f0896 0xbec1dd8baf0a26) (w 0x2aec5cd4baf85ea 0x3d8e32d850a9577 0x1cda179c2f3083d 0xdac1ae4f658292)) (q (w 0x30866108ac89ecf 0x25d41808aab1511 0x93c3de4a89994e 0x16b424c85d49ed3) (w 0x128460a84829ed7 0x13ec56f84d2982b 0x1a6c5564f6d8a1e 0x2c6404683909edf))))))))) (q (q (q (q (q (q (q (q (w 0x3b845f64f718af2 0x2fb65648ba7184e 0x3b8636d80d30f1d 0x11ea4b8c99b12e1) (w 0x336c32b499b8912 0x2ae61278ab88caf 0x349266dc24f04fd 0x26ba566c16f159a)) (q (w 0x1fa7b9c2f705f6 0x132203fc14d05b2 0x17127bac4ab02d2 0x3dde53c8c7798ee) (w 0x259a342c6851a49 0x2362692caab09d2 0x3de626385cf1346 0x125446c84c31481))) (q (q (w 0x3dee2a58c289483 0x134a6acc53f1ab1 0x146c48e8a6f1662 0x29e479c8d249663) (w 0x19cc58684bc9a4b 0x89c3bb89550c6e 0xe5435d87f11df2 0x3cec2a68d2518e2)) (q (w 0x3ce43e28ce90a96 0xa5c53c85af1662 0x193c3ae4d259b26 0x3400580070a92) (w 0x25d479d8aab198a 0x2cc427485af1a4a 0x3a0a692ca791e72 0x3df6006800b000e)))) (q (q (q (w 0x17142a58b630b5e 0x3b2c45985750b96 0x152c29f8f7c96c7 0x3df65b1851b1d96) (w 0x1c673897d1d05 0x3b2c662800d0016 0x3a127bfcb630a36 0x29f426c897d044e)) (q (w 0x3df47bf857903ee 0x3dfe1b58a549efb 0x39227c0c2d91d09 0x14642d785d51646) (w 0x2d8c7be853f1d96 0x3df42d785c90f16 0x152c5ef4b639a4a 0x3df656d83b10352))) (q (q (w 0xec44ba8b230ee1 0x1dc65b18f7d11c2 0x1dc40d28c8112e9 0x29341a4477196c6) (w 0xd265b187710b5e 0x17323b8c4e9160d 0x20a2526c51b18ba 0x14fc5ef4b078ab2)) (q (w 0x3584619877696c7 0x37347284c5d9ca2 0x17326e6c3491a4a 0x33a46ac878b0a32) (w 0x1fd44c38a4d1ece 0x314a2e6c53f0a6a 0x16bc674851b045a 0x31744be81ed0b9a))))) (q (q (q (q (w 0x39446b087771b9a 0x2cb22e6cd250692 0x13ea3bbc0cf02a6 0x1f123faca75065e) (w 0x5dc09f4a4d9b72 0x2cb6168801a94eb 0x1c9262ec3b90af1 0xb746a1829305a6)) (q (w 0x350e16480189a4b 0x38e2162cd250589 0xa4a692cc7f148e 0xaec3a842939a86) (w 0x104406440198032 0x350e27985c48ea3 0x9160d181a70489 0x35662e28f0d0b95))) (q (q (w 0x23526dccbad0c31 0xd2c5694dcd82da 0x2b4e44c838f0722 0x12f2786c4991ee5) (w 0x119c78d43a7874e 0x3dce13488d91e37 0x25f27bec39b097d 0x5dc69241eb83d6)) (q (w 0x86428388769a4b 0x2cc243bc5790aea 0x14fc2eb8ccd10b6 0x136428988b30346) (w 0x25cc1c84f8389a6 0xe427c2c4ff12e7 0x250c5a14f8780da 0x165c0ea84010aee)))) (q (q (q (w 0x168c28d8ced123a 0x3e2658c88d89687 0xe2a7c5c4ab0df1 0x155c3d14f8d86d6) (w 0x18cc34c8a289f1f 0x3e4e4ea89a89f23 0x10f425f890104a1 0x3e562c684ca9203)) (q (w 0x43404f801312d1 0xcc434d4013828a 0x25a61c78391013f 0x10276cc4531db1) (w 0x73c045801f023e 0x172c1a185030722 0x119428a830b099a 0x10744008726803f))) (q (q (w 0xa6c3d440418a16 0x1544386408b8f82 0x119c65a411f8e1e 0x6a285cd3d076e) (w 0x37943e54cb59af6 0x10744758ce29a7b 0x11046f2c0d31af7 0x3e6659a85cc9f2f)) (q (w 0x7ca556c36b1559 0x85c5c181f90a62 0x3e6e1bf841c83f3 0x2132544c5411511) (w 0xb647a14f9d8aba 0x1c427d0cb1d1f3f 0x3c8c1804fa3895a 0x2cda791cb1909e6)))))) (q (q (q (q (q (w 0x13647d18f231de2 0x16d416c8e8d1f42 0x20f47cf853f05a6 0x18e44aa86ca9de3) (w 0x12ec56c867706ee 0x3e8c778880f0876 0x20f429f8fa10912 0xa6c16c801b019a)) (q (w 0xb343eb82d70f4a 0xb6400d8f9d1f3e 0x3c8e79884c89de3 0x20f47918f030e21) (w 0x3bc6778882d1f3e 0xb64781cf9d0035 0x220c2cd89869e47 0x10d441e839510b6))) (q (q (w 0x1e9414d80cd15e6 0x3e7c16687d705ae 0x3cc67918ef1086a 0x1e9414d80cd15e5) (w 0x3e7c16687d705ae 0x1df47918ef1086a 0x3e7c7788f31105a 0x1e14426477d907a)) (q (w 0x15743fe85cd108e 0xb6400d85630ac2 0x3d043be8855059a 0x340c3bec2d90036) (w 0x1c44250881f0f0b 0x22dc4074d038f7e 0xd4c2a8884c9de3 0x170c7a58d03090a)))) (q (q (q (w 0x340e3df877d0e6a 0x20f40988b05103d 0x7e2791c77d0e6a 0x31741c783910396) (w 0xb54119806f1a0a 0x1e143df41cb8772 0x136427988b283f3 0x72c1dc8dfb1412)) (q (w 0x7e440f8f9d1a62 0x340c42881cb0036 0x1e162ae801a83f3 0x1bbc42a8bad1b25) (w 0x20f414b82990536 0x32c06f8ef09a63 0xeac5554ef1907a 0xa6c69888550a92))) (q (q (w 0x3347208ef110e2 0x287a798c77d0e6a 0xa6c69888550756 0x143c2cf88549a63) (w 0x13f4348859f8a0e 0x34c413e81af0332 0x51430388730bde 0x3343b4883b1de2)) (q (w 0x864720877d0e6a 0x3bc626988511e62 0x1fa477880510f29 0x1df439a87691076) (w 0x167e2cf84fc8f2b 0x39022eec0db0bb9 0x20ec0cc86910b3e 0x39022cfc4d30ed2))))) (q (q (q (q (w 0x177462f4d319a62 0x34c42cf869f0bca 0x3343b4883b0fd2 0xb543d2877d0e6a) (w 0x1e541078213042a 0x21343c282d50f4a 0x1b2c68188510f7e 0x7b429e41f983f2)) (q (w 0x3c8c0fc459f86ae 0x268c74745dd8f7e 0x175c59183b1194e 0x1da641e87110a7e) (w 0x14fc31783850a75 0x17743b4820f0426 0x7e6681885103f2 0x20f447e8b61130d))) (q (q (w 0x84e3be87350b86 0x20f41098b170601 0x2a32109c53f0a76 0x14fc58c844b0a22) (w 0x84e4be84d90426 0x20f410982071b6d 0x158c00d421390a2 0x227c3fe82130b87)) (q (w 0x7e63df81f91a06 0x170a109c17d1ab5 0xb2c7a145dd8596 0x2c223b4c1f90fae) (w 0xd4c33d87958616 0x15742b0884d108e 0x4c440f8711107a 0x1ff43b4877d0e6a)))) (q (q (q (w 0x1f5c165801b0bba 0x261a0fcc7bf03f2 0xec44ba88fd086e 0x15a61a985688ed3) (w 0x31a23dfc039024d 0x285c1e4481f82e6 0x18bc0ec88b2913f 0x2c5e0ba8138951b)) (q (w 0x30c25b0c35310bd 0x5dc2654c318532 0x54c3af4c698956 0xcfc4e0475f8532) (w 0x2024e0c121024a 0x197a040c37712ea 0x2eca230c46108ce 0xe6c4404d0386d6))) (q (q (w 0x246048813e9103 0x171c2d689e30b95 0x26d644c89b493c7 0x26a698c1571bf9) (w 0x23c421c4e4182fe 0x216c2c64e8f81be 0x115469b81008b1b 0x7ec61482489de3)) (q (w 0x9260a98d3c83f7 0x30a673086e50e52 0x291c56b817b0ef1 0x238c3c184dc8ef3) (w 0x1f1e51a87c68f07 0x251251ac3691921 0x20aa262c391098a 0x10141f74c919c46))))))) (q (q (q (q (q (q (w 0x3c8e4a785c91a7b 0x172222fc45f1b49 0x4dc7904da59de2 0x3adc4124ef1829e) (w 0x3cc62ab882a9d6f 0x2f0c4dd835709a5 0x25041538c8a9e87 0x3d460278f509e97)) (q (w 0xa8615085a71a69 0x3e7e15384690b95 0x102c4a1896708dd 0x32c469a8d93143e) (w 0x3e8e069841c9f43 0x27842e54fa5887a 0xe4c1b483909f4f 0x7247108a7a86d3))) (q (q (w 0x132c37a88d88393 0xed476588d11c7a 0x38861e8841894f7 0x31ea761cec30e45) (w 0x179a7d4c3011286 0x29413f4c039806 0x3eae21d84ba814b 0x2aca7d6c43b097d)) (q (w 0x146c2bd4ab385ee 0x3ebe250870c8a37 0x38c27d8c0691341 0xf8c08044e789ce) (w 0x3ccc4934e3187d2 0x3ed62508f209f67 0xb9256ac3d115a9 0x2e3a11dc23b055e)))) (q (q (q (w 0x1a8437e4fb78942 0x3ee616381f88d43 0x164a6d8c0ef1b61 0xaac2e64fbb8b46) (w 0x7e1d7801e8b9b 0x8ea124c1070491 0x12ac4ec417f82fe 0x27660b381368477)) (q (w 0x2a9a62ac17b18a9 0xbd41884aa785fa 0x3ef60c088d48623 0x1632618c1531861) (w 0xbfc559458d9962 0x274676589d085ff 0x2aea559c8e117bd 0xbf45d74abb834a))) (q (q (w 0x137e26f860e85fb 0x3e62307c29d1f2d 0xbdc4da4baf8556 0x2f7e0018fb2936b) (w 0x29a7b8c3b91ee1 0x105c02040a785d6 0x227e17b889e8083 0x3cfa271c4e31f05)) (q (w 0x5cc7a24f3f82e6 0x13a62748f789e8b 0x3de61db806d071d 0xc42316c5b50c59) (w 0x55c5ae431185f2 0x26d617c89b496bb 0x227a54ec3b51539 0x130472e489f85f6))))) (q (q (q (q (w 0x2d0e0d28b429cbb 0x1a7b6c9871ed9 0x106a7c1c2af0552 0x106a572cafd15ca) (w 0x10ec05e4f9795fa 0x2f4e5e985d4817b 0x220a4c4c9890e35 0x3b042634883930a)) (q (w 0x3e6644c8b00930b 0x217e42f81d1071d 0x2dfa7d9c17d0991 0x30f2557c8ed155e) (w 0x1245a54b7f9be6 0x398e73187b29f7f 0x1a8a6f6cded0e0d 0x97c2cc4fc1932e))) (q (q (w 0x4ec7904fc387ce 0x262439b4fc5829e 0x22e045878c9f8f 0x1e8c3ea829b10a5) (w 0x1b6c44087d49f93 0x1f2c3e287d10fb2 0x39be0738e6e9103 0x297a796c87d1e59)) (q (w 0x1fec36f87ff1bde 0x16c3fd47f78fee 0x39c05a4a5f8e66 0x1ffc2af88489bdf) (w 0xcbc71683009f97 0x15ea7e6c4c70852 0x14f2106c20d09ea 0x19ea273c53509ce)))) (q (q (q (w 0x23ac20f44f586aa 0xb5c4504fcf84fe 0x1f542a987d09fa3 0x1e7c06f872e9fa7) (w 0xfe01f80a89fab 0x1dfe204885b0efd 0x106a7ebc8e111f9 0x36bc3834fd987a2)) (q (w 0x1f541cd87c49b5f 0x146e116851a8737 0x165a6ffc1551bfd 0x3ad62d589971d6a) (w 0x33140068ac50eb9 0x3ad400586a3000e 0x1b4414f87368ebb 0x3ee07d8cd89d6b))) (q (q (w 0xc244ba8ec91385 0x8941158c3c99b3 0x3f6e1658c289d93 0xf0e47d83c30ef1) (w 0x227a285c50b04d9 0x32544ea8c59078e 0xedc64a477995ae 0x34da3bcc77915ae)) (q (w 0x12ac72b489f854e 0x34de255870e95af 0xc761ad897f0639 0xccc4bfc8b31c91) (w 0xc741da8ecb11b2 0x1c3c20b84950956 0x22cc35e431d8956 0x3b2c46c83090666)))))) (q (q (q (q (q (w 0x79c26c46bd876a 0x1af41ad893715ee 0x12542538565063a 0xc762558e3f1a6e) (w 0x1af420b8c2512fd 0xc7425583b514b2 0x32bc7c4431d95ae 0x2b5c18e8e510a7e)) (q (w 0x3a643bd431d892a 0x2bdc26c8abb0156 0x3584728801b0a7e 0xd6e24a84a70946) (w 0x1c2c2b0820f0035 0xed456483910c5e 0x125425384ab06b6 0xb9218ecad7063a))) (q (q (w 0xfc46c435b8552 0x68c0d282af144a 0xfe25384a30956 0x1af63de85510f75) (w 0x1f4c3d0897b109d 0x93c3528bda8ef7 0x1bee25586fa8d4b 0x48a49bc29b10ed)) (q (w 0x1ec2138c12904e2 0x268a4bdccef19ea 0x145446c497f8a96 0x2f6e2d18a0c95af) (w 0x369a657c4411f21 0x2a7c55d4cef847a 0xa643e44abb8a7e 0x5dc09d4cf58dc6)))) (q (q (q (w 0x1f240ab86be9a6f 0x395e2ad8ce49c7f 0x353a7c4cbdb1745 0x11043684d4f845a) (w 0x60c63f4fdd8e6e 0x2de2fc80b69fbf 0x234c1c8804913c9 0x3b0c3e245f99126)) (q (w 0x3f8613985d49d87 0x23bc20e83791109 0x2216301866d0c0e 0x3f8e6388371143d) (w 0x3cda544c2fb1511 0x2db279bc30112ea 0x13541878b5b161e 0x3f962568abe961f))) (q (q (w 0x12741b588d303cd 0x79a7f3c5490bae 0x2d7c0e34fe98a72 0x17547f483e3137e) (w 0x24ec1058cc50b56 0x2cf44a1897f0a06 0xc0459a830f0a22 0x26fe47089d31fce)) (q (w 0x1b3c38381610df9 0xe7c7ad830096bf 0x3fa616887a89fcf 0x14ac25f4feb8262) (w 0x14ae25982490892 0x33c3158ce31fd1 0x14ac32a839a9fd3 0x12ec2df84890a0e))))) (q (q (q (q (w 0x3fa433b869f097e 0x1f642248feb0f92 0x12cc12489710f1e 0x159c3ea439b8db6) (w 0x1a7c2df85071166 0xff2295c3950892 0x42c13e8015065a 0x180431588ab021a)) (q (w 0x12ec1b3852b0be6 0x1d143e187cd097e 0x33c25982490892 0x22ac102827c802b) (w 0x5433b85f30c56 0x1b6c067839b0036 0x564b8878f0fb2 0x21f4228834d1d21))) (q (q (w 0x2852124ce0f062a 0x3c43a3439b8756 0x2a3412143fd81ce 0xb64499452b8c5e) (w 0x1f362b087d08acf 0x158475280790035 0xa40158c430fa2 0xfa475987469fd3)) (q (w 0x279a759cfe91326 0x3acc37e4fe99e36 0x14fc5858af69d67 0x31c40e68cf095ef) (w 0x27846b24b0b9832 0x35962d18db90c32 0x1cca021c1df0085 0x3fb63ea86c902ae)))) (q (q (q (w 0x1f3c35b8d251dfd 0x1aa43618d249dff 0x1b0e77f815302ae 0xc5477fc3571501) (w 0x2d6c1804fef93ca 0x2d8c4594ff19542 0x2c9c1b7847e9fe7 0x11fe68583e30796)) (q (w 0x1f4a593c0e90299 0xd4c2dc4ff58aba 0x4c460787c88b73 0x1ea416b82c90e3e) (w 0xc640e2850509aa 0xb3c3a38e9d0fa2 0xb3c3d485b90592 0x3fd416482d70e3e))) (q (q (w 0x16e616482d50036 0x3fde37585590dd1 0x1c9a476c8ed1f81 0x14c3994e3f9c7e) (w 0x5c45d64fc18d92 0x5c66b7826f132e 0x3dfa5e9c5a317a5 0xdb452a4ff990b6)) (q (w 0x168c7fc85d106e2 0x5c41338db90c32 0x3dfa0b8c941000a 0x5c414a426786de) (w 0x5c615380ef059e 0x33542e484130601 0xda47a58bad024e 0xb5415380ef0392)))))))) (q (q (q (q (q (q (q (w 0xc40dd81c50052 0x235a018c1710046 0xb3c6f841718a1e 0xa044ee85c88377) (w 0xc041ee85a50b2e 0x72413388da8393 0x72646b84e50a2a 0xc640e48ebd09a5)) (q (w 0x235c27285150e72 0xb2416b8c288393 0x6c2ab888c84cf 0x72416782d705aa) (w 0x1cb43db417182e2 0x278434d86928393 0x29641da834908ca 0xa060e482c906ea))) (q (q (w 0xa9e2328f6f13c1 0x295415386fb098d 0x7240b882810f06 0x5c473e41c985ae) (w 0xa0465683488503 0xb241ba82cf0392 0x147c5eb41c982e2 0x9c121895f052a)) (q (w 0x26847d881fb1466 0xc0479b830d0a32 0xb3c76582c9000a 0x2af40e4803105aa) (w 0x5c452a835309ae 0x9c4b641fb9ed6 0x7ee16b81fa8503 0x11bc17d8baf17d9)))) (q (q (q (w 0x3b2c1ba83490dea 0x5c4164803103f6 0x29fc4a741fb8392 0x1164051834b06da) (w 0x3f44eb8a55174e 0x1476581fb1292 0x12fc14b857081fb 0x20944a08cb104ce)) (q (w 0x10d45d3845d0f9e 0xe540e482c91292 0x209a0fdc0fd0756 0x2ebc67542958ac2) (w 0xb5400d8c8b0756 0x7240fd803106ea 0x7f2018c0fd02e2 0x39f207ec2df0432))) (q (q (w 0x3f42018c1710062 0x102404841718592 0x25444c80c50246 0xb5c7908eb70126) (w 0x53c0b88069006e 0x3a520b8c0ef0592 0xec45b141c992ea 0x5c60b8826683f7)) (q (w 0x99e1ab8b830a75 0x234c75e83371e51 0x3a42153c353062a 0x10a45fd8405069e) (w 0x3dcc23b43379282 0xdb63508f210e12 0x18c5fa44598592 0xc0c0278e8e88cb))))) (q (q (q (q (w 0x179c4668f7c88df 0x132c6a584c889cb 0x15c61ea8ab88a3f 0x22da2f3c05f0299) (w 0x109c5be469380da 0x8843e946fb9742 0x2e9c48e472d8d8e 0x1e0e2878cb11fc6)) (q (w 0x1ede6638cc51831 0x25ca46dcd2b09f9 0xc545f58bc30ae6 0x18440168a3a9283) (w 0xc024b6cbc31796 0x2d6c34d497386d2 0xc541c585f91daa 0x216c568469b83ce))) (q (q (w 0x1a6e0f3869b12ea 0x358c2bc8e4f03e1 0xeac69d834d0a82 0x27767758a5c93af) (w 0x385a519c1670bcd 0x25ca52acbef00f6 0xf644b9c31517de 0x350c2144a599552)) (q (w 0x29fe332847a94bb 0x1e64372896f105d 0x2ae60bd877892df 0x37ea55ec2d103f1) (w 0x22408645698ad2 0x2b462cd8b588113 0x7e25adc561108d 0x1cd20fcc7a5059e)))) (q (q (q (w 0x2c74426477d8efa 0x155c42884890aba 0x158c3c44b838f12 0x10d463c8f5697af) (w 0x22ac3be4bed8966 0x18e42f982df0406 0x211c5f684bb0cee 0xee42ae8561109a)) (q (w 0x21445c18bd70ffa 0x5843c482990aae 0x2e0e7dc87d70dde 0x7e25f7c2190c5d) (w 0x143c4594b839706 0x1f5c14f885517eb 0x211c2ae884d1f72 0x242a63cc7890ac2))) (q (q (w 0x16f42df83fb0d02 0x19cc25d8bf510aa 0x255431a863710e6 0xe841d28bed18f2) (w 0x58441d87e9072a 0x1b2c7dc87d70dde 0x213479e88511706 0x1e242b088470aba)) (q (w 0xa7c2248f108743 0xeac5d743a582c2 0xe841d2885517ea 0x15742b0884d108e) (w 0x1f5c3778789107a 0x21445c186cb1f72 0xe865eb87fd1e7a 0x1a063c48bf516b5)))))) (q (q (q (q (q (w 0x1fa61a989c313cd 0x203c2b08ecf108d 0x1bbc3c484350882 0x20ee1d0882d076a) (w 0x1bbc0ae83b515e5 0x215441d8fb90fae 0x1b2c34083a1105a 0x1a061d0882d076a)) (q (w 0x1a040fcc29903f1 0x3d047dc87d70dde 0x2f5c3fe46818f12 0x27c46146818d02) (w 0x5bc7bc8f871972 0xb3c6c3409f878e 0x203c55c87e90d97 0x30c443887a501a2))) (q (q (w 0x230c2658969009e 0x1cd43eb80cd078e 0x1ff4793883d013e 0x1a047dc86ef17ae) (w 0x230a04fc3a1105a 0x3cd426547359f2a 0xf1c5f7809e8fd3 0x3d0434083a1105a)) (q (w 0x1f5c37781f90f12 0x27e3c48f9d1f72 0x155c4288d250e21 0x7e641e809f0f12) (w 0x2fba0b9c1731aa9 0x21342b187fd0772 0x3cf442887890aba 0x92607382488743)))) (q (q (q (w 0x143c5d68c831871 0x9246b58a891e76 0x3abc1dc8d270c92 0x158442385630ffa) (w 0x27c3c4855d109a 0x23c0924681907a 0x30e414b80bb024e 0x244429f823915b2)) (q (w 0x1f5c066862f151a 0x20b442a843b1f72 0x349c3248249101e 0x27c0fc8eaf0772) (w 0x814473408f907a 0x1e9414d88710177 0x215404780cb01ca 0x92440783a10d02))) (q (q (w 0x3abc1dc8d270c92 0x158c42688470ffa 0x1e2441e855d0ac2 0x3ee43eb80cd105a) (w 0x3cf4428809f03f2 0x27e492852a811f 0x3c0c2ab885117ea 0x1e240478561108e)) (q (w 0x21443fe81fb1f72 0x20f478185570ac6 0x23e55e877d0f12 0x3e8a066c4490ad5) (w 0x60c28f41f98882 0xc5c03c839283f7 0x734281424986a6 0xea450a41cd83b2))))) (q (q (q (q (w 0xc5e0c18e3683b3 0xe8617a854913a1 0xea616482d50ee5 0xea2295c15115f1) (w 0x155437646498aae 0x1b9c32f46818dbe 0x234a377c44d08a6 0x238c4ea8ff7155a)) (q (w 0x1bbc22686e70dbe 0x1bbe37786eb0ab6 0x131c63d83d913b9 0x336436947119352) (w 0xbdc66c458b8b16 0x103c20185968ee7 0x1e2618a85f88efb 0x125434d47a5876a))) (q (q (w 0xeec1ec8fcc8faf 0xeee3eb84c718f6 0x130c0f388930b15 0x1c4446c84950946) (w 0x1bbc37386850776 0x31ec25586ce8777 0x1ba22c5c6ef0dce 0x128c4d486df0abe)) (q (w 0x1baa2c5c6ef0b16 0x2ce446c855b163a 0x1b7c1dd86e708f2 0xeee377858b0f4a) (w 0x1b9c24a82ff18f5 0xeec371458b8dde 0x2b5c48e43bb8b16 0x342c4f3458b95be)))) (q (q (q (w 0x6c7f786de8d9f 0x155c2aa86eb0dd2 0x1742388c5510aa6 0x234429684c31c1a) (w 0x27b44a989bb0492 0x1ba400d86df1dea 0x155c2aa87110dd6 0x1bbc37385510aa6)) (q (w 0x27b2261c3bb0dda 0x1bac374801b09aa 0x15442a985570e22 0x1bbc1dd86ed0986) (w 0x130e36781e68777 0x14fc5ba89f908e5 0x15d429684fc8ba3 0x13cc2b785368d9f))) (q (q (w 0xb4c04c81f10d9e 0xb5c48f8a1d038e 0x349c036838f1b2e 0x1b3e1dc8f871d5e) (w 0x1bb437486df0dd6 0x155c2b085630aba 0x23a36ac2d90daa 0x3e45b446e79886)) (q (w 0x1c465e9808e8ddf 0x1e961d68a2b06d1 0x226418083091f0d 0x1ff6549808e8faf) (w 0x53c36086d51bd1 0x2e3404746d58dca 0xb345b28dec901f 0x387c0a786d50db6))))))) (q (q (q (q (q (q (w 0x1acc02a8792905b 0x20ac284896e9077 0x14264178c13104e 0x20f637680d30f45) (w 0x23ea423c4951841 0x2e12252c4a512ce 0x15c2142c685050a 0x1254557484d81a6)) (q (w 0xb3439848518d0a 0x23ee40d813110ab 0x2e52485c0cf0775 0xb1c4bd4911894e) (w 0xed439a496f859a 0x25ee06786d88e6b 0x23a2ccc599011d 0xccc0e449c3957e))) (q (q (w 0x15ea292c52505ee 0x2ca455949dd9f0a 0x125c09d49ed8af2 0x287610c8a2693f3) (w 0x32da513cb6f011d 0x60c71c4a93858e 0x22f645e808e955b 0xd2158c90b0561)) (q (w 0x129c423490b974e 0x23d47cd8438908f 0x37c33b866d0be6 0x34c36a8ee0955f) (w 0x2afe36a86da957b 0x2b5e3a38163001d 0x8941158eab1d91 0xcec0108124844b)))) (q (q (q (w 0x860d18c970186 0x8ae35681530d51 0x8ac0ae81570da1 0xdfc1bd8a228457) (w 0x10f41bfc885028a 0x167c2b44af381a2 0x245e48b808e96b7 0x23a1f1c3e3011d)) (q (w 0x169c047425784ae 0x16ae2d5808e8b4f 0x23a2cac595011d 0x165c04745938b26) (w 0x135626a808e8b2f 0x134a451c8a3011d 0x164404744d38afe 0x9962bf82648b23))) (q (q (w 0x23a1f7c57f07dd 0x16a404745a38b46 0xf661ec808e8b53 0x23a1eec3dd011d) (w 0x15fc1f643e187c2 0xfc62bf83f087db 0x23a1f4c3e9011d 0x163c04743e787ce)) (q (w 0x98e2bf82628b1f 0x23a2d2c5a5011d 0x974047425f84be 0x26e64dc808e84bb) (w 0x13624cfc57f133d 0x281c04744d98afe 0x2a7e54f808e940f 0x2cda5b2ce2d011d))))) (q (q (q (q (w 0x2b3c0474b378afe 0x2d265a4808e959f 0x23a43dc87b011d 0x281404740838106) (w 0x2b16562808e940b 0x23a54aca95011d 0x29f40474b45968a 0x2ce62bf8b3894fb)) (q (w 0x23a1afc57f06bd 0x15fc5c44b6997b2 0x1c5e38b808e96df 0x23a5aac57f16a9) (w 0x2a44047488b9116 0x2a6e2bf8a9a9523 0x23a550caa1011d 0x1dac0474b83986a))) (q (q (w 0x2e265cf808e8ed7 0x23a563cac7011d 0x15fc4d3463f8c7e 0x2e36631808e934f) (w 0x249248ac915011d 0x96c04749258afe 0xa3e147808e84b7 0x33325a8cb51011d)) (q (w 0x33b40474b9f8afe 0x2f5e5f2808e97a7 0x23a5becb7d011d 0x33240474bd597aa) (w 0x2f96685808e97b3 0x23a5f6cd07011d 0x34240474b7b96f6 0x2b7e56f808e97df)))) (q (q (q (w 0x23a30cc619011d 0x359c0474bf59aba 0x2d4e5a9808e9843 0x23a61acd45011d) (w 0x286404745ed8bda 0x94e129808e9433 0x23a0c6c18d011d 0x15fc4484c399b36)) (q (w 0x16ce2bf85b29123 0x38aa621c57f1c19 0x24e40474c638afe 0x2c96592808e9273) (w 0x3a3263cce77011d 0x15fc5974c838afe 0x26de4db808e965f 0x3afa190c57f0641))) (q (q (w 0x15fc4c84c8b8afe 0x79e0f3808e9323 0x23a65ccf25011d 0x34b40474ae795ce) (w 0x13b6276808e9993 0x23a42bc857011d 0x37640474ba5974a 0x33567dd808e999b)) (q (w 0x23a48ec91d011d 0x293c04740ab8156 0x29062bf8a40949f 0x23a5a1cb43011d) (w 0x15fc2714c45988a 0xa86150808e89c7 0x3c8a4c2c985011d 0x15fc4a74cd98afe)))))) (q (q (q (q (q (w 0x33b6718808e929f 0x34f2683c57f1e85 0x2ba40474d098afe 0x303e2bf8c0e95d3) (w 0x23a5d1cba3011d 0x92c0474d0b9f12 0x2aee55d808e8497 0x23a3b6c76d011d)) (q (w 0x3f0c0474bdb97b6 0x1d763ae808e9a57 0x23a34dc69b011d 0x3f9404749bf937e) (w 0x2c3e587808e9a5b 0x23a69ecd65011d 0x3acc0474d439fe2 0x27e2bf809e9a8b))) (q (q (w 0x23a37dc6fb011d 0x11fc0474a5994b2 0x1e0e3c1808e88ff 0x23a6a5cec1011d) (w 0x15fc6114d299a52 0x308e6a4808e8aff 0x23a3bec77d011d 0x130c047458b8b16)) (q (w 0x153e2a7808e8987 0x1ada047c447011d 0x3fa413444479b02 0x57e0b0815e84d3) (w 0x352600480051cd9 0x35763d6855b0f75 0x328a6b2c8e519c5 0x10ec4104ca38356)))) (q (q (q (w 0x337440d4d679026 0x1e8a6c0c13119bb 0x1b526cbc7a10aa2 0x15543d646d582c2) (w 0x3b9c50b4d9b8f7a 0x382a142c2fb050a 0x32741724a1785ea 0x36e60b489f8993b)) (q (w 0x79a6eccf8b0f31 0x5845434de9966e 0x2a1e36b8dd902aa 0x1be42558a990f31) (w 0x207c05c873e9533 0x3d147c745e78bce 0x1dbc2f38c2f00be 0x2dac3ce8b2305b2))) (q (q (w 0x154c3cf45e788da 0x20430887a31426 0xaa464780931c82 0x1e3c165817f193a) (w 0x1acc01e85e71562 0x12b459184ab1532 0x53c3ce8a870df2 0x2702040c6f9171e)) (q (w 0x34fa2f3c2fb0822 0x207e3ce846d02f6 0x3e5a543c3531819 0x324c7d94a999366) (w 0xebc64a4ab182fa 0x5f45588a470952 0x32c70789b28953 0xb4458289129563))))) (q (q (q (q (w 0x2ac44388c2f809e 0x8842a9801b0f3e 0x1e8c6cb871b0aae 0x26a43c7897102d2) (w 0x2043ce8fb30992 0x12ac236881f0d66 0x17e41ec88e2991f 0x120438d4c938852)) (q (w 0x1dba240c0190102 0x11b47ba4a6794ce 0x1e7c2a987a2993b 0x12ac4d48a8a9a7f) (w 0x376669f879f08da 0x292c0bb801f191d 0x3764236879d099a 0x20e410c8db69497))) (q (q (w 0x1e3c040879d1e72 0x32c58187969073 0x18cc3018af90262 0x3ecc63d878d1072) (w 0x11b4040857f05a2 0x1dbc2ad87a11bb2 0x1c6c40f86b30ac6 0x15543d18d25193a)) (q (w 0x31ea2bfc79d0f26 0x37642368fb31072 0x1e8c692855b0f42 0x18cc255879d0aaa) (w 0x15fc4d98af90c06 0x1acc040879d1a4a 0x1e4c2aa87a3103e 0x292a2bfcc9d0e36)))) (q (q (q (w 0x512581c57f076a 0x306c0bb8ab1185e 0x327438d80810f3a 0x365c2bf8dd908da) (w 0x2c0c3d185570ede 0xa5c22f476f8c06 0x1e3c647822105be 0x1acc471817d02ee)) (q (w 0x18cc40f8a4b1836 0x15fc58187a30ede 0x117e040879d08da 0x15fe22f84ab15bd) (w 0x323a3b7c49703cd 0x15fc2d0c79d0b42 0x12ac23684c89497 0x31ec41c87a09607))) (q (q (w 0x1e8c3cf86330ab6 0x2be45ae83050c06 0x25c44d984450902 0x2c0c0bb86d708da) (w 0x1acc3c98081082e 0x1c6c525881f1076 0x12ac109878f193a 0x232a182c79d0afe)) (q (w 0x327438d878d0496 0xc1400c845f0956 0x111656e8c68860b 0x29f2182cd950609) (w 0x2f942ba44818a96 0xe74223457f97de 0x10ec05e8935149a 0x1f2c4338876873b)))))))))) (q (q (q (q (q (w 0x3f2c2ba8507073a 0x2c644d184d71412 0x111e2b187fe873b 0x36bc05e829b1265) (w 0xe744ba844717a2 0x174c2cd857f0032 0x8dc1138daf0036 0x2a5413b8b290472)) (q (w 0x125425084890a96 0x1f4a1cec1a911fa 0x253405e829b0f0a 0x25f42e9859b0e26) (w 0x8dc1138dbd1b5e 0x6a40d081a70472 0x125425084890a96 0x152c13b80191652))) (q (q (w 0x15fc1ce81a911fa 0x175c2a581a911fa 0xe762a58a7d0a96 0x1732223c3c50af9) (w 0x89c42d801b0ac6 0x23f428c8b290aea 0x17322bac54b0352 0x39442bb83750b82)) (q (w 0x152c2ba85d68aef 0x170a2bac39d124a 0x268c3e6457d844e 0x16a40b1830112ea) (w 0x268c14a457f8ba6 0x1b122e0c30112ea 0x25d44d1881f8ac2 0x3be42e0857f0602)))) (q (q (q (w 0x174c2d481a90afa 0x89c00d89250a96 0x152c2eb84af046e 0x17062a589ec8aff) (w 0x8dc4f6457f8afe 0x36ba41dc54b1073 0x17022bfc83b0afe 0x33e22bfc57f0472)) (q (w 0x1bd472845c18782 0x133467c8b8b12fe 0x152c2eb857f0b82 0x2aca2bfc14f0aea) (w 0x17c0498097007a 0x1bda433c54b0472 0x17060a7818f0b82 0xb6443382d303e9))) (q (q (w 0x36dc5af8f21029e 0xaac0d48daf0472 0x111a0fac54b0afe 0x2c8c66044478a32) (w 0x111e2a581a9088e 0x1bde6388db70aed 0x14642e685c50afa 0x2e3c2578b23175a)) (q (w 0x6a40b08abf0afb 0x15fc15581f50a96 0x1bdc113893290cf 0x2eb428c8ca70b8a) (w 0x2afc0d484af1646 0x7d4223886702be 0x4ec2bf854b0556 0x1b0237bc14f03ea))))) (q (q (q (q (w 0x111c37b87cb0afa 0x152c15581a903ea 0x6a42bf85c10afe 0x31c41138cf083eb) (w 0x3dec59144478342 0x39422beccc10352 0x152c53e84d915ee 0x30ea2e0c5cd06ea)) (q (w 0x2ed46a981c70006 0x111c591822709a6 0xdd42be85c118e2 0x6a40d082770b9a) (w 0x33042a58a7d0aea 0x2cd46538e508afb 0x15f442d8f3b1646 0x152c0d48cc1095e))) (q (q (w 0x170658c8b3a8afb 0x3a1237bc57d1249 0x26c2433c57d1892 0x6a465c9a312ea) (w 0x35c46a888cb044e 0x1bdc69681a910ce 0x24dc3e848678a96 0x245c6b089750ac2)) (q (w 0x23f62b088489197 0x36f400d89171196 0x69c4338db7044e 0x15f40fa81a90342) (w 0x1bdc2e9859b1a5a 0x15f62a588390a96 0x16fa37bc1311ab9 0x2fc42e648398a0e)))) (q (w 0x2c4c61985770af2 0x157c2b0801b044e 0x15f4385854b0352 0xf040a1457789b2) (w 0x2aac2698ff30bae 0x152c0d484470a1e 0x15d413b8577124a 0x1438afa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193138595101796551330933891078),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,389329552765864932019075665589778470084630),(10,5030619471559233034823523358998559),(12,14362787926),(13,1425454),(15,1121523315909451977),(16,534853270134576201759936684176),(24,136903090692231),(26,136903694680245),(31,8302030234801161896089),(32,846816880043695580120248672326),(33,128102769434758),(43,927828394320977935),(46,837768498281513018),(48,3894655970672827581642032573849633),(63,62265583384411803342684294),(64,12214255649),(65,968391028410359922),(68,5679292590952196048860084468629521),(69,9150449853955188408377),(71,1121515066619011186),(72,8117508742071639507089),(79,614091105937086966688518373491),(81,1026942225236975816),(82,767557281178026244116104527878),(83,30226576958603994689978374),(84,534854176828936409132123234440),(85,1121528813467705458),(89,950361788171845811),(91,219907962871826),(93,1967609152768158539089066319929359),(94,36574286124867380379582496),(99,810735904394248338),(102,36574175444388092634726425),(106,14351864157160289329175),(107,1282437145588709876344517400990511179273355296),(108,3689740664197066539031),(125,968374535332282392),(126,96722773211589323270848544),(140,120956816359457),(143,16108044444),(161,132502761922615),(164,1121528809910419486),(175,864770299802165273),(184,1008920128266493985),(185,86321931640977),(188,869295894763380881),(191,106114214731921),(194,1013428676904624273),(198,131951999467550),(199,9187564041576979857568),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,26911473698),(205,92918531571846),(206,95117554827398),(207,99515601338502),(214,194620672491619),(219,1324114368627269638),(220,1121523314097250473),(221,1080983769618186271),(222,1044962120432017577),(227,819750800968704134),(228,5030634339535196795101708847538374),(229,1085481322133446801),(230,127006882013353),(232,1067478470241165512),(236,1058469621383405766),(243,995415378846400626),(245,1085496717980688559),(248,837765199746654346),(249,1053944578930204810),(250,132502761431073),(252,12618117929805699014681),(253,8412728728487886069913),(262,72846304049974937956704399),(265,125359426642077),(269,702640711069474863),(271,1080969473349263407),(274,475423383278404302773246763041),(277,711652313672458273),(285,123709018071197),(290,1080969475833340078),(292,8670956121173276352647),(293,120960977657970),(296,12618090910408166268950),(297,113260301795358),(298,972895730301067431),(299,102816485367922),(300,1058466322915647630),(301,1099002566443196530),(302,100617327632498),(303,102816350888050),(304,837769598330101906),(305,837769598330101875),(306,819754100241612915),(307,1062978718636040331),(308,1026944424796692625),(310,1013423729169260689),(312,7969808679346279465096),(320,114363102060679),(321,1117025214511497416),(322,68917073725762763563991197),(325,9187577545775973195927),(327,1017931727581429874),(329,14362820694),(330,126458870366255),(336,9187564043223428407410),(337,9150666051479267909830),(338,1121530463137489065),(339,71032915325062643820650679),(341,16712081601),(344,1013393482733314071),(353,6711361570),(354,14362001441),(376,93696068076206599713513494),(377,1670883296013762582),(382,9150670557277851328681),(383,14698602709),(386,123707273224246),(387,12027736546106405347334),(392,118210990121095),(393,9150422813659485626426),(395,8412728721890614976665),(398,15436882141),(399,4464634531228745654297),(400,569518312461471699435135221875),(404,1121523315305160857),(411,5050926654774266365506549070626955),(419,9150575971789333659800),(420,9187564034978701901902),(429,869294245697290393),(431,579422437386274564424498511987),(433,32039522943649618979864582),(434,9187564043226314367183),(436,113813212414094),(438,105563720744993),(443,1085492868750647441),(447,240186967199484584104573526038),(459,12986944727088460570656),(460,12987052816778924777545),(461,1085496716705767622),(462,1085487918330298423),(463,1058466323519676623),(464,1117025214175772877),(465,990909026748571801),(466,36573585072016539659739153),(467,12987016787981905428497),(468,12281446446),(477,123709487775768),(481,9187505493128194007185),(492,118211795902578),(494,120410819158130),(496,117112149532786),(497,120410953375858),(499,118211661160562),(500,120410684416114),(502,963886882650996851),(503,981901281160478835),(504,981902380672106611),(505,136905037152437),(507,916111901088998416896095567906),(510,7932964726946336424000),(533,7969961829224621981831),(535,1121523315976626377),(539,1103511116020621519),(540,10551929453568162258958),(546,1013430876196020377),(549,132506923376816),(556,100615918420001),(559,1013409982253522998),(560,1058471271858905241),(561,616566986015761329823170355353),(562,936862535705043083),(566,14564114486),(567,60149335686491133622616095),(568,1117015867454570648),(570,819754099772031030),(571,864778000343957537),(575,67707926540712351242518642),(576,136905372311666),(581,990907927236944019),(582,8855486620552029077654),(583,30226576990133590396829762),(589,1026942225773822109),(594,75264524628598619060306077),(596,8412728725739107000477),(604,9187505493131415617696),(609,68917073748280761432785010),(610,72543555996159725750321294),(617,15705333875),(618,129208120270962),(619,15705358563),(620,15436898419),(621,8412683683694915084441),(622,1121528264047395029),(623,504460889471647778),(624,206716307021912),(625,132506386243699),(626,279803768576604373966018437152),(627,1058470170803470504),(628,9039990090636570853584),(630,136904969658482),(634,8412701699742826209419),(635,927827294809759825),(636,1044962122311000233),(640,1044962122311188519),(644,5030631862445970836595770831593519),(645,68917073685208373128274065),(646,990909026547212321),(653,1121528812326477993),(655,8412728728487885799577),(656,1117024664621465768),(657,963857191877664907),(658,5030634339535307484578848320381096),(659,1117024664621220008),(661,10551893411576533925905),(668,70730683825120790760251596),(678,1121528812594897041),(679,131957100290162),(691,113262583865408),(692,71032804635591001771557038),(693,36574175444400737622622240),(696,284753715345052498620337020950),(698,132505849405495),(702,132502762266679),(703,1117025210349314081),(704,9187564043225576104141),(709,9187519005580706119794),(710,132505983983792),(711,134704335839346),(712,124808731189362),(713,134155586912370),(714,134155586650226),(715,134154512908402),(716,124258908258418),(718,1058460275534192779),(719,1058470171138973835),(720,9150598484287764537398),(721,16712114290),(722,136905641074802),(723,136905640812658),(724,16443416690),(725,16443154546),(729,9150688560678224183411),(732,7896138809285666750528),(733,1085494517279621265),(736,1085497268072366281),(737,1425487),(742,136905372663886),(744,9150670557277314531480),(748,1099007516930179275),(750,1581135),(751,8671005660219421343883),(752,1769950939722170374),(753,13872496542762679066649),(754,26039058466),(755,68916926138282329018409110),(756,1823994135250616326),(757,15089733922307694649350),(758,1121525515335155826),(759,3449143),(760,3514655),(761,3547423),(762,13651694059682269716535),(763,118211594018951),(764,8523368657784785199302),(766,3449113),(767,3514649),(768,3547417),(769,3383583),(773,1121530462063755417),(774,114363101405199),(775,36574249186331140179812377),(776,819750800968704143),(777,1008893184392781883),(778,3187043),(779,27112800290),(780,136903694680178),(781,3186983),(782,1765467132109578246),(784,5030617005654120920731282910216344),(785,2892087),(787,10588683330128273858582),(789,3547447),(790,15436537977),(791,132506923434160),(792,80273610948675),(796,3547457),(797,27808651550416138681237526),(798,8523382168583599734931),(799,1026941125255561330),(800,972895731106570441),(801,711649014735487006),(802,1035908187906162790),(803,15052993570294320398402),(804,12281847872),(807,1121523315976560841),(808,129207314800733),(809,3481935),(810,129207382008015),(811,1544798451580813362),(812,284755528881373903497283764246),(813,3514711),(815,1058471271858864328),(816,3416411),(818,3514715),(820,16175161437),(821,1080944184179867760),(823,1013428127618302105),(825,3514721),(826,85771705991302),(828,1116972981198831736),(829,1026941125121343645),(831,1085496717980950733),(832,131955221004312),(833,1053922586415644778),(834,1085492869623120032),(835,455612715245090992391564951686),(836,3416435),(837,3449203),(841,69823878766430176404488337),(842,129207717552335),(843,990878239953158289),(845,72846304054485687295729778),(846,9187577556774378307793),(848,864778000343892001),(849,1026919683100868776),(850,287236849089221411387440816150),(851,3383667),(853,136355147006072),(855,114362699595855),(856,1099010815867715793),(862,131957100331066),(864,1008889889078911009),(865,72846082531392026856136735),(869,119859049627679),(871,4888642616121620519406147506208913),(873,684627416971264024),(874,1008889885924794401),(880,1085495067438227601),(883,1058472919313989746),(887,968361891486376071),(890,1085487371528036553),(891,1053955574985351199),(893,38386042735230309766337391595998986354),(897,8892393620048958431377),(904,16711786610),(907,9003029041347177382002),(908,1117024664621293736),(918,8633940996796946661425),(922,1085491219147391136),(924,1040455772629557383),(925,12618009843415447429145),(927,819735405792378934),(929,837749804301860922),(931,864771402066083904),(933,1085496717645291693),(935,927821796849270862),(936,995394484165582994),(937,74961665921321318558793817),(939,981864992377716826),(941,1008886590141939808),(942,564567156841017982235245346930),(943,2398324455051618361358),(945,134155117158603),(947,16175038669),(948,8892389114799460065487),(949,120960977100914),(950,14765432946),(951,8302030246898272804978),(952,1121531013564604623),(953,8892357582454437519499),(955,2398324453952576544793),(956,8412728725735952588945),(957,792356587177400500631468638240),(958,121510330515570),(959,8892375604000712237256),(960,936862535235526815),(961,9187564043225575850098),(962,1425515),(963,1085491219953025231),(964,1040450275608494287),(965,15839207605),(970,1085494517682487497),(978,7637875372410497278094),(983,9150593984536695742522),(987,75264524642111064458494120),(991,65289410679054060817121415),(995,846816881224440323224990384150),(998,126456722620463),(1003,68916704772862492212977809),(1012,1085491219214500000),(1014,4340945741489597362302450498011150),(1018,8560329705974331482318),(1019,41210936217151951820151936521968410656),(1020,131957100494954),(1022,1121525514999611506),(1024,8043744286519219970071),(1025,1013430326641533073),(1026,1058459723295211659),(1027,16108044518),(1031,1017933926738837618),(1032,75264044999739703767072925),(1035,14832697501),(1039,126453501255696),(1046,8264825924603047305240),(1050,131956026753114),(1052,1693481561116835896),(1053,16174817453),(1054,8855256894083166822423),(1056,1116991675178483832),(1059,70730683870162285464518863),(1062,284753715345052498620337020953),(1064,1085492869623144608),(1066,128655813328926),(1067,571997215002210520882378014834),(1068,16108011726),(1069,125359158403281),(1070,113813010628689),(1071,8744783628215493673102),(1072,16108011694),(1073,1035947773545725983),(1074,9150621011629736509529),(1076,1116994970223075359),(1077,6420237140058287759494),(1078,1058459725644046478),(1079,1008911879848984609),(1080,19647110820264355939139598),(1081,3449209),(1082,864778000343506977),(1083,596758433233301089616807788576),(1084,1040450275608436886),(1085,1058473471284658290),(1086,1026940026482163865),(1087,1544752266454679566),(1088,41210936217157393979016444960349552672),(1089,66495384627767990056058912),(1090,710606902247952746125117874198),(1091,537320986753730234229943689230),(1092,3088695),(1093,614090803705735665615608791154),(1094,1080983769819889776),(1095,981904030141407378),(1096,74962256293718162583183475),(1097,972895730972352647),(1098,119861331779735),(1099,8412692695292820635790),(1100,1026937277300465809),(1101,8412670174545636294795),(1102,8412683683694915035271),(1103,1121530462734835865),(1104,1008911880251637793),(1105,842271545871089778),(1106,1013423728900579470),(1107,11437526296992653131814),(1108,118211527385238),(1109,10551974489564368805902),(1110,102266997989522),(1111,16375980203),(1112,995401077208334400),(1113,132506923630800),(1114,1085496716772876464),(1115,8523422700980246069390),(1116,1026944424797020317),(1117,1121523864993988761),(1118,136903291977842),(1119,132506923581642),(1120,1013424278857834649),(1121,1085491219751624864),(1122,1121530463808848073),(1123,12952387614),(1124,963850593868234838),(1126,2892097),(1127,112443752355270242096283730),(1128,1026944424595808416),(1129,1040449725382910154),(1130,1026944423991443609),(1131,1044962121035997319),(1132,125359426871496),(1133,8560329705972183736494),(1134,14698537165),(1135,8302016705859263610958),(1136,229),(1137,1026944424327389391),(1138,3383607),(1139,240186664156269352916145717279),(1140,1445686270402805782),(1141,2810167),(1142,120958292951208),(1143,3449175),(1144,1292580927314640918),(1145,70730204160228680669446282),(1146,3383639),(1147,3088727),(1148,16926990841650492131688462),(1149,1053962172525002811),(1150,136354877866031),(1151,9150593984536427307062),(1152,284755528844462396549617623062),(1153,15101288608),(1154,14315123807345938333762),(1155,113260301787166),(1156,131955221053470),(1157,9187505487633588879541),(1158,113262583488576),(1159,7084265876919165763648),(1160,134156593668301),(1161,981886985562406943),(1162,136904365719666),(1163,1062978720179241074),(1164,15101288658),(1165,116009685147786),(1166,136904768684146),(1167,1085494517682217105),(1168,132504909906065),(1169,1085494517078286505),(1170,136355616497779),(1171,62871780463815627174445190),(1172,995408229000396939),(1173,131957100101662),(1174,126457662914590),(1175,128656686170142),(1176,113262583087151),(1177,113262583988288),(1180,120410952876146),(1181,132505111175335),(1182,9150670557827942449320),(1183,16108044391),(1184,72846304045475188767637681),(1185,132505715417264),(1186,72543814295617704243101838),(1187,16108044462),(1188,972895730905047175),(1189,128657893621807),(1190,128657894260832),(1191,981904029939548275),(1192,128656686366774),(1193,1040445877024571527),(1194,11806208971939372072977),(1195,14698496083),(1196,6494024117452704669832),(1197,1445719259778662450),(1198,1116998273120780461),(1199,7084382987553988771984),(1200,5050894460773731803735194545209366),(1201,968387732895285383),(1202,86321931649169),(1203,1085492869623087313),(1204,8412710712440176369806),(1205,9150639008432972570679),(1206,571997215260460429914624344232),(1207,119859720716319),(1208,1116998272919207993),(1209,69823399137573463825432678),(1210,1085492868750647503),(1211,1058466322848465038),(1212,129207784038539),(1213,6862873374452841963543),(1214,132506923581610),(1216,1666466560019808306),(1217,1013428126947156118),(1218,8412728728488490164338),(1219,134156593750236),(1220,7084369466306188484638),(1221,13651108582383788974135),(1222,1026941125658230984),(1223,8412728729038447386839),(1224,9150598490887183245427),(1225,14698561693),(1226,68916704763853643288092819),(1227,14765433011),(1228,958557),(1229,1558366973212639306),(1230,14765695187),(1231,1103499570611110003),(1232,1085481323139809415),(1233,1085497268072218825),(1234,132506722107441),(1235,1117027413601452147),(1236,1085491220020134095),(1237,74960116147105199498666038),(1238,129207314825423),(1239,1121521666306441416),(1240,15705161775),(1241,963870386419859479),(1242,1040445326866129038),(1243,68917073721255864999002226),(1244,120410953302130),(1245,1040449725315760270),(1246,1013430876330262673),(1247,8892371094353368219762),(1248,564567458592767445992035500180),(1249,14765695090),(1250,15101288650),(1251,129207717552333),(1252,118211594494102),(1253,74962293182703809685225672),(1254,14698561741),(1255,1049462423001170121),(1256,9150670557827942711496),(1257,15302598865),(1258,1026944424662982860),(1259,8892389103253648261258),(1260,990879339733221521),(1261,564568668109027016408521334934),(1262,596757225156504630926211858614),(1263,1117015863091470423),(1264,1121521666642092236),(1265,9187523509178924064952),(1266,8523368657784717525126),(1267,1026944424931451080),(1268,13872496542762007986201),(1269,1013430876934234263),(1271,9187577558973267247304),(1272,1085491219147604166),(1273,123709555318944),(1274,188030850195478),(1275,123709823721632),(1276,123709756276893),(1277,977398780709625990),(1278,12987016787981636984849),(1279,932333094467453067),(1280,129207382008013),(1281,15772377293),(1282,124259646742642),(1283,124259512524914),(1284,1058466322915647686),(1285,72846267160999738832773327),(1286,136905573990569),(1287,6715263390866586460175),(1288,1013430876196315281),(1289,127007620407462),(1290,1058460275534569670),(1291,1117015867454496920),(1292,1058472919582457970),(1293,1085496718316282025),(1294,132498198241329),(1295,1121528813870252208),(1296,1544788004408262688),(1297,29319698144468883111936022),(1298,1026944424662892697),(1299,71335294367430789385797746),(1300,7626978365443625745080110658355225),(1301,7674741838960152158350),(1302,564565645462391544464620978314),(1303,8597119583838906024081),(1304,1040449725517127830),(1305,716158662482206859),(1306,129206643695786),(1307,8412692694743064821902),(1308,129207784562893),(1309,8412683685340961161351),(1310,1544765462205054998),(1311,64382089016960390979043464),(1312,596758131740184381002966376563),(1313,26599578134303431016497166),(1314,1085494518957400233),(1315,1026944424931295389),(1316,131951998918686),(1318,9150512907648506642489),(1319,9187564037178060767346),(1320,990891434562527379),(1321,118761685926023),(1322,571993890308614609263431770214),(1323,106115086336030),(1324,571993588077137183757495582822),(1325,39881383643388025501506792008601681967),(1326,75264635322574959376261330),(1327,8855364983772758269967),(1328,8486466158589753508040),(1329,8855473083357954695207),(1330,16376488141),(1331,100059182383134),(1332,16376307923),(1333,1745107),(1334,66196141545404274179309590),(1335,1121523315976634537),(1336,1117015867252736089),(1337,1121523315976364201),(1338,1013430872974762132),(1339,1040455772629491847),(1340,1121530463808970968),(1341,132506252337312),(1342,16712040562),(1343,1932094823784398922),(1344,932356186829086859),(1345,12654903332112488210463),(1346,1589833896957722674),(1347,129207314800797),(1348,75264524660125465249964237),(1349,113261912318006),(1350,132506923434153),(1351,1085496718115217584),(1352,124259378307186),(1353,8707921672961107804332),(1354,129757070663794),(1355,11437373169657520209951),(1356,36558110770398300440433799132133081144),(1357,9187460451637516640371),(1358,72846451650959024357851345),(1359,129757473316978),(1360,1058472920589443186),(1361,9187541523578440220872),(1362,74961702814824861019668632),(1363,134156191015117),(1364,1040450275608510671),(1365,1121528814205984976),(1366,8892357587952868008089),(1367,106690950599804599530684447),(1368,69823436008529866393845783),(1370,16175079629),(1371,188022327369750),(1372,1026944424528289937),(1373,8892389113149185663090),(1374,554655172754491303161277718551),(1375,1008911879848075288),(1376,1950089428668399638),(1377,128653061840920),(1378,124259109585010),(1379,1121520564580032626),(1380,8634058125577939419334),(1381,8265069192108837552161),(1382,1026944424595415185),(1383,9187564043225643262066),(1384,16175161461),(1385,69823878784447326914224270),(1386,15237960912789815353375),(1387,58033826439365945212018721),(1388,596758433233301074223644999712),(1389,98967590600860),(1391,16711909490),(1392,15839535309),(1393,846849518089030855946956030024),(1394,66499000297692828654829590),(1395,120960977641586),(1396,1121520566325100658),(1397,8523422703179605336263),(1398,8412701704141678436551),(1399,91819019985034),(1400,1085496717578248403),(1401,29319661214943689786515481),(1402,710650428004830577800832614425),(1403,8892389113700082729166),(1405,1693474414291255352),(1406,1544855626588028984),(1407,1085496717980852429),(1408,968388282986668167),(1410,1058471271456170126),(1411,128657893679200),(1412,1085481323207401670),(1413,75264524664630714949877934),(1414,1933405),(1415,8671010164368401842290),(1416,571996609764109550677930729494),(1418,123160135164000),(1419,990898031430934676),(1420,132506990485703),(1421,127558852821031),(1422,16175161564),(1423,972895731106177177),(1424,87418892345390),(1425,125359158263965),(1426,1017933924591100018),(1427,720663361822507143),(1429,1666456664415027250),(1430,1531950),(1431,981902925864427635),(1432,1121528813870317737),(1433,990909030171148445),(1434,1085496718115152076),(1435,8043753311868605218931),(1436,8523377665534265466995),(1438,1085494518957662409),(1439,1085495067505336465),(1440,67707778714526292569571424),(1441,1121528810313162866),(1442,1062978720179503218),(1443,98416425255046),(1444,124259244089458),(1445,1026941125591122120),(1446,1085473625417711761),(1447,1044962121573015718),(1448,124256962101362),(1449,124257096343666),(1450,8043753311868269699187),(1451,1589806406348177440),(1452,16376537323),(1453,71032804635591001771557003),(1454,34155069282441684479819793),(1455,1008911880117485601),(1456,1058466322848489614),(1457,1085496718115086536),(1458,15101239410),(1459,129207382007947),(1460,9187505489833484804210),(1461,720663361822531719),(1462,127008761258150),(1463,981902930294153331),(1464,1040450275608019079),(1465,1085496717242679497),(1466,132506923507913),(1467,1396214294534086678),(1468,1058472916629209118),(1469,124257364779122),(1470,8338874179505261527154),(1471,8043618184635646017694),(1472,8670996659617572446408),(1473,14698586226),(1474,8892357587952868188320),(1475,1040450275608092807),(1476,68312389450507019835555954),(1478,1017937225139748978),(1479,14765236257),(1480,8560329705972183711912),(1481,1058470171206344843),(1482,134156593627341),(1483,13651581526867331268658),(1484,132506923573467),(1485,8892389116999087431892),(1486,1121523315238314134),(1487,136355281010803),(1488,8523413684433464967302),(1489,9187505468389987778674),(1490,9187537010630480781426),(1491,1121521666105204940),(1492,8670987639222433071242),(1493,8560329705974532849870),(1494,1121521666105114777),(1495,9187564045425471750222),(1496,1040450824424702118),(1497,15772385453),(1498,1085497268072161446),(1499,1026941125993840790),(1500,15772385485),(1501,136904768413877),(1502,129207784661197),(1503,16711909557),(1504,968361341193633816),(1505,1040455773166624934),(1506,7084346957107501006992),(1507,1026941125456904334),(1508,8744815161659289624774),(1509,69823804979453883109982342),(1510,1058470171944542378),(1511,131953609793590),(1512,123159127523375),(1513,136904768422002),(1514,9187541523578440188018),(1515,1121511768487010418),(1516,128107803238514),(1517,136903694557298),(1518,1008905284121591904),(1519,7674777888649368551563),(1520,1121530462130856089),(1521,134155721203912),(1522,986406529921523826),(1523,279794095952418218034696757270),(1524,11437499272096421175334),(1525,1044962122311327951),(1526,1026941125993349234),(1529,8412692696942356586638),(1530,1121521663890137202),(1531,67707520608741791562473503),(1532,1099007517131505838),(1533,75264524628593670587252920),(1534,16711852189),(1535,1044962121573064870),(1536,128107534688406),(1537,279794095989347741577211330592),(1538,16175030477),(1539,932325396946477102),(1540,127008760782983),(1541,581900130410785320858819879050),(1542,14698496157),(1543,986405979695497331),(1544,963870386017198219),(1545,8486511180284925698087),(1546,14698127507),(1547,1794261),(1548,1121528813870399654),(1549,8412728726288862544029),(1550,1040445877024710791),(1551,1040450824827379878),(1552,1058472918307479666),(1553,71032915262005098922950770),(1554,1049465171377447046),(1555,1035947225669755014),(1556,1008911880251703329),(1557,129207784546474),(1558,12617969311018801094687),(1560,2398324453952106733582),(1562,8338910223695174844530),(1563,26296202859679909463449614),(1564,131956630470770),(1566,810742502202261534),(1567,864790096045736000),(1568,8523413693231168536710),(1569,74055229829061571216269427),(1570,1058473471284396146),(1571,995415378779332754),(1572,1117025214175502509),(1573,129207784399021),(1574,129207784300717),(1575,1116978479696191577),(1576,1085491220019675281),(1577,132506923630768),(1578,1013422626637512849),(1579,99516541018265),(1580,1026944424327389329),(1581,8892141388779454971934),(1582,1085497266461343889),(1583,8782716688776668839248514517295126),(1584,1013431425616298014),(1585,132504104575091),(1586,1085494518957547689),(1587,8892141388778314014750),(1589,65289410719586457463455889),(1590,7896134288640320413774),(1591,106114214846624),(1592,1121528814205984944),(1593,1121523315976298665),(1594,1013416029836263454),(1595,75264635318065312367788238),(1596,118211795632242),(1597,8892357587952868196564),(1598,4564077006535383658608659358941318),(1599,1085491218744606873),(1600,136903694917801),(1601,74962293205220706565341299),(1602,113260301246494),(1603,8892199937224012447774),(1604,34760233285634986286137366),(1605,581898014790542441863391010931),(1606,896308694488260742),(1608,8855446079355061403737),(1609,571997215223571449766557040754),(1610,8412728725739174199456),(1611,65288783476248604570755208),(1612,7600878300365559554063),(1613,121510733201462),(1615,990891434562527385),(1616,14765695157),(1617,132505916735669),(1618,1067474071993254069),(1620,1013430876397363345),(1621,1008925627905581208),(1622,75264524637605818181296335),(1623,1020135437826175645975857856537),(1624,16175112368),(1625,9150666051479267508390),(1626,15704899740),(1627,8707921672960638042284),(1628,68312278770055771986509938),(1629,932341339932188702),(1630,846818694760842776950768074774),(1631,596757829619378413292138127536),(1632,16175038637),(1633,8412728729038313152669),(1634,124806650757288),(1635,1026919682631073959),(1636,990912328974811250),(1637,129207314825355),(1638,68916815462319288170643570),(1639,8412710711340798935190),(1640,103367622207080622914215958),(1641,3039519),(1642,136904365981810),(1643,75263934283211826116313222),(1644,9187460449436949430387),(1645,11437499272096353927190),(1646,131957100593242),(1647,71032878391039350506381512),(1648,1040418382992457758),(1649,11437499272096421175318),(1650,1053941280395296874),(1651,1026919682631098536),(1652,927840490828922958),(1653,15705358383),(1654,66196473861552366888730738),(1655,1085494517749522601),(1656,75264524642109965081100456),(1657,86871888322619),(1658,8043645190834743615543),(1659,4665484102188652763256395961466894),(1660,15101305032),(1661,1008893188151312417),(1662,810742502202146832),(1663,1035926881885814886),(1664,9150620988537844391975),(1665,129206375243949),(1666,1085495067438088337),(1667,69823399115032921807872115),(1668,1103501769634365555),(1669,9187505488181733982322),(1670,11437373169657520111647),(1671,968367938397724810),(1672,131956428595296),(1673,131957100642400),(1674,1008926175781453855),(1675,2398328957001978265617),(1676,1058470170803429519),(1677,16376357021),(1678,1558357077675171922),(1679,1026944424796749977),(1680,1085495068646301872),(1681,1324114368627269655),(1682,1085492869622636697),(1683,1040445877024596103),(1684,1121521666642092146),(1685,1017931725836279922),(1686,14295474290),(1687,1058466322915647623),(1688,10551830369978246414353),(1689,8892389113150192607367),(1690,1121530463808970936),(1691,123709823361177),(1692,129206509478058),(1693,1085496716705767594),(1694,75264044981721456765763698),(1695,131956831862838),(1696,1026944420635943057),(1697,8671010171516301705330),(1698,8670956108524597166144),(1699,8486515704233438339277),(1700,75264155693711646371971219),(1701,1026944424126046322),(1702,8412728728488490205391),(1703,1085496718316134569),(1706,87971467567251),(1707,13825703983),(1708,75264192533143952200892568),(1709,125359426371741),(1710,128656686399546),(1711,16108044494),(1712,15436726319),(1713,1085496716772851885),(1714,15237528551280588808214),(1715,9150593986729276547159),(1716,1085497268072161425),(1717,1121528812259319953),(1718,10551893420373096783894),(1719,136903694655641),(1720,1085492868750573725),(1721,14462706763836066160646),(1722,130305013317679),(1723,130302731477022),(1724,12618550336945597931607),(1725,284752808613717738307371589654),(1726,12654858277971051143182),(1727,16107814959),(1728,1080992568059584543),(1729,8043199300386370977864),(1730,1032478264781824162736613244962),(1731,119859250954271),(1732,102265051111455),(1733,708167595791243854139286085654),(1734,711631420401696798),(1735,1523770),(1736,132506923524253),(1737,1121528813870317752),(1739,131957100298294),(1740,1085496716705530001),(1741,131955221282874),(1742,8892262983769363980430),(1743,6862846396840844943391),(1744,8043618165941666365471),(1745,68914675383286714017652873),(1746,616567892340979451651708567686),(1747,1085494517749383337),(1748,12482994207),(1749,1085494515601842257),(1750,1085496715363328145),(1751,1008911880117420065),(1752,824242854582894622),(1753,113643491624268673533354039),(1754,8154420235271450837128),(1755,132506923598000),(1756,123709756268701),(1757,1121530463137374361),(1758,1026919682966642856),(1759,117108727062681),(1760,1080962878159519856),(1761,111829881506892948957519927),(1762,7674750846159474008206),(1763,14942272563558670942214),(1764,9187500967539676381337),(1765,981890284365807647),(1766,1026944423991435417),(1767,1121528813870252237),(1768,1053948423730757738),(1769,981897980947972174),(1770,833253902531109015),(1771,711654512695975969),(1773,1080963428250927248),(1774,119857371906107),(1775,1085497266461581488),(1776,9187577550176100221080),(1777,8855301930079440609313),(1778,284752808613717738307371589657),(1779,837753099681783832),(1780,66801195287020130507800774),(1781,981883686357368922),(1782,1008893188419813409),(1783,7933045805483658739859),(1784,1080983769819512863),(1785,8043618184635646017567),(1786,981897980947316767),(1787,869293696008462448),(1788,8634085138376321482785),(1789,71032730817082911062605962),(1790,10551749296938616537105),(1791,255044967790932804961032200217),(1792,8892389113697733558444),(1793,1053944574500364319),(1794,1053962172055240735),(1795,990911777272397855),(1796,68917073739273562312286415),(1799,1040450275608486038),(1800,1058470170803527819),(1801,1035947767908229151),(1802,74961665925842512922214550),(1803,69823878775441777262977166),(1804,574473094970082798742581854344),(1805,869295894964707481),(1806,7674777867756701311112),(1808,1540347076943732806),(1809,8855401009271242760281),(1810,7896044216647773003834),(1811,8523382168583667310797),(1812,53198934889711963091353734),(1815,5866767257255587995782),(1817,132505849626805),(1818,711654513233231905),(1821,8634040080387332194393),(1822,123709756670112),(1823,8043645194136902647841),(1824,7674714826158548066440),(1825,126458871267424),(1826,1008893188419747873),(1827,128658297012282),(1828,15705358492),(1829,128658297274458),(1830,8633724803119682150415),(1832,15705358542),(1833,131956831895610),(1834,131956832206944),(1835,1053941280395296847),(1836,9150666047630171045977),(1837,981871590654828574),(1838,1026944424662982865),(1839,136355549855864),(1840,864778000075071521),(1841,8265006138415116664865),(1842,1080990364205138054),(1843,120410080804928),(1844,1058460275534078091),(1845,8412634141897440600217),(1847,64986551913254707258335368),(1848,1080952431926517872),(1849,131956093894768),(1850,1080984316958097520),(1852,8486367051903113371681),(1853,58034269170230913495998497),(1855,136354274697336),(1856,128658297061440),(1857,1053968766440915078),(1859,15705358519),(1860,128653061382168),(1861,6862900444434688688219),(1863,26297162157928485549760526),(1864,8892357580805170086086),(1865,1085496712611577990),(1867,1425511),(1868,9150670557278186627245),(1869,1499182),(1870,1499239),(1871,126457663143994),(1872,7416487435122425118868),(1873,15705161831),(1874,126457663193152),(1875,128658296782878),(1876,128656686448704),(1878,10537304097),(1879,1085496716705276043),(1880,986402681496584331),(1882,9150296712868308394014),(1884,1085481322938507406),(1885,616563963442885807079053992070),(1886,8670996655768946147526),(1889,7600923336368410181665),(1890,66498004353695320703664272),(1891,596758434229817130051825942666),(1894,68917073739274662092333259),(1896,72846304000435343800713398),(1897,66801232157986431163744398),(1899,8523368657784717566090),(1900,1058469622255919319),(1901,702645114417717281),(1902,8855121781696299016225),(1903,123709890977992),(1904,7084369463005371957271),(1905,614090803558058118686878875786),(1906,1013430876934234265),(1908,69823804979453883109859462),(1910,123709756735648),(1911,8671010166567827783815),(1912,8265132242503621312545),(1913,8633760840166997958711),(1914,118761685377159),(1915,8043645194133748531233),(1916,8265069192107898028065),(1917,8043645186437167136801),(1918,8634085111984552419361),(1919,1058459725174530187),(1920,8634085138375918829601),(1922,128657491869786),(1923,8265123235304366096417),(1924,126458468614234),(1925,1581102),(1926,136904500273365),(1927,864776900563828769),(1929,15705161884),(1930,1302574),(1931,1121528813870391501),(1932,1013431426824257595),(1933,123708548259985),(1934,15705161902),(1935,15705161887),(1936,1008911880251736097),(1941,128657894522976),(1942,564565645203929936007949082760),(1943,15436726446),(1944,131956428505135),(1945,936862535235281035),(1947,75264524628591471295561904),(1948,1121528813870317781),(1949,1121528813870252205),(1951,596756013500238099275251327118),(1955,4624936612328584705021965742776456),(1956,564563831077330751115804967048),(1958,123709554950301),(1959,103371275130779929384771615),(1960,1950137255880548374),(1961,120956950651025),(1962,932333094467453073),(1964,10588822942266880737311),(1965,1058466323519627465),(1966,8634058125027579117706),(1967,1040455772025577647),(1968,7932964730244871307328),(1969,15827824379233628250182),(1970,1085462078800461854),(1971,995415378242396298),(1972,8855274888140710928435),(1973,16711901397),(1974,9187577559523090202822),(1976,8892393606853006991505),(1977,125359426314385),(1978,123709554942109),(1979,75264635367604908268863694),(1984,15705358495),(1985,8412584594056007590023),(1990,995409880751382726),(1991,131953609588783),(1992,1020135437826175646525613670425),(1993,72846193360509896199102668),(1995,66495384587235043788128278),(1996,8412683688093565460615),(1999,1121523865665069209),(2000,75264524642103368145567896),(2002,12618009843414642122777),(2003,9187523509180333392056),(2004,72846193360509895997751472),(2005,12987052816778924843040),(2006,12987052816778589241376),(2007,128657693302890),(2010,8265136760948937441313),(2011,14698127393),(2014,1026944423991386257),(2015,8412701700842337722507),(2016,8855148803294063091727),(2018,1008927275696242721),(2019,9150449851754554531870),(2020,9150666030035837517881),(2021,136354878570616),(2023,26297162157928486757777430),(2024,1008911881929359393),(2025,131956831944768),(2026,8486322015906839584791),(2027,14832853192),(2028,1540347076943732758),(2029,1008902534402867233),(2030,9150296712869919252510),(2031,1085491218744877209),(2032,14765465781),(2035,8670996655769617293516),(2037,864787341829996575),(2038,8855301933380123099169),(2039,71032915271017248731816070),(2041,1085496718383677640),(2042,128655745876015),(2043,128658296733720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111e31b86730979 0xc722bbc66d0979 0x103c4b388d91346 0x152c0d485d70ba6) (w 0x20ec3c2896a90cf 0xdbc2bc82270e96 0x219c2e9840f0962 0x29f42be85d70aea)) (q (w 0x213a41dc1430a96 0x644a68785017a 0x33ac24482770d36 0x15e4113801b1076) (w 0x219c258874b06de 0x174c53e859b081e 0x7d42be81430bae 0xdbe0d4854b0aea))) (q (q (w 0x103e13d8d2304f1 0x29ec41382d91cf1 0x377a258c2dd029e 0x2f8c40c457d8a92) (w 0x33fa3a5c8311202 0x1d2c1ca851b177e 0xb543cf836f01a6 0x16b4200882719aa)) (q (w 0x3cdc4f086e91012 0x16344a18bad174e 0x12c426b88310afa 0x156c2e68e510f0a) (w 0x12245df451b9086 0xb7c31b86730976 0x12c42ad85cd086a 0x8b467f82191ca2)))) (q (q (q (w 0xaac3e8851b044e 0x1c2a258c8430f0a 0x14642bec5db1646 0xa643cf8bbb0ade) (w 0x8b467f85af1062 0xaac3e8851b044e 0x14664218785100e 0x12c4413891113c1)) (q (w 0x156c2e688310a32 0x89c1168cff0b5e 0x201c15587d10a36 0x15f2258c8430f0a) (w 0x1ba42358bad0a92 0x89c67f85af0962 0x17343e8851b045a 0x156c40388310556))) (q (q (w 0x3552258c8430f0a 0x26a28ccc29029e 0x21404c42398472 0x2cfc28e83410a4a) (w 0x36dc6b883770b76 0x1412082cb1962 0x33ea042c2ab0012 0x128428c80851aaa)) (q (w 0x3902042c14f095a 0x9041bb8301007a 0x146424c896e8a33 0x146e12089208933) (w 0x146c38484991bd9 0x1bcc0428f211c8a 0xabc0054085810a 0x149617284998552))))) (q (q (q (q (w 0x14646da80270125 0x37b42928675006e 0x90428d80810afe 0x391438482c90556) (w 0x1466042814f1e42 0x9041728f831b41 0x1d6c0ac800e8a37 0x1d2e11e82e48afb)) (q (w 0x30c2be8f83000e 0x2140a7851b026a 0x15fc28c82c70942 0x146e16480810556) (w 0x4ac0f38335166d 0x2704082887d0ee6 0xc0411e800b0186 0x146c00184990a4a))) (q (q (w 0x12842568085029e 0xaac2bf8519095e 0x33aa24cc2c90102 0x12bc25683010b76) (w 0x9046db82cb0036 0x126428dc51919f6 0x30a401e8bf68933 0x1bd44d848099142)) (q (w 0x35d43c5483196ea 0x30fc06188310256 0x2024119823f0036 0xf411c84a102b6) (w 0x53c28c88a11852 0x8fc62b8bdc9013 0x30a401e823917ee 0x22841bb8809029e)))) (q (q (q (w 0x146425684af0602 0x8cc3c242398932 0x250c5ba87311142 0x146425684af0602) (w 0x35dc3c544998472 0x8cc633801b192e 0xddc01e84990136 0xc040a788a11852)) (q (w 0x146425684af0472 0x4144938de88933 0x27040108039066a 0x321c06182a9192e) (w 0xb2418082310482 0xb947c186428073 0x1bd449745258a4a 0x15fc292803916ea))) (q (q (w 0xb24155851b0102 0x53c11c83010932 0x12bc25084ad010a 0x71a01cc8e10a32) (w 0x2924463408598de 0x21224cc0390473 0xcc45d840858592 0x12ac2508d148a33)) (q (w 0x5044b784768a37 0x14960a08ded092a 0x30a40aa82c70a35 0x146e0a085250956) (w 0x146c37182c71bcd 0x14942558c290942 0xb3455f451b8282 0xb3401c45258da2)))))) (q (q (q (q (q (w 0xb34399457f8956 0x1e2c2ab88c68f17 0x13f22bfc51b0afe 0x134427887d10a2a) (w 0x6bc3e78c890602 0xa6467a89710212 0x93c13b8ce304fe 0x1f1c0b08cbc8213)) (q (w 0x209c32787f089e3 0x11ec26884ef06fa 0xc041ea8dc3083e 0x10f453888251026) (w 0x196c332868909e2 0x2af408486290c4a 0x202084c2c504ee 0x398c084837d85ae))) (q (q (w 0x12b425084af0a4a 0x15fc61484890a36 0xb4c61441098956 0x42625581090afe) (w 0x254515833f0851 0x57c3eb856689e3 0x30a455f87cf0f96 0x42425784ad0956)) (q (w 0x149616c85c282bf 0x1aba2e1c0f51681 0x1f5c3f882d916de 0x1b040b088250602) (w 0x15fc6148abf02be 0x12b425084af0212 0x57e37e81098956 0x15fe6bf8b9b1361)))) (q (q (q (w 0x15fa035c06b0129 0x1ac00d809500da 0x16d455282f9067a 0x12e4389833f099a) (w 0x2d7c23b814f099a 0x1c2462c87091db6 0x2b344ea8edb16be 0x57c76d870911b2)) (q (w 0x11dc5af84a3094e 0x146c37982cd0212 0xb34722406b8212 0x35fc00d41099b5e) (w 0x234419fc2d902bf 0x12e667c846718fe 0x1ac0a78adb034a 0x235419f41a58212))) (q (q (w 0x69467c8c7f0356 0x6960a7806b0212 0x53c0d281a90971 0x57a0d2c10900d6) (w 0x6a463182cb11aa 0x1a84084806b029e 0xaa45bf41a9834a 0xb941658dda8357)) (q (w 0xcec16381ab0152 0xfc24a84a31fbe 0x694350806b029e 0xc5c08484c10352) (w 0x6943508cf905f2 0xfe0358109094e 0xfc0358f1b19f1 0x4262ab8f0a8153))))) (q (q (q (q (w 0x3c8401c81a58e1e 0x2bc5f641a98152 0x1be2057cb89101e 0x326c12541ab860a) (w 0x2a542e0830085f3 0xc1626a867f0a7e 0x2dd446244a38f3a 0x12e629f8bd50b46)) (q (w 0x1e8c251855f0f3d 0x155463644a38aaa 0x146e06189648983 0x1aaa2bfcc570015) (w 0x1eda357cf2b0876 0x89c6c98a7904e6 0x2cc46ac4227845a 0x8b472b8ce88d83))) (q (q (w 0x154437547099abe 0x115c58f478b8dda 0xa6c21d856a8f3b 0x20261658a928f9f) (w 0x1d6a412c8e11ee5 0x228403188319cf6 0x210e09b86f29077 0x2c465d8e970e5d)) (q (w 0x23162b0872e90cf 0x1e146708c0f07e1 0x9c05886430092 0xa2462185c89197) (w 0xe9439b88e1054e 0x234c1ca86ad01f6 0x6c38f86430092 0x219c01388cb0846)))) (q (q (q (w 0x234616480b11976 0x134a1b2c3651491 0xe9439b836511a2 0x124469839501f6) (w 0x219c01388cb0c86 0x6c35682c90e3e 0x18621b2c0b11976 0xe9439b83650512)) (q (w 0x108c46980fb072a 0xb2438f88671196 0x6c32180490d5a 0xa2605880271976) (w 0x190c6d880311fb9 0x36c42ef8ea686cb 0x28c4c343a590ce 0x3a9c4d083930b36))) (q (q (w 0x154c34c873313d2 0x106c39b8eb511ea 0xd94018802f004e 0xe9429181010da2) (w 0x1c7c05883d10196 0x2384392872f0592 0xb543c28ce0874b 0x177e05883a507e2)) (q (w 0x219e20d88f70b7d 0x235c39b8eb50a0e 0x148c08083650062 0x1c7c05883d10196) (w 0xd961d287250592 0xfb41f884911351 0x1e142ab8ce10e66 0x1cc2465c2d50036))))))) (q (q (q (q (q (q (w 0x1e144478a25138e 0xe9405882d51196 0x288a465c8e106ca 0xe3c21d8303072a) (w 0xa2445087370726 0x1cc43998eaf08c6 0xb2406587850aae 0x6c39483a50e4a)) (q (w 0x232c2ef835505aa 0xd9647083651b62 0x33b438e8f19098d 0x252447180f3059e) (w 0xe9647083650846 0x238c1d28eb1166d 0x108c4a48643084e 0xe9647080b106ca))) (q (q (w 0x1ccc231c5571d35 0x108c1d284031352 0xa2c68343a586ca 0x177e031828b93de) (w 0x33639b8eb50199 0x3342ef82890515 0x1ca407d871f0e66 0x101407982c91852)) (q (w 0x190c1d282f707b2 0xd9421180b11292 0xe940c48842819b 0x100c20380f30592) (w 0xee479940fb86ca 0x2524321842701f6 0x33405883650846 0x1dcc44d8e90819b)))) (q (q (q (w 0xd5c49540fb91c2 0x252432180cd01f6 0xd9421380b10846 0x1ca414483928517) (w 0xd94213828b074a 0x18c44c838c8513 0x3341458289074b 0x108c4a484270c86)) (q (w 0x33647080b106ca 0x2794144c5610c89 0x2c41c98063180e 0x2182145c4231292) (w 0x251a1b2c8e11d22 0x252443583651432 0x3a4414582d50846 0xa9c4a3436591c2))) (q (q (w 0xb541b28b3710c2 0xa9e47084231d22 0xf3c09b89871969 0x214a1b2c2c90312) (w 0x21c414b829f1b4a 0xd941dd89f10faa 0xb2406585570716 0x1014201801b01e6)) (q (w 0xa9c17b82fb080e 0x2c421189490516 0xd9602780cd1502 0xeee0a781370d41) (w 0x62409b821b0df9 0xeec1b2821f13e2 0x3cc1648a810036 0xa9c20184070516))))) (q (q (q (q (w 0x86e16a807c81e7 0xa2c211894901e6 0xd5c32240f38726 0x2962145c56119d6) (w 0x9542758d071426 0x3cc1c8828b13ca 0xa9e05884231292 0x3a6a1b2cb07104d)) (q (w 0x12410d42a7854e 0x3cc2118949054e 0xa9e2668c288437 0x22621ddc5570f79) (w 0x86c031839114d6 0xa2c00d421b91c2 0x86c4f282d5079f 0x2c4211894901e6))) (q (q (w 0x9c4bb8e8681e7 0x86e07980b10202 0x86c0778e9d0c89 0x3b4c26340ef8162) (w 0x6c5fc8cea8437 0xfac2028c4705aa 0x3be07980ef0162 0xb542efc7851c09)) (q (w 0x210e16783f10dce 0x134c50983dd0601 0x14144bb828106d2 0x210c44dc8e1004e) (w 0x2c40778505032e 0x3be48d80f3019a 0x210e47084970a3d 0x1164421883b0725)))) (q (q (q (w 0x53c00182c906aa 0xb2408c836c9087 0x210c62383eb080e 0x311c70380cc8233) (w 0x3cc16783eb080e 0x23841d248438162 0xf747488946874b 0x3bc42183551502)) (q (w 0x10ec52148cb91c2 0x213c4d4804f129a 0x2f843c289470726 0xfb44cf84010806) (w 0x4641e880cb1196 0xd5454080cd0a46 0x3bc42182cf0526 0x30e208cc0f30162))) (q (q (w 0x2d6c7df83b1181e 0x2a0408c89771412 0x3bc4218355059e 0x3be47080b101e6) (w 0x2f1c20f804f10fd 0xa4c1aa830307a2 0x387445040f391c2 0x13d424b832f066a)) (q (w 0xb24079814f08b2 0x3ce1aa848511c2 0x46600d87851c99 0x33406582cf01e5) (w 0x1b2a079c0ef084e 0x60426744598d2e 0x101c22c44cf876e 0x1f5222ccc4707d6)))))) (q (q (q (q (q (w 0x29d46c344f582b6 0xfac2038c47059e 0x6c4788d8a8a47 0xc0c1e882d50526) (w 0x148c16782c91142 0x33406580f308b2 0x109c058802f0202 0x96c6cf40f381de)) (q (w 0xfac1f88757080a 0x3cc2138197019a 0x96e05880ef005e 0x2c1422cc7850d05) (w 0x290c02782d50a47 0x674464819b0ea6 0x16e43ad815b033e 0x3c341f645b991c2))) (q (q (w 0x67c0ce819b1746 0x16e61e885b911c2 0x145420289e71a99 0x335c7cf889f184a) (w 0x404079825b0b72 0x3340778427005e 0x1b2e47080cb0162 0x279c4d481170a3d)) (q (w 0x45e470830b1966 0x1b2c08b8bcd1d05 0x66c0cb825b0b72 0x404079891b0326) (w 0x3340778427005e 0x1b1a066c0b10196 0x201a077c7311bfa 0x25dc14083dd12ea)))) (q (q (q (w 0x2c40828027005e 0xfb2079c8e1019a 0x3ce05880f3182e 0x20a421d8a210835) (w 0x5d409d4101909e 0xb444d80f2822f 0x3340588105005e 0x96e201813681e7)) (q (w 0x2c4623899d07d5 0x2062079c0f30b73 0x1b2e098881d0aa6 0x2a0c20d47539ca6) (w 0x25f45d185209033 0x67c180803d0686 0x64c0cd8197033a 0x1e247998a1501fe))) (q (q (w 0x33405888991f32 0x3cc1ec84270846 0xe1470c434391c2 0x3a4c29e8c2b0a42) (w 0x23840c9819b032e 0x3ec0398c388a43 0xf64290884392f2 0x3fbc26a8ba08a43)) (q (w 0xcec0e8853a90ff 0x1f4493886b06ae 0xb446cf41d191c2 0x2c465d80730eae) (w 0x227c0e88520913f 0x21fc1a183d90162 0x3cc211842701e2 0xce448e41d1819a))))) (q (q (q (q (w 0xd5c29d83710602 0xf6403e892710d6 0x6745d1452191c2 0x74429080730336) (w 0xd0c21384230162 0x74647080f301e2 0x2c40e88843033d 0x3cc21380f107b2)) (q (w 0x4c4160874283a3 0x190c0c98b470eae 0x3c40e8839306ae 0x74607984270162) (w 0x25d401686e710c1 0x3fc44983d9084e 0x108c05880cd03a2 0x6321a1c8e101e6))) (q (q (w 0x25d41a182d10ea6 0x3fc01688930dce 0x33405883d903a2 0x238407984270846) (w 0x7462be8642831b 0x1c7a1a1c5d91785 0x29a459b4015802a 0x6346848423084e)) (q (w 0x1b620c6c0b101e6 0x1b8a290c71d02aa 0x35da2bec72702aa 0x12f433b85f3028a) (w 0x12242508e451e62 0x11c00d84850a76 0x25dc02783531dfe 0x14f22ecca09072a)))) (q (q (q (w 0x22642ec8193032e 0xd4c50480271d22 0x32c0c683d712ee 0x238407984270162) (w 0x246c5e18806831b 0x6341f184d30bb3 0x3cc21383d71d22 0x2a044a3484391c2)) (q (w 0xf5c2138e911086 0x210e470818d01e6 0x176243fc2d10f55 0x634269884306aa) (w 0x3a0a2ecc0f307c6 0x2c42ec89750502 0xd5448d8bc307ae 0xf8c0c684d31086))) (q (q (w 0x3d722ecc8e101e6 0x6347534843804e 0x3b5c50989729127 0x108c2fc84eb1236) (w 0x25d4495489f884e 0x108c2fc818d07b2 0x23840798893084e 0x2d544d788909193)) (q (w 0x1ac447082fb09a6 0x3424269840309f6 0x224c2fc88c9166e 0x3cc21384230162) (w 0x392a2fcc5d9031a 0x224e72386b18262 0x100c0588d090ba9 0x17642118427166e)))))))) (q (q (q (q (q (q (q (w 0xb444a348c981e6 0x23240c683d901f6 0x1af2465c0f3084e 0xf6407d8cdd0262) (w 0x17e40c685d91196 0x17e607984271192 0xe941a78dc50601 0x18e470889900c6)) (q (w 0xe9647089750501 0x109c05888431d05 0x17e444f818d0bb2 0x63607988c907b2) (w 0x2c40138ed71d05 0xe422ecc0f30846 0x109c2ec8f5d1c12 0x1766470818d01e6))) (q (q (w 0x23841eb88e30435 0x1f416887428437 0x1d5c64a81810262 0x3cc2138a09142a) (w 0x9c32180cd01fe 0x2384058818d0bb2 0x6041c2853c8303 0x2c40138193032e)) (q (w 0x279473240278bb2 0xe441da84230162 0x3cc2138027031a 0x13241658ec48303) (w 0x101c1d780a3076e 0xe441c988e111c6 0x14f668b87d4870b 0x3c41c2834310c1)))) (q (q (q (w 0xed405184050302 0xe441c983af11c6 0x108c48d85d9004e 0x23840c680f3084e) (w 0x133420188e2804f 0x606470818303f6 0x155c3648fc90a79 0x6c1db83b51492)) (q (w 0x60421380cb17be 0x334013800301fe 0x3cc211818d0162 0x9c2138bde8303) (w 0x454264434381e6 0xf5c1ec840319b2 0x108c0c0834311c6 0xc07f818d01e6))) (q (q (w 0x238405880cd004e 0x24ac16888928303 0x132408a860b1122 0x28c1ec840509a6) (w 0xe441d788e3076a 0x3bfc0398a810436 0x9c00180ff0302 0x3cc2118427031a)) (q (w 0x9e47080b1019a 0x238c201840113d5 0x2612066c8e1004e 0x279c44740f391c2) (w 0x5b446084cd0996 0x45647080b10206 0x9c21181470999 0xa0408a416d819a))))) (q (q (q (q (w 0xb5c066802702da 0xb5c01340cd804e 0x2840cc80b6822b 0x18ac085827b07fe) (w 0x106c18f865d0c02 0xf4406589df105e 0x1f2c14c88230eb2 0xfc2050c7990dca)) (q (w 0x11f462340b78ec6 0x2b7c4cf80b68217 0x105c05080b10216 0x2e82050c0cd022a) (w 0x134c1b280b785b2 0x154441580fb07b2 0x109c2e183571052 0x9c050801901f2))) (q (q (w 0x3ba2050c115019a 0x5b608a802701f2 0x106c0c0c3951441 0x40c538818d8502) (w 0x2c41e880cb0032 0x313a10dc115019a 0x4f633684bf027a 0x239413d828b1641)) (q (w 0x25d42038403027a 0xf3a09ec8e1072a 0x134c0b6813d0f02 0x109c07c80b10196) (w 0x3a0a09ec0270436 0xf644ba80fb0f12 0x3e42118427027a 0x238401380b10436)))) (q (q (q (w 0xdd421185cc827b 0x3e020b6c0a1027a 0xe94200840514f2 0x2c409e816d0206) (w 0x4f60508115004e 0x19cc25f85cd1355 0x18dc4aa8f1482db 0xe541dc86b302da)) (q (w 0x109c39f80710722 0x2c41ba80f90846 0x6320b6c115004e 0x5b400c8103087a) (w 0xf44065813d0dae 0x4f605081150162 0xe941b4840117f5 0x2c40818077005e))) (q (q (w 0x5b64708115004e 0xcdc39f82990da5 0x3e421184270b92 0x4f414b897102da) (w 0x4f608a80270162 0x238414b8bfb12e1 0x11245888e8082db 0x134c0b685cd0fb2)) (q (w 0x3d841b480fb07b2 0x2840658423084e 0x9c0588375121e 0x45409e878f0db6) (w 0x1cec0c0828081f7 0x3ec00c8103087a 0xf4409e86db0f1e 0x3ee05081150162)))))) (q (q (q (q (q (w 0x2c40858af107d5 0x3a4a09ec0fb06a6 0x3ec1ab813d01f2 0x2f9a07dc0270162) (w 0x1cfc322801b0366 0x3d844f28bc105b2 0x45405880cb0cd6 0x4f6211802701f2)) (q (w 0x3ba426982d91871 0x9c07c8115100e 0x4f607d813d06ae 0x1dc016889b11e5) (w 0x40c608802f004e 0x5b609e80b1022a 0x60656f84dd07d9 0x86c0c088e1146d))) (q (q (w 0x9c03b810b0142 0x5b40588103005e 0x3ee08a813d01f6 0xd4c1f88adf0435) (w 0x28409e810b01f6 0x28601382cd0162 0x6740cd819f1999 0x2c41a9835707e2)) (q (w 0x9c05080ed01d2 0x4dc65a40fb91c2 0xfac20382d9028e 0x9c05080ed0216) (w 0x1162081c0fb0162 0x3ec081835505b2 0x9c05880a101d2 0x9c0a58bc68143)))) (q (q (q (w 0x40e05080fb91c2 0x1a0c080807110b9 0xb644a38785159e 0x33401383d10196) (w 0xfc400c88950142 0x40c1f582f70646 0x45401784270162 0x384465282608203)) (q (w 0x2d140c98ac51726 0x40417b8a1909aa 0xfc41f582f70646 0x2c4213802f188e) (w 0x40608180a1022a 0x284080814b0725 0xb6474b40a1804e 0x30d2081c0270203))) (q (q (w 0x52c291819707e2 0x45408186451796 0x65c5a3802705b2 0xd82081c8e10162) (w 0x226c28283f109aa 0xe4c07c891b0162 0x40c03b802f06d2 0xee4430402f804e)) (q (w 0x42e16c82cd10de 0x42a09ec2d910c1 0x9c05080e9019a 0xbe0818281005e) (w 0xecc3eb80a31665 0xda4166886f16be 0x304421383930722 0x2840a78115019a))))) (q (q (q (q (w 0x2384013802f00e2 0x28407685b88143 0xd5407d4027804e 0x225a013c02f004e) (w 0xbe470842508a2 0x33aa050c0270c81 0x39aa051c4d912f2 0x28c65c84d71a76)) (q (w 0x2aa40ba82c9008e 0x33aa051c8e1058e 0x25d404184d9117e 0x2aa400d80a3071e) (w 0xb2c430408391c2 0x4140138aa90147 0x20c066c2c90006 0x3fc01380a10596))) (q (q (w 0x20e1648003020a 0x39aa050c0c5162d 0x20c1a780cd0ee6 0xc08280ff02ea) (w 0x4d2041c8e10592 0x20c08980cd82ea 0x20e164800301fe 0x3fa07dc3ef03cd)) (q (w 0x40e1648003019a 0x5d4172822302bd 0x42e1f18992820b 0x57a089c9290275) (w 0xb94082800b0452 0x30c088808302ea 0xb2400180ff0206 0x238455c408391c2)))) (q (q (q (w 0x416157874a8207 0x8dc2bf411582ea 0x375447081751c36 0x3fc0ba8083022a) (w 0x332041c2c90006 0x127c07d40cd8222 0x2384180411185f6 0x51e47088d4822b)) (q (w 0x26520afc8e110f9 0x2384471416d91c2 0x606470889c82eb 0x276a0c6c8e113a9) (w 0x2384516421b91c2 0x8a647089668447 0x2782145c8e1112d 0x2384512430191c2))) (q (q (w 0x36470800c863f 0x1a005c8e10015 0x2384551400791c2 0xcde4708ba68647) (w 0x2cd21a1c8e1135d 0x23845c2434f91c2 0xe3e4708b68870b 0x216a1d2c8e11735)) (q (w 0x238424d43cf91c2 0xffe470865e87e3 0x2eb2202c8e10d39 0x2384445442591c2) (w 0x126e4708bb688b3 0x28ea24fc8e109b5 0x238445b44db91c2 0x148e4708b4a89bb))))))) (q (q (q (q (q (q (w 0x1a8a29ec8e1178d 0x238431f457f91c2 0x1766470898c8b73 0x2baa2fcc8e117e5) (w 0x238462c463f91c2 0x19164708c7a8c83 0x274a32fc8e112e9 0x2384667469d91c2)) (q (w 0x1ace4708d1e8d47 0x1c0a369c8e117e9 0x238440846e591c2 0x1d0e4708d408e07) (w 0x385a3a5c8e119cd 0x238433d475991c2 0x1d8e47089ca8cf7 0x282a3b9c8e11d21))) (q (q (w 0x23844db478191c2 0x20464708e5c8f13 0x2bb2411c8e11d79 0x2384766484391c2) (w 0x215e470885690b7 0x291a43ec8e11985 0x23841bb488b91c2 0x224e4708be286ef)) (q (w 0x3d1a44ac8e11d75 0x2384666489791c2 0x22764708b629137 0x3cfa44fc8e1151d) (w 0x23847a448b791c2 0x23264708acc9183 0x1a12465c8e11ab5 0x2384520468591c2)))) (q (q (q (w 0x23564708d2491a3 0x325246cc8e112d1 0x23847de48e391c2 0x23ce4708dcc91e3) (w 0x270247bc8e11b79 0x238444c490191c2 0x24464708ad29133 0x2eba3b4c8e10ed1)) (q (w 0x23845c0492191c2 0x24d64708cc69253 0x118249bc8e113c5 0x238442f446191c2) (w 0x25264708ba290bf 0x35c24b3c8e11a15 0x23843bf496991c2 0x25d64708fa68eff))) (q (q (w 0x142a1e1c8e10785 0x2384544450b91c2 0x25fe4708b0492f3 0x1de23aec8e10eb9) (w 0x238434d477991c2 0x26164708d3c8d37 0x25b24c6c8e11a85 0x23847f9496d91c2)) (q (w 0x1ede47087b6932b 0x35320e4c8e10391 0x238434949ab91c2 0x147e470851e8d27) (w 0x352a0fdc8e103f5 0x23842b449af91c2 0x26de4708fe68ad3 0x63a4e0c8e11a51))))) (q (q (q (q (w 0x2384556418f91c2 0x162e470858a9397 0x3ea2134c8e104d1 0x238442849d391c2) (w 0x130e47084c290a3 0x22e24eac8e11b6d 0x238425248b991c2 0x211e4708846894b)) (q (w 0x242a18bc8e1062d 0x23846a4490b91c2 0x277e4708da293b7 0x179a142c8e10509) (w 0x238425445e791c2 0x27864708c928953 0x84a4f1c8e11835 0x23847c9421391c2))) (q (q (w 0x279e4708f2c93cb 0x2ba3ebc8e10fad 0x23844c740af91c2 0xc164708304931f) (w 0x89a25cc8e10971 0xb643c2422791c2 0x204c309882911c3 0xaec56f8b150f66)) (q (w 0x1e142b08d8c93d7 0x122456f49ed8036 0x282e2108c2693df 0x28863ee80df13e9) (w 0x383a512c1310fbd 0x1e12515caa9004e 0xb4c3904a2d8596 0x28ee2ad87da946f)))) (q (q (q (w 0x1604520c3371455 0x291e16887848b03 0x37c525c2d90e41 0x1624346865b156e) (w 0x296617582ed049e 0x2f4a15ec2bd152d 0xa5c14d87eb0a1e 0x2adc32e862b057a)) (q (w 0x2964470872101be 0x1e143d58a2d0f86 0x389c5124a69948e 0x29ae515815f0756) (w 0x137c43985bf0fd5 0x93c10c86070f06 0x13c3af8c311156 0x13ac2b282ef0e92))) (q (q (w 0x1b7414c8a2b086a 0x1eac53487dd14d6 0x28b43e18a3b148e 0x62409b86fe85df) (w 0xe44204840d0772 0xc543f082ef0516 0x1f7453581411456 0x28ec52387ab14d2)) (q (w 0x216c4f84189945a 0x1eac09887df0312 0x1f745158315148e 0x1e145258a3b14d2) (w 0xa6410182de8313 0xfc409c42ef8036 0x5ec11987e8881b 0x10d404443c7878e)))))) (q (q (q (q (q (w 0x1f0c2638c310532 0x4c43ef82cb092e 0xb441c087ab072a 0x181c30485fd0ca6) (w 0x1ae402a81510a56 0x235436e82b1078e 0x22637f82e905ce 0x89c51a85190795)) (q (w 0x2aac11982070416 0x27521c0c53f18e2 0xf1e14d82df0432 0x2754103898b122d) (w 0x1fac1e386330d4e 0x14fc16587c30702 0xbac17682d10f56 0x2241ba81890fca))) (q (q (w 0x56c16587c28703 0x22604487e10702 0xa5c14d8d930fd5 0x2adc32e862b057a) (w 0x1f0c51587dd01be 0x135457f898c857b 0xe7e1cf87728703 0x1f743ef831506a6)) (q (w 0xaf41c08a590262 0x2243ed81890fca 0x262a044c2cb10fe 0x1dca15ec2eb05da) (w 0x1bfc20183f10616 0xbb61a989ad090a 0x158c3ed81310fbe 0x2243ba81890fca)))) (q (q (q (w 0x62417687e48797 0x28ac18a839e85db 0xbb43ed439f86a6 0xbb604487750ac6) (w 0x14c1c883b90d71 0x272c36e452b809e 0x5640a887c30fc2 0x2a3400645fd9a62)) (q (w 0x349c304c63114a2 0x1ae475783b91b5a 0x14ac0a2814f0bfa 0x2243ba81890fca) (w 0x18ec24483cb0f56 0x1bfc32e85f305ce 0xba420b80df13ea 0x14ae17687df05d6))) (q (q (w 0x3abc1dc8dad0c11 0x12240a785fd0d72 0xbbc34b86dc8bfb 0x45416380c10f86) (w 0x1ae4757886d0c62 0x17f4747804f00a6 0x1bfc29583190616 0x197424486390be6)) (q (w 0x105c06f89f50c76 0x1dd417582e905ce 0x1f941e587ab0112 0xbb617687df0312) (w 0xc54515839b069d 0x1f9417687dd05df 0x158c3ed42ed8312 0x2243ba82ed0737))))) (q (q (q (q (w 0x32da176ca370113 0xb6417684d506de 0x22439081890fca 0xf2e0c487e50a7e) (w 0x1eda295c8d50dfd 0x364c19482ad0286 0x14ac3f0843b0fd6 0x2adc21a80d30dba)) (q (w 0x196c17582e70832 0x50e1e582bd0d1a 0xe7c3ef866908f5 0xb643ba85630fb6) (w 0xbac17481430fba 0x22439081890fca 0xf2c15e868d0cca 0x22417687aa8113))) (q (q (w 0x25fc51287aa8113 0x3a3c027814385a2 0x1c820c4c2eb05ce 0x8c439a41438286) (w 0x55c0ac87c30fc2 0x53c0a1806f0d72 0x1f7416c87210312 0x2242af87e28287)) (q (w 0x1c820a1c1430fb6 0xb9e3d581898262 0x1f6a174c3e31359 0xb9c3ef82e90abe) (w 0x1f8c0a182d905a2 0x346412c41438112 0x4c452542eb86a6 0xbac1cfc7df05db)))) (q (q (q (w 0x13643f1855f0fb6 0x1eaa175c0890286 0x50c26c82eb03d6 0x13640f542eb8112) (w 0x1f7c1a9852283d7 0x157c3ed83b105da 0x50c17581eb0f56 0x1dd20a1c0890fc6)) (q (w 0x1f8c0a181eb8ac2 0x15643f241438112 0x22604487e30286 0x2243f385570ee9) (w 0xbae0df86e68287 0x50a1e5c4d50ad1 0x1e426d441985a2 0x1f9c2a987e289b7))) (q (q (w 0x2884525452b8112 0x92a304c1430bfb 0xfa44d64653892a 0x1f9c2a887e48d2f) (w 0x26b41cf47358112 0x50c1f4839e8e93 0x29dc2cf86310e92 0x15543ed814309aa)) (q (w 0x1f9c2a887e50a56 0x21fc34682bd0112 0x25dc1cf42bd8286 0xe7e3f280790632) (w 0xd5c4dd8a590fb9 0x1f941cf863100e6 0x1f9c20c87ab0aa2 0xe7e29581430112))))))))) (q (q (q (q (q (q (q (q (w 0x106615e865b0c11 0xb4407a82e70fbd 0xc540a184dd12ee 0x632173c52b0832) (w 0x27f43f081d983b2 0x1ec03787210d72 0x50c04487e705ce 0x10d418a82bd0ce6)) (q (w 0xb9e29584191456 0x295402788ab0e41 0x113c1b487e10dba 0xa8c4ed845508ba) (w 0x28ac18a82e709a6 0x13ac044839f0832 0xaf42f881430a56 0xb9c2aa87da85cf))) (q (q (w 0x17f2044c0890fce 0x196c17687df015e 0xb443d584d5057a 0x9dc0a1852b0112) (w 0x1e143f240898e6a 0x22416a87908287 0x12545ba8644857b 0xaf40f542e785ee)) (q (w 0xb5c0c441eb8fc6 0x131a0c4c0890f22 0x23dc31742ed908e 0x13545228c2112fa) (w 0xaf615e877486d3 0x1f9c37f87950cf5 0x6243ef83530aae 0xb3c1cd87ab03d6)))) (q (q (q (w 0x234a044c0890f22 0x50a0c4ca2b079e 0x22615e81ff0112 0xc54515844d0515) (w 0x132c46a83cc8287 0x27dc4128147088a 0x169438c41eb8956 0x150c1ae895302ea)) (q (w 0x15fc27389171856 0x16645be826f057e 0xc43d81d30b26 0x71426a8c09000a) (w 0x2a7422c426f8dce 0xbdc5628b8d174a 0x116215ec87b09aa 0x79c58782bf963a))) (q (q (w 0x9bc15e83eb0286 0x1460481c50bda 0x9be37384d50006 0x263408a81e7139d) (w 0x8541478c2b0286 0x21ec37382d10422 0xa3e13784d51742 0x2a7438c83e115d1)) (q (w 0x6441ae839102ea 0xaf41f5439b83a6 0x30ac1cd800916fa 0xb4410882151432) (w 0x13545d0887b0dce 0x1662108c28f04de 0xa3e37384d5051a 0x1b9c26a828d1589))))) (q (q (q (q (w 0x9541f5428d8422 0x30ac4c6828f051a 0x2410886e709aa 0x12c5a984e684ab) (w 0x21ec0e984d504aa 0x2de212ac2110dce 0x175c16b84ab1b0e 0x13541678ba90a62)) (q (w 0x95437382110382 0x2b1412e81908383 0x1c5c2e789aa851b 0x30ac1ae898d13c2) (w 0xa340e089171432 0x1b9c137821104aa 0x270c08a41c189aa 0x1c5a108c4c7065e))) (q (q (w 0x84450285cf03ce 0x45467c89c28423 0x263426a82110616 0x452108c1c10a8a) (w 0x175a12ac30b069a 0x2a7c5a28255144e 0x35620e0c1c10422 0x79c56f42118a2a)) (q (w 0xa361bb857884df 0x16fa147cfd70bad 0x144428142bd89be 0xc6c5b8891b0446) (w 0xf9424d422394a6 0xe7e1eb81148737 0x175a1e6c2c70fa9 0xee45804419902e)))) (q (q (q (w 0x22431580a4888b 0x116601d8092814b 0x1b6c35b81510e3d 0x2d5c1d3422b8456) (w 0x3dc31e43a782c6 0x126e508818c81ef 0x21e20aec15d12a9 0xafa26fc115131a)) (q (w 0x7141f180fb0ffa 0x2a843ac86e70866 0x2dc418d8c09161e 0x71626a8003000a) (w 0x15145a2836b1771 0xafe26a8b4909be 0x3521ecc3d90859 0xb4c39940d58112))) (q (q (w 0x14ae0ff886089bf 0x9f400c80cb09b9 0xb7c31988e51a1a 0x14c602782050406) (w 0x226425f821f16ad 0x114450a882b072a 0xc5421a845702be 0x37c37680191c1e)) (q (w 0x1e8c16e80cb019e 0x51431388708af3 0x251c29885790b3f 0xb747e487a303fe) (w 0x59c0a645318a56 0x1bb40a984de8af3 0x169657b8b1c89bf 0x181c47783791f49)))))) (q (q (q (q (q (w 0x12fc55789088b9f 0x20f46488a6c8bfb 0x2d3a20bc82b082e 0x226473446099802) (w 0xb418d86e68c4f 0xc5415141c5838a 0x28ac22e88908547 0x203457986ec8c63)) (q (w 0x5b231ec82b02b6 0x158c596416d8612 0x1ccc0ad83cc8d73 0x5d425e882a879b) (w 0xb343ea46dd872a 0x20ac364807d02c6 0x28240ba83b30dba 0x1b7600480050616))) (q (q (w 0x1b7437fc67b0e1d 0x11f429e83df0912 0x1b742688a848dbb 0x19544d68dfb07a2) (w 0x1ef41278009128e 0xcec1c546dd9cea 0x221c14b8ea1024e 0x1b240ac8c37082e)) (q (w 0x125c29e882b00de 0x1ccc244847d07e2 0x211220bc27705b2 0x134427781af09fe) (w 0x49c2c4827f0086 0xc0c21a86890bde 0x3a3c52186050c0e 0x20aa277c0df0872)))) (q (q (q (w 0x13fe7f6815903f6 0xf4473a800509de 0x1ccc1f2880d015a 0x13be36480b105b2) (w 0x290c21a89ab1921 0x54640686ed02a2 0x13bc14b84ff186d 0xf7c1e886c902a2)) (q (w 0x203416c873301be 0x2444403415187ca 0x1c3a277c06f12fe 0x20340568151082e) (w 0xf7c27780b107ca 0x54623e853c8163 0xe447e783390a01 0x454192830b060e))) (q (q (w 0x192c0a884850696 0x17842698807127e 0x2c4027805112fe 0x1d9404e84ef0d92) (w 0xf7c1e883751cea 0x203416c873301be 0x1e8a028c08907ca 0x1ef2028c05105aa)) (q (w 0xb543d1824f05a2 0x251a028ce7500a2 0x24002807d12fe 0x282204ec2d300a2) (w 0x251c058c97f08de 0xc7c267415187a2 0x137c415849718aa 0x1ccc0a883cd0e1e))))) (q (q (q (q (w 0x226416387d505a6 0xf9440680ad07be 0x27416787a300a2 0x1e8c36e8860813b) (w 0x1f404e805105ae 0x24002894712fe 0x1444a3415180a2 0x136418586fe860f)) (q (w 0xc1c1a98dfb1412 0x14404e81511132 0x39cc73a800907be 0x27607386a280a3) (w 0x54602886b90ff5 0x1fec183c5631d35 0x105e6bf8e9a879b 0x2e40bb84970271))) (q (q (w 0x1441e6446f8e1e 0x1b2402a875e879b 0x27e40be817b0faa 0x1c3c3d1824f0ff6) (w 0x1441e6846f0dda 0x1ccc73a81510f7a 0x173c1bd88aa80ab 0x1f5416487a30bfa)) (q (w 0x1bb431e8c9102aa 0x20ac40687330ff6 0x28041ef811482a3 0x37021e6c3f10906) (w 0x171413984a11766 0x357c1e685150b96 0x2164194805110b2 0x10d472c870f00a2)))) (q (q (q (w 0x5141bd85fc84e7 0xf3606f888502b6 0xde41bd8d7d0839 0xf3416587d486f3) (w 0x203439987fb04e6 0x6c02a81511056 0x1e8a02ac0511afe 0x1560288055082e)) (q (w 0x15602a83e51ce5 0x15602a8051067d 0x9ce7388d550e1d 0x147c4f184671115) (w 0x5ae0b58f54879b 0x1052233c0f5057d 0x9542cd83e10182 0x11c45d4829d13d2))) (q (q (w 0x12243fe82d310a6 0x1c3c34c80090976 0xc0c7d288f50cda 0x1bb440680051742) (w 0x119c71182d70f46 0x15413981c11056 0x9541668de284ab 0x30e46bf81c11056)) (q (w 0xb6400d8861128e 0x2b0212ac27300aa 0x1f54127865d0532 0x20f416687bd0e76) (w 0x1bb416b82d30f46 0x95440683d504e6 0x9421f0c055103a 0x10561278299147a))))))) (q (q (q (q (q (q (w 0x278c3de87d5086a 0x1e8c0b482d3059a 0x57614c815c88df 0x207416b883d08dd) (w 0x9cc376825500aa 0x20341f0882b067e 0xf4459543e18e1e 0x11be4308a311796)) (q (w 0xb3431c815d0fa9 0x11bc349868f0d92 0x93c16c801b10c2 0x1e8c19f82d30f7a) (w 0x9541f080f505ae 0x57613986ed000a 0x57439980550375 0xa6468b8b2c8377))) (q (q (w 0x1b240be87d50dda 0x6ec3d182b102f6 0x57439988cb02ee 0x57439980551be2) (w 0x5de0bb83cc8377 0x132a0ddc1bb0e1d 0x37ba12ac8e3094e 0x2242f4427387ce)) (q (w 0xf86044848e879b 0x191a237c0891209 0x2242f044718112 0x35e04480d6891f) (w 0x371a267c0890bd5 0x22400944df8112 0x604480008027 0x19aa044c08901b1)))) (q (q (q (w 0xaec14940d980e6 0x72e16881ca89df 0x1b52041c0090105 0x3ec62344ff8966) (w 0x14064c78ed881f7 0x37fa252c4a5031d 0x253c518451f887a 0x18fc3b945cf9456)) (q (w 0x17861aa848707ba 0x128400d85610e15 0x121429e80730bc2 0x19243ea45e186aa) (w 0x17ae1aa853c8bd3 0x1c3a2fec3551819 0x1cc00d86398aae 0x1ce2f085fd0bd6))) (q (q (w 0x178645086c30d41 0x3f5c42188a90715 0x121c24282ff004e 0x1cc1aa8009181e) (w 0x1a84285847680e7 0x15da1aac14f1e42 0x2c421c83950c06 0x6c2b48cea8163)) (q (w 0xefc12088b48a17 0x150413389d6877f 0xbc42de45418756 0xf3c50a42f18536) (w 0x17ae5848a608aef 0x54c41587430dd9 0x1ccc3878fed02b6 0x2f6c24645fd8faa))))) (q (q (q (q (w 0x1954375448d923a 0x18f62b1855d0dbe 0x41c25982d91fb5 0x1b841208a2e8c8f) (w 0x33ec39187330772 0x158c083814f1852 0xb34324c01b0aae 0x192e25981550c8e)) (q (w 0x1f5478086cf0fa1 0x41c0a7864b1266 0x15842ab878502c2 0x55432386490036) (w 0xb34437464b8966 0x55432386490c96 0x1cca083c4b3020e 0x2752323c6c902b2))) (q (q (w 0x1e1439882e185c2 0x321a324c2cd0596 0x53c32482e518ae 0x412324c2cd19f6) (w 0x4161668cfb029e 0x28541408901027d 0x15bc65b84f3124e 0x1dfc09f42818ae6)) (q (w 0x22cc06183b10042 0x8dc67e80c30502 0xb8467d814f05ca 0x1b1c36286bb020a) (w 0x1584323864902b2 0x6c3c285630aae 0x12cc16582cd058e 0x841668dd68043)))) (q (q (q (w 0x4162ab8f148043 0x41438742818d92 0x41608287d485c3 0x228408281630501) (w 0x2282082c4b30042 0x76c646428185b2 0x13540928123016e 0x2da092c2d70702)) (q (w 0x76e16982d71816 0x13cc6b1895f0af5 0x16321c4c3870712 0x2574091813912be) (w 0xe24281850f0086 0x3b42021c1c70d0e 0x24ec28c81c78616 0x34ec12d865f022a))) (q (q (w 0x68413181f1016a 0x4940ed80430346 0x3c07180b9029a 0xbca092c2d305ae) (w 0x134426a8dc307aa 0x15b458d8fce85e7 0x2df429a824f07aa 0xb142b7c30305e6)) (q (w 0x26ec1c980cb004e 0x16741ab8efb029a 0x53c004807300e2 0x158436287850d8e) (w 0xb4c35a82d70102 0xa0400d85630d76 0x12cc01088a1020a 0x4844ae8cb68ae7)))))) (q (q (q (q (q (w 0x13ec011850f0ada 0x1dc59340238a0a 0x1aec3628573024a 0x1e142b185610d8e) (w 0x2afc0a782810036 0x846d788a1020e 0x532092c1050966 0x197a140c14f00ee)) (q (w 0x98c6d380b504b6 0x53402181a3039a 0x135414081970172 0x22840a789ff05b2) (w 0x159c7e882d31b5e 0x75c6d340b59142 0x10c1c483870242 0x36bc16c80b9029a))) (q (q (w 0x10e18c814f1142 0x2d4021890f0299 0x53c2b383751fa2 0x76c0a640439142) (w 0x53c16c831913fe 0x76e2b388a0816b 0xb4c32f80c50045 0x2d405b82d9183a)) (q (w 0x53c02181db1fa2 0x1f42011cdaf1142 0x23843e940438202 0xe4c2b787a8816b) (w 0x16741ab87c905a6 0x32c013807300e2 0x2043a382c50ace 0x3a407580e301da)))) (q (q (q (w 0x58c02180b50046 0x2afc4508105024a 0x8e08384b30042 0x6c2b181730e01) (w 0x14943a7404385b2 0x28cc45b8134816b 0xb6400d85630e02 0x10c05a805f029e)) (q (w 0x41c55f8b6b157e 0x10e0a780230966 0xcfa05bc4d516f9 0x12b44ec40438086) (w 0x19aa074c627018a 0x155c0ae80e916d6 0xb840a782d90036 0x8c2598107157e))) (q (q (w 0x38c0b540e98086 0x41c55f8eaf0cea 0x3a41dc8c1d0966 0x15e2075c0430046) (w 0x65c70040e381c6 0x3ac6ce82d301c6 0x3abc1dc82d9183a 0x53c021806d01d2)) (q (w 0x12cc0838abf0046 0xee46938e7a8087 0x13d439940e39d5e 0x1a3425b8a7e81d3) (w 0x14142688dc31912 0x32c07882c507aa 0xcc1278ef7068a 0x70c04089770726))))) (q (q (q (q (w 0x2afc0b88319006e 0x1c745bc84b3020e 0x3a42ab801b05a2 0x2012019c0430046) (w 0xcc32180eb83da 0x38c07485570036 0x39ea019c0230086 0x3ae021831901d6)) (q (w 0x3ac4bb8feb1ded 0x155c00d803302b6 0x10c01180e301d2 0x38c0748557180e) (w 0x182019c0430046 0x36fc1bb406180ce 0x41c55f814f012e 0x3a4119806110ea))) (q (q (w 0x158c00d80230aaa 0x10c25980331596 0x1ea40ad871c8067 0x19e048887480c3) (w 0x1bc0a784591269 0xb12048cbb31cc2 0x32c68782970d4a 0x1d2c01d81230256)) (q (w 0x102c21b85b11dee 0x3140a7859b0b52 0x7b42ea88751cc2 0xb4403082d50102) (w 0x242071c2d91766 0x19c07182171942 0x21d444c8817018a 0xecc03782d91cc2)))) (q (q (q (w 0x24666284e680cf 0x38e5158a17136d 0x374a075cf690f45 0x512080c01b0ac6) (w 0x12f4237837b01aa 0x3562f88673072e 0x369a082c8171945 0x12cc4164125847e)) (q (w 0x1482095c1070da2 0x4ae166812b058e 0x2f2a0b8c87d0275 0x317418a83b91792) (w 0x1fc44158827088a 0x6c2b185570ac2 0x4ac16582c9129a 0x85e0a782e483b7))) (q (q (w 0x3cc20edc10303b5 0x4ac0ed82410206 0x2e42095c2cb0036 0x318450841db89aa) (w 0x3182131c453031a 0x98e13184c9030a 0x1322140c4530309 0xa040a78cf90936)) (q (w 0x4ae166812b1bda 0x4ac67d84ab1c69 0x20442654281859a 0x4ac67d82810992) (w 0x1dba095c14f059a 0x12a4140c88b16de 0x115c2648497099a 0x115c05484c885a3)))))))) (q (q (q (q (q (q (w 0x2a60a7812b05a2 0x22b413081a318f9 0x10443be82c9058e 0x1e240ba80e701e2) (w 0x115c26684c90986 0x2a60a7812b0152 0x2a4134896f04c5 0x2a43a1814f0256)) (q (w 0x5fc09540a98256 0x4fc08e8ef484c7 0x3342d9413f833a 0x331405784a10baa) (w 0xaa415982630592 0x336095814f05ca 0xc4404983f1027d 0x26a049c19d006e))) (q (q (w 0x4d41f8811b1152 0x33404980830276 0x24e0a782e50256 0x2e4206845b18d5) (w 0x53c095809301ce 0x3ec44c809a8127 0x47408d842d0276 0xb940b98135018a)) (q (w 0x20c7458756819b 0x4ac0b980cd01e2 0x24e1638093029e 0x4ac62b85571bed) (w 0x24c117801b029e 0x2040fa81a48127 0x4ac0bf8adb0592 0xb2c4f640cd8126)))) (q (q (q (w 0xaa40a78b4c823b 0x85a09fc12b019a 0x33609580cd0552 0x6c049813f0c71) (w 0x28aa049c0cd045e 0x4e2017c4dd005e 0x68c12380cd8072 0x391417280c3034e)) (q (w 0x4ac15480a90126 0x39c0cf413f829e 0x10ca0cec1a30d0e 0x179c1f880fb004a) (w 0x3c418884db0242 0x20c0ce4025800a 0x30c15481a30d0e 0x20c01281388107))) (q (q (w 0x53c15480c3027e 0x2a40498e450256 0x24c7568e44804b 0x5645ee40838152) (w 0x8f411b8c8719fa 0x1c00581d08187 0x4fe18781148243 0x7d417282af0241)) (q (w 0x30c1648081029e 0x4ac04180b9004a 0x9605480931c8a 0x2a401281091055) (w 0x9616680930042 0x36bc041c1110275 0x1dc0c085f71306 0x1401280650056))))) (q (q (q (q (w 0x10ca015c14f01f2 0x209a049c431129e 0x2a63e886c502c6 0x3e40a7802b0299) (w 0x30e0a7814c8057 0x6c4c783851afd 0x19403a807710de 0xac012814f0186)) (q (w 0x3e418d8093170e 0x1dc78e402b800a 0xac15f814d05b2 0x3582015c0f9029e) (w 0xac03a801b00ee 0xae07c814f029a 0x252032c98f0999 0x1d60a780371dea))) (q (q (w 0x53c03a84cd1141 0x53c153802b004a 0x209a03ac02b004a 0x20c2fb40f99cf2) (w 0xdc04a800500d2 0x2284790815f029e 0x94015807508ae 0x18603087b280d3)) (q (w 0x1a4614817108ed 0xac012814f00ea 0x115c44584c880d3 0x53c11588a10d42) (w 0x1a419d802b004a 0x30a4081847680eb 0x9403a80370107 0x113414240378056)))) (q (q (q (w 0x53c23b822b0c82 0x1d6034802b004a 0x125c44580fb0855 0x1406281750992) (w 0x115c078812300d2 0x48601b814f00ea 0x48c09087510991 0x1d4078845704e2)) (q (w 0x1d601b8005029e 0xac03a80251f89 0xc4452981150222 0x48c0628899000a) (w 0x30a401b814f01e2 0xac03a88a11e42 0x3f1201bc069004a 0xac01b8069079e))) (q (q (w 0x4ea015c02500ea 0x3edc7904037879e 0x125c5c74069804a 0x1a82078c06900eb) (w 0x3c423b8121904a 0xe6a034c069004a 0xac33a40f181ea 0xcbc291412381e2)) (q (w 0x5340248431099a 0x32a2095c0ed08ae 0x4ac76d864100ca 0x9437e814f0246) (w 0x53c48c83d713f2 0x48e2b1874e80cb 0x2f0416c816b0036 0x58c0b0800f157e)))))) (q (q (q (q (w 0xac012875b0e8e 0x3e034806501e2 0x3b40a680491819 0x41c5e8412b829e) (w 0xb6400d8abf02c3 0x94007812b00e6 0x532007c06900ca 0x2d7c6d780ed1c5e)) (q (w 0x3c40158025001e 0x3e0348065029e 0xb6400d816b1aad 0x945af80ed1b5e) (w 0x1a4c75785c280cb 0x155c3f888271056 0xb6400d85630ac2 0x3c621a8a2a80d3))) (q (q (w 0x1a616c80691299 0x9407684ff1ec1 0x2c7c1ed81228257 0xac16c84510036) (w 0x30435181388247 0x48c27f874707b6 0xac012814f0256 0x48e03482fb00ca)) (q (w 0x41e0768107157d 0x19401281231466 0x94083412380d2 0x48c036814d00d2) (w 0x1b40614069829e 0x226423287d68187 0x112083c0c30256 0x11604a809703ae)))) (q (q (q (w 0x3b409d806b03cd 0x12bc5c74097829e 0x122c4e4412380ca 0x452095c14f022a) (w 0x53600783ef1392 0xcd40948adf0571 0x4540cf819b02be 0x1d1c27f814d093e)) (q (w 0xac012814f0256 0x41c04b8a3305ae 0x48c032800f00d2 0x5344ef89e68253) (w 0x48c09481e700d6 0x3c0a78107012e 0x2f4204bc06900ca 0x25c16c801b0186))) (q (q (w 0x5843d287d6812f 0x25c076814b157e 0x53c03482d90036 0x15dc0af4069804a) (w 0x28ac18a83e709a6 0x15840548a311796 0x94437802b04ee 0x1d6c1be80978036)) (q (w 0x3b44ff82d90056 0x30e0a7802510de 0xb5c040809715ad 0x53c16c89ff0186) (w 0x9443780ed0056 0xac0a7807e8103 0x1fe012886f01da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,23575750736072334194630662),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,14698602529),(9,47525580171614371215325860694117785622),(10,5030619471559233061865463296565312),(12,14362787926),(13,1425454),(15,1121523315909451977),(16,106112536551457),(17,9664471073),(18,14429986849),(19,14161666199),(21,14429511713),(23,1040449725315358862),(24,136903090692231),(25,8671010151720326799393),(26,136903694680245),(27,119311038677149),(28,1085490670330953761),(31,995381289220464673),(32,846816880043695580120248672326),(33,8671010151721199214625),(34,62871522038249713900306566),(40,1080984320984899696),(42,131956093378672),(43,927828394320977935),(46,837768498281513018),(48,8265006138415519318049),(49,64080706283422559432220811),(50,1008924524702564385),(51,581894992476020427438175297569),(52,1008924524702474273),(53,121506236358689),(57,14698537099),(58,123709756252193),(63,67707778926199872968278049),(64,67708000327687543414980641),(65,7932964729695182659617),(66,869290396802613382),(68,450407795184123927),(69,9150449853955188408377),(71,1121515066619011186),(72,1058456975187476648),(73,8043748798918967836787),(78,8154429269961918849171),(79,614091105937086966688518373491),(80,990909028963164313),(81,16108011713),(82,130870426092171431447281670),(83,30226576958603994689978374),(84,8486511185785705512993),(85,1121528813467705458),(87,8338914727845095194738),(88,319901816720765743859613968165253381611534),(89,950361788171845811),(90,927828944211755142),(91,71032915243979706371031154),(93,1967609152768158539089066319929359),(94,36574286124867380379582496),(99,810735904394248338),(102,72846045493789241990348833),(106,4783645974150342695150915339024680305775869983),(107,156547503123621811077211596800599508926496),(108,72543186917134474973069424),(113,614089292400855664595276783768),(116,8855301933377975492641),(117,8855274924974552252467),(119,708172430461504676964849680406),(120,127008023109721),(121,1013430876934627442),(123,8523382168583600005267),(124,8486511185786645037089),(125,8154442781860782784658),(126,96722773211589323270848544),(128,981897980948103326),(129,123709487816849),(130,132504574402717),(132,1581169),(133,120410952933490),(136,66801084584032741841150098),(137,7563930770129036624011),(138,14228750536),(139,120959232352409),(140,1053937979980242959),(142,106113476214814),(143,16108044444),(144,8301899611169642192929),(146,1085494517749325969),(158,16108011679),(159,1040449725651321031),(161,1040455223410811022),(163,123708950970521),(164,1121528809910419486),(168,72543814282106352920887408),(174,131952066846832),(175,119311441690777),(176,1008919569383039001),(182,64987511369154562693996691),(185,86321931640977),(186,123709286916303),(187,123708950945945),(188,869295894763380881),(191,106114214731921),(194,1013428676904624273),(196,1040453024387555530),(198,123709622509772),(199,1121528813467697312),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,26911473698),(207,99515601338502),(212,995382389537398817),(213,15100985398),(214,194620672491619),(219,1324114368627269638),(220,1121523314097250473),(221,131956496031856),(222,1044962120432017577),(224,1058472921126355058),(226,1058472920454586482),(227,72846304000435344203391158),(228,614091105900292572029103235270),(229,132505044115601),(230,127006882013353),(236,8670983143871089336518),(237,71032952232041246404968562),(243,995415378846400626),(245,123705796829337),(248,837765199746654346),(249,1053944578930204810),(252,12618117929805699014681),(253,1013430876330533017),(262,72846304049974937956704399),(264,616563963000100890667562369176),(265,15101075613),(269,68010194893611054520688790),(271,1080969473349263407),(273,4888632708068129704853648545235079),(274,475423383278404302773246763041),(275,9187564043225642967215),(276,132506252378321),(277,864778000075456545),(284,131954348638238),(285,123709018071197),(290,1080969475833340078),(292,8670956121173276352647),(293,120960977657970),(296,12618090910408166268950),(297,113260301795358),(298,123709488234656),(299,102816485367922),(300,1058466322915647630),(301,959382729845350548),(302,100617327632498),(303,102816350888050),(304,837769598330101906),(306,819754100241612915),(307,1062978718636040331),(308,123709756219537),(310,1013423729169260689),(311,1121516168412774514),(313,7932901676551351984242),(320,68010231796106400993231005),(321,1117025214511497416),(324,1035908187906162735),(325,977397681265098894),(326,1085497266796888209),(327,15839486152),(329,14362820694),(330,126458870366255),(336,9187564043223428407410),(337,74962256293718162717466831),(338,1121530463137489065),(341,16712081601),(344,1013393482733314071),(350,930967483681179397312951549986),(351,1058472920454709362),(353,6711361570),(354,14362001441),(371,1085496717913841865),(372,1058466323385409650),(373,8671010155020405497970),(374,8634116681719548084431),(375,1085496718316462287),(376,7626953570371634206016490975977494),(377,4766938253766190357717882698653718),(380,986406528108871734),(382,9150670557277851328681),(383,14698602709),(384,136904298930380),(386,1085496718316494962),(387,1499215),(393,9150422813659485626426),(395,1013424279059439769),(398,15436882141),(399,123709622419609),(400,569518312461471699435135221875),(401,1121526064285843656),(404,1121523315305160857),(411,136903762043084),(417,136903963279560),(419,9150575971789333659800),(420,9187564034978701901902),(423,132506923507916),(426,7637816833862081413153),(429,869294245697290393),(431,579422437386274564424498511987),(433,32039522943649618979864582),(434,128658297323616),(436,8892389116447989096562),(438,105563720744993),(439,16174653495),(443,132505379938449),(444,217903744039531901117022855190),(446,10670751777),(447,240186967199484584104573526038),(448,8892389116448593272946),(455,1121516718302879858),(460,12987052816778924777545),(462,1085487918330298423),(463,986406530055766216),(464,1117025214175772877),(465,990909026748571801),(466,1085496718383653076),(467,34155733486830477442940945),(468,12281446446),(477,131953878057007),(479,1085496716571451537),(481,1121520013012082833),(483,96722957958226299228446752),(485,71032915284523648158122098),(486,222653386473478),(487,14832836817),(492,972895731307430002),(494,120410819158130),(496,3689767698990916796488),(497,120410953375858),(500,120410684416114),(502,963886882650996851),(504,121510733349021),(505,136905037152437),(507,916111901088998416896095567906),(510,7932964726946336424000),(511,129207717494984),(514,1121530463473434833),(519,93702598165047054264844334),(522,2332702436106670095721047907311638),(523,16107815095),(524,15839330461),(530,136903761952921),(535,1121523315976626377),(540,10551929453568162258958),(547,1445708812874547232),(549,132506923376816),(559,1013409982253522998),(560,129207717535897),(561,1499249),(562,936862535705043083),(563,8671010164365583343730),(566,14564114486),(568,1837523629186318408),(570,819754099772031030),(571,864778000343957537),(575,67707926540712351242518642),(576,136905372311666),(582,75264487744112722690883698),(583,216056316706822),(588,8265136746653003554846),(593,8670956103025092583478),(594,1121528813467205789),(596,1013428127551463581),(600,136904903016550),(604,1121528814138777714),(608,7896134288641394221145),(610,72543555996159725750321294),(615,1842004685469507590),(617,15705333875),(618,129208120270962),(619,15705358563),(620,15436898419),(623,1824007880823816198),(624,206716307021912),(625,132506386243699),(626,279803768576604373966018437152),(627,1058470170803470504),(628,9039990090636570853584),(630,136904969658482),(631,14362001467),(632,532377693172994132397702389902),(635,927827294809759825),(636,1044962122311000233),(640,1058469622188810455),(644,5030631862445970836595770831593519),(645,8486520207832595775662),(646,990909026547212321),(652,127008157278374),(653,99516339658897),(655,31133418915283602346598425),(657,120410550649032),(659,1117024664621220008),(661,16108011567),(664,5030631855493097532009655514169375),(668,70730683825120790760251596),(670,120410416431246),(672,1085496716705767610),(678,1121528812594897041),(679,131957100290162),(692,8670987648569691291822),(693,36574175444400737622622240),(696,284753715345052498620337020950),(698,132505849405495),(700,716158662482206862),(702,8043492068447883051041),(703,98968060395688),(704,1121528813870309583),(709,1121523315909525618),(711,134704335839346),(712,124808731189362),(713,134155586912370),(714,134155586650226),(715,134154512908402),(716,124258908258418),(719,160949132097927575430135726094),(720,9150598484287764537398),(721,16712114290),(722,1085496717980942542),(723,136905640812658),(724,16443416690),(725,16443154546),(732,120410215088242),(733,1085494517279621265),(736,1085497268072366281),(742,136905372663886),(743,69823509831548701609443443),(744,9150670557277314531480),(748,120410617757896),(750,1581135),(751,1053962172055797791),(752,8892195421527541555231),(753,13872496542762679066649),(754,26039058466),(755,8154420248466060157078),(756,131954281734208),(757,72846267097939997529555142),(758,1121525515335155826),(759,3449143),(760,3514655),(761,3547423),(762,13651694059682269716535),(763,118211594018951),(764,977399330801049742),(766,1080969474289303585),(767,3514649),(768,3547417),(769,3383583),(772,1040449724912812182),(773,1121530462063755417),(774,114363101405199),(775,36574249186331140179812377),(776,819750800968704143),(777,1008893184392781883),(778,3187043),(779,27112800290),(780,136903694680178),(781,3186983),(782,1765467132109578246),(784,5030617005654120920731282910216344),(785,2892087),(789,3547447),(790,15436537977),(791,132506923434160),(792,72544072590571531473723507),(797,27808651550416138681237526),(798,990912324745682968),(799,1040451924674601159),(800,123709286916241),(801,711649014735487006),(802,1085491220020134100),(807,1121523315976560841),(808,129207314800733),(809,123709756727410),(810,129207382008015),(811,1544798451580813362),(812,284755528881373903497283764246),(813,3514711),(815,132505379938511),(816,3416411),(818,3514715),(820,16175161437),(821,1080944184179867760),(823,1013428127618302105),(825,3514721),(828,1116972981198831736),(829,120410080870557),(831,1085496717980950733),(832,131955221004312),(833,1053922586415644778),(834,132506252411040),(836,3416435),(837,3449203),(842,129207717552335),(843,1058466322848047218),(845,8892371096552592826482),(846,1777873),(848,864778000343892001),(851,3383667),(853,136355147006072),(855,9150639026031869763671),(856,1053968771272106015),(857,123709756276889),(862,131957100331066),(864,616566985905080858782836637848),(869,1080990369036328991),(873,136901546975346),(880,1085495067438227601),(882,1085497268071800977),(883,1058472919313989746),(887,968361891486376071),(890,1085487371528036553),(891,1053955574985351199),(893,38386042735230309766337391595998986354),(897,9187491980133442781341),(900,8634004066987234681004),(904,16711786610),(918,8633940996796946661425),(924,1040455772629557383),(925,12618009843415447429145),(927,819735405792378934),(931,864771402066083904),(937,1080990369037369375),(939,981864992377716826),(940,8523373161384681005198),(941,1008886590141939808),(942,66498926884576881244700786),(943,2398324455051618361358),(945,9150670554528199868616),(947,16175038669),(948,1085496717511106767),(949,120960977100914),(950,14765432946),(952,1121531013564604623),(955,2398324453952576544793),(956,1013428124397052049),(957,792356587177400500631468638240),(959,1085495068377948360),(960,8892366595151921602767),(962,1425515),(963,1085491219953025231),(965,131957100052504),(970,1085494517682487497),(974,1013428127752511641),(983,9150593984536695742522),(987,9187564043223227007144),(991,65289410679054060817121415),(995,846816881224440323224990384150),(998,126456722620463),(999,36574175444400187866800160),(1014,4340945741489597362302450498011150),(1018,8560329705974331482318),(1019,41210936217151951820151936521968410656),(1020,131957100494954),(1022,1121525514999611506),(1024,8043744286519219970071),(1025,1013430326641533073),(1027,16108044518),(1028,1062978719843885228),(1031,1017933926738837618),(1032,123709622509777),(1035,14832697501),(1036,240186967199498103152007438358),(1039,126453501255696),(1041,1058466322848481478),(1042,15100747921),(1048,67706930159792552986853409),(1050,131956026753114),(1052,1693481561116835896),(1053,554659706595276793534137548833),(1054,8855256894083166822423),(1056,1116991675178483832),(1057,986406530122899655),(1059,8634116681719883628751),(1062,284753715345052498620337020953),(1064,132506252435616),(1066,128655813328926),(1067,69823546729544850863652978),(1068,16108011726),(1069,8302021240799134081227),(1070,113813010628689),(1071,1067469673812541582),(1072,16108011694),(1073,1035947773545725983),(1074,9150621011629736509529),(1075,36573843362474465589395478),(1076,1116994970223075359),(1077,6420237140058287759494),(1078,1058459725644046478),(1079,1008911879848984609),(1081,3449209),(1083,596758433233301089616807788576),(1088,41210936217157393979016444960349552672),(1089,66495384627767990056058912),(1090,710606902247952746125117874198),(1092,3088695),(1093,123709890822301),(1094,1080983769819889776),(1095,981904030141407378),(1096,74962256293718162583183475),(1097,16376357064),(1098,75264155635160452833616006),(1099,547222696003848361992449564808),(1100,116562259992721),(1101,8043744285425212391538),(1102,132506923442376),(1103,132506923573424),(1104,1008911880251637793),(1105,842271545871089778),(1106,1013423728900579470),(1107,11437526296992653131814),(1108,118211527385238),(1109,10551974489564368805902),(1111,16375980203),(1112,995401077208334400),(1113,132506923630800),(1116,123709756547229),(1117,1121523864993988761),(1118,136903291977842),(1119,132506923581642),(1120,63173163197345761804320904),(1121,1085491219751624864),(1122,126454440779806),(1123,12952387614),(1124,123709554942097),(1125,15100805277),(1126,2892097),(1127,112443752355270242096283730),(1128,72846451614927477284282483),(1129,1040449725382910154),(1130,132506251927705),(1131,1044962121035997319),(1132,995414828620832910),(1133,8560329705972183736494),(1134,14698537165),(1135,8302016705859263610958),(1137,1013428127618662560),(1138,3383607),(1139,240186664156269352916145717279),(1140,1445686270402805782),(1141,2810167),(1142,120958292951208),(1143,3449175),(1144,123708950913169),(1145,123708950962329),(1146,3383639),(1147,98967926169768),(1148,16926990841650492131688462),(1149,1053962172525002811),(1150,136354877866031),(1151,9150593984536427307062),(1153,15101288608),(1155,113260301787166),(1156,131955221053470),(1157,1121514518406955189),(1158,113262583488576),(1160,8523382166934332252302),(1161,981886985562406943),(1162,136904365719666),(1164,15101288658),(1165,116009685147786),(1166,136904768684146),(1167,1085494517682217105),(1168,1121528814138654798),(1169,1085494517078286505),(1170,136355616497779),(1172,1058470171474780360),(1173,131957100101662),(1174,126457662914590),(1175,128656686170142),(1176,113262583087151),(1178,98967590600871),(1179,1121523864255914168),(1180,120410952876146),(1181,132505111175335),(1182,9150670557827942449320),(1184,72846304045475188767637681),(1185,132505715417264),(1186,72543814295617704243101838),(1187,16108044462),(1188,1121495274805854322),(1189,128657893621807),(1190,128657894260832),(1192,128656686366774),(1193,1040445877024571527),(1194,11806208971939372072977),(1195,14698496083),(1196,6494024117452704669832),(1197,1445719259778662450),(1199,7084382987553988771984),(1200,5050894460773731803735194545209366),(1201,968387732895285383),(1202,86321931649169),(1203,1121515066552057970),(1204,132505379864733),(1205,9150639008432972570679),(1206,69823804979453883109982376),(1208,1116998272919207993),(1209,69823399137573463825432678),(1210,1121523865665241272),(1211,1058466322848465038),(1212,9187564045424532250829),(1213,6862873374452841963543),(1214,132506923581610),(1215,129207314800782),(1216,1666466560019808306),(1218,9187473961886441472114),(1219,134156593750236),(1220,7084369466306188484638),(1222,1058472920589369458),(1223,1013431426891849943),(1224,9150598490887183245427),(1225,14698561693),(1226,132506923630792),(1227,14765433011),(1228,958557),(1229,1558366973212639306),(1230,14765695187),(1231,1103499570611110003),(1232,1085481323139809415),(1233,1085497268072218825),(1234,132506722107441),(1235,1117027413601452147),(1236,1085491220020134095),(1238,129207314825423),(1239,123709085573234),(1240,15705161775),(1241,963870386419859479),(1242,1040445326866129038),(1243,1058466323519627468),(1244,120410953302130),(1246,1013430876330262673),(1247,8892371094353368219762),(1248,136904298930290),(1250,15101288650),(1251,129207717552333),(1254,14698561741),(1256,9150670557827942711496),(1257,8892344074404670046384),(1258,16175161520),(1262,596757225156504630926211858614),(1263,5903665252851059400841),(1265,1013428677307007133),(1266,8892344074404871397580),(1269,9187532514173114908731),(1270,95668115750942),(1271,16711041117),(1272,1085491219147604166),(1273,123709555318944),(1275,123709823721632),(1276,123709756276893),(1277,977398780709625990),(1278,12987016787981636984849),(1280,129207382008013),(1281,15772377293),(1282,124259646742642),(1283,124259512524914),(1284,1058466322915647686),(1285,1035947225468428422),(1286,136905573990569),(1287,6715263390866586460175),(1289,127007620407462),(1290,1058460275534569670),(1291,1117015867454496920),(1292,1058472919582457970),(1293,1085496718316282025),(1294,132498198241329),(1295,1121528813870252208),(1297,29319698144468883111936022),(1300,7626978365443625745080110658355225),(1301,127008090284239),(1302,1581163),(1304,1040449725517127830),(1305,716158662482206859),(1308,129207784562893),(1311,64382089016960390979043464),(1312,1121523315238363340),(1313,26599578134303431016497166),(1316,131951998918686),(1318,9150512907648506642489),(1319,9187564037178060767346),(1320,990891434562527379),(1323,106115086336030),(1325,39881383643388025501506792008601681967),(1326,75264635322574959376261330),(1327,8855364983772758269967),(1329,8855473083357954695207),(1330,16376488141),(1331,100059182383134),(1334,66196141545404274179309590),(1335,1121523315976634537),(1336,1117015867252736089),(1337,1121523315976364201),(1339,1040455772629491847),(1340,1121530463808970968),(1341,132506252337312),(1342,16712040562),(1347,129207314800797),(1349,113261912318006),(1350,132506923434153),(1352,124259378307186),(1354,129757070663794),(1355,11437373169657520209951),(1356,36558110770398300440433799132133081144),(1357,9187460451637516640371),(1359,129757473316978),(1362,74961702814824861019668632),(1363,134156191015117),(1365,1121528814205984976),(1367,106690950599804599530684447),(1368,69823436008529866393845783),(1370,16175079629),(1373,8892389113149185663090),(1377,128653061840920),(1378,124259109585010),(1379,1121520564580032626),(1380,8634058125577939419334),(1381,8265069192108837552161),(1384,16175161461),(1386,15237960912789815353375),(1388,596758433233301074223644999712),(1391,16711909490),(1392,15839535309),(1393,846849518089030855946956030024),(1394,66499000297692828654829590),(1395,120960977641586),(1399,91819019985034),(1402,710650428004830577800832614425),(1405,1693474414291255352),(1406,1544855626588028984),(1407,1085496717980852429),(1413,75264524664630714949877934),(1414,1933405),(1416,571996609764109550677930729494),(1418,123160135164000),(1420,132506990485703),(1422,16175161564),(1426,1017933924591100018),(1430,1531950),(1431,981902925864427635),(1432,1121528813870317737),(1435,8043753311868605218931),(1436,8523377665534265466995),(1438,1085494518957662409),(1441,1121528810313162866),(1443,98416425255046),(1444,124259244089458),(1448,124256962101362),(1452,16376537323),(1454,34155069282441684479819793),(1456,1058466322848489614),(1458,15101239410),(1459,129207382007947),(1461,720663361822531719),(1462,127008761258150),(1465,1085496717242679497),(1466,132506923507913),(1467,1396214294534086678),(1468,1058472916629209118),(1469,124257364779122),(1470,8338874179505261527154),(1473,14698586226),(1480,8560329705972183711912),(1482,134156593627341),(1483,13651581526867331268658),(1484,132506923573467),(1486,1121523315238314134),(1487,136355281010803),(1488,8523413684433464967302),(1493,8560329705974532849870),(1497,15772385453),(1498,1085497268072161446),(1501,136904768413877),(1502,129207784661197),(1503,16711909557),(1505,1040455773166624934),(1506,7084346957107501006992),(1509,69823804979453883109982342),(1511,131953609793590),(1513,136904768422002),(1515,1121511768487010418),(1516,128107803238514),(1517,136903694557298),(1518,1008905284121591904),(1519,7674777888649368551563),(1522,986406529921523826),(1524,11437499272096421175334),(1525,1044962122311327951),(1534,16711852189),(1535,1044962121573064870),(1536,128107534688406),(1537,279794095989347741577211330592),(1538,16175030477),(1540,127008760782983),(1542,14698496157),(1543,986405979695497331),(1545,8486511180284925698087),(1546,14698127507),(1547,1794261),(1548,1121528813870399654),(1551,1040450824827379878),(1553,71032915262005098922950770),(1556,1008911880251703329),(1557,129207784546474),(1558,12617969311018801094687),(1560,2398324453952106733582),(1562,8338910223695174844530),(1563,26296202859679909463449614),(1564,131956630470770),(1566,810742502202261534),(1567,864790096045736000),(1568,8523413693231168536710),(1570,1058473471284396146),(1571,995415378779332754),(1572,1117025214175502509),(1573,129207784399021),(1574,129207784300717),(1576,1085491220019675281),(1577,132506923630768),(1579,99516541018265),(1581,8892141388779454971934),(1582,1085497266461343889),(1583,8782716688776668839248514517295126),(1586,1085494518957547689),(1592,1121528814205984944),(1593,1121523315976298665),(1594,1013416029836263454),(1595,75264635318065312367788238),(1596,118211795632242),(1600,136903694917801),(1601,74962293205220706565341299),(1602,113260301246494),(1605,581898014790542441863391010931),(1612,7600878300365559554063),(1613,121510733201462),(1615,990891434562527385),(1617,132505916735669),(1621,1008925627905581208),(1622,75264524637605818181296335),(1623,1020135437826175645975857856537),(1627,8707921672960638042284),(1631,596757829619378413292138127536),(1632,16175038637),(1634,124806650757288),(1636,990912328974811250),(1637,129207314825355),(1640,103367622207080622914215958),(1641,3039519),(1642,136904365981810),(1645,11437499272096353927190),(1646,131957100593242),(1647,71032878391039350506381512),(1649,11437499272096421175318),(1650,1053941280395296874),(1652,927840490828922958),(1653,15705358383),(1655,1085494517749522601),(1656,75264524642109965081100456),(1657,86871888322619),(1658,8043645190834743615543),(1659,4665484102188652763256395961466894),(1660,15101305032),(1664,9150620988537844391975),(1665,129206375243949),(1666,1085495067438088337),(1670,11437373169657520111647),(1672,131956428595296),(1673,131957100642400),(1674,1008926175781453855),(1675,2398328957001978265617),(1677,16376357021),(1678,1558357077675171922),(1680,1085495068646301872),(1683,1040445877024596103),(1685,1017931725836279922),(1686,14295474290),(1687,1058466322915647623),(1689,8892389113150192607367),(1690,1121530463808970936),(1691,123709823361177),(1692,129206509478058),(1695,131956831862838),(1698,8670956108524597166144),(1699,8486515704233438339277),(1703,1085496718316134569),(1706,87971467567251),(1707,13825703983),(1708,75264192533143952200892568),(1710,128656686399546),(1711,16108044494),(1712,15436726319),(1714,15237528551280588808214),(1715,9150593986729276547159),(1716,1085497268072161425),(1717,1121528812259319953),(1718,10551893420373096783894),(1719,136903694655641),(1721,14462706763836066160646),(1722,130305013317679),(1724,12618550336945597931607),(1725,284752808613717738307371589654),(1727,16107814959),(1728,1080992568059584543),(1729,8043199300386370977864),(1730,1032478264781824162736613244962),(1731,119859250954271),(1732,102265051111455),(1733,708167595791243854139286085654),(1735,1523770),(1736,132506923524253),(1737,1121528813870317752),(1739,131957100298294),(1740,1085496716705530001),(1741,131955221282874),(1747,1085494517749383337),(1748,12482994207),(1749,1085494515601842257),(1753,113643491624268673533354039),(1756,123709756268701),(1757,1121530463137374361),(1760,1080962878159519856),(1761,111829881506892948957519927),(1764,9187500967539676381337),(1765,981890284365807647),(1767,1121528813870252237),(1768,1053948423730757738),(1769,981897980947972174),(1774,119857371906107),(1776,9187577550176100221080),(1778,284752808613717738307371589657),(1781,981883686357368922),(1784,1080983769819512863),(1785,8043618184635646017567),(1786,981897980947316767),(1788,8634085138376321482785),(1792,8892389113697733558444),(1793,1053944574500364319),(1800,1058470170803527819),(1801,1035947767908229151),(1802,74961665925842512922214550),(1808,1540347076943732806),(1809,8855401009271242760281),(1810,7896044216647773003834),(1812,53198934889711963091353734),(1817,132505849626805),(1821,8634040080387332194393),(1822,123709756670112),(1823,8043645194136902647841),(1825,126458871267424),(1827,128658297012282),(1828,15705358492),(1829,128658297274458),(1832,15705358542),(1833,131956831895610),(1834,131956832206944),(1836,9150666047630171045977),(1837,981871590654828574),(1839,136355549855864),(1842,1080990364205138054),(1843,120410080804928),(1844,1058460275534078091),(1847,64986551913254707258335368),(1855,136354274697336),(1856,128658297061440),(1857,1053968766440915078),(1859,15705358519),(1860,128653061382168),(1863,26297162157928485549760526),(1867,1425511),(1868,9150670557278186627245),(1869,1499182),(1871,126457663143994),(1873,15705161831),(1874,126457663193152),(1875,128658296782878),(1876,128656686448704),(1884,1085481322938507406),(1889,7600923336368410181665),(1891,596758434229817130051825942666),(1896,72846304000435343800713398),(1902,8855121781696299016225),(1903,123709890977992),(1904,7084369463005371957271),(1905,614090803558058118686878875786),(1906,1013430876934234265),(1910,123709756735648),(1911,8671010166567827783815),(1912,8265132242503621312545),(1913,8633760840166997958711),(1916,8265069192107898028065),(1918,8634085111984552419361),(1920,8634085138375918829601),(1922,128657491869786),(1923,8265123235304366096417),(1924,126458468614234),(1925,1581102),(1927,864776900563828769),(1929,15705161884),(1930,1302574),(1931,1121528813870391501),(1934,15705161902),(1935,15705161887),(1936,1008911880251736097),(1941,128657894522976),(1943,15436726446),(1944,131956428505135),(1948,1121528813870317781),(1949,1121528813870252205),(1958,123709554950301),(1959,103371275130779929384771615),(1960,1950137255880548374),(1961,120956950651025),(1964,10588822942266880737311),(1965,1058466323519627465),(1967,1040455772025577647),(1969,15827824379233628250182),(1970,1085462078800461854),(1971,995415378242396298),(1973,16711901397),(1974,9187577559523090202822),(1976,8892393606853006991505),(1978,123709554942109),(1979,75264635367604908268863694),(1990,995409880751382726),(1991,131953609588783),(1992,1020135437826175646525613670425),(1995,66495384587235043788128278),(2000,75264524642103368145567896),(2002,12618009843414642122777),(2005,12987052816778924843040),(2006,12987052816778589241376),(2007,128657693302890),(2010,8265136760948937441313),(2016,8855148803294063091727),(2018,1008927275696242721),(2019,9150449851754554531870),(2021,136354878570616),(2025,131956831944768),(2026,8486322015906839584791),(2027,14832853192),(2028,1540347076943732758),(2030,9150296712869919252510),(2032,14765465781),(2042,128655745876015),(2043,128658296733720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc84049830f102d 0x2040f3807f0012 0x9443780ed0056 0x53c034800f0276) (w 0x232c787406580ca 0x940a789f308ae 0xa04264406980ca 0x45203fc18d13c6)) (q (w 0x1e7445480818806 0x9403f8f0f01da 0x238c0a7818d0992 0x194007814f00d2) (w 0x1fe0a784cc80d3 0x2322049c14f04a9 0x19404983bd031a 0x941b6406580d2))) (q (q (w 0x53c3bc406980ca 0x6ec335406980d2 0x115c0a78f4c8127 0x1a6034822b0d42) (w 0x20aa04bc02500ca 0xcbc20c40c381d2 0x19404b80251e42 0xdc429f83c8820f)) (q (w 0x2b2c2ad8df9020e 0x25c197802500ca 0xdc41e785d6820f 0x25c0128c2902be) (w 0x96c214412380ca 0x3ec7e24129829e 0x19404b81230852 0x3ee0078107004a)))) (q (q (q (w 0x3c8407d80c50251 0x25c61481070246 0x10c207dc02500ca 0x41c09180fb01ce) (w 0x9403280971852 0x3e42a980e881f7 0x57c30980251456 0x18478383ad0772)) (q (w 0x3c0128c291142 0xe8a083c0fb00ca 0x8ac35081751116 0x3ec08383b7075e) (w 0x3ee0328025029e 0x53c115866f1141 0x3ec03f4107804a 0x48e037801a80ff))) (q (q (w 0x17f4094c1cb0035 0x3ec08385530ac2 0x94032807f01f2 0x9474b80f88257) (w 0x536032812b08ae 0x53403788d90275 0x3c8407d8107029e 0x194012812b08ae)) (q (w 0x19401281070106 0x954614408381f6 0x2b2c2af80f8820f 0x1940418097004a) (w 0x116c40b8fc48107 0x79c59c8816812f 0x9403f800f1e42 0x3e03280831456))))) (q (q (q (q (w 0x3f12041c2250035 0x194012807f001e 0x115c04b8f20801f 0x41c0128065001e) (w 0x940a7806501f6 0x2f940248094801f 0x2741f88831007a 0xf8c12589b9139a)) (q (w 0x3c84614802b029e 0x9ca01ec0251142 0xac41888a30172 0x947908c29001e) (w 0x1fe0f38fc480cb 0xf4015804d1076 0x25e01280650012 0x2304062889900fd))) (q (q (w 0xec4ac809503aa 0xf40f180470016 0x3c8403288a118ae 0x53c00780251852) (w 0x18c1848114808f 0x4d408981e7018a 0x11c04b80490276 0x30a40a7803d00ca)) (q (w 0xf601288a11e42 0xb3c023c2650581 0x355441881e30093 0x3c015814f034e) (w 0xf40128f211852 0x3c62b804880c7 0x3c84004803d029e 0x37e201ec0251852)))) (q (q (q (w 0x7a40f7801b0aba 0xf6012800f007a 0xec73781d5112d 0x2e462b8137001a) (w 0x53c01e883101ce 0x22847908c290056 0x1a2006c063004a 0x482006c00d004a)) (q (w 0xb4c006402583d6 0x2f2c144400d801e 0x6c16b8197016a 0x3e0b386ef05b2) (w 0x3d42bc806d1e5d 0x2b40b381348057 0x8fc3db403b801e 0x38541bb8a1f0a9a))) (q (q (w 0x4d405c80bf0182 0xec6bf80f502ce 0x1b416c801b0056 0x3e00780f50af2) (w 0xda015c4f10089 0x158c3c9403782ce 0x4547688d608077 0x6c088840306ee)) (q (w 0x9c16b800905b2 0x3d4c0078a33084e 0xf1440b813a807b 0xc0b3803d0056) (w 0x3c51980ed00be 0x108c01b802a807b 0x3b402f800302ce 0xae007803d1466)))))) (q (q (q (q (q (w 0x31c0d182451c51 0x17c51980ed0056 0xb6400780030012 0x212a001c167059a) (w 0x3e10c821d1a0a 0xae21885f90865 0x3bf201bc51b19c9 0x53c78087d316d6)) (q (w 0x37e201ec4b31bf2 0x252022c4b31e3e 0x2594062810f1132 0x1a0c519805f008a) (w 0x1c346fc814f007a 0x12cc78087d31dfa 0x3c0477e870d02e6 0xda01ec4b30fa6))) (q (q (w 0xde01e817f02f2 0x26c44c83770ff1 0x8d44b280c50236 0x53c01b82a919ca) (w 0x215201bc03d02fe 0xdc375803d02aa 0x1b1c0ac8854806f 0xde386803d006e)) (q (w 0x380a01ec2c70f75 0x206c1668731058e 0x3ebc08b870c808b 0xc0c6bd4045808a) (w 0x1261ca84b50722 0x12fc1938017014d 0x30dc06f8d7b185a 0x2a5c31486730cb6)))) (q (q (q (w 0x2ddc2cb405f849e 0x2f433b859b0c56 0x155c6e840638976 0x1962da82cb0036) (w 0xcb41b383fb07c1 0x43425f84bb0bc6 0xa742fd866d0d32 0x22ac42a40698892)) (q (w 0x180c472827d040a 0xdc419847900d2 0x213c14e82cb0036 0x1e8402286eb00ca) (w 0xf601e88fb0592 0x1e8401e80cf10a9 0xf602286eb0592 0x11641987610585))) (q (q (w 0x12fc3bd8a1d0b7d 0x239433986330d32 0x16d413b8ce30c52 0x1f4c01b856b1096) (w 0x1160228065807a 0x122431a887315f5 0x1bac067873080d3 0x33ac093801b05b2)) (q (w 0x250c2bd85110682 0x3f846518275072a 0x15ac42585d51106 0x32c01e87d3006e) (w 0x1dec02284890432 0xdc2da827700d2 0xdbc672407f807a 0x1f4c01b856b1096))))) (q (q (q (q (w 0x49a03fc07f007a 0x1d8c0af85d50826 0x37c375880b0a92 0x6c16c8731019e) (w 0x14740ef81dd19d6 0x12242bd8ad91b4e 0x9dc3bd82190196 0xf43e980370b6a)) (q (w 0x25e1ca8882812b 0x212c244807f012a 0xdc03480450ad6 0x3a8a022c03d0fa6) (w 0x1a6275831d1352 0x247403fc5151fad 0x6e400d409595be 0x2761b383e08137))) (q (q (w 0x1f2a053c2511041 0xe5456c4015802a 0x2d61d8889c815b 0x12ea05ec4d50b49) (w 0x330466240bf8912 0xdec25f40c18eda 0x3164428aaf028a 0x17bc47782f10835)) (q (w 0x17c400940c790e6 0xa6400940e78bfe 0x3b60a081008027 0x4a07acb751329) (w 0x1d043da85f30c02 0x4c432e878d0f52 0x18a2009c0d104a2 0x1ec414c8ce301ce)))) (q (q (q (w 0x1d5440a87c90f2e 0x1872009c0d10026 0x15546e040e7891e 0x288a07ccce90f6e) (w 0x21c00040fb8606 0x5c09682df1f5a 0x31c6bd86350ce2 0x1d343ff8a4d0fda)) (q (w 0x93c00c80df018a 0x2abc1bc8fac810f 0x41e33480d68203 0x29e47780c7014d) (w 0x359a086c8ef0f8e 0x18d41e3410f8262 0x4c408688210f92 0x2fa2086c4ef01be))) (q (q (w 0x44628385bf1112 0x1e7a089c13100c1 0x37c66d41179516 0x3f1c2b587328237) (w 0x213a090c71f0e6e 0x1e82093c8490ab2 0x3f5406f812b8ab2 0x123c6b941359d4e)) (q (w 0x5360038c40826f 0x18e0318ad50cd9 0x27619383f50139 0xa320aac5ab16b1) (w 0x127421241638466 0x1e4a04ac09515be 0x10e20b3c0df0946 0x138441f416b9eb2))))))) (q (q (q (q (q (q (w 0x269c0d1824282e3 0x24944ea8b590dca 0x235437141738a7e 0x1f24382815302eb) (w 0xe6422180d482f3 0x18dc33486730976 0x1eec3a087b5078e 0x1ea43e0878d0ab6)) (q (w 0x44c18381310f66 0x234434240d58282 0x44e55a834f163a 0x3542ad83750f76) (w 0x2f43dd40d58262 0x4c41ba80d50ab6 0x1c14304810481ab 0x2fa40658801035e))) (q (q (w 0x331431988e519c6 0x16941b78d4f078e 0x1ec416a87970536 0x5e4783417f9042) (w 0x5fc05e41798282 0x3543e48f0502f2 0x3561ba85630036 0x37d20bfccf9098d)) (q (w 0x209435a418181aa 0x3c4149418d8db2 0x66e58680d681e3 0x13ac3a087b30f5e) (w 0x676149853f0a52 0x60406a82ef0262 0x1eec16a8784834b 0x13c75c81188373)))) (q (q (q (w 0x6e609881b88377 0x23445241a5834a 0x22cc317809f09e6 0x7461da82d51906) (w 0x6040d28a7b0372 0x82c5da8816834b 0x14fc4ea81730bae 0x77646a8d888373)) (q (w 0x18d405387af0626 0x1f043c683c701be 0xbbc09882930f52 0x1b62053c1a50302) (w 0x32fc06783ab02be 0xc544a084351622 0x77e3c687c11456 0xe5428389a505bd))) (q (q (w 0x31c40c88670c6a 0x37c3e087b30f5e 0x77436c41e38526 0xed417684350026) (w 0x77c14983d503c6 0x6043d4878d0116 0x4c405384d3034a 0x69628981bc814f)) (q (w 0x6f6660876d00b9 0x77634d8315034a 0x248c1b787670eb9 0x1bd40ee82db0f1a) (w 0x50451583150d36 0x22720eec181014e 0x14fc1b484d50b82 0xb5400d855d0f76))))) (q (q (q (q (w 0x197c37a81c683bf 0x25a0e3c4ad102e 0x34842bd87b30f5e 0x71c0de8513045a) (w 0xb6c0458d870f82 0x29c0a081dd03be 0x2d41b440a78302 0x6f67c68ac88303)) (q (w 0x1a741c8820f197d 0x77651583150702 0x29a0efc22d1b4d 0x3d7c3c240a78262) (w 0xc5417784d31036 0x23407285e683c7 0xe4458e86e3022a 0x1d5c14b829f142a))) (q (q (w 0x268c56c84f31a4e 0x22cc317809f1cd2 0x2d429f88210f92 0x74453d40b59ace) (w 0x74664180b501cb 0x7440f4c7851035 0x1fbc0f1829305aa 0x7a20e8c0d5014e)) (q (w 0x1fbc0e8818105aa 0x1c120c0c0d5014e 0xa4c6b3844102ea 0x3543f782ef021a) (w 0x6043cb88210f62 0x6bc088410d814e 0x28ac5e18beb086a 0x3eb419582bc8223)))) (q (q (q (w 0x1d544098d671b66 0x1b8a0bac8210536 0x5d41da88d5195e 0x18a447286730d32) (w 0x4441498705152e 0x1594275810d09a6 0x208414d80d50fde 0x6043cb824f0f92)) (q (w 0x288a086c0a70f62 0xc0c1ca88131ace 0x248c1168da71a42 0x71c3b68deb0a26) (w 0x77414988010e0a 0x1fbc0a0836f05b6 0x29c0c0879701aa 0x235438040a7821a))) (q (q (w 0x4360a08ec31596 0x4340a78a7b1a29 0x372c053815b01aa 0x3566d48834814f) (w 0x28ac3d74175814e 0x118c3de4181886a 0x28ac14941d1814e 0x7420eec4350876)) (q (w 0x118c40e41d18262 0x37c20e8c0a703a2 0x15ac3d941e3814e 0x7a60c087c10116) (w 0x7a2078c0f10ad5 0x7440ba81e30262 0x1f3c14d80f083df 0x208440e88130f2e)))))) (q (q (q (q (q (w 0x7440ba80a703de 0x28ac18a81d881e3 0x7421f813683b3 0x3434616812f083e) (w 0x76414983d501be 0x1af431988e511ea 0xdd4275822105be 0x5ec4de401d8e82)) (q (w 0x37c31d8d870912 0xd14181829307aa 0x1bc13683910286 0x6c00e86b5076e) (w 0x29c3c6808b0aae 0x74407881e310d2 0x117c37c401d82ea 0x76098801c825f))) (q (q (w 0x764472880119c5 0x88416f8cdd0c66 0x1b8a09bc797103a 0x1c14307817b11be) (w 0x50c45282930606 0x6c09b86bf00de 0x20743cb829b0aae 0x3c400e87b11042)) (q (w 0x29c0ba837503a2 0x3c60ad8d14803b 0x4c40c64137803a 0x740ab8153026e) (w 0x38fc41286e28287 0x54c0a0814303c7 0x766e58137003a 0x1ef209bc2a31455)))) (q (q (q (w 0x7440ba80a703d2 0x50e098801d0382 0x50e0a180a70d79 0x50a06cc07901b1) (w 0x1f3c14941438262 0x1354409813703d3 0x3374410881d0382 0x5d40e881430f2e)) (q (w 0x766e5801d014e 0x55c0a0818d00c1 0x29e098801d02a6 0x50405381e31e0d) (w 0x345200ec01d02a6 0x12ac4de40a78382 0x7600e8dca826f 0x50e29f8d69051d))) (q (q (w 0x6c2b18d910e01 0x2c720bac01d05aa 0x111c1e341d19cfe 0x122425086f909ee) (w 0x7440f7c53f0bae 0x7d46c8870683eb 0x740a1801d02ea 0x214a0bacd9b0287)) (q (w 0x50c20b41f58aaa 0x229c6bf81b6841f 0x6b42c4868f0c56 0x133c1e6867d0c3e) (w 0x2d9c1e8866b0022 0x4b438789930942 0x4602a87650a52 0x7d400e80eb0f46))))) (q (q (q (q (w 0x50c107855509d6 0x1a245cb41b782ea 0x186c0d6840f0c4a 0x1c042f284a10c2a) (w 0xb543c98a4d049e 0x1fcc3a685570036 0x14a427581b70ff6 0x5d60ba8143003a)) (q (w 0xdfa0d6c3050039 0x2bc14981f50876 0xa4c0b3801d09aa 0x740a1820f015e) (w 0x20aa0b3c17509aa 0x59c0a181b78aaa 0xa445ec8c448287 0x59e26a82bf101e))) (q (q (w 0x83c3c980af03d1 0x1ffc3f881ad0ff6 0x740ba84d50286 0xb543b48ec68287) (w 0x5d603983530a7e 0x720d6c3530cf5 0x208a0f4c14302ea 0x83e515831508b6)) (q (w 0x15460740e381c6 0x6c071855706a6 0x740a181e905aa 0x7a606f8a6c81c7) (w 0x2c210bcfd70ca9 0x2d84243804f07a2 0x624149871307e2 0x1e9c41786550912)))) (q (q (q (w 0x37c063421d86a6 0x3eac3388c9b018f 0x12240c482930876 0x1952112c65506a6) (w 0x38c10e8225162a 0x64a071c01d0286 0x28642b48a770d2e 0xd4c03980e309aa)) (q (w 0x7a2071c01d0286 0x720a1c2930876 0x1d1a0c9c0e31cce 0xff4111842d07ca) (w 0x37c08041e982be 0x540f482930876 0xd6449883a90f1e 0x740a0819306a2))) (q (q (w 0x38c3e287cb0fb2 0x1f52080c01d060a 0x1f1408081938aaa 0x5d42f4410181c6) (w 0x7a6071801d0202 0x1e3c00a820f0285 0x1f2c3ec814103d2 0x74080835301c6)) (q (w 0x50c6a2853c8287 0x74071810106a6 0x40600e8b9901c7 0x105a0a1c1f50ffd) (w 0x246c50941e98202 0x120c10d83ff06b2 0x140426382ff090a 0x7d600e80e3092a)))))))) (q (q (q (q (q (q (q (w 0x2b9210dcbcf0f25 0x1ad406f88250626 0x22c06f849516ba 0x8763d687bd0f1a) (w 0x4bc12785550021 0x50c0fa8293043a 0x740f4810109d6 0x88435d401181c6)) (q (w 0x18cc4fc82df02f6 0x37c671870111ca 0x443fd8793149a 0x50c0fa8293043a) (w 0x7407181e90202 0x1fd419c85b88023 0x12545de898d098e 0x38c0b3810189aa))) (q (q (w 0x281a097c011003a 0xce43fa414389aa 0x2ef44c68115098e 0x4020b3c4d5092a) (w 0x4426a812f015e 0x38c34a801d01c6 0x2e640c94011803a 0x443e280e3003a)) (q (w 0x4600e80e30d2a 0x504071c0391639 0x2b2c0ad81b70022 0xe2a080c0110282) (w 0x6b4097c30b0766 0x7408081ad86a6 0x50400888a11e42 0x1a8413484768203)))) (q (q (q (w 0x50462885e0836f 0x155476141e9829e 0x7a40a786b30bfa 0x4040a081b7092e) (w 0x125c32a801d0022 0x440808141036e 0x364437e4101803a 0x64c00e8101036f)) (q (w 0x6b40c9c1010f8a 0x228408086fd003a 0x1f52008c1410022 0x19540c941ad921a) (w 0x7400886fd092e 0xb5478e40118202 0x21a0c9c0110203 0x254479589b10d5e))) (q (q (w 0x3f5a0f4c1410526 0x134c6ae81e9167a 0x357c0c9801d0022 0x3eac3d941e98022) (w 0x3ed40f441f58f82 0x4520f4c01d0282 0x120c4ce835f167a 0x44269801d180a)) (q (w 0x30141cf8482843b 0x21a111c4d3167a 0x88c0a082930876 0x35744d8810112a2) (w 0x746af86ab1e56 0x2b2a043c1e90022 0x21c080cdf90ab6 0x4475480110282))))) (q (q (q (q (w 0x2f0c07b8190810f 0x44207bc73900e6 0x446515846d0536 0x1ce43418c150e19) (w 0xb543c2807309a6 0x7a616a89468323 0x45431f851113b9 0x88e4c983df0cbe)) (q (w 0x30141118a770cf1 0x1e14389807309a6 0x440438191109e 0x25ec5884225803a) (w 0x8be515831502be 0x1a7c0fa89990b79 0x37c0638c5f0ce2 0x15d40f9822f0526))) (q (q (w 0x60403984d3180a 0x1eec3c6808b0f0a 0x7400880870322 0x29dc39f408b844a) (w 0x1cc26986f90446 0x1e843c281f5980a 0x21c11281910536 0x192117c01d0022)) (q (w 0x20a43d0843b01be 0x3eac0248fac846b 0x31c61b8671009e 0x10ec0fa824f01be) (w 0x12626981110526 0x88c4c9899f0ba9 0x7d608887070942 0x8d40fa80490f09)))) (q (q (q (w 0x4441498c05045e 0x89400e81910116 0x12600884d3010e 0x22e427855110a5) (w 0x8d42a880510cd5 0xa4c53b808b0536 0x365c44886bd128e 0x4426981910092)) (q (w 0x12600e808700e6 0x30a405c814f0199 0x22841dc8d271062 0x21c00e8f2100e6) (w 0x56c68880490282 0x440a080491bf2 0x1f4c2ae83a88093 0x6466028222819b))) (q (q (w 0x1e1453b87470dfa 0x21c03984d3019a 0x12400887d3003a 0x7d62a887d4810f) (w 0x4402487d3010e 0x21e00886aa8093 0x19e40d2c3190349 0x1c4c250876b0182)) (q (w 0x19e2111c01d00e6 0x8960398b250e72 0x21c11282230115 0x88e0088049003a) (w 0x19e4112c3191245 0x1db416d876b1082 0x1cc3d3839d0942 0x740a08713045f)))))) (q (q (q (q (q (w 0x4411180870116 0x42c78940878092 0x36e06d81448447 0x220c3848dab19d1) (w 0xdfc38084a10eda 0x254414d80df073a 0x64c11182930876 0x21c00e80110092)) (q (w 0x3cac0c9814105b6 0x4040088d5f0022 0x1a0a080c0110282 0x16e41f4851111ae) (w 0x3ebc03988dd0906 0x7400882d50f0a 0x7a2111c1010092 0x88e11181e98022))) (q (q (w 0x165c33b80bf132d 0x7cc06585ab18be 0xa6c1ce8a31198a 0xbe41f184351246) (w 0x1cc0578a2b062a 0xc2c1d88ed0817f 0x1be42d48968846f 0x11b411b8fd70baa)) (q (w 0x12ec0b8809c846f 0x1a7c616841d097e 0x7cc62f865d0cee 0x8dc14d839d01be) (w 0xb6c05f82930876 0x1cc0a0801108f2 0x18c7d5409d803a 0x402031c0df0876)))) (q (q (q (w 0x1240438223013a 0x1d6c1128bdc813b 0x1c1c250876b0eda 0x1240a0839d05b6) (w 0x1e6400e810100e6 0x9f204ec223013a 0x12240d784bb0c46 0x32c5ec824b17fe)) (q (w 0xf8c21a829b1462 0x365a05fca2b05f2 0x5c6111809d0022 0x19ac06c809712a5) (w 0x12244a387cf00a2 0x10ec0b8829b00c6 0x1cc00880bf0526 0x12404382230202))) (q (q (w 0x274689809d003a 0x72c4a640878022 0x34440ad81411142 0x4040438df902b6) (w 0x332043c1410022 0x3aa204bc0870022 0x236204ec0870022 0x92c5ff83cf041a)) (q (w 0x1e140578a2b17b2 0x25c04e85510faa 0x443e9801d0092 0x13c4a940bf810e) (w 0xf7452187470cbe 0x33603983d107d2 0xc0c1c883b107e1 0x51420e804f0dfa))))) (q (q (q (q (w 0x19dc33685f311ea 0x120c21d84891f56 0xa4c21d80df019a 0x1242a887d5017e) (w 0x1f2c00887d30fb2 0x27404380970f1e 0x72c0744049803a 0x12445087850aa2)) (q (w 0x21c3e987cb013a 0x872024c0110282 0x21e024801d092a 0x1244249898f10ad) (w 0x2760a78902812f 0xdb205fc049003a 0x1c3203ac14100ea 0x2bd407780e99006))) (q (q (w 0x157431e884f01a2 0x6c14984950282 0xc7c21a83b505aa 0x134c07b88dd0f0e) (w 0x7402481930022 0x6c24a85d71aea 0x251c024801d05aa 0x12404e801105aa)) (q (w 0x6940cb409d803a 0x1254039876b0182 0x1ce42ae868281df 0x1cc00880ef164a) (w 0x12416a801b0326 0x2760f4801d013a 0x357a077c9af1c79 0x1462043c011010e)))) (q (q (q (w 0x19144e981150416 0x1254573876701ef 0x21c04e804905b6 0x446af8141003a) (w 0x317c34f8a28810f 0x1b6406387850c6a 0x30da063c7c10f76 0x93c080cd7b0c1a)) (q (w 0x7cc4b882b1018e 0x10d44c8831f0526 0x30143c389e508da 0x12540438073076a) (w 0x2740248011003a 0x5c600886bd018f 0x5ec319872d0ef5 0x24c08f88e50aa2))) (q (q (w 0x251c14d8a7719c6 0x5c40d580df0116 0x240c06388910526 0x74043807309a6) (w 0x22e0248011013a 0x12140c3834b063d 0x2df457e8fd8818f 0x8bc14989710562)) (q (w 0x42c46a876b0182 0x72c0ef80c70b42 0x3cc21a80ef135e 0x22c16d801d092a) (w 0x2740a080870092 0x1be03789108183 0x1312085c85b1991 0x11cc1858c1f15de))))))) (q (q (q (q (q (q (w 0x31c0bb876b0216 0xb6c0608b6500de 0x125404580f301de 0x1cc04e80490282) (w 0x42a037c01d010e 0x402045ca2b012e 0xc7c14989710562 0x30143c389e5086a)) (q (w 0x1ea41278087076a 0x125404e806f0f1e 0x1f4c0fa801d0092 0x120a04bc06f0022) (w 0x10d40fa80df019a 0xa4c3e9849501e6 0x1bc04b878f0116 0x124008801d010e))) (q (q (w 0x8aa00ec0bf013a 0x1260a78177137a 0x7426c85a51ca1 0x136416a8c8280df) (w 0x364437c4087803a 0x74728806f010e 0x7440f78e4280df 0x1bc13b89d50466)) (q (w 0x7426c85a51906 0x2752037c01d1ca2 0x1364641897d040e 0x743584087803a) (w 0x49a04bcd8f010e 0x4ac3cf409d803a 0xf9403c8e82817f 0x197c42189930722)))) (q (q (q (w 0x142c03982ff1c92 0x8d4149807989b2 0x3e5a060c0bf0536 0x12841e880df0876) (w 0x1e438589930526 0x2fc14d80c10ab2 0x7426c850b05aa 0x21c6c78097013a)) (q (w 0x74043836500de 0x1bc00e875280df 0x27611083a6812f 0xc0c1498e591c41) (w 0x2d844bb89630bb2 0x1cc02880d90cd6 0x3644bf40c186a6 0x5b47eb40c780a2))) (q (q (w 0x924732865507ca 0x15ac3e788650526 0x34fc14d80c70aa6 0x2ef472f88610c5a) (w 0x395442c807309b2 0x201c037801d012e 0x26a2037c01d00de 0x2ad41a78fcb063a)) (q (w 0x397c00e806f024e 0x23543744097803a 0xe447b340c78e16 0x82417383c11632) (w 0x14fc44f82830bae 0x320c4be88bf03da 0x336037801d09b2 0x31a06cc4ab1a6d))))) (q (q (q (q (w 0xf4448c40c79586 0x23d4098841b1c96 0x10d41da8f9101a2 0x34618e8e511352) (w 0x1e0418f82931fee 0xc741da89a90742 0x1bc00e8e511c8e 0x1b2a04bc0cd012e)) (q (w 0x201c72988590d2a 0x1be037801d012e 0x3a0204bc4970ca9 0x3f4c0378087003a) (w 0x2aea037c01d00de 0x27dc552408785fa 0x2094081817b0c82 0x125458a40cd8956))) (q (q (w 0x724184876281df 0x3ce26b8b490cbe 0x452080c33313a1 0x1504184834f07b2) (w 0x22ca015c0f30056 0x2742080c53f0202 0x1d8a081c53f16e6 0x164c0ca85a91342)) (q (w 0x11fc081410b8b32 0x5b63288faa8257 0x5544ea822d00b9 0x391c729806f1892) (w 0x743dc85610036 0x205c2d4898682e3 0x8b4546844b0cbe 0x19120c9c1551082)))) (q (q (q (w 0x1c4a0d2c31d153e 0x158400d8e990326 0x212472f81271f96 0x64e6b08e9a824f) (w 0x72600d85611c25 0x5544ea822d1bd5 0x8cc62e41cb8262 0x1bc0e5817083a3)) (q (w 0x5c4358801d1892 0x740b881c9003a 0xe9419e87628393 0x14fc54f81a50452) (w 0x5c40e486ca834b 0xf8c09541c9803a 0x390c0b181ee8257 0x14fc0d2801b152a))) (q (q (w 0x49c7288d610326 0x58e03781c9003a 0x85c3b48b190bd5 0x64e1a982e90a7e) (w 0x9841e8859b0b2d 0x1dac3b68f970b7a 0x18c62f84890d3e 0xa6c14981350876)) (q (w 0x50474380bf015e 0xc7c063406389ae 0x1e1c1498d4701a2 0x18c16a8365015e) (w 0x135c2858c4903e6 0x49c0b180730326 0x1bc0e4801d02e2 0x1f3c16a8d3e80c7)))))) (q (q (q (q (q (w 0x5b433688f50182 0xba414986951caa 0x18c42c8861100e 0x1bc0e4801d024e) (w 0x2fe027897e80c7 0x6b40e48063036d 0x35144bf40c180c6 0x724031806f0182)) (q (w 0x18e00e80631d02 0x55c0c6406f81e2 0x4c40f140c182a6 0x50403781530182) (w 0x23c42f0406f80c6 0x3bc09d40c18282 0x56c0a08f21029e 0x18a063c06300de))) (q (q (w 0x1be063806f00ea 0x3a942b081290bc1 0x18c03787d11fa6 0xdda031c141003a) (w 0x14fc45984050b5a 0x24ec105824280df 0x33c203acf3b143e 0x4943db82331776)) (q (w 0x31e2878f3b143e 0xddc3fa844f1e71 0x1d72063c50f018e 0x1d40ea85190efe) (w 0x247479d8a1f1b9e 0x171a03ac50f17a6 0x452068c5a7055a 0x16406d40ef8b5a)))) (q (q (q (w 0x36e267847080b3 0x168c24082a50f6d 0x7dc4ea40f18542 0x3dda092c97d1c02) (w 0x49e1f185a3071e 0xf8c2d1838f18ed 0x54e2508ade826b 0x143c03784d3018d)) (q (w 0x31c42a58474818f 0x364c1138d59055a 0x55e287846d1662 0x32c0d783d112c1) (w 0xc3c5ce85030852 0x3dac08a41638a2a 0x6365de842f02e3 0x39a0d6cc9b15bd))) (q (q (w 0x39e13f812d0316 0x4fa0c5c8b91aad 0x4fe216843107ae 0x39a0dbc1bf1269) (w 0x113c4b940e7849e 0x3bb20e4c4eb1456 0xb2448941838306 0x1e642d086f88397)) (q (w 0x78e16583ca83ab 0x12ec3ac8f510ced 0x10d412584890812 0xf8c51880cb1456) (w 0xb2451687a083d3 0xc941e88ae283db 0x1be433d89ad0c9a 0x23d40a280dd099e))))) (q (q (q (q (w 0x5b433b866d0be6 0xdd427581ed06a6 0x23fc3d3873d0526 0x7b206ec4b30592) (w 0x37606e804f12fe 0x26b20b6ca2d0079 0x15a4268858907a2 0x1814344816d0596)) (q (w 0x37412782930872 0x13c4bf816c81bb 0xb240ea40dd81ba 0x7b6165894c83ab) (w 0x14120f7cef3109d 0x154404941f389a6 0x10d40fd89a903de 0xc64185841d1dbe))) (q (q (w 0x46c0d781f30606 0x30dc30385ef11de 0x93c06f80730872 0x3740f6829303aa) (w 0x4641da80e88127 0xb2c074c9470f0a 0x24e04980dd03da 0x7ce06f89571485)) (q (w 0x7d61a989570b0d 0x30dc41785b703e5 0x19540fa8495049e 0x93c21c86050d12) (w 0x75404980bf06a6 0x20e2049c29301ba 0x184418b850303de 0xc0c4f883910696)))) (q (q (q (w 0x213c16487a1083a 0x20a44a383b519de 0x3764778873007a 0x20a421a81831c75) (w 0x3a421c4183807a 0xb2c0c180dd0c0e 0xf4427882901be 0x78c51682c90f42)) (q (w 0x1eea049c2930126 0x10ec53640dd945a 0x27143d940e986a6 0x37c06e835301d2) (w 0x1f0414982c90f1a 0xb2c4b640938126 0x134c5e18beb03a6 0x282206ec2c90126))) (q (q (w 0x3741a98f5b0a46 0x3760498a2b062a 0x22c26a81e903d9 0xb2404980dd015e) (w 0xc9c1b380da8117 0x107425f8fab0362 0x17bc477866d0236 0x290c303860307a6)) (q (w 0x24e21d80df0872 0xfc4314865b1e9d 0x81412085bb04fe 0x10ec380809300ae) (w 0x1e4c3ff80df049e 0x158c6bf87f30e9a 0x27f202bc1410592 0x39c00086290ce6))))))))) (q (q (q (q (q (q (q (q (w 0x15c7854001825a 0x12fa02bc2930116 0x1ebc55780df06f2 0x12cc02b87ad0f1a) (w 0x15e149808b0592 0x158c3f888b90e01 0x15e04580571e16 0x76a057cd7f1e15)) (q (w 0x45406dc51118ca 0x26c426a81430cfe 0xb2405782cb0036 0x39e04580ae81bb) (w 0xb8c5da802d0109 0x33a409f89d51c66 0xdbc29f8a1b069e 0x15c00d89b1180a))) (q (q (w 0xb243c980e701ba 0xb62ee82cb0116 0xb402bc1091be1 0xe441818040810b) (w 0x1afc31483b90cb6 0x13c102805304fe 0x1d5440a88210126 0x93c06f81410262)) (q (w 0xb24165801b021e 0xb404281cb0966 0xc2c651408b8526 0xe54677839100ba) (w 0x1224027866d097e 0x19641b78a4311ea 0x1ec40c083d504a2 0xa4c0e580df0116)))) (q (q (q (w 0x17604284b3005a 0x17404282ef02d9 0x135450280a080bb 0xf426a81248117) (w 0xb2c02e80850f0a 0x24e045811480bb 0xb2c02e802d01d9 0x155c0168df080bb)) (q (w 0x334c6c540a18036 0x27542cd82410b0a 0x14fc64184d10ba6 0x93c2ef801b01be) (w 0x37601680a10396 0x37414981d91a29 0x376016805d0bbe 0x14fc4d18cf91639))) (q (q (w 0x177c06e87b3076a 0x28602e802d0142 0xed446a817d0c41 0x29c01685de81bb) (w 0x28602e802d0142 0x29e016805d1a29 0x3c12050c2cb0141 0x28401681310226)) (q (w 0x3572053c0a7010a 0x21405387b30226 0x1fc2042c0a100ba 0x1bdc78240a78bba) (w 0x28404280a70382 0x148a016c02d00ba 0x322c69780291426 0xd4c2b48051032e))))) (q (q (q (q (w 0x1cc00d89470aae 0xa602b80af0596 0x251a028c02d0556 0x1761658c390ad2) (w 0xb2461c87fd128d 0xaac165802d00a2 0x12840d4402d805a 0x1e1401b894c80a3)) (q (w 0xd4c3ca8216810b 0x286014802d010a 0xfc4500850d0229 0x8412087010b76) (w 0x2840b087f10dbe 0xa4042801b0ac6 0xd6c2be40a1805a 0x5040988d151bd6))) (q (q (w 0x90462e8543029e 0xb40148085123e 0x8c68a40e78142 0x374a011c0a1005a) (w 0x158c050802301ce 0x8e16581410036 0x2142b18d990f59 0xb2c35a801b0482)) (q (w 0xb401187b302b2 0x53c42840238052 0x374c0a78a7a8143 0xb40a085dd0142) (w 0x8e01180290143 0x172014c0371051 0xde05780570046 0x45202bc4d501b5)))) (q (q (q (w 0x17626a81430cfe 0x34546c3808b0af9 0x45402e81410262 0x21402b84d515fe) (w 0xb2401b8023005a 0x1c041df809280bb 0x29c0b080210dbe 0x2142b1805700ba)) (q (w 0x8c01682c90036 0xb202ec2cb006e 0x1741dd402d810a 0xb426a81250036) (w 0xda011c2cb0046 0x20a2011c0230142 0x8c051402d807a 0xb6516802c806f))) (q (q (w 0x35842b0856910c5 0xb2c01684d90036 0xba4431403d8046 0x1760118d610ac2) (w 0x12141e884890161 0x25fc1a989ad009e 0xa4c6b0856110c6 0xf4011801b00ba)) (q (w 0x40201ec02d0596 0xae0158431070e 0x6c02ec5610f3d 0xb2401182cb007a) (w 0x209c1658e96807b 0xf6011803d0117 0x24e01e82cb0109 0x218c504833319bd)))))) (q (q (q (q (q (w 0x35842b083b90dc2 0xb2c00d800d0042 0x8c01b803d0126 0x2c72010c0230116) (w 0x62c785403d83ce 0x22e4010408b8042 0x1f41188d208127 0x3b7c4db81850666)) (q (w 0x96450486550926 0x22c1da80731a66 0x22e0a08021006e 0x846c3817d14f5) (w 0x3c22050c08b006e 0x8c74f40a38262 0x28404580230146 0x135c165850a8117))) (q (q (w 0x6a050c08b0046 0x24c05082cb1aae 0x129425480dc8127 0x22c0118e5102fa) (w 0x361c01b80930042 0x137c30b40218126 0xde01082388047 0x85c29f8b191411)) (q (w 0xb401b808b8ed2 0x14fc4044093859a 0x2c3421d80d68143 0x136427582ef0526) (w 0x1ca438a83750142 0x1cdc29f85290e4e 0xdbc08e80210556 0xb40498021006e)))) (q (q (q (w 0x841648a57059a 0x241ac8c0e805b 0xde56885848013 0x841668c85118d) (w 0x2a6c0e4402d805a 0x24540598cd48127 0x213c0fc86ea8143 0x240c1098e5a814f)) (q (w 0x31d4057c0210e3a 0x6a058c021005a 0x70c00d40b383c2 0x1f60ff807c81b7) (w 0x6a06ec1ff10d5 0x7fc0f840e7845a 0x3b60ff824281d3 0x6a084c1ff05b5))) (q (q (w 0x1ec00d410f842a 0x44e0ff894680f7 0x2e4208dc1ff12bd 0x7fc5d0411d83fe) (w 0x4fe0ff8bca825b 0x33c20a0cc5b0035 0x7fc65b414383fe 0x5860ff8c8282b3)) (q (w 0x322a0b6c1ff0ad1 0x7fc092417d83fe 0x60662f801a824b 0x2f120c1cc730035) (w 0x313400d418583fe 0x70e27c801a8317 0x2c2a0e5c1ff17bd 0x7fc04f41d383fe))))) (q (q (q (q (w 0x7560ff86fa813f 0x6a0f0c1ff11b5 0x7fc08c41e394ee 0x7a60ff89ec8233) (w 0x76a0f6c3550035 0x19c00d41db83fe 0x7be6a7801a80cf 0x2d20b9c1ff02e5)) (q (w 0x7fc04240b583fe 0x77e0ef801a810b 0x15a0ddc1ff0375 0x55c00d405783fe) (w 0x3de07b801a82af 0xb1200dc1d10035 0x153c05041d1801a 0x145407785c883e3))) (q (q (w 0x1bcc24c813a83e7 0x860168021029e 0x82016ccc50299 0x370c26a4021859a) (w 0x53c057413b89a2 0x8616680210162 0x1cbc057c5530e65 0x53601080630163)) (q (w 0x23945f481b50045 0x1c9c45083c70c66 0x1cac38a808b0036 0x584496853f0e3e) (w 0x1cbc39b871d09b2 0x9dc01080631f8e 0x5044ea401b829a 0x53400d856102aa)))) (q (q (q (w 0x6e01080630e5e 0x58478a4023827a 0x4f600d84d90046 0x3eb20a0cf150035) (w 0x40a056c43b015a 0x2a5409583e306ee 0x843e6412b8a7e 0x31e432f414d8282)) (q (w 0x9c13d8103049a 0xd3c0c9802b0196 0x2b414a402b8a82 0x4f413b802b0032) (w 0x239414d81410a7e 0xf1c31b86730c66 0xf2015c023029a 0x8c09e803d8256))) (q (q (w 0x640568e428257 0x18dc339802b0256 0x14fc13b83c70536 0xa0a015c14d0046) (w 0xac47e412b8762 0x4041c8402b8282 0x2a2036c3b900da 0x6c010806d0ac2)) (q (w 0x3584011802b0282 0xc742eb401b8282 0x6c39780af0a7e 0x8e78a802100c6) (w 0x8c18e8b1d0a55 0x2fc6e5401b8036 0x259a011c0210872 0x79a015c4ed011e))))))) (q (q (q (q (q (q (w 0x218a036cadf026a 0x37c2047c70b150e 0x23c2a9870f150e 0x23e78a80b110b2) (w 0x8e01080230e3d 0x23a054c0210211 0x3c54011408f8a56 0x2be78a871e8047)) (q (w 0xdb40a787030091 0xdd451c89208163 0x4062a08920817f 0x4d61ba808f0036) (w 0x2d62080c3750201 0x39c47b813d8b5e 0x14fc4be83230896 0x23c00d84d90cfe))) (q (q (w 0x4d404784d90b4a 0x6c25c808e81cf 0x3a7c49680a301ce 0x492051cf15026a) (w 0x28e051808f09b2 0x23c073c53f14f9 0x6200dc0a30036 0xd4c32a81890046)) (q (w 0x482011c2770036 0x23e39b87290876 0x10d478a81210e51 0x3c5404740a39456) (w 0x9dc00d80110032 0x4413b80a30042 0x2422047c0210036 0x8400d80a38022)))) (q (q (q (w 0x28a047c08f1e2a 0x3c5400d81d90042 0x3f7454c40a3811e 0x1cdc00c84ab02ee) (w 0x6404b872707aa 0x1a546ee409784ee 0x262438e8909012e 0x8400d80110e6e)) (q (w 0x3c5413b80a3011e 0x277c0418098811f 0x26d40338817193e 0x1ca448480330246) (w 0x53c4508c291e42 0x8400d8011011e 0x242425580488067 0x44019890903da))) (q (q (w 0x3c5404780210036 0x1262308f748067 0x1184412803f1dc9 0xf1c46680ac807f) (w 0x440dc86f280cf 0x3c5401980210036 0x2c742b888b08067 0x9dc36d8ee10882)) (q (w 0x25e1dd8032811f 0xcc04cc5570fa9 0x1c477140a38042 0x19cc25f8945072a) (w 0x18dc0ee8a2b062a 0x8410f82df1afe 0x1c3a038c82b02ba 0x4452480710006))))) (q (q (q (q (w 0x155c14d80210036 0x35fa001c0330146 0x15c2038cc0d06a6 0x1c3a044c29b0112) (w 0x3964044881d00e2 0x1d9441b80030032 0x25c01982770aae 0x155c42940038146)) (q (w 0xe019800300e3 0x1c3c7ba88110475 0x2bf4668881c8113 0x10d46dc86ed107a) (w 0x1c3c2558f750092 0x642ab829b04ee 0x292413b85570112 0x8400d80110066))) (q (q (w 0xcc03880a30006 0xfe024803e8007 0xcc52480431e61 0xc010801b0022) (w 0x3b7403589bc8093 0x155c6bf814f007e 0x440198a490092 0x28c00180210036)) (q (w 0x22c08387c88007 0x843a284eb0a52 0xbbc00c801b03ba 0x9dc3e585631262) (w 0x6c3ec80030066 0x25c4047403f8042 0x12cc3ec827711e6 0xfc49881d90032)))) (q (q (q (w 0x4413b87a90e3e 0xc01980210036 0x1260b98712807f 0x1ec2038c633078e) (w 0x1eb4177808b033a 0x18cc35380368113 0x12401bc24f078e 0x22401f812509a2)) (q (w 0x8401980030ac6 0x1dc0be40498036 0x29ec0b7809e80ef 0x1c743d68089876a) (w 0x158c010801b0022 0x23e00180490066 0x23c09284d1006d 0xde01f80030066))) (q (q (w 0xdc39b80890ffd 0x6c00885630092 0xde00180330042 0xfe07081b104fd) (w 0x38c02181730e0d 0x8400180370066 0xd3c34240338036 0xdc0a78033156a)) (q (w 0x3c545bc40038006 0xc00d80210022 0xafc23381d48067 0x76a01bc4d5038a) (w 0x98417b81a30a4e 0x5b405b8c3507d6 0x13542ab8d7f02ba 0x840088b79006e)))))) (q (q (q (q (q (w 0xc01984d5024a 0x9f2001c2770036 0x346c37e401191d6 0x372c00185af0042) (w 0x60c0c58c3f0042 0xce00d80030042 0x1a3c2f980231219 0x264c37e40238042)) (q (w 0x93c011858907a2 0x372c26880210f52 0x13cc59b40238042 0x117430588bb0b5a) (w 0x1f540118032806f 0x9dc01081090e3e 0x3e41a980908047 0x1262128d6e8067))) (q (q (w 0x1fe5df807f1ab1 0x35ec3af80170001 0x5443a686df049e 0x10d44db837f1b36) (w 0xcc024807f0003 0x60c01184eb01be 0x645de81090316 0x84001801b031a)) (q (w 0x26dc03f401784ee 0x5c61e80491212 0x4240c58183177a 0x9dc01080030036) (w 0x22651c8a40802f 0x23e00d800301aa 0xc0248a3901a9 0x389400986d88123)))) (q (q (q (w 0xfda009c0190042 0x25e34488150eaa 0x93c67186250262 0x37c6f980910026) (w 0x14a413b808f0032 0xc0c185b509d6 0x15c2051c18b0036 0x6436889b3087a)) (q (w 0x242451c80890092 0x28c38e8c3d0e4e 0x4240c58183002e 0x9dc01080030036) (w 0x26dc1bf86de802f 0xcc01a8049086a 0xd600d800301be 0xd461e80490da1))) (q (q (w 0x60c0c68bbd0032 0xc00d81090316 0x4a051c2770042 0x37cc0488cf50262) (w 0x60c13b8021011e 0x23e0c5801b0006 0x1b440248a39120d 0x28c0478733187a)) (q (w 0x62c00b82970532 0xc00d81090306 0x5e01182770042 0xc19b816302e1) (w 0x1344501808f8036 0x17142fa8d9a8123 0x60428a83530d1e 0x151c05983230a76))))) (q (q (q (q (w 0xc02484250066 0x13ac00040a38036 0x9dc00c80df0036 0x14542a383228003) (w 0x1fc6ac8033016f 0x280c26880a30002 0x5c048801901be 0xc00d81090046)) (q (w 0x35ea019c2770042 0xc2c6cd81510982 0x450685ad022a 0x26c1818937056a) (w 0x37c50180330a2e 0x8c00b80910032 0x84001801b0212 0x31436f400184ee))) (q (q (w 0xd4c2e58435084a 0x2cc191853b0a2a 0x26a019c0df0a8e 0xcc01a8517126e) (w 0x42400082970532 0x8c01080030036 0x24450182770032 0x4bc3564001802e)) (q (w 0x19542448fd7013a 0xce399890906a6 0xca42e580b71989 0xa643688049084a) (w 0x280c0008033052e 0x5c01180030036 0x2efc0408a5c8003 0xce2d783371672)))) (q (q (q (w 0x6c00185af14ca 0x17542018a5c806b 0xcdc59c81150b5a 0x93c2cd895a80ff) (w 0xdac6cd85d501fa 0x2cc29d807f1a72 0x134400d80030a8e 0xcdc64081148103)) (q (w 0x26c18a80d48123 0x1a02051c0030036 0x34e414b8299006e 0x3314059807f0102) (w 0x6c00180350146 0x2ff4296885e806b 0x361c6e9804f0ba6 0x175201bc003186e))) (q (q (w 0x4c0248d87095e 0x155401b40818b5e 0x205c2ea40379be2 0x145409887050147) (w 0x93c01b82970b8e 0xd400c85af0102 0x42401180170002 0x9dc01080030036)) (q (w 0xf544cd8bb28103 0x260401b40b78f62 0x199c34780b7049e 0x6406f84d10302) (w 0x2cc2a3853b068a 0x8c0008017006a 0xde13b80210212 0x233c12883f90b05)))))))) (q (q (q (q (q (q (w 0x198c34888ef0d16 0x1ec405b819907aa 0x172a05bc7410f6a 0x33d2062c42503e6) (w 0x2dc68180c50262 0x14ec1a28037052e 0x13442da85470166 0x401a801901be)) (q (w 0x6c0848023002e 0xde13b80210006 0xd34027885d1031 0xad40628e8f086a) (w 0x366c00983d50652 0x37c00d80030f62 0x1892009c2770032 0x93c67182f3012e))) (q (q (w 0x16d427585290026 0x9dc01a801901be 0x6c001809b0606 0x1041278656812f) (w 0x172c2cd84350026 0xc0c04b82970b8e 0xdc66285170136 0x42401a80190102)) (q (w 0x9dc01080030036 0x400b84d10046 0xdac0c489088027 0x8e01985450bae) (w 0xce04d83151211 0x2cc03f8d030a75 0x8c0198cc50a8e 0x16bc53280488047)))) (q (q (q (w 0x26c6bc83288067 0xde68e853a806b 0x33142a380b3161a 0x1cec3688033006a) (w 0xf54346865b0cca 0x1c9c01180190276 0x5c00080130e3a 0x84001801b0212)) (q (w 0x43c281400184ee 0x3f5c28a830b16c2 0x4242aa87f10caa 0x8413b80030036) (w 0x1ca468a80011056 0x16bc20240018002 0x14fc0f788b30f6e 0x424000850f06de))) (q (q (w 0x6c00182770042 0x4e01080988003 0xc0c684d1011d 0x2eac53740178036) (w 0x1dc33540238a2e 0x242ab8d7f02ba 0x3c5450180170013 0x2246bf40178002)) (q (w 0x73c49b40779e2a 0x1fe28b84fd09f6 0x1bb4711883d0829 0x1ef46e0881d0092) (w 0x5642a2807f0aae 0x64009801b0006 0x3bc457401384ee 0x47429b836b0a2a))))) (q (q (q (q (w 0x6842a38bb309ce 0x9dc03b8013034e 0xc00d80011e2a 0x2ce40484013802e) (w 0x52c2e74077866e 0x155c6bf815d0126 0x206001801b1e2a 0x34e41ca826701d1)) (q (w 0x10d421284bf0a8a 0x1bb40198cc50652 0x1a3432d86730e76 0x1ef440e83d51b86) (w 0x6426885571afe 0xc00d8f150102 0x9dc00080170026 0x11ec09983628113))) (q (q (w 0xfc5d98489097a 0x1a3431586650ce6 0x20741ea8dc30d1e 0x158c3b287bd01d6) (w 0x20400c80890aae 0x9dc00b801309a2 0x3cc40008f150a52 0x364a009c0011e2a)) (q (w 0x314c037811b01ea 0x3c54009850f06de 0x6c00180210002 0x4e02181088003) (w 0xcc61f815b1879 0x3c540c1818b1852 0x8413b8012802f 0xc01080170036)))) (q (q (q (w 0x372200bc0010036 0x280c02880c51766 0x2cc0fe403f8066 0x196c01a8cc50a8e) (w 0xfc783813b0d1a 0x228461480330106 0xc0108f1500c2 0xce00081d10036)) (q (w 0x16bc024806b0ba9 0x5c0098032806b 0x400d82770042 0x47428a83228027) (w 0xd45ee818b0a8e 0x3d9a00bcbbd00fe 0x28e429a85d70096 0xce01a85451856))) (q (q (w 0x8e0118a3900fd 0x8c5ee85570315 0xc13b80170066 0x20ac000800d0036) (w 0xfc61440178026 0x8c0048f148047 0x4006801b0006 0x184a004c0170042)) (q (w 0x2440985571e2a 0x2600987b31056 0x1dc478a85631df1 0x22cc03784051142) (w 0x4004850f0a7e 0x600d80030042 0x24d427383530059 0x6345d9807f177e)))))) (q (q (w 0x5fa004c495177a 0x14145b6835d0706 0x2e005893509ce 0x1714009c51519f1) (w 0x1fc00585af177e 0x1514570400b8602 0x26004800b002f 0x62c5d980130239)) (q (w 0x452004c0090342 0x131c0e785ad1426 0x145c1808975141a 0x2466289c70017) (w 0x424a8bbf04ee 0x12545d980030036 0x138002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1058469070217568311),(1,136355213951031),(3,98967590600839),(4,9187537021628550226102),(5,9187519003931103035561),(6,1761313),(7,579426063720700743885124935727),(8,1544765462204956694),(9,1058466321438498871),(10,5030619481231008661753662960197696),(11,15772426445),(12,14362787926),(13,129208052826167),(14,1117019714067316767),(15,1121523315909451977),(16,1581242),(18,8301899612269288038433),(19,14161666199),(20,128657893703713),(21,1121525514328285298),(23,1040449725315358862),(24,136903090692231),(27,104580791318307591615635538),(28,1085490670330953761),(29,113261911916591),(30,614091105937186063475258540146),(32,846816880043695580120248672326),(34,4746383463504526401794694638403639),(35,6899902037667009937523),(36,136902889349273),(42,131956093378672),(43,72846451641938078321229871),(44,10551893424771143294983),(46,126456051449903),(47,10505658187620803681588654651823965248114730991647),(49,136352328269855),(50,38882373333029080283479604536747155478),(51,40047780603555444514679510182492823584),(52,1085496168158003303),(54,1121522765482541170),(56,560826551642218536300768222385747125461024),(57,14698537099),(58,75264524642100070147293298),(59,75264155648675649896652915),(60,596757829582489428744279113843),(61,113810124955694),(62,5829819724262903169071),(66,128657893220385),(67,9150670557277851033714),(69,132506923524303),(73,75264155648675650097758323),(74,1121523315506356338),(76,131954280759343),(78,4169401060404111015953),(79,614091105937086966686504869935),(80,9187496464489939107954),(81,16376201373),(82,130870426092171431447281670),(83,846825948905777046959218540599),(84,102266796490799),(85,1121528813467705458),(86,7140004938915411448747889822990368),(87,105557411610654),(88,9187491972435854737441),(90,1520415935617376625646042108273414870430166127646421147680),(93,1967609152768158539089066319929359),(94,8892389116448660373618),(95,1121528814138835151),(96,72846082598965263324160031),(97,8855446067260836151329),(98,1121523314499977369),(99,9187564043224971616371),(102,1117016416874373265),(104,1121523862712033394),(107,156547503123621811077211596800599508926496),(108,15100780697),(109,127004801294382),(110,6309498121124226056239),(113,1085496717846233121),(114,41210956511948514344768848051442212979),(115,136905372819570),(118,7084346956007787855919),(120,1121528813870047346),(121,614091105900292572029304561778),(123,72846304040974338255061038),(125,60147638590542702428028950),(128,1121528814138679482),(129,74962293205222907535048912),(130,132504574402717),(131,2687559680957648398105950197089295177001222176),(132,864793395251626031),(133,337600155644457797560260334780218801733746),(134,8892258490609593229343),(136,4685796232328693435870563699007547),(137,16108044335),(138,14228750536),(139,126457663111222),(140,1053921480796266511),(141,7084382987553854324783),(143,16108044444),(145,113809185431598),(146,1085496717980680239),(147,9187564036628506329202),(148,132505043869742),(149,9150670557278186905807),(150,8523413684433464639535),(151,1040445326933696657),(155,1013423726350540945),(158,136905372819637),(159,69823804979453883109654575),(161,75264524642109965081051183),(163,123708950970521),(164,1121528809910419486),(169,136903895785586),(171,75264524642091273382445102),(175,119311441690777),(179,581901642232232713187092971634),(181,26296202859673312393682958),(184,136903896170696),(185,614091105937190549478806806575),(186,8892389109850852245687),(188,8892312533805926981663),(191,123709555343560),(193,1121523315976249390),(194,7084346955458032042031),(199,1121528813467697312),(200,596756922740550760782997201043),(202,98416089710726),(203,124804368777350),(205,321245664175993304749998733597342603427872),(207,99515601338502),(210,9150670557278187036786),(212,995382389537398817),(213,15100985398),(214,1121516715953242166),(219,1040430481513177223),(220,74962293205223455746924659),(221,72846414640361881517416463),(222,8634071641874446803142),(224,1058472921126355058),(225,1044962122310950958),(226,1058472920454586482),(227,72846304022958839898226845),(228,9187518998432672448654),(229,7674777888648294653999),(230,127006882013353),(232,704545),(233,75264524664630714949877807),(236,1058472921126330575),(238,8523328109439380889689),(239,1085494517749325870),(240,8560329705972183736367),(241,1040455772629164078),(243,995415378846400626),(244,86869069389854),(245,123705796829337),(248,75264487762132616812609650),(263,8671010166568365187225),(264,616563963000100890667562369176),(269,131955221250102),(277,864778000075456545),(296,12618090910408166268950),(297,113260301795358),(299,102816485367922),(302,100617327632498),(303,102816350888050),(311,1121516168412774514),(321,1117025214511497416),(325,977397681265098894),(329,14362820694),(353,6711361570),(373,8671010155020405497970),(374,8634116681719548084431),(375,1085496718316462287),(377,4766938253766190357717882698653718),(380,986406528108871734),(384,136904298930380),(386,1085496718316494962),(398,15436882141),(399,123709622419609),(404,1121523315305160857),(411,136903762043084),(417,136903963279560),(419,9150575971789333659800),(420,9187564034978701901902),(423,132506923507916),(434,128658297323616),(438,105563720744993),(439,16174653495),(446,10670751777),(455,1121516718302879858),(481,1121520013012082833),(483,96722957958226299228446752),(487,14832836817),(497,120410953375858),(500,120410684416114),(502,963886882650996851),(505,136905037152437),(530,136903761952921),(540,10551929453568162258958),(562,936862535705043083),(566,14564114486),(571,864778000343957537),(582,75264487744112722690883698),(600,136904903016550),(617,15705333875),(618,129208120270962),(619,15705358563),(620,15436898419),(625,132506386243699),(626,279803768576604373966018437152),(628,9039990090636570853584),(644,5030631862445970836595770831593519),(652,127008157278374),(655,31133418915283602346598425),(661,16108011567),(664,5030631855493097532009655514169375),(668,70730683825120790760251596),(703,98968060395688),(704,1121528813870309583),(709,1121523315909525618),(711,134704335839346),(712,124808731189362),(714,134155586650226),(715,134154512908402),(719,160949132097927575430135726094),(721,16712114290),(724,16443416690),(725,16443154546),(742,136905372663886),(744,9150670557277314531480),(752,8892195421527541555231),(758,1121525515335155826),(759,3449143),(760,3514655),(761,3547423),(763,118211594018951),(769,3383583),(780,136903694680178),(789,3547447),(791,132506923434160),(792,72544072590571531473723507),(801,711649014735487006),(807,1121523315976560841),(809,123709756727410),(810,129207382008015),(813,3514711),(815,132505379938511),(816,3416411),(825,3514721),(831,1085496717980950733),(832,131955221004312),(834,132506252411040),(846,1777873),(862,131957100331066),(864,616566985905080858782836637848),(873,136901546975346),(883,1058472919313989746),(890,1085487371528036553),(904,16711786610),(943,2398324455051618361358),(947,16175038669),(950,14765432946),(952,1121531013564604623),(955,2398324453952576544793),(959,1085495068377948360),(965,131957100052504),(987,9187564043223227007144),(991,65289410679054060817121415),(998,126456722620463),(1014,4340945741489597362302450498011150),(1019,41210936217151951820151936521968410656),(1022,1121525514999611506),(1027,16108044518),(1031,1017933926738837618),(1035,14832697501),(1039,126453501255696),(1042,15100747921),(1050,131956026753114),(1056,1116991675178483832),(1059,8634116681719883628751),(1062,284753715345052498620337020953),(1069,8302021240799134081227),(1078,1058459725644046478),(1083,596758433233301089616807788576),(1088,41210936217157393979016444960349552672),(1089,66495384627767990056058912),(1094,1080983769819889776),(1095,981904030141407378),(1097,16376357064),(1098,75264155635160452833616006),(1101,8043744285425212391538),(1104,1008911880251637793),(1105,842271545871089778),(1113,132506923630800),(1118,136903291977842),(1121,1085491219751624864),(1122,126454440779806),(1129,1040449725382910154),(1134,14698537165),(1138,3383607),(1139,240186664156269352916145717279),(1140,1445686270402805782),(1142,120958292951208),(1143,3449175),(1144,123708950913169),(1146,3383639),(1148,16926990841650492131688462),(1150,136354877866031),(1151,9150593984536427307062),(1156,131955221053470),(1157,1121514518406955189),(1161,981886985562406943),(1162,136904365719666),(1166,136904768684146),(1167,1085494517682217105),(1168,1121528814138654798),(1172,1058470171474780360),(1173,131957100101662),(1175,128656686170142),(1176,113262583087151),(1178,98967590600871),(1179,1121523864255914168),(1180,120410952876146),(1181,132505111175335),(1182,9150670557827942449320),(1185,132505715417264),(1188,1121495274805854322),(1189,128657893621807),(1194,11806208971939372072977),(1203,1121515066552057970),(1205,9150639008432972570679),(1208,1116998272919207993),(1210,1121523865665241272),(1212,9187564045424532250829),(1214,132506923581610),(1218,9187473961886441472114),(1225,14698561693),(1227,14765433011),(1236,1085491220020134095),(1239,123709085573234),(1240,15705161775),(1241,963870386419859479),(1242,1040445326866129038),(1244,120410953302130),(1247,8892371094353368219762),(1248,136904298930290),(1256,9150670557827942711496),(1258,16175161520),(1269,9187532514173114908731),(1271,16711041117),(1272,1085491219147604166),(1275,123709823721632),(1277,977398780709625990),(1281,15772377293),(1283,124259512524914),(1285,1035947225468428422),(1287,6715263390866586460175),(1290,1058460275534569670),(1291,1117015867454496920),(1301,127008090284239),(1304,1040449725517127830),(1311,64382089016960390979043464),(1312,1121523315238363340),(1313,26599578134303431016497166),(1316,131951998918686),(1318,9150512907648506642489),(1319,9187564037178060767346),(1320,990891434562527379),(1325,39881383643388025501506792008601681967),(1327,8855364983772758269967),(1329,8855473083357954695207),(1331,100059182383134),(1336,1117015867252736089),(1337,1121523315976364201),(1340,1121530463808970968),(1341,132506252337312),(1352,124259378307186),(1355,11437373169657520209951),(1362,74961702814824861019668632),(1363,134156191015117),(1365,1121528814205984976),(1368,69823436008529866393845783),(1378,124259109585010),(1379,1121520564580032626),(1380,8634058125577939419334),(1388,596758433233301074223644999712),(1391,16711909490),(1406,1544855626588028984),(1430,1531950),(1431,981902925864427635),(1432,1121528813870317737),(1441,1121528810313162866),(1443,98416425255046),(1444,124259244089458),(1448,124256962101362),(1452,16376537323),(1456,1058466322848489614),(1462,127008761258150),(1468,1058472916629209118),(1469,124257364779122),(1473,14698586226),(1482,134156593627341),(1487,136355281010803),(1497,15772385453),(1501,136904768413877),(1503,16711909557),(1511,131953609793590),(1513,136904768422002),(1515,1121511768487010418),(1517,136903694557298),(1524,11437499272096421175334),(1535,1044962121573064870),(1536,128107534688406),(1537,279794095989347741577211330592),(1540,127008760782983),(1545,8486511180284925698087),(1547,1794261),(1548,1121528813870399654),(1553,71032915262005098922950770),(1556,1008911880251703329),(1558,12617969311018801094687),(1560,2398324453952106733582),(1566,810742502202261534),(1567,864790096045736000),(1570,1058473471284396146),(1571,995415378779332754),(1573,129207784399021),(1592,1121528814205984944),(1602,113260301246494),(1612,7600878300365559554063),(1613,121510733201462),(1617,132505916735669),(1621,1008925627905581208),(1622,75264524637605818181296335),(1632,16175038637),(1634,124806650757288),(1637,129207314825355),(1642,136904365981810),(1649,11437499272096421175318),(1650,1053941280395296874),(1653,15705358383),(1657,86871888322619),(1659,4665484102188652763256395961466894),(1660,15101305032),(1664,9150620988537844391975),(1670,11437373169657520111647),(1675,2398328957001978265617),(1683,1040445877024596103),(1685,1017931725836279922),(1686,14295474290),(1690,1121530463808970936),(1692,129206509478058),(1695,131956831862838),(1710,128656686399546),(1711,16108044494),(1712,15436726319),(1714,15237528551280588808214),(1716,1085497268072161425),(1717,1121528812259319953),(1718,10551893420373096783894),(1719,136903694655641),(1727,16107814959),(1728,1080992568059584543),(1729,8043199300386370977864),(1730,1032478264781824162736613244962),(1735,1523770),(1737,1121528813870317752),(1739,131957100298294),(1741,131955221282874),(1747,1085494517749383337),(1757,1121530463137374361),(1760,1080962878159519856),(1769,981897980947972174),(1776,9187577550176100221080),(1778,284752808613717738307371589657),(1784,1080983769819512863),(1800,1058470170803527819),(1827,128658297012282),(1829,128658297274458),(1832,15705358542),(1856,128658297061440),(1860,128653061382168),(1869,1499182),(1875,128658296782878),(1911,8671010166567827783815),(1912,8265132242503621312545),(1930,1302574),(1931,1121528813870391501),(1936,1008911880251736097),(1949,1121528813870252205),(1969,15827824379233628250182),(1970,1085462078800461854),(1973,16711901397),(1974,9187577559523090202822),(1976,8892393606853006991505),(1991,131953609588783),(1992,1020135437826175646525613670425),(2000,75264524642103368145567896),(2002,12618009843414642122777),(2016,8855148803294063091727),(2019,9150449851754554531870),(2027,14832853192),(2030,9150296712869919252510),(2042,128655745876015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x33e418080490421 0x8e6628bbf094e 0x366c34080d305e5 0x7c2818303106a) (w 0xca400c8cf9039e 0x1dc00589751662 0x9dc00080090602 0x6c00185170026)) (q (w 0x40048023002e 0x8413b801b0006 0x33ca005cbb30013 0x35fc41a8d9b1e2a) (w 0x2c2558cf9003e 0x4c00d80030002 0x1eda000c00906de 0x10946c98329055a))) (q (q (w 0x6c2f680028013 0x201c000c00104ee 0x2e0bd81368007 0x843ea85510fa5) (w 0x23740b840138002 0x6e46e8342802f 0x8400e8f151255 0x1e2a00ec0010006)) (q (w 0x13c03d892b0ebe 0x357c32786310392 0x3614312401f89a6 0x3602011c24f152e) (w 0x1af44958d5f11ba 0x314375402d8002 0x8c14b802d0532 0x13ac2a888330ec2)))) (q (q (q (w 0x7400f80190b6a 0xc00986bd049e 0x7e000892b04ee 0x47c40b801b1be1) (w 0x357c327892b003e 0x4001801d09a6 0x6e14c884c8007 0x40898f150005)) (q (w 0x101c05c83ec8007 0x7e25089930272 0xc000827703e1 0x4089801c8047) (w 0x48c4da80a2805b 0xd614b86d28067 0x1b1c01a89ef0139 0x135c2d180330aa2))) (q (q (w 0x47c00180010046 0x4c01680011abe 0x42a888288027 0x3c5444640138026) (w 0x54c38740338026 0xc01680130066 0x2ba009c0010226 0x162a016c02100c6)) (q (w 0x7401184d71382 0xe00980030002 0xa009c2770211 0x7a001c0010226) (w 0x41461f401d82ca 0x1f4c2ae802c803f 0x1bca011c0210002 0x1cc0f186430322))))) (q (q (q (q (w 0x18c00084d30006 0x2b22016c2770042 0x1d9c02083950606 0xc0e38afd1106) (w 0x44400c81dd1f8e 0x1cdc011800109a6 0x9dc6c7802100c6 0x44978ea7005a)) (q (w 0x2284379802100c6 0x18c394892f0252 0x3c5400080030042 0x26cc6b28f90805b) (w 0x2b642a4831f0da2 0xed408882ed086a 0xc011892f1d4e 0xb46c7800109a6))) (q (q (w 0x18c39b82771f8e 0x29ec49740338042 0x840318033029e 0x3c5401680010006) (w 0x30f41ca81de805b 0xce1b7876d1106 0xcc01ac4a1038d 0x3a9c0ee86f304ee)) (q (w 0x1ca47e3873704a6 0x84031800104ee 0xce78a802d0006 0x3c54450812904a5) (w 0xc01080630066 0x100407b4033805a 0x2b642d585970a92 0x77c21a8c3d11da)))) (q (q (q (w 0x3a9c1da884705da 0xdbc7e3873704a6 0xb4011802100c6 0xc13b80010066) (w 0x29ec129403f9e2a 0x18c0168f15029e 0xcc01f80210006 0x4e0108013005b)) (q (w 0x35c375801d1035 0x114088801901a6 0x1d8413b84d300ca 0x5940658a3e803b) (w 0x64053841d022a 0x75c5ff83030616 0x24ec3b3811b039a 0xe5448f85131b4e))) (q (q (w 0x1db457e888319ca 0xdbc13b801d006a 0x774386884f12d6 0x252c2b187bb109e) (w 0x33ac2ae89b10ac2 0x8c00180010042 0x40428013005a 0x5a4386401d805a)) (q (w 0xb42ae89b114f6 0xc000801d0026 0x1c4448589848027 0x2454050826b132e) (w 0x31419b8fa0803b 0x7842a48b31039e 0x143c27e81d30286 0x1604093826e8047)))))) (q (q (q (q (q (w 0x2fa414b8d34805b 0x13f43db81af0b5e 0x143c1b784d30306 0x6422e86ea8067) (w 0x9dc6718a97019e 0x1e47254035849e 0xd9c02f81310032 0x18a433984bb097e)) (q (w 0x1d844198e47006a 0x157c2e684351ca2 0x135c2588559003a 0x9dc00180130002) (w 0xd678a8148803b 0x4675836f003a 0xd200ec0030026 0x109446e881b0262))) (q (q (w 0x173400e82990dd6 0x391c728855f0ab2 0x3a0467584b106ca 0xc1b780010042) (w 0x447d2401d8026 0x463d986d901a6 0x37943148f630dc5 0xcdc00c80110066)) (q (w 0x224c3bf83f30a92 0x10d41988297055a 0x1edc2d78a791a6a 0x13ec0e181af0606) (w 0x9dc26984fd0046 0x4c287836f0002 0x3ec7b640118006 0x1c741ca83cf01be)))) (q (q (q (w 0x160478a80750032 0x1ecc6ae855d0252 0x413b80210f76 0x4448e84350b46) (w 0xc009801d0a1e 0x10043bf8a4e8067 0x9340d788bd0a32 0xa5c48e8a971a1a)) (q (w 0xb400c850f17a6 0x120c6c1403584ee 0xfd4193848906ce 0x107425d84bf07a2) (w 0x196c3398131185a 0x3d9406f80350c52 0x10d42da836f1e2a 0xb400c89eb123a))) (q (q (w 0x44000803304ee 0x4c001801d0a1e 0x247d28e88807f 0x1dfc3198b9511ea) (w 0x140c28c82df0606 0x168c1b781af0402 0x143c5e98297123a 0x10613b802d0032)) (q (w 0x1bac5a182ad1291 0x9f413c80d3049a 0x1b1a021c29706de 0x18cc16f8955001e) (w 0x1f4c020804311ca 0x27ac01f855d1362 0xa5c019802d0032 0x74287801117a6))))) (q (q (q (q (w 0xc00082770042 0x6c375400f8026 0x11542348e4b0032 0x15640348435195a) (w 0x3a042588e471ca2 0xc00082770042 0x28200dc00f0026 0x6c0558915132e)) (q (w 0xc000827709ae 0x1b0200dc00f0026 0x143c78b83010012 0x9dc010800f0036) (w 0x3e009800306de 0x401485590961 0x63a00dc00f0026 0x4c001801b063a))) (q (q (w 0x27ea00dc00f029e 0x13ec53d868501b6 0x134c00884fd0046 0x340a7800104ee) (w 0x4c00d850f001e 0x1dfc5ca40118006 0x3c54614401d85ea 0x740048301010a)) (q (w 0x143c00885a3123a 0xdbc009800f0036 0x600180010042 0x18c0008e9b0e35) (w 0x3e78a80038042 0x4674d80011a7d 0x1952009c0270919 0x193c00b401b9936)))) (q (q (q (w 0x1c6c489801b09a6 0x3a6c0008011001e 0xbd40e4401b9e2a 0x17b46cb401d9482) (w 0x400780110036 0x40d5400f9d36 0x423685cc8023 0x3c1ba802100c6)) (q (w 0x3e74d800114ce 0x2314007401b8a56 0x172014c02100c6 0xa416b800f0002) (w 0x5d40cd80b48053 0xa4c1ba81250a7e 0x1ccc39481dd05de 0x1c6c2948b790aae))) (q (q (w 0x400784eb0e2a 0x8403180290e6e 0x4072871a8067 0x84031802916f2) (w 0x3c2ab8733007f 0xce019802100c6 0xcc020c55d0e61 0xce0108063001e)) (q (w 0x11da021c557001d 0x53c0a3822b0016 0x1ccc07180328017 0xfc01080630086) (w 0x8403180430e66 0x84031800f0082 0x402187a28067 0x116019803f85ae))))))) (q (q (q (q (q (q (w 0xa4c04581070f2d 0x13ac1ba846d1456 0xa40ee873d0a52 0x492025c0010f4e) (w 0xa4007804b09aa 0xa602280010f32 0xa601482d70065 0x43d0855d001d)) (q (w 0xcc16b8029008b 0xdf401982d70022 0x3a008c0010066 0x4bc03e40298152) (w 0xd4c32a8fd716c2 0x225406e403380e6 0x2904049834d1a72 0x10c446404b8066))) (q (q (w 0xa4018800f0066 0x2b7a00dc01b0022 0xfa445e4043988e 0x6542ca405184ba) (w 0xc40398051032e 0x6c08940518b46 0x136405f801b801e 0x3e0078ceb0022)) (q (w 0x306427d8287126d 0x143c04588dd09a6 0xdd44bc892080bf 0x3cec3b885da80c3) (w 0x306453989350a96 0x1bd43bf806109a6 0xdd41a48bbb00be 0x8401485810a1e)))) (q (q (q (w 0x3e008801b001e 0x17e00881010035 0x282c527865f0379 0x17c26b8cd51522) (w 0x841a480510dea 0x44014803106ea 0xa2018c00f0036 0x4400d803101e2)) (q (w 0x234076400f801e 0xa601f800e8037 0x1e82008c1010021 0x4402240318aba) (w 0x3e00782d70052 0x3c0008e9b0435 0x45a008c00f1afe 0xa014c00f0002))) (q (q (w 0x18c00787230ac6 0x3a6c01440038042 0x55a014c00f1ac2 0x4400080211d36) (w 0x24845018dd28043 0x8400889b10ac6 0xe00780030052 0x52448e869d1e75)) (q (w 0x3c5400140118a1e 0x84007803a8043 0x600182d70002 0x2001c04319a9) (w 0x2cb4000400f8576 0xa616380008043 0x201fc2570001 0x228c000404583ca))))) (q (q (q (q (w 0x17e160800080a3 0x2031c2cf0001 0x97c000406585a6 0x1ae563800080d3) (w 0x2037cbd70001 0x3c161407596f6 0x1e6708800080ef 0x203dcc4b0001)) (q (w 0x3c052407d9a56 0x60238000801f 0x343400780591499 0x2a007c0df0c56) (w 0x14ac010400b8052 0x11c29f8b9e808f 0x358202cc02119d6 0x1646758021017e))) (q (q (w 0x16602384d90042 0x16203fcceb0041 0x21da040c047027a 0xa0c0c2859b078a) (w 0x25f429f89d516b2 0x1f4404088490536 0x1640d184d90042 0x842b08029008e)) (q (w 0x84675802100ba 0xe425581a880bb 0x9d44fb8ef08073 0xa401c85d51946) (w 0xe602e814f00b2 0x9f202cc0210a56 0x33c14c8c310402 0x23c4473882880bb)))) (q (q (q (w 0xc54375896b0032 0x4643e987770046 0x80c4d881130376 0x164010855d040a) (w 0x4fa040c02909a6 0x44c01040839812 0x64041802e8113 0x167c06780df0dd6)) (q (w 0x15744d887d312d6 0x20404480230052 0x10426980590042 0x10601080310042) (w 0x3f72040cc850041 0xed404f8ad911e2 0xbbc39280ad0e52 0x14fc014871f0042))) (q (q (w 0xf1c31b86730102 0xdbc0a48f651f8e 0x16402080290e3e 0xce77780328103) (w 0x20601080811491 0x158c01481b90e01 0x20e02080590042 0x31c406384e301d9)) (q (w 0xdbc29f80830046 0x16402080290042 0x2011c0211afe 0x1241948dc1008a) (w 0x82000c055084a 0x280c59740499afe 0x8400e8a410096 0xa404c8020803b)))))) (q (q (q (q (q (w 0x15600e80610097 0xda000ca030001 0x1145d985470912 0x10d46b783291b82) (w 0x440e83d504a2 0x23bc2ab805d0dda 0x181430386610bde 0x6406f80210872)) (q (w 0xa5c473882a8003 0x1ddc37680c5104a 0x3f0443682050406 0x154000804f0aae) (w 0x8400e801900c2 0x8c04080590082 0x28541d680dc8003 0x57c1078b2f1a72))) (q (q (w 0xa40108015005e 0xc5402081d90002 0x5601180591456 0x5400ec5570a61) (w 0x164020802105de 0x5600080230102 0xbe1da8825013d 0x110421d86db0f96)) (q (w 0x1bf201bc7d90042 0x1adc48f8d69003e 0xf5401b8a4300a6 0xdbc29f808b0f92) (w 0x10401480210096 0x37c000802300b2 0x7e04080150032 0x4011801d0041)))) (q (q (q (w 0x1c200ec01f0102 0xde01484390c06 0x210408a85b116b1 0x1b34436891f1ad2) (w 0x23a41e340458a7e 0x14c10280450536 0x741b78037009e 0x5400c80df003e)) (q (w 0x8404080230002 0x82000c0590082 0x3e3a00ac0010076 0x8400a83750692) (w 0x76014800108da 0x13a200fc5570041 0x290c47f8b59076a 0x66a011ca2b0032))) (q (q (w 0x6439e879911fe 0x8c558802f006f 0x14fc045879707aa 0x13ac010801f0f46) (w 0x1c6c02080290a52 0x28ac00c8375003a 0x42368059002a 0x35a40bf80368047)) (q (w 0x7c3d1853f0772 0x13c50780330f2e 0x541ba8a2b0046 0x4236871b003a) (w 0x13ac01080410a52 0x14bc02f400180b2 0x1f4c4b5859e802b 0x25ac473401d8aba))))) (q (q (q (q (w 0xbe1ab80788047 0x82000c0630001 0x432019c0291262 0x12401982dd0ac6) (w 0x17a019c0010042 0x155c06140378a66 0xa400080210077 0x400580328083)) (q (w 0x29440cf400b8082 0x243db846506e6 0x349c6b58aab1e76 0x5cc04240098772) (w 0x3c8461480090042 0x2c0a780330bc2 0x18c00580390002 0x30b4031846c8013))) (q (q (w 0xd1423d866311de 0xcc40bc89f107aa 0x2a9421a8489092e 0x230c05884cb08ee) (w 0x17841dc80090182 0x40e8800d029e 0x601480330016 0x4395871500ed)) (q (w 0x164402f400180ca 0x23e45e787ec8013 0x934028804d009e 0xa5c296852f00be) (w 0x24242d18de10ba6 0x1b461489b30ffa 0x121a005c0010bda 0x174c296852f0012)))) (q (q (q (w 0x1b5a004c0010b46 0x23e467b87990a3e 0x2f6c21a8a5b00b6 0x175414b82b70912) (w 0x8448485a31bc2 0x1bc61480191366 0x1b400088bd049a 0x10a006c0010bda)) (q (w 0x2c002800d0012 0x42f687fd00da 0x174c01f8014800b 0x168c30c8bdb056e) (w 0x32ac1a740098ffa 0x17b40368009000a 0xc02002c00100c6 0x18c0048005154e))) (q (q (w 0x1f2002c0010b46 0x332c07f8b47006e 0x41f189b91272 0x1354187812c8013) (w 0x45429580010042 0x17542eb85a90a8a 0x40f380010042 0x71429540098012)) (q (w 0x2600080210012 0x17cc0078c990289 0x6bc181841d0cba 0x13545bc8c23025a) (w 0x2e00c80010042 0x297c3d18a6302d5 0x14243fb84e50e66 0x3661489711102)))))))) (q (q (q (q (q (q (w 0x1a646b685bf0ffd 0x107432e88f50be6 0x311437385070606 0x1d403d8007037e) (w 0x3426a8b790016 0x2400c89b314e2 0x144b880010042 0x401e40059852)) (q (w 0x418280bc800f 0x1601080051ac2 0x7045c1865302cd 0x146b080098002) (w 0x34b406640058042 0x2e000836d0456 0x844d880630009 0x8ac1e1800a800b))) (q (q (w 0x82005c14f06da 0x194002400d9362 0x2db40db812c800b 0x2b1403d89290616) (w 0x18c01084d516a2 0xc64175400f8002 0xbc03d80510afe 0x426a800f00ea)) (q (w 0x560028047001f 0x3002017c00101cd 0x27444598103004e 0x3c017812b0a7e) (w 0x1e9c68087768067 0x14fc3178ad90432 0x1ca40338736806f 0x207a01cc53f0e36)))) (q (q (q (w 0x2b6201bc0370772 0xdc37886a90772 0x29c43e680391a2e 0x25c44d980190a7e) (w 0x3dc42558186806f 0xed453d89a913a2 0xcc03085d1006e 0x8400780150a7e)) (q (w 0x22400ac00500c6 0xf67fa8020806f 0x32c0f481bb0b3d 0x8417c83e31462) (w 0x14e418a800100c6 0x25c400a8a17007a 0x28ac34e80630b02 0xd8201fc005006e))) (q (q (w 0xfc423885b0ece 0xc5434e88d30396 0x1400a80211456 0x10840de403f806e) (w 0xd2456f8cd5071e 0x45a4865f06ea 0x42c2fb80508083 0x3cc03983e3101e)) (q (w 0x2d2403e865f0082 0x401b803f09ae 0xa2a01fc015000a 0x10740278303182e) (w 0x18a42f8865b028a 0xd42364041886a 0x18c00c80630082 0x2b7a01ac001000a))))) (q (q (q (q (w 0x4401a86f50efe 0xfc4d983490a1e 0xdc000837500c6 0x5401e4035800a) (w 0x167c10180ba8083 0x8401880211296 0x8402081e900c6 0x25c44d98019002a)) (q (w 0x4031803f006a 0xa2c0e6801a8083 0xd1c17b830b1286 0x29ec42382ed1982) (w 0x8401a8041135e 0x1401f80150002 0x8400a8ceb006e 0x140058c28800b))) (q (q (w 0x82002c02900ca 0x13c47c400b9ac2 0x11f42e4838d052e 0x12200ac24d0b1e) (w 0x15c08a401b801e 0x135450380210cfe 0xd6031801b0002 0xae00280010055)) (q (w 0x2a01bc035008d 0xd601b808b006a 0xde39e879b00ed 0x6e010801b0a55) (w 0xfe000800f0179 0x8401a801b0f9a 0x10e01f800a8083 0x19cc68680ad1825)))) (q (q (q (w 0xf1c319863711ca 0x23f401b853f0536 0x10402180330032 0xbc01a803f0042) (w 0xcc00340378036 0x1c7c7e380390032 0xd4017803f006e 0xaa003c0630036)) (q (w 0x6e003800508d2 0x24f2004c00f0011 0x8429f808701da 0x2400288250002) (w 0x12545d98009008e 0x14aa004c01b000e 0x40e08021034a 0x1e00380090036))) (q (q (w 0x1c01080e30075 0x1c0a7836d03d6 0x404a4007800a 0xce400a4009800a) (w 0x24e400c400f923a 0x3a00ac0cb01be 0x14423585d5061a 0x168c0028073002e)) (q (w 0x335400a800b0002 0x2426b8001122a 0x40d64009800e 0x1c04440098012) (w 0xdbc6dd889a8017 0x143c06885a3005a 0x2400580050002 0x1174009826e801f)))))) (q (q (q (q (w 0x245466a80690006 0x135c001c0050002 0x4e0038009001e 0x259c034845d111d) (w 0x141b7891519aa 0x135c009800100d6 0x260048007001e 0x2400380310041)) (q (w 0x2400f87328013 0x3e00480010022 0x11ac3df82971805 0x9c32180c9002e) (w 0x3dac0a9824d00d2 0xc48a8cd500e6 0x1ac38f80051212 0x6cc000800709ae))) (q (q (w 0xe39980210e5e 0x3c001836f0291 0x26fa001c0090e36 0xf2004ca2b08a2) (w 0x1c006400f800e 0x40048004801b 0x8a004c00b001a 0x15744a582050406)) (q (w 0x2400c80df003a 0xc0038021001e 0xe00380210062 0x7a4001800700fd) (w 0xe03180010042 0xc00380850041 0x4234858a8007 0x364002400b800a)))) (q (q (w 0x37c08c801c801b 0x1c01080090032 0xc0058005104a 0x33ac001800d0df2) (w 0x840f480070042 0x53c01240018002 0x18c00180050002 0x2900ca)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h95 h97 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4114,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u55 Z1136 55),(R u98 Z2145 98),Z3439⟩,⟨Z350,(R u95 Z1368 95),(R (R Z2324 u77 77) u111 111),Z3799⟩,⟨Z560,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123),(R Z3949 u14 14)⟩,⟨Z821,(R Z1980 u47 47),Z2922,Z4027⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1202,Z2198,Z3560⟩,⟨(R u1 Z414 1),Z1424,(R u126 Z2365 126),Z3866⟩,⟨Z612,(R Z1795 u97 97),Z2695,Z3967⟩,⟨(R u82 Z906 82),Z2026,(R (R Z2991 u26 26) u62 62),Z4045⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4150,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1228,Z2233,Z3635⟩,⟨Z492,(R (R (R Z1498 u77 77) u94 94) u125 125),Z2472,Z3909⟩,⟨Z724,(R u98 Z1841 98),Z2782,Z3985⟩,⟨Z961,Z2054,Z3111,Z4063⟩⟩,⟨⟨Z329,Z1282,Z2262,Z3735⟩,⟨Z532,(R u95 Z1637 95),(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z796,(R Z1903 u97 97),(R u63 (R u55 Z2824 55) 63),Z4007⟩,⟨Z1053,Z2100,Z3319,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1158,(R u98 Z2154 98),Z3464⟩,⟨Z372,(R u95 Z1373 95),Z2329,Z3835⟩,⟨Z584,Z1777,Z2652,(R Z3954 u14 14)⟩,⟨Z828,Z1997,(R (R Z2938 u59 59) u61 61),Z4031⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨(R u65 Z434 65),Z1432,Z2370,Z3895⟩,⟨Z616,(R u34 Z1802 34),Z2700,Z3972⟩,⟨(R u82 Z912 82),Z2039,(R u126 Z2997 126),Z4050⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4156,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1232,Z2242,Z3642⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1586 95) 127),(R (R Z2484 u111 111) u128 128),Z3914⟩,⟨(R u95 Z758 95),(R Z1875 u5 5),(R u126 Z2793 126),Z3989⟩,⟨Z966,Z2058,(R (R Z3120 u123 123) u128 128),Z4069⟩⟩,⟨⟨Z333,Z1287,Z2268,Z3745⟩,⟨Z543,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z807,(R u98 Z1932 98),(R u55 Z2866 55),Z4011⟩,⟨Z1063,Z2109,Z3325,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R u95 Z1166 95),(R u98 Z2161 98),Z3489⟩,⟨Z399,Z1381,Z2356,Z3847⟩,⟨Z594,Z1781,Z2679,(R Z3958 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2009 u111 111) u119 119),Z2958,Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R (R Z2221 u111 111) u123 123),Z3613⟩,⟨(R u65 Z447 65),Z1438,Z2377,Z3900⟩,⟨(R u13 Z634 13),(R u98 Z1827 98),Z2736,Z3976⟩,⟨Z934,Z2043,(R u126 Z3010 126),Z4055⟩⟩,⟨⟨⟨Z305,Z4162,Z305,Z305⟩,(R Z1256 u26 26),Z2253,Z3670⟩,⟨Z519,(R u127 (R u95 Z1594 95) 127),Z2488,Z3919⟩,⟨Z782,Z1886,(R u63 (R u55 Z2808 55) 63),Z3995⟩,⟨(R u82 Z999 82),Z2064,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4073⟩⟩,⟨⟨Z341,(R u82 Z1328 82),Z2272,Z3760⟩,⟨Z547,(R u34 Z1719 34),(R u55 Z2607 55),Z3938⟩,⟨Z813,(R u98 Z1943 98),Z2901,Z4018⟩,⟨Z1070,(R Z2116 u97 97),Z3337,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨Z404,Z1400,(R u126 Z2361 126),Z3858⟩,⟨Z604,Z1791,Z2690,Z3963⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2016,(R (R Z2964 u123 123) u125 125),Z4041⟩⟩,⟨⟨⟨Z176,Z4146,Z176,Z176⟩,Z1224,Z2228,Z3619⟩,⟨Z486,Z1442,(R (R Z2456 u47 47) u64 64),Z3904⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1837 98),(R Z2749 u119 119),Z3981⟩,⟨Z950,Z2047,(R (R Z3092 u59 59) u64 64),Z4059⟩⟩,⟨⟨Z318,Z1271,Z2257,Z3719⟩,⟨Z528,(R u127 (R u95 Z1599 95) 127),(R Z2538 u97 97),Z3924⟩,⟨Z786,Z1898,(R u63 (R u55 Z2817 55) 63),Z3999⟩,⟨(R u82 Z1009 82),Z2093,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4077⟩⟩,⟨⟨Z345,(R (R Z1363 u31 31) u59 59),Z2276,Z3765⟩,⟨Z556,(R u98 Z1737 98),Z2636,(R Z3944 u14 14)⟩,⟨Z817,(R u55 Z1964 55),(R (R Z2909 u119 119) u128 128),Z4023⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3417,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4115,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u55 Z1139 55),(R u98 Z2148 98),Z3460⟩,⟨Z351,Z1369,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3823⟩,⟨Z562,Z1746,(R (R Z2645 u119 119) u123 123),(R Z3950 u14 14)⟩,⟨Z822,Z1985,(R (R Z2933 u59 59) u61 61),Z4028⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1210,Z2200,Z3572⟩,⟨(R u13 (R u1 Z417 1) 13),Z1427,(R u126 Z2367 126),Z3868⟩,⟨Z613,(R Z1796 u97 97),Z2696,Z3969⟩,⟨(R u82 Z907 82),Z2028,(R u126 Z2992 126),Z4046⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4153,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1229,Z2235,Z3637⟩,⟨Z497,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2476,Z3911⟩,⟨(R u13 Z725 13),Z1850,Z2783,Z3986⟩,⟨Z962,Z2055,Z3112,Z4065⟩⟩,⟨⟨Z330,Z1283,Z2265,Z3737⟩,⟨Z539,(R u95 Z1640 95),(R u98 (R u82 Z2577 82) 98),Z3930⟩,⟨Z797,Z1905,(R u63 (R u55 Z2826 55) 63),Z4008⟩,⟨Z1057,Z2102,Z3320,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4119,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1160 95),(R u98 Z2157 98),Z3465⟩,⟨Z384,Z1375,Z2330,Z3837⟩,⟨Z588,Z1778,Z2664,(R Z3955 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),Z2946,Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R Z2218 u111 111),Z3579⟩,⟨(R u65 Z440 65),Z1433,(R u126 Z2371 126),(R Z3896 u14 14)⟩,⟨Z617,(R u34 Z1811 34),(R u55 Z2712 55),Z3973⟩,⟨(R u82 Z914 82),Z2040,(R u126 Z2998 126),Z4051⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1233,Z2243,Z3644⟩,⟨Z512,(R u127 (R u95 Z1588 95) 127),(R (R Z2485 u111 111) u128 128),Z3915⟩,⟨(R u95 Z767 95),Z1880,(R u126 Z2794 126),Z3991⟩,⟨Z967,Z2059,(R (R Z3122 u123 123) u128 128),Z4070⟩⟩,⟨⟨Z334,(R u82 Z1316 82),Z2269,Z3756⟩,⟨Z544,(R u34 (R u1 Z1668 1) 34),Z2594,Z3935⟩,⟨Z808,(R u98 Z1936 98),(R u55 Z2869 55),Z4012⟩,⟨Z1064,(R Z2112 u97 97),Z3327,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4124,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u95 Z1169 95),(R u98 Z2163 98),Z3491⟩,⟨(R Z400 u70 70),(R u95 Z1384 95),Z2357,Z3848⟩,⟨Z595,Z1782,Z2680,(R Z3959 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2010 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z4038⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,Z1218,(R (R Z2222 u111 111) u123 123),Z3614⟩,⟨(R u65 Z452 65),Z1439,Z2435,Z3901⟩,⟨(R u13 Z637 13),(R u98 Z1828 98),Z2745,Z3977⟩,⟨Z935,Z2044,Z3015,Z4056⟩⟩,⟨⟨⟨Z308,Z4163,Z308,Z308⟩,(R Z1260 u26 26),Z2254,Z3684⟩,⟨Z522,(R u127 (R u95 Z1595 95) 127),Z2511,Z3921⟩,⟨Z783,Z1892,(R u63 (R u55 Z2811 55) 63),Z3996⟩,⟨(R u82 Z1000 82),Z2067,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4074⟩⟩,⟨⟨Z342,(R u82 Z1329 82),Z2273,Z3762⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),Z2623,(R Z3940 u14 14)⟩,⟨Z814,(R u98 Z1948 98),Z2904,Z4019⟩,⟨Z1074,Z2117,Z3339,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨(R Z405 u70 70),Z1401,Z2362,Z3860⟩,⟨Z605,Z1792,Z2691,Z3964⟩,⟨(R u82 Z901 82),Z2019,Z2965,Z4042⟩⟩,⟨⟨⟨Z184,Z4147,Z184,Z184⟩,Z1225,Z2229,Z3620⟩,⟨Z488,Z1447,(R (R Z2458 u47 47) u64 64),Z3906⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1838 98),(R (R Z2750 u119 119) u125 125),Z3982⟩,⟨Z951,Z2051,(R (R Z3093 u59 59) u64 64),Z4060⟩⟩,⟨⟨Z320,Z1274,Z2258,Z3722⟩,⟨Z529,(R u95 Z1600 95),(R Z2539 u97 97),Z3925⟩,⟨Z787,(R Z1899 u97 97),(R u63 (R u55 Z2820 55) 63),Z4000⟩,⟨(R u82 Z1010 82),Z2094,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4079⟩⟩,⟨⟨Z346,(R (R Z1364 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3773⟩,⟨Z557,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),(R Z3945 u14 14)⟩,⟨Z818,(R u55 Z1968 55),(R (R Z2910 u119 119) u128 128),Z4024⟩,⟨(R u82 Z1115 82),(R u34 Z2134 34),Z3432,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u55 Z1148 55),(R u98 Z2151 98),Z3462⟩,⟨Z352,Z1370,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3830⟩,⟨Z564,Z1763,(R (R Z2646 u119 119) u123 123),(R Z3951 u14 14)⟩,⟨Z823,Z1988,(R (R Z2934 u59 59) u61 61),Z4029⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1211,Z2205,Z3574⟩,⟨(R u13 (R u1 Z423 1) 13),Z1429,Z2368,Z3875⟩,⟨Z614,Z1799,Z2697,Z3970⟩,⟨(R u82 Z909 82),Z2029,Z2994,Z4047⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4154,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1230,Z2239,Z3639⟩,⟨Z498,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z2479,Z3912⟩,⟨(R (R Z749 u31 31) u47 47),Z1852,(R u126 Z2787 126),Z3987⟩,⟨Z963,Z2056,(R (R Z3118 u123 123) u128 128),Z4067⟩⟩,⟨⟨Z331,Z1285,Z2266,Z3739⟩,⟨Z541,(R (R Z1658 u94 94) u128 128),(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨Z804,(R u34 Z1906 34),Z2859,Z4009⟩,⟨Z1058,Z2103,Z3321,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,(R u98 Z2158 98),Z3467⟩,⟨Z387,(R u95 Z1378 95),Z2331,Z3840⟩,⟨Z590,Z1779,(R Z2670 u20 20),(R Z3956 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2006 u111 111),Z2947,Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R (R Z2219 u111 111) u123 123),Z3601⟩,⟨(R u65 Z441 65),Z1436,(R u126 Z2374 126),Z3897⟩,⟨(R u13 Z630 13),(R u34 Z1812 34),Z2732,Z3974⟩,⟨(R u82 (R Z916 u66 66) 82),Z2041,(R u126 Z3003 126),Z4053⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4159,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,Z1235,Z2250,Z3651⟩,⟨Z513,(R u127 (R u95 Z1589 95) 127),(R (R Z2486 u111 111) u128 128),Z3916⟩,⟨(R (R Z772 u77 77) u111 111),Z1881,Z2795,Z3993⟩,⟨(R u82 Z997 82),Z2060,(R Z3123 u128 128),Z4071⟩⟩,⟨⟨Z335,(R u82 Z1322 82),Z2270,Z3758⟩,⟨Z545,(R u34 (R u1 Z1669 1) 34),(R u55 Z2601 55),Z3936⟩,⟨Z810,(R u98 Z1937 98),Z2897,Z4014⟩,⟨Z1065,(R Z2114 u97 97),Z3328,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4125,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1172 95),Z2166,Z3493⟩,⟨(R Z401 u70 70),(R Z1391 u123 123),(R u126 Z2358 126),Z3849⟩,⟨Z597,Z1789,Z2681,Z3961⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,(R (R Z2960 u123 123) u125 125),Z4039⟩⟩,⟨⟨⟨Z159,Z4144,Z159,Z159⟩,Z1222,Z2223,Z3616⟩,⟨(R Z455 u77 77),Z1440,Z2446,Z3902⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3978⟩,⟨Z937,Z2045,Z3071,Z4057⟩⟩,⟨⟨⟨Z309,Z4165,Z309,Z309⟩,Z1265,Z2255,Z3716⟩,⟨Z524,(R u127 (R u95 Z1597 95) 127),Z2525,Z3922⟩,⟨Z784,Z1893,(R u63 (R u55 Z2814 55) 63),Z3997⟩,⟨(R u82 Z1007 82),Z2076,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4075⟩⟩,⟨⟨Z343,(R u82 Z1334 82),Z2274,Z3763⟩,⟨Z551,(R u98 Z1735 98),Z2624,(R Z3942 u14 14)⟩,⟨Z815,Z1958,(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨Z1075,(R u34 Z2122 34),Z3341,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R (R Z2195 u47 47) u59 59),Z3500⟩,⟨Z406,Z1404,(R u126 Z2363 126),Z3861⟩,⟨Z607,(R Z1793 u97 97),Z2692,Z3965⟩,⟨(R u82 Z902 82),Z2020,Z2968,Z4043⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,Z1226,Z2230,Z3632⟩,⟨Z489,(R u30 (R u13 Z1453 13) 30),(R (R Z2459 u47 47) u64 64),Z3907⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨Z952,Z2052,(R (R Z3094 u59 59) u64 64),Z4061⟩⟩,⟨⟨(R Z323 u5 5),Z1277,Z2259,Z3724⟩,⟨Z530,Z1606,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z794,(R Z1900 u97 97),(R u63 (R u55 Z2821 55) 63),Z4004⟩,⟨(R u82 Z1011 82),Z2096,Z3317,Z4081⟩⟩,⟨⟨Z347,(R (R Z1366 u31 31) u59 59),Z2307,Z3774⟩,⟨Z558,(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),(R Z3946 u14 14)⟩,⟨Z819,(R u55 Z1970 55),(R Z2911 u128 128),Z4025⟩,⟨(R (R Z1126 u70 70) u94 94),(R u34 Z2135 34),Z3434,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u95 Z1157 95),(R u98 Z2152 98),Z3463⟩,⟨Z363,(R u95 Z1372 95),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3833⟩,⟨Z565,Z1769,Z2647,(R Z3952 u14 14)⟩,⟨Z824,Z1991,(R (R Z2935 u59 59) u61 61),Z4030⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4135,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1212,Z2211,Z3575⟩,⟨(R u13 (R u1 Z424 1) 13),Z1430,(R u126 Z2369 126),Z3881⟩,⟨Z615,(R u34 Z1800 34),Z2699,Z3971⟩,⟨(R u82 Z910 82),Z2031,Z2995,Z4048⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4155,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1231,Z2240,Z3641⟩,⟨(R Z509 u66 66),(R u127 (R u95 Z1583 95) 127),(R (R Z2482 u111 111) u128 128),Z3913⟩,⟨(R u95 Z756 95),Z1854,(R u126 Z2788 126),Z3988⟩,⟨Z964,Z2057,(R (R Z3119 u123 123) u128 128),Z4068⟩⟩,⟨⟨Z332,Z1286,Z2267,Z3741⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z805,(R u34 Z1916 34),(R u55 Z2865 55),Z4010⟩,⟨Z1059,Z2106,Z3322,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4121,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u95 Z1163 95),(R u98 Z2160 98),Z3488⟩,⟨Z396,(R u95 Z1379 95),(R (R Z2354 u14 14) u62 62),Z3841⟩,⟨Z593,Z1780,Z2678,(R Z3957 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2008 u111 111) u119 119),Z2948,Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R Z2220 u123 123),Z3602⟩,⟨(R u65 Z446 65),Z1437,(R u126 Z2375 126),Z3899⟩,⟨(R u13 Z631 13),(R u98 Z1826 98),Z2733,Z3975⟩,⟨Z917,Z2042,(R u126 Z3004 126),Z4054⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,Z1248,Z2252,Z3661⟩,⟨Z518,(R u127 (R u95 Z1592 95) 127),(R Z2487 u128 128),(R Z3918 u14 14)⟩,⟨Z777,Z1882,Z2802,Z3994⟩,⟨(R u82 Z998 82),Z2063,(R u126 Z3220 126),Z4072⟩⟩,⟨⟨Z336,(R u82 Z1323 82),Z2271,Z3759⟩,⟨Z546,(R u34 Z1714 34),(R u55 Z2606 55),Z3937⟩,⟨Z812,(R u98 Z1942 98),Z2898,Z4017⟩,⟨Z1069,(R Z2115 u97 97),Z3333,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4126,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1178 u119 119),Z2170,Z3495⟩,⟨(R Z403 u70 70),Z1394,Z2359,Z3854⟩,⟨Z598,Z1790,Z2682,Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),Z2013,(R (R Z2961 u123 123) u125 125),Z4040⟩⟩,⟨⟨⟨Z172,Z4145,Z172,Z172⟩,Z1223,Z2224,Z3618⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z1441,Z2448,Z3903⟩,⟨(R (R Z719 u70 70) u77 77),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3979⟩,⟨(R Z940 u20 20),Z2046,Z3087,Z4058⟩⟩,⟨⟨Z310,Z1268,Z2256,Z3718⟩,⟨Z525,(R u127 (R u95 Z1598 95) 127),(R Z2537 u97 97),Z3923⟩,⟨Z785,Z1894,(R u63 (R u55 Z2815 55) 63),Z3998⟩,⟨(R u82 Z1008 82),Z2091,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4076⟩⟩,⟨⟨Z344,Z1341,Z2275,Z3764⟩,⟨Z554,(R u98 Z1736 98),Z2630,(R Z3943 u14 14)⟩,⟨Z816,(R u55 Z1961 55),(R (R Z2907 u119 119) u128 128),Z4022⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3385,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1192,(R (R Z2196 u47 47) u59 59),Z3505⟩,⟨(R u13 (R u1 Z411 1) 13),Z1413,Z2364,Z3864⟩,⟨Z608,(R Z1794 u97 97),Z2693,Z3966⟩,⟨(R u82 Z903 82),Z2025,(R (R Z2990 u26 26) u62 62),Z4044⟩⟩,⟨⟨⟨Z187,Z4149,Z187,Z187⟩,Z1227,Z2231,Z3633⟩,⟨Z491,(R u95 Z1484 95),(R (R Z2460 u47 47) u64 64),Z3908⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1840 98),(R u126 Z2781 126),Z3984⟩,⟨Z953,Z2053,(R (R Z3096 u59 59) u64 64),Z4062⟩⟩,⟨⟨Z328,Z1280,Z2261,Z3733⟩,⟨Z531,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z795,(R Z1901 u97 97),(R u63 (R u55 Z2823 55) 63),Z4006⟩,⟨(R u82 Z1012 82),Z2097,Z3318,Z4083⟩⟩,⟨⟨Z349,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3794⟩,⟨Z559,(R u98 Z1742 98),(R Z2643 u119 119),(R Z3947 u14 14)⟩,⟨Z820,(R u55 Z1977 55),Z2912,Z4026⟩,⟨Z1129,(R u34 Z2137 34),Z3437,Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
