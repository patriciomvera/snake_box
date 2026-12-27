import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2561523 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12148170901) (lf 120960977617098) (lf 15369207836)) (node (lf 17044108140551) (lf 12685107373) (lf 127008761233574) (lf 12214796342)) (node (lf 18144022437905) (lf 120410416455883) (lf 66528440164409) (lf 1876064)) (node (lf 12550774955) (lf 119861130461395) (lf 3211601) (lf 12550774955))) (node (node (lf 1663117) (lf 101717107957911) (lf 14832853149) (lf 827422)) (node (lf 48932092846089) (lf 292768064666468384) (lf 1062978719843958954) (lf 14362001472)) (node (lf 319523) (lf 14027432139) (lf 1941725) (lf 15435956326)) (node (lf 1433647) (lf 16443482325) (lf 85771570872336) (lf 1433647))) (node (node (lf 43432789811215) (lf 66524816023577) (lf 53332287299617) (lf 15435874339)) (node (lf 50029859676187) (lf 56630687948871) (lf 7449927727) (lf 15704342595)) (node (lf 88858040197222780681601030) (lf 113813078204559) (lf 549504033107984446) (lf 88858040197222780681601030)) (node (lf 35737416622097) (lf 119311441649815) (lf 9664659472) (lf 35737416622097))) (node (node (lf 6493974569610265067656) (lf 103916399583387) (lf 860261) (lf 11677859886)) (node (lf 8117288054694580748428) (lf 5973286921) (lf 66528306159701) (lf 14362124374)) (node (lf 15637749927) (lf 114912858316945) (lf 3211559) (lf 15637749927)) (node (lf 92487031301390908245950482) (lf 103972048106303450790821912) (lf 128653061865496) (lf 92487031301390908245950482)))) (node (node (node (lf 2617368583) (lf 12685058197) (lf 120410617757850) (lf 133051376877596)) (node (lf 30238650327059) (lf 4362592315) (lf 128108608430249) (lf 117660227125306)) (node (lf 53328528793617) (lf 14698520779) (lf 545000433883217976) (lf 16241279072)) (node (lf 129205167055019) (lf 1744981) (lf 3244381) (lf 129205167055019))) (node (node (lf 1400987) (lf 101167352135830) (lf 6510338139) (lf 917534)) (node (lf 119307280507029) (lf 614467) (lf 62129722712109) (lf 1876032)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 15906611389) (lf 133056611369066)) (node (lf 4058562945784431853582) (lf 48934106587159) (lf 102264245534736) (lf 4058562945784431853582))) (node (node (lf 43433863667727) (lf 101716906541208) (lf 436900846807679008) (lf 100067235512366)) (node (lf 12550643867) (lf 118211393167559) (lf 1990771) (lf 117661569302606)) (node (lf 127005875314855) (lf 114363102445710) (lf 3227907) (lf 127005875314855)) (node (lf 35737416572945) (lf 118761685827734) (lf 95667712540696) (lf 35737416572945))) (node (node (lf 7674638256168252833928) (lf 103366643761306) (lf 1941733) (lf 12214337590)) (node (lf 8117414157133615890572) (lf 13490512009) (lf 16443662517) (lf 14362214486)) (node (lf 12416524425) (lf 114912791167120) (lf 3309875) (lf 12416524425)) (node (lf 133603213615283) (lf 1794139) (lf 10469228572) (lf 133603213615283)))) (node (node (node (lf 4765048839) (lf 65424767508519) (lf 53332555816989) (lf 12214255646)) (node (lf 47832447049751) (lf 4228341815) (lf 4501501009324950700106) (lf 15369453626)) (node (lf 53328528777233) (lf 15772278987) (lf 8255332411) (lf 15705350250)) (node (lf 4094042157) (lf 6241820693) (lf 3342691) (lf 4094042157))) (node (node (lf 1207006484530167821) (lf 1515577) (lf 6376087639) (lf 12214255651)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 7584211051) (lf 16241279040)) (node (lf 1482925) (lf 1695823) (lf 1007711) (lf 16241328242)) (node (lf 792729753094504590) (lf 65426780905495) (lf 117657408552976) (lf 792729753094504590))) (node (node (lf 13892968591) (lf 67624059232283) (lf 106994141352965631956762658) (lf 113261375242286)) (node (lf 119859250954395) (lf 117661570236615) (lf 134706483716275) (lf 15369617486)) (node (lf 126456052383911) (lf 53331750412361) (lf 3211529) (lf 126456052383911)) (node (lf 97318524493969) (lf 53332287348809) (lf 10201096216) (lf 97318524493969))) (node (node (lf 3422773267) (lf 35738222026805) (lf 4353927054535982596134) (lf 119858981978166)) (node (lf 3468267126628559306766) (lf 15638143177) (lf 8121147479) (lf 14630559834)) (node (lf 32438747504683) (lf 63228026216531) (lf 3227973) (lf 32438747504683)) (node (lf 133053390684339) (lf 67626206978075) (lf 102265050841116) (lf 133053390684339)))) (node (node (node (lf 109962438246537) (lf 4353710855362368126998) (lf 14832853205) (lf 13825064990)) (node (lf 14362787991) (lf 4228309023) (lf 130307900334283) (lf 133053390143546)) (node (lf 53330676293649) (lf 6241755211) (lf 13946292525157864652858) (lf 16242221170)) (node (lf 12685025453) (lf 14295916693) (lf 3187075) (lf 12685025453))) (node (node (lf 95118293082253) (lf 66524816023607) (lf 6376054815) (lf 14362001443)) (node (lf 7969822190145161560200) (lf 1745101) (lf 7449960551) (lf 14630469699)) (node (lf 1368103) (lf 4058707078566841499662) (lf 974911) (lf 1368103)) (node (lf 96218677297294) (lf 4353854988144777674774) (lf 126453501706256) (lf 96218677297294))) (node (node (lf 97316510998665) (lf 4501284810151336230938) (lf 133056343867619) (lf 11677769774)) (node (lf 51131384569869) (lf 5436416071) (lf 134156727894194) (lf 133054732320846)) (node (lf 2751782921) (lf 62128917192781) (lf 3195173) (lf 2751782921)) (node (lf 32439284441139) (lf 66526963769429) (lf 10201333784) (lf 32439284441139))) (node (node (lf 116560313385109) (lf 35738221912093) (lf 127008828350631) (lf 126456051843126)) (node (lf 18144022470681) (lf 50033081294923) (lf 7986896951) (lf 14630649946)) (node (lf 10994736881380184383522) (lf 120410953392339) (lf 3211591) (lf 10994736881380184383522)) (node (lf 7852204085) (lf 4501428942933745811482) (lf 117658213859356) (lf 7852204085))))) (node (node (node (node (lf 1006706695) (lf 16443154611) (lf 990912328639266970) (lf 126454307012636)) (node (lf 30238650343447) (lf 12685107357) (lf 1908841) (lf 12482773050)) (node (lf 35736342749209) (lf 129206509478091) (lf 66527500640313) (lf 15435874400)) (node (lf 129205167038635) (lf 133055269994707) (lf 3162451) (lf 129205167038635))) (node (node (lf 1269903) (lf 101717107859607) (lf 14832803997) (lf 1875998)) (node (lf 3246879176145877778452) (lf 292768064398032928) (lf 129758144315562) (lf 14630469696)) (node (lf 352291) (lf 14832738507) (lf 1941693) (lf 133056342933606)) (node (lf 26941189316623) (lf 14832803989) (lf 9663922192) (lf 26941189316623))) (node (node (lf 43433863553039) (lf 101717107974297) (lf 436900847076180048) (lf 917539)) (node (lf 50031738724379) (lf 98530627489893313900199942) (lf 7449731119) (lf 917571)) (node (lf 88859811120682653817520134) (lf 114363102478534) (lf 3162371) (lf 88859811120682653817520134)) (node (lf 62126769446959) (lf 118211661586583) (lf 85772107743256) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 102816351084699) (lf 958565) (lf 133052584837166)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 13724904574675183108148) (lf 15369683030)) (node (lf 12416589993) (lf 114912858284177) (lf 3326247) (lf 12416589993)) (node (lf 92487031319405306755432466) (lf 119311441764505) (lf 10201464856) (lf 92487031319405306755432466)))) (node (node (node (lf 4764852231) (lf 16443220149) (lf 1810525) (lf 10469965852)) (node (lf 47830836371475) (lf 4362592311) (lf 128108407095464) (lf 119859250413626)) (node (lf 53330676293663) (lf 15772262603) (lf 545000433077911608) (lf 983136)) (node (lf 15772016811) (lf 5973385299) (lf 3318163) (lf 15772016811))) (node (node (lf 1663131) (lf 828762948696850582) (lf 6510338135) (lf 16241279006)) (node (lf 119307280507017) (lf 680003) (lf 15906726093) (lf 15435874368)) (node (lf 1417385) (lf 14027432077) (lf 134156258083004) (lf 15704457322)) (node (lf 4058562945784431820814) (lf 48934106488855) (lf 9664200720) (lf 4058562945784431820814))) (node (node (lf 11745239183) (lf 1531963) (lf 1859683) (lf 102266258800686)) (node (lf 14698127515) (lf 127007486189767) (lf 4501537042520553046098) (lf 119860592590926)) (node (lf 127005875364007) (lf 113813011087502) (lf 3293443) (lf 127005875364007)) (node (lf 62126769446953) (lf 118211594469526) (lf 100065759117336) (lf 62126769446953))) (node (node (lf 1812111379) (lf 846779546229620890) (lf 2007269) (lf 12214362166)) (node (lf 34636696870935) (lf 14564335817) (lf 1103514964915290292) (lf 133055269191766)) (node (lf 15637881001) (lf 114912656949392) (lf 3350935) (lf 15637881001)) (node (lf 133603213631667) (lf 51133398278171) (lf 10469269532) (lf 133603213631667)))) (node (node (node (lf 9740205152083657170950) (lf 65424767508503) (lf 53332555767837) (lf 12482723870)) (node (lf 118209782161559) (lf 4228341807) (lf 4501501009324950700074) (lf 126456320278586)) (node (lf 53330676293661) (lf 15772377291) (lf 8255266907) (lf 917605)) (node (lf 11879686315) (lf 14564368595) (lf 3309941) (lf 11879686315))) (node (node (lf 10537279629) (lf 35737953558581) (lf 6376087631) (lf 12482723875)) (node (lf 7969822190145161576596) (lf 1679561) (lf 7584211047) (lf 983104)) (node (lf 1876141) (lf 61028331806795) (lf 1007679) (lf 1876141)) (node (lf 96768768688294) (lf 4353854988144777773126) (lf 119856431841296) (lf 96768768688294))) (node (node (lf 1187857) (lf 32439015923739) (lf 106994141370980030466244642) (lf 117659421818926)) (node (lf 1286173) (lf 126457663258823) (lf 134706483585203) (lf 126457662455886)) (node (lf 126456052433063) (lf 62128917192783) (lf 3227913) (lf 126456052433063)) (node (lf 97318457409704) (lf 66526963769431) (lf 113259898847256) (lf 97318457409704))) (node (node (lf 5570256915) (lf 35738222026797) (lf 4353927054535982366758) (lf 12214599734)) (node (lf 3468267126628559273998) (lf 14564270217) (lf 8121147447) (lf 15369715802)) (node (lf 58827026571307) (lf 50033618214931) (lf 3293509) (lf 58827026571307)) (node (lf 3825639475) (lf 67626072694811) (lf 10469507100) (lf 3825639475)))) (node (node (node (lf 109962438312073) (lf 4353710855362368028694) (lf 121510733455517) (lf 14362001438)) (node (lf 1253401) (lf 4228243487) (lf 130307900334251) (lf 12483231802)) (node (lf 88521223381137) (lf 6241787981) (lf 2007277) (lf 983141)) (node (lf 11879686285) (lf 14832836821) (lf 3219847) (lf 11879686285))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 6375989279) (lf 14630469667)) (node (lf 1269787) (lf 1876181) (lf 7449960527) (lf 786499)) (node (lf 56628003282983) (lf 4058707078566841466894) (lf 909407) (lf 56628003282983)) (node (lf 1450033) (lf 4353854987594686316566) (lf 128652524994576) (lf 1450033))) (node (node (lf 114910844559501) (lf 4501284810151336165402) (lf 133056612303075) (lf 15369355310)) (node (lf 103914386186389) (lf 5973286983) (lf 134156727763122) (lf 13825409102)) (node (lf 11879653543) (lf 62128917192777) (lf 3309861) (lf 11879653543)) (node (lf 63225610018867) (lf 66526963769417) (lf 10201374744) (lf 63225610018867))) (node (node (lf 116560313417877) (lf 103916399665309) (lf 127558852821190) (lf 128655075131446)) (node (lf 18144022470673) (lf 58829979639883) (lf 7986798679) (lf 133055537627226)) (node (lf 102816082665643) (lf 133605092925651) (lf 3293511) (lf 102816082665643)) (node (lf 7852236853) (lf 4501428942383386017818) (lf 119857237147676) (lf 7852236853))))) (node (node (node (node (lf 2617319431) (lf 12685090997) (lf 120960977617050) (lf 128653330300956)) (node (lf 47830836387863) (lf 12685058205) (lf 66528037642343) (lf 12482797626)) (node (lf 53328528793625) (lf 13893214411) (lf 545000433883349080) (lf 15704342624)) (node (lf 15772000427) (lf 133055538430163) (lf 3342675) (lf 15772000427))) (node (node (lf 1400975) (lf 100617327796375) (lf 14832738461) (lf 15435874334)) (node (lf 3246879176145877778440) (lf 292766964886405152) (lf 129207784521898) (lf 786496)) (node (lf 417827) (lf 15906480331) (lf 1810621) (lf 15436021862)) (node (lf 61026184060943) (lf 9003002018649834406036) (lf 95667175669776) (lf 61026184060943))) (node (node (lf 25840603750407) (lf 101717107875993) (lf 436900847076180000) (lf 16241279011)) (node (lf 50029859659795) (lf 98531217785703672605851654) (lf 62129856913489) (lf 16241279043)) (node (lf 100617059377319) (lf 936862535504150670) (lf 3187075) (lf 100617059377319)) (node (lf 62125695688721) (lf 118761685926086) (lf 10200793112) (lf 62125695688721))) (node (node (lf 7674638247921714299016) (lf 103366643826858) (lf 1876195) (lf 11677925422)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 13724918087123332661300) (lf 126458199326806)) (node (lf 11879653513) (lf 114912791199944) (lf 3162411) (lf 11879653513)) (node (lf 102816619602099) (lf 119311441666201) (lf 133051108442136) (lf 102816619602099)))) (node (node (node (lf 2617434119) (lf 16443154581) (lf 53332555817045) (lf 286750)) (node (lf 30238650327047) (lf 4362592303) (lf 1925227) (lf 12483035194)) (node (lf 35736342732825) (lf 129207314800843) (lf 8255332459) (lf 15435874405)) (node (lf 15772115115) (lf 6241820755) (lf 3162467) (lf 15772115115))) (node (node (lf 1663147) (lf 101167352037526) (lf 6510338127) (lf 983070)) (node (lf 119307280490633) (lf 811075) (lf 15906726061) (lf 15704342592)) (node (lf 1482921) (lf 15906611405) (lf 1007735) (lf 16241279088)) (node (lf 4058562945234340462606) (lf 65426915254295) (lf 9664225296) (lf 4058562945234340462606))) (node (node (lf 13892722831) (lf 67624059232307) (lf 63229100089443) (lf 11677466670)) (node (lf 120409073885339) (lf 127008023060679) (lf 4501537041969656250418) (lf 13825212494)) (node (lf 100067236446375) (lf 1712209) (lf 3326211) (lf 100067236446375)) (node (lf 62126769446929) (lf 1777753) (lf 102264782405656) (lf 62126769446929))) (node (node (lf 1812127763) (lf 102816283967642) (lf 1892455) (lf 113261912113206)) (node (lf 3468132018089646800910) (lf 15638077641) (lf 8121147507) (lf 14362280022)) (node (lf 15637749897) (lf 1728595) (lf 3178821) (lf 15637749897)) (node (lf 102266796671155) (lf 67626206978123) (lf 95667980976156) (lf 102266796671155)))) (node (node (node (lf 92919001391241) (lf 65424633159703) (lf 53332555702301) (lf 524318)) (node (lf 12215058583) (lf 4228341791) (lf 4501501009324950503466) (lf 128655343566906)) (node (lf 53328528744465) (lf 1053962173398221003) (lf 8255266875) (lf 1876080)) (node (lf 12684992683) (lf 14832804051) (lf 3342709) (lf 12684992683))) (node (node (lf 13758505101) (lf 35737953558569) (lf 6376087583) (lf 524323)) (node (lf 7969822186296669536392) (lf 1745097) (lf 7584211023) (lf 13825065027)) (node (lf 1876149) (lf 44535523106831) (lf 974959) (lf 1876149)) (node (lf 96768768688270) (lf 3468384250458863616022) (lf 9664462864) (lf 96768768688270))) (node (node (lf 2951695242168969052172) (lf 67623924883483) (lf 133606435250403) (lf 119858445107246)) (node (lf 51129237069837) (lf 126458200129735) (lf 133605898215603) (lf 128656685744206)) (node (lf 1384489) (lf 53331750412305) (lf 3244301) (lf 1384489)) (node (lf 97318323159184) (lf 53332287348761) (lf 117657945423896) (lf 97318323159184))) (node (node (lf 99516339658901) (lf 35738222026781) (lf 4353927053985891008550) (lf 12214640694)) (node (lf 3468267126078467915790) (lf 15638012041) (lf 7986896999) (lf 126458467762266)) (node (lf 58827831877675) (lf 63228026183699) (lf 3342661) (lf 58827831877675)) (node (lf 7852171315) (lf 4501428942933745877066) (lf 10469531676) (lf 7852171315)))) (node (node (node (lf 1269901) (lf 4353710854812276670486) (lf 14832853197) (lf 14630469662)) (node (lf 31338296188951) (lf 292768064666533936) (lf 129758144512202) (lf 548928)) (node (lf 10805805208) (lf 7315628109) (lf 2007261) (lf 1876088)) (node (lf 15906250925) (lf 16443449557) (lf 3244411) (lf 15906250925))) (node (node (lf 1171471) (lf 66524816023605) (lf 53332555800657) (lf 786467)) (node (lf 17044376608787) (lf 125358554317000) (lf 7449960495) (lf 1876035)) (node (lf 56628540203047) (lf 4058707078016750108686) (lf 909375) (lf 56628540203047)) (node (lf 35737416622125) (lf 119311441748167) (lf 9664593936) (lf 35737416622125))) (node (node (lf 114910844559497) (lf 4501284809600976371738) (lf 1876069) (lf 126455514972206)) (node (lf 121508719730837) (lf 5973352521) (lf 133605831098546) (lf 119861129461846)) (node (lf 12416524455) (lf 62128917192721) (lf 3326245) (lf 12416524455)) (node (lf 32439284424723) (lf 53332287234073) (lf 15369175064) (lf 32439284424723))) (node (node (lf 1237015) (lf 12685107381) (lf 127558852821158) (lf 12214730806)) (node (lf 35736342749213) (lf 12175328513094859710530) (lf 7986798647) (lf 14630715482)) (node (lf 11745468587) (lf 133605361361107) (lf 3342663) (lf 11745468587)) (node (lf 12416622771) (lf 121510733439179) (lf 10469769244) (lf 12416622771))))) (node (node (node (node (lf 1543626759) (lf 12416622741) (lf 120960977551514) (lf 10469900316)) (node (lf 47832447000599) (lf 12684992669) (lf 66528037642313) (lf 113262180548666)) (node (lf 35736342749201) (lf 129207314784459) (lf 545000433883349048) (lf 917600)) (node (lf 12550791339) (lf 133055538446547) (lf 3211609) (lf 12550791339))) (node (node (lf 1663119) (lf 101167352135846) (lf 995415378645057692) (lf 15704342558)) (node (lf 84122774184073) (lf 581699) (lf 1941613) (lf 827456)) (node (lf 811043) (lf 14832771277) (lf 16443482301) (lf 15704391786)) (node (lf 4058562945784431853606) (lf 1761367) (lf 100065222246416) (lf 4058562945784431853606))) (node (node (lf 43432789794823) (lf 101717040857256) (lf 436900847076114464) (lf 983075)) (node (lf 50031738740763) (lf 98531217821732469624815622) (lf 62129856716849) (lf 983107)) (node (lf 127005338443943) (lf 114363102478478) (lf 3195139) (lf 127005338443943)) (node (lf 62126769446957) (lf 118761685926038) (lf 10200834072) (lf 62126769446957))) (node (node (lf 7674638256168252850316) (lf 103366643826842) (lf 1908965) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 16443662549) (lf 128657222615126)) (node (lf 15637815465) (lf 114912791199888) (lf 3162419) (lf 15637815465)) (node (lf 133602945179827) (lf 119311240331416) (lf 10201530392) (lf 133602945179827)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 53332555817037) (lf 11677319198)) (node (lf 47830836371463) (lf 4362592287) (lf 67627146567755) (lf 12483076154)) (node (lf 35736342732817) (lf 14698537163) (lf 8255332443) (lf 15436914790)) (node (lf 4094009387) (lf 7852466261) (lf 3309923) (lf 4094009387))) (node (node (lf 909820593553129612) (lf 100617260679318) (lf 6510338079) (lf 11677319203)) (node (lf 6789122479188201341064) (lf 630851) (lf 1067481769849749676) (lf 917568)) (node (lf 1876137) (lf 8707854109071898132620) (lf 1007727) (lf 983152)) (node (lf 97318524510351) (lf 47834326425623) (lf 113259361976336) (lf 97318524510351))) (node (node (lf 113811198713999) (lf 67624059232299) (lf 106993846205060452603936802) (lf 11677491246)) (node (lf 14698373275) (lf 127008023109831) (lf 134706483716307) (lf 13825253454)) (node (lf 126455515512999) (lf 53331750412365) (lf 3350935) (lf 126455515512999)) (node (lf 97318524526737) (lf 53332287348821) (lf 10201071640) (lf 97318524526737))) (node (node (lf 3422740499) (lf 1548349) (lf 4353927054535982596166) (lf 117659958689846)) (node (lf 3468267126628559306774) (lf 14027399305) (lf 8121147495) (lf 14630518874)) (node (lf 1400875) (lf 50033618231379) (lf 3195205) (lf 1400875)) (node (lf 133053122248883) (lf 51133398212635) (lf 100066027552796) (lf 133053122248883)))) (node (node (node (lf 110511187435657) (lf 4353710855362368127014) (lf 12839352759550854397980) (lf 548894)) (node (lf 14362542231) (lf 4228309039) (lf 4501501008774590709802) (lf 12483166266)) (node (lf 53330676293657) (lf 5436448843) (lf 8255135803) (lf 16241279077)) (node (lf 15906218155) (lf 16443416787) (lf 3252619) (lf 15906218155))) (node (node (lf 13758603405) (lf 35737953558553) (lf 6376054863) (lf 13825064995)) (node (lf 7969822190145161576584) (lf 1876169) (lf 7584210991) (lf 14362001475)) (node (lf 125356406571176) (lf 4058707078566841499718) (lf 974943) (lf 125356406571176)) (node (lf 96768768655502) (lf 4353854988144777773078) (lf 9664503824) (lf 96768768655502))) (node (node (lf 2951695242168969052168) (lf 4501284810151336230954) (lf 128658297356515) (lf 11677728814)) (node (lf 51131384569883) (lf 1646665) (lf 134156727894226) (lf 13825343566)) (node (lf 3825541159) (lf 62127843434513) (lf 3178789) (lf 3825541159)) (node (lf 1466419) (lf 66526426882073) (lf 119856968712216) (lf 1466419))) (node (node (lf 117108525703317) (lf 35738221977629) (lf 128108608643271) (lf 15369420854)) (node (lf 1318945) (lf 1663051) (lf 7986896983) (lf 128657491050586)) (node (lf 58827831894059) (lf 102158438002440724053245970) (lf 3162439) (lf 58827831894059)) (node (lf 4094107701) (lf 4501428942933745877018) (lf 113260167282716) (lf 4094107701)))) (node (node (node (lf 1400973) (lf 101717107957927) (lf 121510733389981) (lf 786462)) (node (lf 48929945346057) (lf 292768064666533920) (lf 129758144512170) (lf 13825065024)) (node (lf 10805805200) (lf 6241755149) (lf 2007229) (lf 128658296356966)) (node (lf 15906349229) (lf 14564368533) (lf 83572547584016) (lf 15906349229))) (node (node (lf 25840603766799) (lf 66524816023593) (lf 53332555800609) (lf 1876003)) (node (lf 32437673631771) (lf 1630279) (lf 7449927759) (lf 15435874371)) (node (lf 56628003266567) (lf 114912858300615) (lf 778303) (lf 56628003266567)) (node (lf 35737416622121) (lf 119311441748119) (lf 133050571571216) (lf 35737416622121))) (node (node (lf 114910844690577) (lf 103916399648939) (lf 827491) (lf 128654538260526)) (node (lf 6936696433977169445004) (lf 5436416009) (lf 2007157) (lf 14362083414)) (node (lf 11342766217) (lf 101553901283135817486237712) (lf 3162407) (lf 11342766217)) (node (lf 63225878470707) (lf 66526963769369) (lf 126454038577176) (lf 63225878470707))) (node (node (lf 17044108140563) (lf 103916399599773) (lf 127558852591782) (lf 133053121708086)) (node (lf 53328528793629) (lf 12175328519691929477186) (lf 7986667575) (lf 827488)) (node (lf 129204361732267) (lf 133605361377491) (lf 3342667) (lf 129204361732267)) (node (lf 12685058227) (lf 121510733439131) (lf 10469810204) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x195a399c37f0789 0x193239ac5b5038a 0x16aa39bc1c5039a 0x1cde39b85a50386) (w 0xcda39cc4b5066d 0x1cee1a984b5085a 0x1cf625984b50da5 0x1cfe11484d3078d)) (q (w 0x178c33e86e90126 0x90411c83cd07a6 0x13bc28385050462 0x137c39786af0e42) (w 0x48409384708e83 0x1d1617582bc8e87 0x1d1e1a583490606 0x1d261a582e3068d))) (q (q (w 0x133c23782bf0789 0x1a84188849d0896 0x11ba3a5c51b0d5a 0x12dc32e474d89de) (w 0x1304330474f8e42 0x11ba3a7c74f0966 0x1d46392868109fa 0xa2c3a9c03f0351)) (q (w 0x19e4312865d0b72 0x1d4639b87510e9a 0x1d3c3a887410e0d 0x1d460e082a28e83) (w 0x16f4281828b0216 0x1c1c33e86290cc2 0x42c15147558e5e 0x121433c86250516)))) (q (q (q (w 0x4f423a45038a06 0x1c94340866509fa 0x121428187028eaf 0x1d043aa87370eae) (w 0x62c1a383610e9e 0xb3c15f8093004a 0xf1c22584a302de 0xaf4181849d099e)) (q (w 0x146c23584e70592 0x12143854503879a 0xf7c2ef47418e06 0x3ba3acc4850eab) (w 0x42c147875b818e 0x1bf4316869b0852 0x1d663a087590ebb 0x1cbc38383df0bc5))) (q (q (w 0x128c0c687588ebf 0x1d663af807d0606 0x1d741ef874d0bbd 0x1c0c3a6870a8ec3) (w 0x1f40c6874f0ec2 0x1d8e01283468ec3 0x127422587590ec1 0xd1a3acc3030946)) (q (w 0x1d96027876186c2 0x1d5639287550e05 0x1004281818b0eb1 0x128c24e84cf078e) (w 0xb3c16482bd0606 0x147428d846b057e 0xa8a281c3cd09ce 0x8e42834759839a))))) (q (q (q (q (w 0xc4424e476789de 0xf143b5c4cf0ed3 0x140e28d83cd0a06 0xf9a3b6c0c70d19) (w 0xd0c26783c505d6 0x1dbe273851b093a 0x128a3b8c45508f5 0x1d1c15e8303004a)) (q (w 0xaf23a3c3c507ca 0x1dac3a3477387ca 0x1d1e273851b08d6 0x1dae24284ef0a09) (w 0x1dd6146828b0c91 0x14223bbc2410545 0x1de633e84ef0472 0x1dee085842f0891))) (q (q (w 0x145c2a0477d8c4a 0x1e0614780f28eff 0x1dba3c1c4f30a11 0x1e0a3a3c7470622) (w 0x1dbe39286790472 0x1e0e390835d0b71 0x1e16314835d0b45 0x10a414584fd0efd)) (q (w 0x1dac37e86810d36 0x1de439747878966 0x137c3b784df0f0e 0xc0c28e8401059e) (w 0x1e1e23582c9057a 0x1de23abc74f0ead 0x6243b787570ed6 0xb3c15f84df0f0e)))) (q (q (q (w 0xc0c24e844b0946 0x146c23582c9057a 0x1dbe0ae82288eaf 0x57409b817f029d) (w 0x1d6a3bcc22f0452 0x18a421481170526 0x1be42f186970cc2 0x1e1c3b5877c8f0f)) (q (w 0x62c1a3834d0eba 0x1de403e8093004a 0xb3c26f8757031a 0x1474200851b0946) (w 0x11ac16482bd0606 0x1c2c3b587028eaf 0x133c26887570e0e 0xb2415e8303093a))) (q (q (w 0x11ac2818747059e 0x13a4273851b09be 0x1d1e25985408a07 0x8e410b475789de) (w 0x146c3b447798516 0x1df609c84708ed3 0x13bc2838231044e 0x1e1e22584b3090a)) (q (w 0x19ba3c4c30d0801 0x1b9424287670f0e 0x1ba43b4845509a2 0x140e26f85030dda) (w 0xafc1e483cd0ed5 0x13bc117813908e6 0x1e023b3c4b3090a 0x1784313803d022e)))))) (q (q (q (q (q (w 0x1f41e180930696 0x8c411447678ece 0x524176848a8f0f 0xb3c240847b0686) (w 0x137c23587670e3e 0x1d9e382872b0e4e 0xbb43c5c1610915 0xb3c240847b0686)) (q (w 0x8e427985068f1b 0x137c26e87670cf6 0x1e3438f872b090a 0x10a4393846b0dce) (w 0x19ea3b3c5030e0a 0x8e41e385e10126 0x1dac28383cd07be 0x134c3c7c4ef090a))) (q (q (w 0x1cac38284df0ece 0x11ac373878d0e3e 0x10023b3c5030e4e 0x1d9c37b878d86fe) (w 0x1d9e28186e70a3a 0xd243c8c3210e89 0x1e561e280270f27 0x1e54167878f0e3d)) (q (w 0x1c9c27384df08d6 0x140c37387050e56 0xc1415e478f8ece 0x1c7a3ccc2c90f2f) (w 0x11ec14485170eae 0xd2413382ed0d2a 0xc1415e80270056 0x134c37b84290f32)))) (q (q (q (w 0x11ac3b3878f06fe 0x1cac39384e70a3e 0x1d9e28186e70e0a 0x189a3c7c0270691) (w 0xd0c1a687998ef6 0xb3c1e283cd0f2a 0x1b9c3b38457099e 0x139c23585030e0a)) (q (w 0x1d9e08c84488a07 0x1e561b083630579 0xd0c1a687670b76 0x1d9c2dd479b88d6) (w 0xb8c15e83610f3b 0x10ac1e9846b069a 0xecc1f985408f3f 0xf4c3cc43f381e2))) (q (q (w 0xa3408583f28f33 0x13c32f8627096e 0xf43cc835d0b76 0x1e6c15f879f068e) (w 0x139c28e84010dee 0x1cac1e984f10e4e 0xfce28187050856 0x1dac38f82cb0f2d)) (q (w 0x1c9c27384df08d6 0x140c382872b07a6 0xd743b3479787e6 0xd341b1879c8ecf) (w 0x9c1828349057a 0x139c1f9879708d6 0x1c14215872b07a6 0xafc1d943f38a06))))) (q (q (q (q (w 0xe04187879b0f2f 0xf4c21583f306da 0x139c395870509e2 0xb521f9c503074e) (w 0x11543ccc34b0e92 0xc44251849d004a 0x1e760c481b88f37 0x8a23cfc13d034d)) (q (w 0xd3422447a183d6 0x1e960f582648f47 0x140c1d3879b07e5 0x70c15143f38a36) (w 0x1be420886068a07 0x1e9e26f876a8f37 0xd223d4c2750c0d 0xf4c28447ab857e))) (q (q (w 0x1ebe1b183488f5b 0x1ab23d8c07d0451 0x1d2a3b4c3f30ed2 0x13bc3d383cd07a6) (w 0x115435584b3090a 0x1ab435786b30ed2 0x18521f9c3f30d4a 0x1a2a3a5c6690532)) (q (w 0x1b923b4c5130a2a 0x1c823d3c4ef09e2 0x1b723d9c4b10972 0x1bb23dac4290856) (w 0x1ede3d3872509f6 0x1ed436f84310ddd 0x1ee606380f08f6b 0x13c432947bb8216)))) (q (q (q (w 0x13fc34047bd8cca 0x13cc33747bf89e2 0xd2a3e0c7bf0dda 0x13cc33c47938f26) (w 0x13f439247c389de 0x19f23e1c7c30d02 0x101a3e2c7210292 0xc3c3e3c34b0046)) (q (w 0x11fc0b582268f93 0x10bc30e47cb8292 0x10d430f47cd8852 0x6a23e6c7cd0dde) (w 0x183c30987cf82ee 0x42c08385b48fa3 0xa34144864a8fa7 0x1a6c1e984488fab))) (q (q (w 0x159a3ebc6890d1a 0x70c0d345678b32 0xb8c17583c88fb3 0x1f7624284728fb7) (w 0x13bc3efc4850a15 0x41404180f28fc3 0x52c23e47e38532 0x1f9e14782a08fcb)) (q (w 0xa823f4c28304cd 0xa4430947eb8512 0x324065868a8523 0x1fbe16783428fdb) (w 0x1fc620e8301080d 0x1b223b9c3e30ee5 0x186a3f9c6190872 0x1fce3f9843b086e))))))) (q (q (q (q (q (q (w 0x1fd636d84f30cd9 0xa2614482950c29 0x1fde35084ff0cd1 0x1fe630884ff0c35) (w 0x1bb23fdc17d0369 0x1ff6350866f0472 0xaf23ffc14b045d 0xf4c3404801883a)) (q (w 0x6aa401c6730cde 0x8e43854805896e 0x1c2a403c6730d4a 0x4da404c6df09e2) (w 0x15b4158480b8dc6 0x1a24278869a901b 0x186c278862c901f 0x204e279862c9023))) (q (q (w 0x12d430c48158c22 0x153c2ae48178c52 0x1440dc454f8252 0x6e240cc1870abb) (w 0x99410f881b8046 0x101a40ec17b04d2 0xa2c308481f861e 0x10e4215861e9043)) (q (w 0x209606782689047 0x1194413c46b09b1 0x99c01482649053 0x1a3421586889057) (w 0x20be0c38656905b 0x1932418c1890365 0x6242514833852e 0x1acc27686b0906b)))) (q (q (q (w 0x19a427986b2906f 0x19cc279870a9073 0x20f622a849e9077 0xd2241fc2cf0691) (w 0x37403d48418592 0xd0a06ec2090746 0x1bda104c349004e 0xe8e3b486950a2e)) (q (w 0x1da630782950c95 0x1da414d82930c25 0x210e18784008527 0x211631484b10c4d) (w 0x6e2423c14b08fd 0xb5401688498296 0x212e0288349068e 0x213634982750c05))) (q (q (w 0x213e30482750d31 0x1a7a40cc8190c25 0x183a428c64d0986 0x1932429c615051a) (w 0x214e429828f0536 0x208c36f842f0c35 0x1c0c21786249047 0x18ac226862690ab)) (q (w 0x2166226870490af 0x216e42b842f0e12 0x1c0242ec20100f5 0x135a42fc623085e) (w 0x6d2430c46508d6 0x6aa431c051030e 0x12cc39348658536 0x2fc30148678972))))) (q (q (q (q (w 0xdaa434c6930c4a 0xd241a582eb0642 0x1c9c25e866090d7 0x12dc258865e90db) (w 0xf4c332486d90da 0x67c251486f8ca6 0xae41b5419f832a 0x77c12c4871856a)) (q (w 0x7c012806090e7 0x21de1a6834890eb 0x21e60fe820504cd 0x155c43dc5990a85) (w 0x11d243ec1290002 0xe7c03d487f8272 0xbce17980189103 0x220e39582390d59))) (q (q (w 0x150e2a285430001 0xa822a2c23b0435 0x9bc14f48858376 0x8dc11c85e6910f) (w 0x222e22684969113 0x223634d81770cc9 0x1a3222cc46508b1 0xac252488f84da)) (q (w 0xd2a449c0291123 0x9c2524895861a 0x4f40d54897804a 0x226e11c82a29133) (w 0x186244ec13d042d 0x187a44fc42d085e 0x227e44f86cd0876 0x6e2450c7cd061a)))) (q (q (q (w 0x1762451c13902de 0x1852452c5c5085e 0x10bc30848a78472 0x77c26648a98ce6) (w 0x22b639a81a89157 0x1004400c4191001 0x14ec4568656915f 0xe7427548ad8a7e)) (q (w 0x8ec04182189163 0x195c217860e9167 0x22de1648800916b 0x22e6382842f0c4d) (w 0x22ee0ca81990369 0x133245ec15b0369 0x9bc15048bf86da 0x15b42cc85829183))) (q (q (w 0x230e44382668b07 0x16f23acc53f0eb1 0x70c462c6610382 0x1cdc46248c78342) (w 0x232626f8506918b 0xf22465c23b0d65 0xdfc20448cd8592 0x1dbe3b7814e919f)) (q (w 0xd1a468c2cf0695 0xe6c15e48d38046 0xc9c3ed83c711ab 0x236617283c691af) (w 0x92246dc13103a9 0xc8c20248dd8256 0x1a94217861491bf 0x238e015840491c3)))))) (q (q (q (q (q (w 0x239e1bf88e58802 0x11ce29d853708e5 0x8ba474c15d029d 0x137c28448eb8ede) (w 0x15b2477c4db11db 0x21ee158800110f6 0x7660ec81dd10f9 0x6aa0eec1eb045d)) (q (w 0x7ac13648f1838a 0x194c218865491e7 0x115e232845691eb 0x112247bc2e505a1) (w 0xac1a548f986ba 0x23f61bf83c691f7 0x23fe20e8307080d 0x1faa1d0c3a109ad))) (q (q (w 0x14cc14f490184ea 0x241618683429207 0x169a46cc8d90795 0x24263248907807e) (w 0x145c396837f0df1 0x14c4077490b8a22 0x243e05d80ee921b 0x3ba46fc8df0811)) (q (w 0x1372488c439010a 0x11e422c491383d6 0x245e2768540922b 0x246617682e308fd) (w 0x134e10184d309d5 0xce248dc4df0a09 0x3ba48ec4b506a6 0xfe248fc0c7052a)))) (q (q (q (w 0xdbc43d4921818e 0x3041fc436f86e6 0x125a1b9c51305f6 0x5f409b492385f6) (w 0xca42504925828e 0x12861758791057a 0x3ba493c04101e1 0x142a494c295017e)) (q (w 0x101a495c48507be 0xb3c1e5492d864e 0x24c61f984da925f 0x234a45ec8bd0371) (w 0x15ac2bf48d38056 0xbf600082fd0a9a 0x1724499c2410a15 0x24de2778540926b))) (q (q (w 0xc0c49cc4ab0939 0x13bc499864c9277 0x1d9c2d24933890a 0xc043b047678c9a) (w 0x24fe0f584d8927b 0x250626f81d709b5 0xce24a1c0c101dd 0x251e020894586aa)) (q (w 0x1e024a4c04101e5 0x2441dc494b8082 0x24460828910929b 0x3ba4a7c4110889) (w 0x23ca4a8c2990122 0x102c2224953831a 0x255e0ad814e92ab 0x2566307891f0c95))))) (q (q (q (q (w 0x10444adc2830bd9 0x15d62ba82b092bb 0x27407b80b30b91 0x10d40828958813b) (w 0xbf41fd49598c1e 0x16141bb83f7081e 0x1fc000854d0ad6 0xf8c2e489590102)) (q (w 0x1234317864f078e 0x10a428b83a70712 0xbf6325860f018e 0x1f404989590b91) (w 0x1d3217ec33105fa 0x19843a7862f890a 0x7ac17e865692bf 0xbf626484e709b6))) (q (q (w 0xafc4afc95f0cb9 0xf8c04a83cb12c3 0x258e27384d70896 0x258c4b0c9610789) (w 0x199427384d70896 0x112217ec65505fa 0x183c02685a50212 0xd0c1a5886f069a)) (q (w 0xbf447a865705aa 0x8ec3f0866085fb 0x256211dc5c90c92 0x1724332823b03d6) (w 0xe741f1865709b6 0xf2c1e2807d079a 0x1214237423b8cba 0x19844acc4bf0fc3)))) (q (q (q (w 0xb0427384d70896 0x258e332865309f6 0x12944b2c44b08dd 0xb4c11d896292cf) (w 0x197432a82fd0ca2 0x8ec20c84008477 0xbf627384d68477 0x111211dc23b0932)) (q (w 0xd342214963822e 0x25ae089844492d3 0xa7a4b6c2c112b1 0x115417e496f8216) (w 0xc44168423b8476 0xf124b8c4a508f6 0xb541a1497385a6 0x25de1e6844292eb))) (q (q (w 0x7b24bcc3530885 0x25ee23e8149031a 0x8ec4bec4ab0579 0x31c1fb423b8cb6) (w 0x2606085860e92ff 0x2724c1c2c10765 0xedc224823100fa 0x19444ba834d0a16)) (q (w 0xe4c329886f1306 0x12ac15e837b0732 0x198433284ef090a 0x197411d836d0cb6) (w 0x194204ec6570852 0x19424c2c9751306 0xdb443789830622 0xdec32984fb0852)))))))) (q (q (q (q (q (q (q (w 0x8ec32d8325057a 0x27632b809d0cba 0x26124c3c42b0765 0x10ac192832910de) (w 0xdf432982bd09f6 0x195c04e865506fe 0x197411d836d0cb6 0x16342cc856c813b)) (q (w 0x58c116456d8562 0x26260a4847c930b 0x5322b8c5710561 0x122c09b847d03ce) (w 0x4b422a897a9317 0x263632d897c92f7 0x4ac0cb848b12e1 0x5843cb84808257))) (q (q (w 0x11ea4b8c97b0f2f 0x25c4252497b85a2 0x11544c5831108aa 0x25ec3cb848a92e3) (w 0x21bc26c812b12e2 0xdec1cb86530f7a 0x8ec1b6865b131a 0x4ae214809d08aa)) (q (w 0x1e2e23d878b0901 0x194c3de886f130d 0xdb4095865506fe 0x11543c582bf0476) (w 0x27632b865b013a 0x4ae18887630949 0x97211dc0ef0c1d 0x1d3c2a04797818e)))) (q (q (q (w 0xf2c04983e692e3 0x15cc158497b878a 0x261e012834a8ae7 0x1274225874d057e) (w 0xaf404e83030946 0x135a4c5c6650cb6 0x1214277844b1236 0x128a48dc6610cba)) (q (w 0x145c325898d831a 0x183c18582990a82 0x257c15f897b0c92 0x262c4b983cd1236) (w 0xaf404e86570852 0x1214277874f0cb6 0x262e32e86610cca 0x22ba4c7c10d053d))) (q (q (w 0xd843b34991860e 0x257a3b3c30312ea 0x1d9c32882c11236 0x1994330865d10de) (w 0x196c4c888f50ca6 0x264432a898b0cae 0xce23b3c65b057a 0x256c32548f58082)) (q (w 0xac248dc0c70182 0x33c20445838b06 0x248628b892092b7 0x257a4bac2c108dd) (w 0x13bc4b8498b8582 0x256627789589323 0x9624c9c0770749 0x7ac3ba49958a2e))))) (q (q (q (q (w 0x42c22247d58faa 0x265e307864d0cae 0x17b403b89330b91 0x265c2058411074a) (w 0x1974330865710de 0x1272499c6650ece 0x266e24f8999805a 0x24ce3b384e71265)) (q (w 0x183c325891b1329 0x9bc3ea899712ba 0x75c29586570c9a 0xf341ce839b09b6) (w 0x1f563b3809d1266 0x135c225866512c2 0x24d248dc76709ce 0x121448d83cd0ee6))) (q (q (w 0x196c3ea86610c9a 0x199427787670572 0x13bc4b647d58cba 0x17b408984489237) (w 0x193432880db06a6 0xe9420287890a56 0x21bc04e86610832 0x1d9c3ea86550cae)) (q (w 0x194206dc76709ce 0x135c3c4844b1316 0x194c06d839d0736 0x195433287670cba) (w 0xc4c20040db8faa 0x195406d89730736 0x1e2206dc7670faa 0x19543b380db0832)))) (q (q (q (w 0x95a06dc8b50faa 0xb3c1e2425783ae 0x1f5615f873a8ecf 0x24ce41e84551331) (w 0x260a06dc09d01b6 0x90414f493589f6 0x258611b82a292bb 0x12ba275c46b09d5)) (q (w 0x119c24544af88d2 0x22c623588b08917 0x138a269c46b09a5 0xa9c16344e388c6) (w 0xbfe15482fe858f 0x13920bcc12302f1 0x4940f144e588c6 0x78609281e083c7))) (q (q (w 0xdda0a0c1210281 0x4840a143778556 0xb1615382c48287 0x1142161c2a70585) (w 0x49c2274451824e 0x114e0938452889f 0x247a3f1c42f0fc5 0x10bc3dd491f886a)) (q (w 0x1f4614987d08f77 0x862459c2991165 0x10ac1dc496d8532 0x249e21d89268857) (w 0x3ba1b7c2ab06dd 0x13fc4a64983885e 0x152e2a58000929b 0x22a6c54d0001)))))) (q (q (q (q (q (w 0x152400045478a8e 0x15262ab81288003 0x4a22abc5590251 0x15bc15841298ab6) (w 0x14662ce85188563 0x15da2acc5990b19 0x16642af455b8b32 0x15962cc85648abf)) (q (w 0x155a2a3c59b0a8d 0x166c15845578b36 0x154e2cb85528563 0x15c2000c5970001) (w 0x162c2bd456f8b2e 0x152e2c5854a8ae3 0x158a2b9c58b0ae5 0x15ac2a645638ad6))) (q (q (w 0x114615684508a9b 0x114a227c2ad089d 0x117c2284453855a 0x113e22f844e88a3) (w 0x116a229c45f08a5 0xe5c269445b88ca 0x15ae19484ae89a7 0x25422bbc4f30ef1)) (q (w 0xa543dd457b8872 0x1636216891c8b17 0x249a2cbc4351241 0x10e44a645998212) (w 0x1676277892a8b37 0x1f5a3bcc4371269 0xafc1a147bb905a 0x20b625c85408faf)))) (q (q (q (w 0xfd248ec5130a81 0xbec1fd492185f6 0x24d62a585689257 0x15ea4a6c309080d) (w 0xe541d049518182 0x13641cb84dc8743 0x2656048896c9317 0x15024ccc4bb1239)) (q (w 0x3c4307499d90da 0x21b448e865e933f 0x23c045854c9343 0xd5c47a49a381e6) (w 0x2696469826891eb 0x1e1a4d3c1eb1055 0x244079478783ae 0x26ae28a85409353))) (q (q (w 0x10124d6c093078d 0x30c1fb49af86da 0x26ce28785409363 0x15024dac07d01dd) (w 0x1f41e449b7896a 0x26ee28685409373 0xa8a4dec1f1044d 0xde447249bf8462)) (q (w 0x199427689b69383 0x271628885409387 0xcda076c0c101d9 0x19824e3c4bb05f6) (w 0xdc426549c9936e 0x273604280f29397 0x273e2a6857d0589 0x101a4e8c0bb0809))))) (q (q (q (q (w 0x2ec2bd49d38176 0x275e1b683c693ab 0x183a4ecc2750541 0x196c09b49db8ef6) (w 0x160e2c1837693bb 0x277e04e818d1079 0xb1a4f0c9790cc1 0xce439d82c78016)) (q (w 0xaf24f1c353096a 0x278a4f2c423084a 0x144c17d854109de 0xf4c1ed809d0cbe) (w 0x139c1bd899293cf 0xcdc2bc82c69327 0xf6c21e82b10672 0x10f61b683c4858f))) (q (q (w 0x19824f4c3850789 0x260432649c39386 0xd4c4f5c4471303 0x115424e49ed8cc2) (w 0xbdc17d865f13df 0x193c32c865d058e 0xb1e1e9840d081e 0xf224f8c1bb0fd5)) (q (w 0xf344f389f3859a 0x19641ed82b10af2 0x1974206840f0c9e 0x24c3318661058e) (w 0x14d427784f30c92 0x21bc1ef85c91392 0xb1e4f689c30cca 0x7e628581f909c5)))) (q (q (q (w 0x15e6273837b09ad 0xf220fcc1f90a09 0x13a426c49c38126 0x11224f6c1e713cf) (w 0x19841a982c71302 0xcec003854c858f 0x27de089864c93eb 0x105e2b78589082d)) (q (w 0x101a2b7c7bd1391 0x27e618985898196 0xf2211dc07d0475 0xc6424849fb857e) (w 0x13b44e4431d863a 0x102c2b788e70cc6 0x124616386550cca 0x27822b7c2cd0789))) (q (q (w 0xbc41e244918922 0x27f606d82cd0ee2 0x23f24ffc0cb119d 0x19243318a018126) (w 0x17244e484f309da 0x12441e6886f07be 0xb1e33282c70caa 0x12460678313080d)) (q (w 0x12924e4c85d0169 0x21bc4ed4a03831a 0x276e33083530c9a 0x281624082e708f9) (w 0x99a503c3530891 0x7fc0f74a09819a 0x197a505c26d04d2 0x1444286864b0922))))))) (q (q (q (q (q (q (w 0x276c47382c70cc6 0xd4c4fb8446941b 0x102c21085ed0cc2 0x164c0fc4a0d941a) (w 0x103c20681f98ae6 0x15b2507c4850886 0x256439c845305f2 0x15b615f82f986a6)) (q (w 0x283c1e683d9078a 0xb5c32e866106a6 0x193c32c80db13fa 0x1ce6331865f0caa) (w 0x27415e830b1319 0x276c39c837b0cb6 0x144c32f86650a5a 0x145c325850f0cc6))) (q (q (w 0xc2e1638a0d0caa 0x1ce627481e909b1 0x266c24484ad13ba 0x122622a82cd0ee2) (w 0x10fe1f8843f0475 0x324019828301c9 0x27dc08485ed0b4a 0x192c21f844701ee)) (q (w 0x19541e4860f0a2e 0x283c1ec856d079a 0xc2c16b84890cba 0x193c32c866106a6) (w 0x192c4ed852d0cca 0x197c28786630a2e 0xb1c50686550a26 0x30407f823a8617)))) (q (q (q (w 0xf342f683c90c1e 0xdec15e8443084a 0x198c32f865b01b6 0x324134443f8816) (w 0xa0c4acc18d0adb 0xacc15a842713bb 0x10fe32f8655087e 0xf6c17cc3d905f1)) (q (w 0x19644ef865d13c2 0x145c32586650c9e 0x143c33185130cbe 0xbe44f049df8cc2) (w 0x277c16b84890cba 0x19841a9843f057e 0x192c332864f0cb2 0x198c289865f0a2e))) (q (q (w 0xb1c50686550a1e 0xb1e185840b13b6 0xbe615a82cd13d1 0x245a163c2c70cad) (w 0xc2e32f886d0a1a 0xce221fc1eb044d 0x8c414f448985f6 0x107c20d82bc8c97)) (q (w 0x107e1a984468837 0x7c248bc14d08f9 0x276e117822d03fa 0x9a24efc3cd0891) (w 0xe4c3c849e18a52 0xdb44e8857a93ef 0xe6c193874493a3 0x27f61c184008e8b))))) (q (q (q (q (w 0x283602b809f01e5 0x99249cc3071271 0x4642234a0f83de 0x284e00a80b69423) (w 0xaf250ac07d1305 0x102c4e94a17864e 0x28660f5826693a7 0x152250dc38109ad)) (q (w 0x1f5a50ec4530ab2 0x1f5e1d983f505ee 0xeca50fc2cf08f5 0xe4c3c44a2186e2) (w 0x267e01e899e9447 0xd2a4fec30113f9 0x7d42724a25809a 0xd1a0fac4cb099a))) (q (q (w 0xae44fe44cb809a 0x20b6286882c89cb 0x1e3c3f749fd8cbe 0x1692513c2cf0f1f) (w 0x26ca514c35d0996 0x82c1334a2b8e9e 0x267e05d899e8417 0x101a508ca110b49)) (q (w 0x3c1624a2d8836 0x1f5a007c3b70766 0xe6c51142c586e2 0xb1c51386508faf) (w 0x27a402688709447 0x19444bb8a2f859e 0x195c511834d058e 0x288e18888d092ef)))) (q (q (q (w 0x25c4163865112ee 0x1954287866509da 0x267c20349778cc6 0xd344f54a31861a) (w 0x194418687ef13d7 0x25de4bb8657058e 0x25dc22c89eb0255 0x25de16386510cae)) (q (w 0x1944276850f0589 0x28a422142c5858e 0x101a221c2c70ca2 0x28a618689eb91a6) (w 0x195418684430cc1 0xb1c3288663058a 0x25dc43789690ca6 0x1fba162c6650cae))) (q (q (w 0xc2c3324443861e 0xf2a162c663058a 0xad4213430b86da 0x71c0e5854e92d3) (w 0x28ce17b834692ef 0x235206dc2c901b5 0xd341044a358646 0x1e2c176812a946f)) (q (w 0xb3c32d84550ee2 0x275e4eb83f69473 0x13451dc311068d 0xd341ae85a5147b) (w 0x36e06d83c4947f 0x270a520c3631479 0x13cc32e8649059e 0x28e44d04a4389de)))))) (q (q (q (q (q (w 0x290c16787330caa 0xf3443783df0b92 0x1d82522c2c70ca2 0x13415e87618606) (w 0x1934508865b1482 0x194406d837b147e 0x4416140db858e 0x290c2a04a1188e2)) (q (w 0x1d3c1638651147f 0xf3443783df0b92 0x22dc4734a41948a 0x290245bc65b0e66) (w 0x197c45b86550a26 0xf34332886f01b6 0xb1c3288661132e 0xd0a06dc2c50cae))) (q (q (w 0x24448f42c58606 0x115c2bc82bc916f 0x29060eb84cc932f 0x195a3d1c7a3144d) (w 0x102c514834d0892 0x290e163865101b6 0x291633184ed0cc9 0x194a523c3930709)) (q (w 0x195c16386510f46 0x195452286631456 0x2926188834a9457 0xf341678a27145e) (w 0x2914331850f12e2 0x28be16386510caa 0x196c16782f90f15 0x257c3324a4b879a)))) (q (q (q (w 0x7d2526c65d089a 0x442388485087a 0x15cc2ad85930586 0x293415f82db101a) (w 0x103c32786590cc2 0x194c32b80db081a 0x12e422683cd058e 0x116c525850f0cba)) (q (w 0x29145158a2f0cbe 0x198c16386510ca6 0xbc43c541f58caa 0x156c007443d88f6) (w 0xb1c3278659101a 0x11222c9c37109ee 0x1034207859306b6 0x19540fa866108da))) (q (q (w 0x25c432b80db0cc6 0x198c0fa84f70a1e 0x7d41d3886f0caa 0x28c41a541f58cae) (w 0xb3c06d840b061a 0x8ea2c9c2c70ca2 0x25c6202892f0176 0xc043f8899f0695)) (q (w 0x196c4b88379057a 0x287c51382ed059e 0x36c205859308b6 0x164e163865103ea) (w 0x7d432b886f1485 0x13dc4ce49718b26 0x197c28685930ca6 0x7d22c9c66312e2))))) (q (q (q (q (w 0x197427a89fd1486 0xaf24b8c6630b26 0x8ec3ed499d8652 0x24e420382bd0176) (w 0x102c32d8a29061a 0x1f2211dc2c70ca2 0x197c226895f057e 0x199443789c10476)) (q (w 0xb1c32886630816 0x164c22c865d03ea 0x7d606d89710cae 0xf4c2298a110e99) (w 0x8ee48e848507b6 0xb1c32887a30cad 0xf7c51f85c88b27 0x21b42898593079a))) (q (q (w 0xb1c3288a390cbe 0x199432a81f50cae 0x172618889ee8b27 0xfcc50d82b5013a) (w 0x1ef44d0848d08aa 0x7d416386510b26 0xd6c0fc409d8caa 0x156c11d45938892)) (q (w 0x103c1ed880d0ab2 0x12142c984ef081a 0x27432e874f09de 0x103c20686650cc2) (w 0xb1c32786590caa 0x7d426480db0cae 0x36c20588e6813b 0x169211dc09d03ea)))) (q (q (q (w 0xc3c3a4455991f2 0x13449e82bd0b27 0x1564421865b06fa 0x36c20586570cc2) (w 0xb1c328809d03ea 0x27632b823b10de 0x27206dc371076d 0x150204ec6571302)) (q (w 0xb2439941f58f6e 0xb1e2b381e28477 0x11c22acc0c1124d 0x11543c545678896) (w 0x19560ad81368b4b 0x9a232cc3530cf9 0x144c33d465b8a4a 0x197e4aa84068cbb))) (q (q (w 0x19f23a6c4b50cf9 0x1e8e188867b0962 0x1ef633c84b30cf9 0x210e32484b70cf9) (w 0x21be3e082cf0f85 0x19b2473c18704d1 0x90434046598cb2 0x257e2088446927b)) (q (w 0x25c621689df078d 0x12924c0c18904d9 0x124078499f88aa 0x27060e182a09343) (w 0x6f60de81bf0a91 0x25aa0dfc04f0369 0x13d44e249df8822 0x1d96181876493fb))))))))) (q (q (q (q (q (q (q (q (w 0x9b2508c0fd0541 0x4da50dc26903fe 0x8fc2a74a298cee 0x28be06682689457) (w 0x19ec25d82090cd9 0xe741c984d69463 0x28c418883429473 0x1d363a6866c9463)) (q (w 0x1dec3344a319462 0x290e0c48268947f 0x28e2522c4590949 0x28fc3394a4b88aa) (w 0x1844518834d079a 0x28fe48f86669463 0x1282526c0510695 0x1f5c3c4838308aa))) (q (q (w 0x19e433d82cf0316 0x1d1433e84b30962 0x1445188677068e 0x1154510867e8943) (w 0xafc29d8535079a 0x129451882cf0cde 0x12c433c867b0316 0x1284338867d0966)) (q (w 0x22f40a881b88943 0x210c3d184a09463 0x1e8e26489148943 0x1d32421c14708f9) (w 0x51c0d944a18942 0x36e27b80da8e9b 0x3c248ac2fb07f1 0xaf2527c0c1086a)))) (q (q (q (w 0x294e3f88a518596 0x217c0118801080d 0x227c1a082c90f9a 0x8c1a543419046) (w 0x295644f8823059e 0x18b252bc1110bd1 0x8c1a582bf0fc2 0x1f6c1b58327080e)) (q (w 0x227c41185370a76 0xd1a52cc0530f9a 0x29641a0c3430682 0x24b41b54a59913e) (w 0x208c3f78a550fb6 0x234a496c7cd113e 0x296e200840911ae 0x12743ed832906d5))) (q (q (w 0x116452c885b0256 0x24b442a8a5b06fe 0x227c411885f00a6 0xde445740538f9a) (w 0x208c3e682bd125b 0x1f3444f830f10be 0x296644f836106c6 0x227a249c1770925)) (q (w 0x1012265ca590996 0x4e40d54a599002 0x227c18784ca94b7 0x8c20144cb8f9a) (w 0xc3c1a1834b0e8a 0x1f3444f885f0807 0x4aa52ec823078a 0xb2415e812b8652))))) (q (q (q (q (w 0x227c24e882310be 0x1d141e24a5f9142 0x22ba3c4c789120a 0x261a3c4c7890592) (w 0xde422c84a514be 0x217c450878906fe 0x1e263e6889f1046 0x133413781d71055)) (q (w 0x14c429b853f0542 0x7143e8862b11c2 0x10842f486290222 0x14401188b5080e) (w 0x227c29d834b007a 0x22e426585a30c3e 0x1f341bf885b06da 0x44623687891046))) (q (q (w 0x132c2d180530c51 0xc3c41181110786 0x11ca029c7cd113e 0x8b41e58139057e) (w 0x8e445288a90126 0x4643ac82310482 0x18a431688e1090a 0x132c2d1861f1046)) (q (w 0x100c3b3405380a6 0x14c31282cf10be 0x4463e68823113e 0x22d409c88f10c51) (w 0x1fc415e80511232 0x1fbc1a58a55007a 0x168c42f853b0a7e 0x14c31282cf0996)))) (q (q (q (w 0x208c0888379113e 0x227c3e6830f0f9a 0x217c18788ae80a7 0x227c52e82c90f9a) (w 0x1d0423741119046 0x227c3e387cc8807 0x297c42d840288df 0xafc167885508b2)) (q (w 0x14dc29d870708de 0x4441bc837f113e 0x14c21787cd1046 0x100e3e6889f061e) (w 0x5bc0bb81d7111d 0x13444f446f899a 0x14dc23788ac88e7 0xffc384836d0a62))) (q (q (w 0x1e2442d88b90806 0x4441bf8053085e 0x22d442a88230f9a 0x227a237c473007a) (w 0x44420183fd0682 0x11bc38343418f9a 0xaf444f83fd0e92 0x217c1bc8403064e)) (q (w 0x4441a08053085e 0x2462237c8230f9a 0x14ec29f846f14b6 0x22d401f87070e6a) (w 0xc9c15e83630b6a 0x208c08883790806 0x227c1a0885f0f9a 0xb245268053085e)))))) (q (q (q (q (q (w 0xff41a08327057a 0x1f3408883790806 0x14e42f8823113e 0x285a088c37914b1) (w 0xd062048407072a 0x80c0f643fd85c6 0x28c2201c4dd09ae 0x27dc1e4446f8052)) (q (w 0xb9416944738692 0x1372265c3cb078e 0x80c26e453b86fe 0x21f23acc37f09ae) (w 0x7b426e4789831e 0x282a3acc37f0eb2 0x52c11647c7830e 0xb3c0168a308f9b))) (q (q (w 0x5323e8c349068e 0x53623d848102c2 0x11fa411c10f1201 0xb3c240485585e2) (w 0x217e3fe82a290b7 0xd1a23ac2bf08e9 0xaf21fec34b07fa 0xb3c0a6488f859a)) (q (w 0x5740f88228913f 0x22864ed814f025a 0x16a2452c1c30fd5 0x15942a448a9838a) (w 0x22b60e189608acb 0x11942338a1f0e1d 0x2344239892e916b 0xef43c94473859e)))) (q (q (q (w 0xb3c23f48b98726 0x23c60e181a891c3 0x101a4b0c3e7078d 0xe5420349878842) (w 0x69a4fbc95b0706 0xe541c14a178272 0x296e09e870294ab 0x296615e837d14b1)) (q (w 0x1bf22a2c0870a89 0xb9416a4a5d8eee 0x127c19284a494bf 0x10c02485a294c3) (w 0x186401f85ae8087 0x20cc3344a638086 0x12407947758eea 0x296e52d86729067))) (q (q (w 0xeda532c1c30fcd 0x16aa533c09109fe 0x29a635286150212 0x1a5c31480bf0c0d) (w 0x1a7c024861494d7 0x29be38c813694db 0x1842538c691026d 0x8c0da42918522)) (q (w 0x5ec53ac26914e7 0x208253bc623026e 0x9b23a5c74b051e 0x20860d9821f14e6) (w 0x214c53b8137032a 0xa2430982450486 0x207253bc6230e96 0xe541c24a798332))))) (q (q (q (q (w 0x20743094a7b87fe 0x214c3a58a7d8512 0x2a06311813694ff 0x29dc540819914fd) (w 0x29de3a582450486 0x1a0a53fc6a9026d 0x29fc4298289103a 0xa3c3a58243048a)) (q (w 0x664410481d94ee 0x1a0c0c38a7f103a 0x90c1228a77051e 0x207614488530e96) (w 0x5740fe821f048d 0x29de1aa84469043 0x1202541ca0505a1 0xb043504a8588aa))) (q (q (w 0x115423e4a878d56 0x2a2e10282649513 0x2a360b1815d0365 0xe02547c281141d) (w 0x12b424f4a91872a 0x9a254ac17f1527 0x2a2a54bc17b1176 0x5740d84a8b83fa)) (q (w 0xd7436b4a9982c6 0x1674357435586aa 0x182c1ef85c28b3b 0x1bf41ef85d69537) (w 0x2a7e1ab833a953b 0x2582550c53f129d 0x258615982b9070a 0x19b2551c02504d1)))) (q (q (q (w 0x9c4674aa58582 0x2dc44080ae954f 0x2aa613e82649103 0x2aae2f7828b0be5) (w 0xfea556c1890949 0x12c0da4aaf86da 0x6645394ab1830e 0x4a559c26504da)) (q (w 0xda2002c2e1000a 0x6da1b3c3670566 0x58c0ae8a8d004a 0x28be1418a2e86d3) (w 0x1872298c5310891 0x122255ac62b0a1e 0x145c4d844898866 0x2ade02989629363))) (q (q (w 0x122a55cc3710999 0x1dc255dc16b05e2 0x4aa55ec2f105ca 0x4ae18889ef08aa) (w 0x150255fc3110949 0xa4c28b8629096e 0x6340c586130c1e 0x18743da8311094a)) (q (w 0xaf417e845506fa 0xb3c16588110256 0x1dfa095c4550c46 0xc4c1c042fd8866) (w 0x194021833c8eff 0x183c17b88970042 0x205c540815b028e 0x135c26e8203095a))))))) (q (q (q (q (q (q (w 0xba450287f30efe 0xafc15a82e3059a 0xb424f812b0c32 0x15e4168404388aa) (w 0xb45308043057a 0x10e09584550c46 0xb444be84550af1 0x10c4f7812b0c46)) (q (w 0x298c0dd80648407 0xa4c26181ad034e 0x62c0c6801f0c1e 0x12940b78619112e) (w 0x4ac17482e30086 0x11541018a050272 0x5344f68a808087 0x12040b0818b030a))) (q (q (w 0x4ae021877108aa 0xbf20c2c1a10299 0xc4430e8619102e 0x205430982910626) (w 0x13a426c81e703d2 0x12040b084ad1502 0x127c25280430ee2 0xd1a021c4550256)) (q (w 0xbb4245412b861a 0xf4c1eb85d88407 0x179c1ea870a8523 0xf7c2ea42918522) (w 0xf7c2e242938dbe 0xa4414986ec85fb 0xf1417389728527 0x1dfe01281b28c1f)))) (q (q (q (w 0x6da3dac0510fa1 0x10c315477f8efe 0x13bc27686250fa3 0x298e160842a8fe7) (w 0x2b06337828b0d41 0x1f4c2d181190c3d 0x24241b0866c8fa7 0x128a324c6490092)) (q (w 0x1243364ac38652 0x1f3e25e87ce958b 0x2b1e13a81130541 0x29a22b5c19d0ad5) (w 0x5640024a698fa6 0x56621c8a66800b 0xdca533c43101b5 0xf8c4c943738866))) (q (q (w 0x10d621a87b89327 0x26a23dcc4f71441 0x10b450349a98872 0x124e28a84929443) (w 0x160a486c5331219 0xa2c45645838556 0x23c614688f0915b 0x23d24f1c42d13c5)) (q (w 0xa340d448f58876 0x273621c89cc9593 0x268a565c4370765 0xa3428144398872) (w 0x2b3621484449347 0x10d24c9c4231325 0x10c43dc4295852a 0x10d614c89a88863))))) (q (q (q (q (w 0x124a3dcc42d083d 0x10a44ef4493897a 0x248e25d89229353 0x2662216c42d136d) (w 0x12d447a49998866 0x257608b895c91eb 0x26ea416c4f51059 0x65c25749b789ee)) (q (w 0x18be259862e9377 0x1dc24efc40b0809 0xc341fe42d185a2 0x2b3e00881408ee3) (w 0x2b2a568c18b0369 0xa45394acb8582 0x11f4502848a95a7 0x2b5e1a9833a95ab))) (q (q (w 0x187a56cc53914c5 0x20044a64adb9442 0x135422c494d94b2 0x2b762b0814094b3) (w 0x1b324a7c94f0d45 0x4da56fc5b506ae 0x2a0c2404ae18e3a 0x2a0e18887988903)) (q (w 0x2b8e22d84d50811 0x1a82215c2bf0855 0xe5c1e34ae58996 0x2b9e0498228872f) (w 0x4da574c465026d 0xac1344aeb83ca 0x189442b897495db 0x25d629e85390c36)))) (q (q (q (w 0x135a577c18914e9 0x2042a64af186fe 0x3342034af38aea 0x26b61b689ac95eb) (w 0x116257bc31312b5 0x25dc2ba4af99092 0x2bf6011826895f7 0xa24309818710a5)) (q (w 0xc2e18584cc95ff 0xf1c1e582e511a9 0x2c06011826c91ab 0x214c0bd82890c26) (w 0x6cc10f82890c26 0x2a040bd81991176 0x214c1448613040a 0x2c0c53e88529607))) (q (q (w 0x184c0c3826494fb 0x299a582c8530512 0x8c4244b0787ae 0x29f45758b049613) (w 0xa2430986231606 0x2c0e1408a8094fb 0x58c0ae8aff0365 0x29f63a58a7d10a6)) (q (w 0x214c0a2827d1605 0x29f41448613044e 0x12c2d14b038e96 0x2c160dd81cd0362) (w 0x1712585c8970f39 0x25d41208b0d8126 0x12c2d1810f054a 0x18645828b0b0372)))))) (q (q (q (q (q (w 0x184c30a85e91032 0x11643a581450512 0x8b43168625090a 0xa963a5814514fa) (w 0x211c2d182bf153d 0x1440b381d10c32 0xa94424874d007a 0x18a43a5853f0a7a)) (q (w 0x188c141828115d6 0x2c0c3a581eb04de 0xa9642982890c26 0x184c29fc89104d1) (w 0x2b7240cc2a50512 0x2c243a548918aae 0x29f60b38ad492eb 0x215c011877d0371))) (q (q (w 0x189422c84851032 0x14f429c885312ea 0xa943d282690c5a 0x18a414486130e96) (w 0x1df60a58226854b 0x277a152caff0549 0x524575481986da 0x187242bc229045a)) (q (w 0x12cc312497594ce 0x2a7e160861893bf 0x2b7631580430c4d 0x2bfe5458a8d15d1) (w 0x24fa581c27d04cd 0xb4467420b8416 0x9c2044b058052 0x14e41d880f2961f)))) (q (q (q (w 0x2c4638881368763 0x19b2589c6d1026d 0x96a58ac6d3027a 0x12f438f4b178512) (w 0x1da404e4b198982 0x2c6e05f85fa8ed3 0x219258ec2890f9d 0x12f424a4b1f807e)) (q (w 0x1bba24ac51502ee 0x96a590c6cd05f6 0x1444439425b8a2a 0x2c6e0638b1a90e7) (w 0x1a52591c2fb0b2d 0x1752592c5110a1a 0x19ea2eac0910106 0xf1a593c66702ee))) (q (q (w 0x31c2f44b2980fa 0x3042f84b2b8186 0x172c042866e965b 0x4142da45d58baa) (w 0xa240d44b2f8202 0x2cce38081369663 0x2cc259ac70f026d 0x4f43924b37807e)) (q (w 0x5dc59b4b398d02 0x23542024b37897a 0x21ea59dc37f11be 0xb64039838d0636) (w 0xedc22284490022 0x1a2440783d30772 0x1a14347863300a6 0xb9c178873280e7))))) (q (q (q (q (w 0xb8c175873285cf 0x11dc187860e871b 0xaf451a83a10e66 0x101446f88cf05ce) (w 0x10ec19e42e786fe 0x11de048821a8743 0x100212cc28904b1 0x2c1418984a30a42)) (q (w 0x1444384860f86fe 0x145438285170dde 0x148401484a2946b 0x2cf618984010812) (w 0x8c2518521080d 0x127259fc313004a 0x14b4297852112ca 0xb0418987070e82))) (q (q (w 0x1bbc59f8a830d9a 0x11b428a87050a2e 0x259a4b2ca350dbe 0xb044b284070052) (w 0xc4c59f8a830d9a 0x1c1c3a08a350dbe 0x145c28a86ef0e0a 0x1d06296852f08da)) (q (w 0x6342528a5904d9 0x20ba4b2c95b019e 0x19cc40381d7113a 0x149449f84d904d2) (w 0x115c28687090a3a 0x33c20389650e0a 0x1a34296853308da 0x22f432b482f8e82)))) (q (q (q (w 0x2ccc30f80fd0a06 0x7a401185fd100e 0x99413489590f4a 0x1c1c2518523095a) (w 0x1c14384818d0d4a 0x20bc37785130a1e 0x20be3a0868d0a66 0x6e454b815b1665)) (q (w 0x9b413481ff036a 0x14cc403829c913b 0x266c38249678d4a 0x28d638484590a1a) (w 0x7ac38381c312cd 0x195c29186a5146a 0x9a4136826f113a 0x20bc0158027005a))) (q (q (w 0x195e3a0868d08da 0x2a4a3a0c1d70aed 0x4f42a2482f8306 0x259e02486cc913b) (w 0x28d6261804910c9 0xa9252cc03f0f01 0xa6c1524a93851e 0x2d0e14485409683)) (q (w 0x9625a2c0530a81 0x1cdc3574b47817e 0x12f436a4b49918e 0x5940e94b4b8986) (w 0x22620e9c06700c6 0x7ac26d4b4d896e 0xb0425f833a969f 0x237609888dc96a3)))))))) (q (q (q (q (q (q (q (w 0x14e4138823d0539 0x2d5601e829496a7 0x186a5abc3130949 0x1b7c1508b598216) (w 0x14441398a1c96b7 0x14fe0c4853e943b 0x12cc23687b71689 0x2d641514b5d8dd2)) (q (w 0x1b725b0c6df16bf 0x24fc375850f0922 0x1a244cd85210a36 0x1ff411e8a1d16c7) (w 0x2d745ad8b61047e 0x1bb422586390dc2 0x148c53a4a1d8dce 0xa7a5b2c189093e))) (q (q (w 0x153c11e8b6784e2 0x1a2428884530b22 0x2d7436f8b5916ca 0x70c0e381cb0ca6) (w 0x18e43708a1d0376 0x1ba437386ed0896 0x7d623681f4943b 0x1a8250eca1d0d41)) (q (w 0x287650e8b5d9526 0x138c2cac9770b29 0x142c28383d903f6 0x12e40fa4b69853e) (w 0x20aa5b5c053143a 0x2db649f81eb0a3e 0x2d645b44b6f8ffa 0x14543448b6f16be)))) (q (q (q (w 0x121436f86a116d6 0x1edc22586390dc2 0x113437586ed08da 0x2d6414f4a1d943a) (w 0x2d7450e86e896d7 0x2dc60c38a74943b 0x1dfa0bcc179034d 0x13244de4b738296)) (q (w 0x1f940a58a7c96eb 0x240a14a7d96e6 0x1f020a1c1a70352 0x112c53e4b7794fa) (w 0x2d825bcca1d0dca 0x2df65bc8b7b8ffa 0x16445be8b6712ed 0x287431c86e1089e))) (q (q (w 0x1ff436f8b590dd2 0x12c44d54b6796f2 0x1a24374805316ce 0x50c0b8854e96cf) (w 0xa7411e8239047e 0x1a2437686390dc2 0x2d9c32984b70386 0x113c2c885630dd2)) (q (w 0x93c0d34171943a 0x55456a8b450272 0x5c413982710a9e 0x18e4370844f0b22) (w 0x1a2450e86e50896 0x2d9c32984b70386 0x194c25b89ab0dd2 0x1ba4029868916ce))))) (q (q (q (q (w 0x5bc5ab86dc82e3 0x8fc37581430a1e 0x15045b08b6f0472 0x158c37680530896) (w 0x12dc50e844f0b22 0x5c43738b7d0ca6 0x2d94329444f8dd2 0x1b9c22781bb0386)) (q (w 0x113e0b886e90896 0x158e3758b6f16bd 0x14c22585410a1a 0x113c25881710dbe) (w 0x6fc3644b618dd2 0x121c23e89e3124a 0x1b9422586e30906 0x1bb437486df143a))) (q (q (w 0x1ce42c7857116d2 0x143424786eb08a2 0x14c31c86e10a82 0x12c436f8b590dda) (w 0x7342d881bb089e 0x70c3298a7d0ffa 0x1b940b886e916c2 0x28aa0b8c44b143a)) (q (w 0xa84281827304e2 0x1b8434481bf8386 0x1f045bc86530c72 0x13b422885910dd2) (w 0x1bb40b88b59143a 0x2dbc151444f8dbe 0x194c0e18b59089e 0x1f042768b790dd6)))) (q (q (q (w 0x1b7c37486ed02e2 0x12430d41718896 0x5c60b886a0889f 0x2b041468a7d0ca5) (w 0x2874372844b0d42 0x61c559417182e2 0x2c2c139807288a3 0x158430d855701de)) (q (w 0x4e4116814100fa 0x7dc118823f0022 0xa8415187e108e2 0x6840b886390dc2) (w 0x1bb424287b7041e 0x12cc02986df16b2 0x1a22039ca7d0dca 0x1b9c28a850d0ac6))) (q (q (w 0x14c36f81f500e6 0x1a8453e86e50966 0x50617b859680e7 0x1ce350807316f5) (w 0x1a820fac03301bd 0x3bc30d448796b6 0x8c4116807d091f 0x93c0d381390a06)) (q (w 0x2d6402984b704a2 0x155e3298b630dbe 0x2d7a2b0ca050579 0x150424385570ffa) (w 0x1cc32984b70d42 0x186a243c6df00a6 0xdf403e86dd123e 0x28140b582bd045a)))))) (q (q (q (q (q (w 0x79c405814908fa 0x12b428d84d909ae 0x1b8c34489330956 0x1b7c5ac87b70f82) (w 0x2db437684ed0dd6 0x121c3e084ed0dd6 0x121e37686a10dce 0x3bc09c807d03b9)) (q (w 0x2ec0b7861b034e 0x7ac28f826704ca 0x143434486eb127e 0x50a28dc0530a2a) (w 0x2b540aa85490abe 0x2d4c0d384a90272 0x13bc25b81770926 0x50c5b686888287))) (q (q (w 0x15043db84ed0dd6 0x1b841078b590a36 0x194c25b81710c72 0x2dec37686df00a6) (w 0x1ce24380730d42 0x15720a1c0510f39 0x121e0a581558316 0x12cc25a86e50d92)) (q (w 0x241436444938dce 0x2242254c34d06a6 0xa8411e823f04e6 0x1f8423880110546) (w 0x1bac22a86e5090a 0x5c431c86e10a22 0x2bac132451b96b2 0x211c29184ad02ce)))) (q (q (q (w 0xcec17b82bf106a 0xf436483530b1a 0x52c42481430366 0x62436f80530dc6) (w 0x4e457f843e8287 0x12143d284710502 0x6240a186e508b2 0x1bb42a0851b0d12)) (q (w 0x83c24980530dbe 0x50e32986e702e2 0xd741a4804f0b61 0x9bc14e4493869a) (w 0x1cc0a18b7a8a37 0x63441241438d42 0x1b74150826f0aaf 0x1bac288850f0d12))) (q (q (w 0x158e36f8b590dce 0xf6c0d4844f0585 0x6fc224824f0afa 0x145c36e84a90542) (w 0x14c25b86390dc2 0xafc36f8b590dda 0x10fc11889a2837f 0x4409c81bf0d12)) (q (w 0x1b9424287e108e2 0x5c45ac856308aa 0x150437686df0dce 0x50c5bd84b700a6) (w 0x1e92008c0730d42 0x9bc41541439182 0x1baa161c2a1037f 0x1bb43db84ed08aa))))) (q (q (q (q (w 0x1cc3738011089f 0x1b7c5ac82c28023 0x145434482c383d6 0xd22254c48d08b6) (w 0x12a40394563807a 0x4425880530a82 0x1b7c5ac885f0d42 0x140422444a98d42)) (q (w 0x1b7c3768b590546 0xb2c42545718a6e 0xd4c364834d0926 0x125c01e8a328927) (w 0x124c32981770f9e 0x1b7c3e083530d92 0x5c43448571069a 0x1f02249c52d0962))) (q (q (w 0x115c25484930586 0x1a84008848d08b6 0x13c568401180e6 0x16c40dd84b50d92) (w 0x440e18653039a 0x11c2039c6e70d42 0x157c24287e1159e 0x2b42161c23d0a92)) (q (w 0x70c32986e7112e 0x124e00881bb0d42 0x12a6029807313f9 0x71c161848516d1) (w 0x2da2161c1cb0386 0x121425482c30472 0x271437542c38dca 0x1b8424982c308aa)))) (q (q (q (w 0x1bb437381710c72 0x1b7c5ac805300e6 0x2daa039c6a10022 0x9f440581450ffa) (w 0x29d40d9826f0502 0x1b7c03986890312 0x440e186530376 0x29f2039c6e70d42)) (q (w 0x1cc3e087b7089e 0x440e186530dce 0x12c45a240738d42 0xb0e039851502e3) (w 0x6ec1618ab10d11 0x7342d881c30ca6 0x194a161c6a10022 0x1a8400881c316ee))) (q (q (w 0x113e16187b70586 0x1f02249c04b0ff5 0x6ec227845716e6 0x1a8400881c30ca6) (w 0x461618073091a 0x1202039c0510369 0xc4c4b242c388aa 0x2d7400886e8889f)) (q (w 0x1206144829e8023 0xe02254c3030945 0x15da2afc4dd1316 0x2342a145718272) (w 0x160e2c183f68afb 0x21ca2c7c35915f5 0x145437346538512 0x1b7e28886ea8d93))))))) (q (q (q (q (q (q (w 0x1252371c4c10a81 0x2242be449585f6 0x1b9e02481ac8afb 0x95a3e7c13d0aed) (w 0x139c2b042578512 0x175430d456188aa 0x1fee13786528fc3 0x129444b802907f9)) (q (w 0x64c0ce84a28ffb 0x217e14489fc904b 0x2d0a439c4ed0dd5 0x5ac4c448918a2a) (w 0x259622a89ec924b 0x15824c4c26f0fcd 0xe3c27145618956 0x28821c7c5070a16))) (q (q (w 0x102c3dc44e3879a 0x271614487469317 0x278e0ff8205044d 0x26f24fec0490529) (w 0x9c4124a1d828a 0x1ecc433871e9457 0x2ace11c829e9467 0x1cc2560c2390bdd)) (q (w 0x78a567c4f109ee 0x61c2b641e3926a 0x24d625e89b68adb 0x4e40d181b70139) (w 0x78a57dc1bb007a 0x1f9a0f1c12500e2 0x7241514b598382 0x10c4ef41c9846a)))) (q (q (q (w 0x22f2021c8450c52 0x1ee433e49df80a2 0x2d763dc872696b7 0x26525afc0150169) (w 0x12421a499589fe 0x2d8e01f80f296c3 0x185404e8a6d01e5 0x2d9e25886f896cb)) (q (w 0x1b5a5b4c03d0869 0x16f25b5c4bb0962 0xd561aa85af06a6 0x2dbe27f84fb0cf1) (w 0x2dde0bd81cf0369 0x18425bcca210cf9 0x288434f4ac5958a 0x222449e85ca96f7))) (q (q (w 0x222446585ce927b 0x175404385c49113 0x15ec3344087874e 0x299437c48cb8c2a) (w 0x12a625584a894cb 0x1ca21d4c3a907ed 0x22625bec50f0a26 0x11443d48998982)) (q (w 0x293c1ba838b062e 0x111416e83f707f2 0x143c0608411088e 0x8f413c812886eb) (w 0x70c28182a1047e 0xe2e11c85028253 0xea622283a901dd 0x111407783eb076d))))) (q (q (q (q (w 0x140e430871887d7 0x21ea5bfc5130e09 0x143436c4b8186b2 0x10d433e4b838daa) (w 0x2e1e5038628970b 0x1b525c4c3550891 0x1c125c5c6cb0a26 0x12dc36b4b8d9332)) (q (w 0x14343884b8f8986 0x2e4e14f8a7e9723 0x17ca5cac9990c4d 0x104c2ba4b97949e) (w 0x2acc3164b99882a 0x145c1d44b9b8c22 0x2b743124b9d818e 0x26f60a489bc973f))) (q (q (w 0x14125d0c03f0529 0x1552230c46308c2 0x8c411645058aa6 0x6ac15181390aa7) (w 0x17bc279860a8aab 0x2e96085857a9747 0x21ea5d3c16f1591 0x3145c04ba9818a)) (q (w 0xf3c1e883a9088e 0x111c18b83f88753 0x143437d4317881e 0x17e25c0cb7d0dee) (w 0x6041344bab86ea 0x18e45d586dc975b 0x18e637586b70dc2 0x2c0a01cc03901c9)))) (q (q (q (w 0x392581c13715d6 0xa3c4434bab92aa 0x115443648878216 0x31c3334baf8e9e) (w 0xe614380389763 0x3825d9c02b065d 0x57c1164bb580ee 0x42c14783ea976f)) (q (w 0x2236446872a9773 0x1b62108c2111469 0x9145094bbb89da 0x90c0f38ae69427) (w 0x2efe4fe86da977b 0x18a5e0c9d504cd 0x2ecc0724bc38066 0x2f1607e8a4e9767))) (q (q (w 0x18aa5e3c9370e05 0x266433d4bc98a1a 0x2b3c43986ec9797 0x285e50b822c90e7) (w 0x142e11c83d30a15 0x2f3639385130df1 0x2f3e13f827b1501 0x1b6a560cac10c15)) (q (w 0x2b825e8c66d0472 0x19ba514ca290472 0x19be5b786e509fa 0x29c2372c4110f71) (w 0xa825e9c287050a 0x13bc3124bd5851a 0x44c2fb4bd78c5a 0x2ae60ef8ab897b3)))))) (q (q (q (q (q (w 0x2f0a5edc40d0ae9 0x57c0a74bdd802e 0x2e365c686ee97bf 0x29fa5dbcbb7016d) (w 0x20e42a04be18502 0xea61d4844497c7 0x1b8e277850d0dc5 0x1e5a5f2c0ff0be5)) (q (w 0x10441b9479782ee 0x2fa6288868297cf 0x19e25f5c193026d 0x2c425f6c4f909ea) (w 0x1ca25f7ca710a2a 0x2fc659286990a2a 0x1b525f9c7c30a81 0x19c25fac6870a2a))) (q (q (w 0x1caa5fbc6fd09e6 0x184a5fcc69b0a2a 0x16825fdc6270a2a 0x1bf25fec0ff0212) (w 0xcba5ffc72b0a26 0x19ea02cc05d00b2 0x1c9a600c6670a2a 0x2b9a601c69702ee)) (q (w 0x168a4e4c0931392 0x184a52bcbfd14ae 0x1a5a5fec6870092 0x144431548a99152) (w 0x301e07f8928980b 0x302630985170c39 0x302e33384f30d35 0x187a07dc0fb0bf9)))) (q (q (q (w 0x45c3574c0d8af6 0x145c34c4c0f8bc6 0x4142e74c118a1e 0x144437d4c138216) (w 0x1712608cc110d16 0x173260ac10b022e 0x1cba60bc5d70a2e 0x1be260cc67d09e6)) (q (w 0x17925dcc6e91772 0x199a60dc5d70a1e 0xfaa60ec6710a2e 0x179a1eac3d5010a) (w 0x4da042c4f1010a 0x20cc36b43eb8e2a 0x174c1ef86da983f 0x2f265e486269843))) (q (q (w 0x186248ac5131229 0x1bcc09b4b87970e 0x30961ef869a9847 0x309e4cf819713dd) (w 0x202a612cc250b99 0x1ee437c4c2989e2 0x30841a9875e9857 0x1712616c445088e)) (q (w 0x167a08ac109022a 0x45608a85a3020a 0x30be37e84f10db9 0x30c630584f10bf1) (w 0x30ce37484f10e5d 0x30d639385150d2d 0x30de189890f0811 0xf2261cc323005d))))) (q (q (q (q (w 0x22d426a8c3b887a 0x30f6236892f059e 0x30fe34984ef0d35 0xfc2d980c70b51) (w 0xf9a620c0f301de 0x13bc3914c438572 0x13d43984c4589da 0xb3c45a8c3a988f)) (q (w 0x312602683489877 0xbe2625c3111449 0x10f43c582030886 0x11b416788b5143e) (w 0x110e0248ad68407 0x11b461d4c4d9842 0x26f609689bc9877 0x311e6228c470e49))) (q (q (w 0x11ea627c7b90e59 0x13b4397447b88ce 0x2eee5dd86da98a3 0xf22629c4f50e41) (w 0x1b243444c55859e 0x1b2c4a185f68d93 0x1b2a62bc79b06a6 0x1a5a62cc6870a2e)) (q (w 0xb941f3490b9216 0x26e262dc3c70796 0xe5c2754c5d859a 0x23e42d143979162) (w 0x317e49b86249163 0x21725b1cb630b3d 0x2b9c1e380b30732 0x247c2fd4ae78126)))) (q (q (q (w 0xdd437c4c619252 0x190c389872d0c0e 0x180409b4c638d86 0x319e1cc80b498cb) (w 0x1c3a634c4f70c35 0xd743034c6b89de 0x23e434b4c6d8b42 0x13bc3954c6f8b52)) (q (w 0x19c177801a98e3 0x6845a4401b80c2 0xb9e23382e69693 0x21a249c1cf0925) (w 0xa0c5e94087841e 0x976144825c97a7 0x2d4212dc28904b5 0x10cc4e34437886e))) (q (q (w 0x10be2178c06938f 0x11da491c5131245 0x794105447789fe 0xec629b83b08417) (w 0x72229bc28d0ea1 0x13cc28541c98516 0x151627985448a17 0x22622b0c46b0ac1)) (q (w 0x41c5ac4751852e 0x29660838a589133 0x2ae21c5c2970715 0x144c3cb4ab98a1e) (w 0x2d4626181a88f2f 0x762145c28b1135 0x10a44a141d9824a 0x10ee21d88329287)))))))))) (q (q (q (q (q (w 0x283206dc42901b5 0xa945cd41018202 0x7e623081f8941b 0x135a1bac42906e9) (w 0xa6423b442988aa 0x10ce219891488c3 0x1e5a23bc4ff1571 0xa2456347978512)) (q (w 0x25be147896e922b 0x10ea4a1c0ff1285 0x3fc5274ab98536 0x4a61468128958f) (w 0x4da1bac0ff06e9 0x30a45704197832e 0x2a7e54f862496b3 0x17325cdc5110b51))) (q (q (w 0x1732603c5e50a22 0x16ca614c5e10a2a 0x16ea639c5a90a2e 0x31d60bb8c03038a) (w 0x2b52418c1451061 0xf4c3464c778296 0x12fc36b46898d12 0x299a39ec73d0e42)) (q (w 0x12fc3664c7987a6 0x3ec30f4c7b8e06 0x2a0a07dca570b6a 0x271434d4a5780a2) (w 0x31f63978725138b 0x31fe39081c50b71 0x26e223ac4750695 0x1d5c38149b9857e)))) (q (q (q (w 0x28760968a1c9903 0x287c42d81610405 0x80e0e2875282c3 0x2ae22b7c56f0579) (w 0x13bc4d5475380fa 0x320e0eb87969357 0x321634985170de9 0x321e34b84b30d25)) (q (w 0x322638384b30e05 0x202c57083d31665 0x301660286129667 0x29c6538851114dd) (w 0x322e34685110e11 0x1a5a458c8b10c3d 0xf4c3834c8d8a22 0x1a6a647c72f0dd2))) (q (q (w 0x324e3988c918a22 0x324c1e986df0d11 0x298c34346df9916 0x298c3824c958d1a) (w 0x298e64a85150daa 0x249a344c6890d35 0x14543824c958512 0x1b4a64cc68d192f)) (q (w 0x13bc3854c9b940e 0x75c45f4c9d8e06 0x32860618432993f 0x3182651c2bf0c5d) (w 0x740744ca580fa 0x30de1bf8c36994f 0x32a639784b30e49 0x2a9a655c313119d))))) (q (q (w 0x32b658281b514e6 0x268a568c04b15a1 0x305430a4caf8482 0x1dbc0ee4cb19826) (w 0x2304133476f83d6 0x32d608586289967 0x2a0a65bc0c90be5 0x24dc3554cb9809a)) (w 0x1977 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(2,1188999232510689289),(7,6612357715470792692375182931247176),(8,1753174),(13,53198934889711963091353740),(28,8117346603139205382289),(33,16308363294),(41,95),(44,71334740848004539675189385),(57,113811266068650),(66,684612570140893207),(67,83568722632727),(78,95663820357678),(109,4243188036150737166358),(110,14832607381),(118,28413114212497433196412942),(125,10470162465),(128,1906766880251053822287523365396494),(136,8412701704141745488026),(138,83572548182049),(148,8194393095520625958989047787683869),(149,1058466322915647630),(160,914281307998478367),(161,601695383127035776167529807904),(166,1040455772025569454),(170,129206509232294),(172,396364601467789343),(176,1089998118585032911),(184,549504033309417534),(188,6044430440735662447284741625708582),(194,1040455772025569327),(203,1067478468093370536),(207,129206173802669),(222,117269494144196338226946082),(223,12550815805),(228,292764215100571665),(233,62870562861605474578579596),(236,247607957310063223078939590662),(238,1094477526070509718),(240,11289920813158069854226),(241,34456821090472030252523526),(250,6936696433977169445009),(252,2454463750349346649189708462620738),(257,34156212967058508525854737),(260,13960339654),(261,8966135536155247419546),(264,35968457975834282608156703),(285,8966104026902922125513),(299,806211407535628330),(300,549472143847866394),(301,481918149437243418),(302,549471593488007194),(324,516155),(325,544971292731113504),(328,10201276503),(329,14362542169),(330,409860003831472142),(338,516126),(344,14499591248083033849922),(353,8966176092743230144678),(354,1058460275534569670),(355,14352080331592878678034),(360,73450914556265487358607560),(371,1094502817254269082),(377,119308287082633),(380,8929264583050610270409),(382,684613670324084766),(383,1486246157188956235),(389,532374064255357168497080418354),(395,36875816589984887401087002),(398,4501501008774590865485),(416,8412701700842472407194),(426,113259362132049),(435,14027440272),(436,12416573609),(439,247615514129579597174357114886),(441,3948017612972643049501),(442,19109680920556403959044094108176211997),(443,12470512451469814947858),(453,4464621008333423632416),(454,1094495120404390089),(455,112434565867713786131447860),(459,1103514964042612886),(464,4058639521273291726862),(465,128657491705979),(468,91301561244720474489726421603211846332740013759127558),(472,4390716941745265041422),(490,2393564522011632934011561415270425),(501,98967590600816),(505,134706483552362),(510,8412701699742960402574),(513,1094498968359354550),(523,247616118703174372530829410332),(525,1026942225773822109),(527,4169401061505434771488),(532,1099011915513651410),(533,7342335619424651501590),(534,4501537040870077489214),(535,436881601528569878),(536,517963990832963654),(537,481935743771074586),(538,391843406298734606),(539,463918595744325646),(540,1012661248707267142652436668430),(541,2914864812663677116438),(542,1040456873416532166),(543,1094477526137757862),(545,279807697917627076529539637279),(551,129208053096635),(552,102816284008621),(553,194621209395299),(555,15705358563),(556,16242229475),(557,16242262243),(560,391843957598109727),(567,1035927981598662798),(569,8523422700980246069390),(570,512568232257444774751155011622),(571,4243192539750297198647),(573,127008962789574),(576,292766965087797280),(579,1058472919918108847),(580,4058765631409378418702),(581,15638003880),(583,64680999724612173204504598),(584,129207382007995),(585,11745468561),(586,3984978655114472939567),(592,119309226336310),(596,129206509478058),(599,130307833036972),(613,1035946125889749142),(617,16443400371),(625,977343248056573984),(626,8929215044004330725581),(629,134706416484532),(641,15369650290),(642,2203913),(645,4464580493531110973495),(652,14610375311811408511034),(653,851216067862134832),(664,553996086386753568),(667,292764765259038737),(669,1094498968963571890),(671,1058470169864003759),(673,1751936541212688390),(674,4464503913093844484121),(675,1769950939722170374),(676,14315123789751604543522),(677,1823994135250616326),(678,1842008533760098310),(679,15089887040847405711394),(681,100616455241785),(682,3712052372727899697046269599154190),(683,129207314645179),(684,27505977261037230997348369),(685,3187015),(686,113811198918822),(687,1094498968896454834),(688,9039999101135031689382),(689,114363102445583),(690,11031603344631304355874),(691,8375353294700285845542),(693,130307833077937),(694,103366643802269),(695,69823878770938177635631308),(696,752167662586880050),(697,14942313105852063088706),(698,15052993570294320398402),(699,544971292731129894),(700,133605831139541),(701,391843406298734618),(702,14351864157160289329175),(705,1360500642486940681195683245894506461473751058),(708,120960977551517),(709,3579078213603831308302),(710,508960089509019662),(711,153824247165813226898073070772647151149090),(713,120410416423054),(714,112736502093620529255030818),(715,414381198463688735),(716,3579024168757156331537),(717,396364600662482975),(718,4464575989929940025369),(722,8966176092744169619654),(740,1094504467595583695),(746,963870386016215063),(775,133606435152087),(791,544997684231815238),(796,329429556983175493383717258991095421075487),(804,63173938059685388611739663),(805,833201669352685600),(809,517946946456313882),(810,1026919682966651047),(811,8255234144),(812,927841585306673206),(813,121508585619610),(814,1053942376617959478),(815,66196141802114401211973664),(823,126458199982199),(836,117660227149882),(868,1053959973032124502),(879,1089988770051088473),(881,36574249276421277017948207),(882,4169401059855294529565),(883,33248374904214966652682271),(921,1094495120471548102),(922,783705507583754289),(923,95667176218673),(924,133605830910133),(925,508960089509019718),(926,15436726383),(927,74055672541911589154381974),(928,806210858115325990),(929,531485236149411875),(930,125359158403281),(931,4501537040870480265278),(932,113813011112078),(933,1491007),(934,1040428282691272873),(935,15436464239),(936,463901001410535438),(937,680086977596620831),(938,126454038577241),(939,4501550551669362376766),(940,8966135553749580988598),(941,28413114347620815381717014),(942,8043618151645263175702),(943,10201464921),(944,1058459725644046478),(945,114363102478507),(946,1058459725644292241),(947,1040450275608510671),(948,102266259095598),(949,544999334170386520),(950,837722313356206107),(951,8966153550553756844182),(952,8670996655768945770638),(953,1026940026482163865),(954,12215238719),(955,4464404833901572522009),(956,463919145969926223),(957,436897547735801887),(958,1040432681274720431),(959,11812593830),(960,3468280637427441385486),(961,1035907085978312785),(962,79171347423262),(963,100615380738099),(964,2028404386888390116774549011972102),(965,1040456873416392902),(966,1094495670428688586),(967,1040449725382910150),(968,1026940026280878283),(969,8412692695292820635790),(970,1026937277300465809),(971,3948013091778883608607),(972,1035945575932575886),(973,981870488190722141),(974,1058448728514674830),(975,33249260347934903160397866),(976,1094477526137757846),(977,124807925784691),(978,1094478076094898346),(979,126458199482487),(980,702623118883528763),(981,114363101986887),(982,4464643554371925893176),(983,932355637073027214),(984,101167352135703),(985,15435948139),(986,968388282986971311),(987,15436791927),(988,508960090381475872),(989,963872580207853600),(990,126456051916854),(991,12214788183),(992,14362787959),(993,15436529783),(994,761200153763561526),(995,1089973926376104090),(996,120960977592518),(997,1040440377856114857),(998,1040432681274695830),(999,4464575972337149952047),(1000,129208119345182),(1001,9664208929),(1002,896278454763905098),(1003,1058466323519676623),(1004,34156212980577554080808998),(1005,118211527385238),(1006,36574359983911165934223398),(1007,4464643552723061112888),(1008,963870386016665623),(1009,436879402505281550),(1010,1044962122311065775),(1011,292766964349403167),(1012,102816283861146),(1013,292766965087731744),(1014,86322065391674),(1015,1040449725382910154),(1016,120410416455834),(1017,129200737411102),(1018,113261912449102),(1019,117659958960192),(1020,117659958960158),(1021,851243555451494426),(1022,8670996659618042208458),(1023,1040432131183337622),(1024,125359158419656),(1025,117659958714422),(1026,4169243410226689130510),(1027,12214599737),(1028,14362271840),(1029,963869287847886934),(1030,14315123807345938333762),(1031,117660227395642),(1032,14362271774),(1033,7986405406),(1034,12214788126),(1035,13825335326),(1036,120406858768467),(1037,96218677297307),(1038,12416393279),(1039,120960977592474),(1040,12416606375),(1041,292766414593564689),(1042,129206173704365),(1043,133606032556210),(1044,16309330098),(1045,12617998514),(1046,517972787932676158),(1047,129207784399021),(1048,8670811988390934077609),(1049,28412671625756449282711574),(1050,1062978718233223343),(1051,16241320000),(1052,12214788160),(1053,12214788192),(1054,1094504467595583658),(1055,1040449725382910094),(1056,968388282987126926),(1057,1044962122311000233),(1058,15704383518),(1059,1044962120432017583),(1060,1040432130981970062),(1061,7896143326083057901743),(1062,8486340029205837258813),(1063,8929061886975671803965),(1064,113261375512640),(1065,1425471),(1066,1040450824424702118),(1067,69823878640316744065187990),(1068,1053905541636317280),(1069,1040455773166624934),(1070,116560246309013),(1071,517974437200117819),(1072,16309330130),(1073,113812004274351),(1074,4058499894839288782862),(1075,15704383591),(1076,1035930179346415643),(1077,977394931881607310),(1078,15704899695),(1079,113812809629815),(1080,14295900304),(1081,16242098295),(1082,792727553399988360),(1083,113812742193233),(1084,102816753819802),(1085,247613398103517356855681761286),(1086,247607957051759260403119570950),(1087,6161744005855072501830),(1088,55617229250801190030196872),(1089,128649974456375),(1090,797172872333721632),(1091,851233660249505823),(1092,10201014327),(1093,36876480744837932821069866),(1094,1053944579064004651),(1095,8523422700980582056135),(1096,531485236350664763),(1097,15772434587),(1098,1058466322848465038),(1099,15772434575),(1100,292766964282286097),(1101,4464404833902042415136),(1102,299617156619161784526542594073),(1103,8523413693780991590574),(1104,8929260061856581927062),(1105,96216797241383),(1106,4169256927623446388768),(1107,66524279136286),(1108,837748699420827695),(1109,36876591447815424003498039),(1110,4169256924873861890073),(1111,1026941125658230984),(1112,5313171251669196079134),(1113,4464643520833666670617),(1114,125908511481958),(1115,3357699267022003896351),(1116,8412692696942356586638),(1117,103915594293390),(1118,96218677321870),(1119,7785075503138874343474),(1120,851216067862069280),(1121,56523849801464235422056480),(1122,95667175825457),(1123,79169199677487),(1124,1103448437078949944),(1125,819702965232467994),(1126,972895730905194646),(1127,1094495120404332698),(1128,1040449725315760270),(1129,13960339611),(1130,8412710711340798935190),(1131,8412710711340798976150),(1132,118211594494102),(1133,99517681959056),(1134,12416557208),(1135,120410617782426),(1136,1044962121573064870),(1137,120960977617099),(1138,14765744338),(1139,103366643802266),(1140,126456253759655),(1141,1035928531555958934),(1142,1103448437078818872),(1143,73449991975806942420074552),(1144,4169459592354651783182),(1145,1094477526070542490),(1146,508950193568473105),(1147,119311374598343),(1148,4169401061505165950993),(1149,113812742299790),(1150,1094495120471548054),(1151,129207314784410),(1152,292766414593589277),(1153,553978492321464352),(1154,1058466322915647686),(1155,6715263390866586460175),(1156,6715398548333900587023),(1157,968389930844643440),(1158,553960348433203222),(1159,5718914035301942026262),(1160,3579060197554175295513),(1161,1094498968359362743),(1162,436884901942657053),(1163,8560329705972183711912),(1164,127007620407462),(1165,4464621029227030569039),(1166,4353927056184646000702),(1167,409860003831472150),(1168,36876185524866912287866959),(1169,481939042305957930),(1170,1040455771153162409),(1171,2914864804417272758289),(1172,3468253615829677219862),(1173,36876185524866361928048666),(1174,8412701704141745504456),(1175,1040449725517127830),(1176,1094490172064940138),(1177,133606502392039),(1178,4243233073796210999343),(1179,4501550550020094935102),(1180,129207784661197),(1181,129207784562893),(1182,100065759207481),(1183,1099011914909311159),(1184,133604756594739),(1185,3579078211952684802070),(1186,33249039131134402605752334),(1187,33249039131134402605867025),(1188,28412671625748202878320657),(1189,28412671639259001760432145),(1190,1094500068475076762),(1191,65890036260734337454178333),(1192,3357699264821437128733),(1193,1094503914618151066),(1194,995348850271780896),(1195,126455716888743),(1196,129205234262173),(1197,120410617757883),(1198,4464548950739855573017),(1199,3579091738697773875229),(1200,8929206034605448298646),(1201,3579091739248066830361),(1202,1094503917570941109),(1203,927794302950825999),(1204,995415378108162204),(1205,3579091739248066830365),(1206,4353683833214512390166),(1207,436884902009831455),(1208,64987511112390551941013536),(1209,8486475169637500305608),(1210,8043298378478862450710),(1211,123616834470152191827386402),(1212,4169401061505434845263),(1213,7933054830278254051511),(1214,1067482319605629128),(1215,36875705900513246224801823),(1216,1058448728716075162),(1217,3578947591070816616470),(1218,824256049930616982),(1219,120410080518298),(1220,851216066922414111),(1221,995357646566055968),(1222,129758144315579),(1223,2398355985748245848089),(1224,69519654644284510375231550),(1225,1094492921246490777),(1226,391843957598208031),(1227,73450877653768491484414152),(1228,531483586009358398),(1229,15839617250),(1230,1067478470241165512),(1231,1094503917571096746),(1232,28412671625756449282711578),(1233,508942495779250208),(1234,936862534564536490),(1235,133603280773303),(1236,436899197540114461),(1237,36574064808980539922432059),(1238,972895729294188627),(1239,120960977158227),(1240,3468402267056396263453),(1241,4353949575832050294846),(1242,5571340082712265613338),(1243,4243246591742388658238),(1244,118761684787223),(1245,130307833036971),(1246,8929264565456276480169),(1247,833201669352587296),(1248,4169256928723025125408),(1249,972895730301067417),(1250,56219552158131075809075294),(1251,481935193277063238),(1252,534855084556336815274632355976),(1253,36876591452328370553708631),(1254,3210012709596625575950),(1255,252563344724350999822212415494),(1256,66499000144567690397483039),(1257,120410079993883),(1258,698105774689484831),(1259,534855082268661278025188073498),(1260,2398355985197953187869),(1261,1089973376687325334),(1262,15772115101),(1263,113811198918825),(1264,1067474620272427162),(1265,103916131229862),(1266,125359158263965),(1267,133605830860978),(1268,8929206035155875692742),(1269,990912328505090250),(1270,133605830877365),(1271,1094504467595583690),(1272,797172872199495712),(1273,1040450275608436886),(1274,67959012582317134502898406325194252306),(1275,8929210537655118815386),(1276,129207382007965),(1277,118761685434439),(1278,3357663238224448061471),(1279,1094495120404332701),(1280,8966104026902921928857),(1281,129207784521915),(1282,127008761258150),(1283,4169401061505166336032),(1284,986391685037965469),(1285,1089973926376063130),(1286,819690870336127006),(1287,8929070911221921120426),(1288,2398355985747708993565),(1289,65288746528717261354746001),(1290,5571353593511147724826),(1291,455617248347785962607578832938),(1292,1094478076094898330),(1293,102816485294234),(1294,8929061902373466005673),(1295,1044962122311327951),(1296,508960090113040416),(1297,1058472920455176334),(1298,113813011087505),(1299,127008023118031),(1300,6715425585332478287929),(1301,129204495949967),(1302,8412701696994047139994),(1303,120409073991837),(1304,1035927981598785678),(1305,15705358447),(1306,355810761995763743),(1307,13893156945),(1308,133605831155925),(1309,129206576603278),(1310,129206576603281),(1311,56221765636780341953028118),(1312,6604483882421463040082),(1313,1058449279075868826),(1314,1090000317876617386),(1315,133055538471123),(1316,129206509420686),(1317,1094503917571219669),(1318,113813011087535),(1319,3357586662186302021646),(1320,8523422699330979070151),(1321,69823878784447326914666650),(1322,133055739773139),(1323,1058472370632253615),(1324,3468280645673778593809),(1325,1035927976296177703),(1326,65889777875698621601808409),(1327,126458401571015),(1328,129207784546474),(1329,4746593934770265498480691198484502),(1330,65889777875697522023071775),(1331,517963990832963606),(1332,1179681),(1333,102265051283483),(1334,113253993013263),(1335,1089970077414260850),(1336,8929061900173704495227),(1337,96768768688283),(1338,846779546095444138),(1339,3579091739247462580241),(1340,6899915550115629490349),(1341,133055739748507),(1342,127008761110703),(1343,98967590600768),(1344,98967590600734),(1345,1058472370632253582),(1346,1094503917571063974),(1347,1035945567341568064),(1348,1094503917638443174),(1349,102816753819818),(1350,101716571013289),(1351,8929066404873380405418),(1352,121510666354899),(1353,532543),(1354,129207784300717),(1355,842269349196808334),(1356,833262149740863630),(1357,702645111263797276),(1358,981868288160776281),(1359,1035941169831927838),(1360,3579078226248483471389),(1361,103366643630223),(1362,7600878270131204579382),(1363,1094495120403939471),(1364,102816485359786),(1365,100066027626524),(1366,1058470170803527855),(1367,7785075489943124000794),(1368,102816149790865),(1369,4464404833902378016800),(1370,133055537700894),(1371,436899747295928345),(1372,355810211233259542),(1373,15638143161),(1374,1094503917571219657),(1375,129207784562858),(1376,819740898450939932),(1377,1058460825156141226),(1378,927841582420713487),(1379,3579078211952684802062),(1380,4058576456583313965070),(1381,4353895520541424107599),(1382,436899747497443360),(1383,16241320023),(1384,129204428857489),(1385,11812593819),(1386,127008760987814),(1387,34156213124710336490422286),(1388,31133418919791602168225814),(1389,508955141706350622),(1390,127001244287006),(1391,927820695659610193),(1392,98967590600824),(1393,8634098664021563957402),(1394,8486448143087906242624),(1395,65289927187904618030137497),(1396,124806650757288),(1397,8412557571359201657000),(1398,111613048217770),(1399,1058449279075877039),(1400,1099011914909573335),(1401,16617053857906804222867422093523476498),(1402,990912328102273181),(1403,129207314825403),(1404,8929246549407895470222),(1405,423372453121941519),(1406,103366643761295),(1407,8375664084311025746090),(1408,102816283967631),(1409,8412557571358731862170),(1410,133605361377451),(1411,4464630029828476837910),(1412,1040432130981970075),(1413,1058470169796796582),(1414,968374535332282392),(1415,120410617364623),(1416,1053941280395296874),(1417,927840490828922958),(1418,8486430115490425069607),(1419,549472143847800858),(1420,128658296397871),(1421,981870484633411611),(1422,481917598943272974),(1423,4058499894839288782865),(1424,981897975645864011),(1425,3948017612972643278879),(1426,128655343706227),(1427,8633913996085943459883),(1428,118761685925911),(1429,85768014356507),(1430,6862891406993494630427),(1431,79167052046361),(1432,4058549434985549742094),(1433,963869287847886937),(1434,1035926881885814886),(1435,3947868970543292342289),(1436,1035927977906790439),(1437,8966144560948835467414),(1438,15772377298),(1439,15772377231),(1440,516143),(1441,549504033107984443),(1442,67078129041470),(1443,4501275802401721540637),(1444,9664077871),(1445,128656685785135),(1446,34155954712645875041427470),(1447,1099011913835569335),(1448,2914864813214439653390),(1449,4464648029931456340016),(1450,644064778452729887),(1451,129207784661162),(1452,963869287847886967),(1453,6715051742576968646688),(1454,8633553661389060038688),(1455,65288783422201560281809041),(1456,3210089283435748392991),(1457,3083282814898412462854855486275606),(1458,62266099600464606927257622),(1459,119854217388122),(1460,644062579161038879),(1461,13825335403),(1462,133605830910135),(1463,126456051982423),(1464,103366643810479),(1465,127005875372207),(1466,6863017558368784269427),(1467,842269349196734606),(1468,6715051740377945391136),(1469,7600567518458448183328),(1470,133056611442779),(1471,128651115626587),(1472,133056612221051),(1473,1089999766509543502),(1474,6715119293819445829646),(1475,7600495459215142551582),(1476,7600707130047299518496),(1477,1053962173397557326),(1478,8634058076092466061374),(1479,13825335343),(1480,128658229387379),(1481,54408008319258495233228832),(1482,8633607701285181046814),(1483,47151464560656416111845390),(1484,123314123386407213708361757),(1485,837748703783444496),(1486,1967626492090249233019706968113183),(1487,62679277158430),(1488,3357573159633824243729),(1489,100066028085276),(1490,3579060199205053390874),(1491,6309281904905026920462),(1492,16617195854582279560451134474103775238),(1493,3813489193755106008996229065408544),(1494,103366643785882),(1495,133605897912431),(1496,6863008500583537827867),(1497,584374197137547170308611612812),(1498,66498779112442267255906444),(1499,65288783485260751829147798),(1500,36225803612981841767490158644999479318),(1501,133054732361806),(1502,1094492919233421465),(1503,62264107338591097627869215),(1504,56826413405859704702500895),(1505,7674566196924947480712),(1506,3357600189477858549774),(1507,69517736178391197170778174),(1508,133056611442718),(1509,70728875593773426107990070),(1510,128657491189872),(1511,851283145185796126),(1512,927841584031473721),(1513,103915124400186),(1514,292766964349526048),(1515,15436013598),(1516,7600761173241754034209),(1517,1010189298781447905144931418178),(1518,62871558931740610635374734),(1519,126455515504777),(1520,851283145991192640),(1521,6715164342464264273982),(1522,702614872478982175),(1523,3948040130970779901981),(1524,102262836715584),(1525,1026919682966642856),(1526,126456051982451),(1527,8633913994994351669371),(1528,133056611958907),(1529,8486321996116167213118),(1530,1053955574985613390),(1531,119858982215770),(1532,128655343706232),(1533,128655343706142),(1534,927843781712404495),(1535,128657491189880),(1536,1053944579600900150),(1537,1053944574902657067),(1538,133053390217246),(1539,1089973374606598168),(1540,119859250683934),(1541,102266796171322),(1542,432393396674625562),(1543,83570400698401),(1544,133055538217083),(1545,83569393541151),(1546,83569393803297),(1547,981886983549706264),(1548,12214788208),(1549,1089990966792642584),(1550,981886985562972214),(1551,510065149576793017750294618134),(1552,927825092632322126),(1553,981883686357368922),(1554,837753100084912186),(1555,1094503917571096749),(1556,1053944577587634200),(1557,8043217315884794765344),(1558,7600743158844318515232),(1559,119861129699418),(1560,117658214129692),(1561,14362271856),(1562,128655343706224),(1563,4929207431702441188973479054270486),(1564,8154384211972057055372),(1565,1040455773166624918),(1566,8966158069548157657238),(1567,126456320417850),(1568,4422025850815476087144288507650070),(1569,119310770569368),(1570,133056342990967),(1571,16242229367),(1572,114363102445713),(1573,129206509420689),(1574,34230704097529036698804553811512123423),(1575,8928737595365431828512),(1576,7986897008),(1577,126451824091248),(1578,1040450275608486038),(1579,296760454740245888674260100788558137384982),(1580,981897980947685454),(1581,968390482211307670),(1582,1040450275608436759),(1583,69517736178391197036298270),(1584,65892212976519090115174422),(1585,40213568824058446978572162212319985695),(1586,810742502202245148),(1587,65289853522526062416937096),(1588,117655731068958),(1589,126459206115447),(1590,702640713217220636),(1591,56220363711274331782201376),(1592,128650847273063),(1593,981886983012835344),(1594,70729023284802011896602667),(1595,1040455771018879144),(1596,4464630033127280664598),(1597,126457662529632),(1598,8486340010515347980382),(1599,1035907085977919535),(1600,69517736178392846438219838),(1601,6604416313579886993439),(1602,1035947773545898086),(1603,126456320352314),(1604,15435948128),(1605,133053390217312),(1606,102262836715632),(1607,14362214489),(1608,102262836756595),(1609,133053390217336),(1610,2914851293618390646801),(1611,128651115626555),(1612,128655343706208),(1613,569514681920408661009067868192),(1614,15436013664),(1615,7785332210516859183202),(1616,3948017612972643278877),(1617,896282853884354658),(1618,65892213233243512140726303),(1619,8117414157133615947924),(1620,15436021871),(1621,1094503916765896858),(1622,1094495120404119727),(1623,4464621008332886638617),(1624,10201341985),(1625,56523849801464235421990944),(1626,61579161247777),(1627,102814739595292),(1628,1058472370632253585),(1629,69517736178391197036314686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561523,get4 s2561523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a516c0cb1459 0x149c2034cbd940e 0x115c016893f0abe 0x32fe4a9826704da) (w 0xa0457589df16f5 0x61c35488e704da 0x17cc55086a29983 0x2a8666080c9019e)) (q (w 0x330613482811605 0x3302550ccb11541 0x1444ef87990056 0x1a8456c81870d3e) (w 0x1aac354807d0126 0x33c4a785f295b3 0x1aa40a28cc10192 0x207456c822d030e))) (q (q (w 0x2b66141856c929f 0x4da4a7c94f1541 0x7940a2811f0926 0x2074114822d15ce) (w 0xf7c35085cf0126 0x2b6435483cd07a6 0x253c07f82a48927 0x124e56c85f30926)) (q (w 0x4dc0a28a99087d 0x9b413e82810046 0x253e0f581870f4a 0x124e4298a930925) (w 0xa242498a930d05 0x124c54986ae8927 0x27dc1878cbc8927 0x1a8435880db0d46)))) (q (q (q (w 0x2b9e0f58cbe9543 0xb432f4cbf9542 0x20041b183449987 0xc3c20484070786) (w 0x1aa45b28cc5809a 0x1145d44cc780fa 0x3bc270840f06b6 0x1dac222844901e6)) (q (w 0x1a7466386a31753 0x23e42d586350d4e 0x331e30a807d013a 0x2c14664c5130d45) (w 0x7ac4a9826d0d5a 0x331e66386b1126e 0x33c2f989430d45 0x25c6638ccb8192))) (q (q (w 0x185403e85cf07be 0x1aaa663c74f0d56 0x278425147578eae 0x330c248831313c3) (w 0x143c28686a30d5a 0x331c3b786b10eae 0x1a8a3abc5cf07be 0x32406785f306ea)) (q (w 0x1a7430a8757199b 0x1ac404e86350d4e 0x1d5e6588cc70ede 0xa0c08d80331755) (w 0x32fa663c5f31757 0x32fe03e80931996 0x138418e835b0ae9 0x11343b584450892))))) (q (q (q (q (w 0x13454186ad0a1a 0x22c047869f0a9a 0x1a743508aa1140e 0x23e42d586350d4e) (w 0x331a270c6b10d56 0x18d4353869d06ea 0x1dcc06e80b49543 0x37618787f1080e)) (q (w 0x33041228015197a 0x2a843518cc304d2 0x16ac65f86a909c2 0x32fc3b786b111f2) (w 0x3332270c09d0c2a 0x2a8631a86a70d3a 0x32fc3b786b109c2 0x105a270c09d0c2a))) (q (q (w 0x143c223831f01aa 0xd742a080f100aa 0x27439b85ab007e 0x1cde27786a70d3a) (w 0x17cc141811b03e9 0x1a8c1c283750732 0x2a8431a86a70d3a 0x9145af41f58d62)) (q (w 0x33040c08b0296bf 0x284c08d89c89607 0xde45818245002a 0x1ac4550873703ea) (w 0x1a8404983c70ede 0xf341e983d907b6 0x1aa404e861509c2 0x1d2434f41f58d56)))) (q (q (q (w 0x1ab44f2850d085a 0x2564016802501ca 0x99c0f586b10066 0x3fc2f9828304d2) (w 0x3dc354861514d2 0x185407f8cb689c3 0x13bc3ab81f509c2 0x7d63a784930d56)) (q (w 0x268c47c82410b3d 0x176c5d485e489c3 0x167e2eb85d10b8e 0x250c0f587e90b85) (w 0x174c66285d70b3e 0x9042ee85c51066 0x177a2cfc07d1346 0x13842cf8737995e))) (q (q (w 0x306c2a0459f812e 0x102c24885e08eaf 0x1d5c2a084450a1a 0x311c4d182410bca) (w 0x2743a7859f0ede 0x175a2cfc1f50926 0x32bc2e285c31286 0x175c1ba85e48fd3)) (q (w 0x171c2e885c50b86 0x1dbc65783758bb6 0x32406787e900fa 0x7d4249859f013a) (w 0x171e27787568b3f 0x171c4a9891d0bc1 0x171e27783df153a 0x171a2edc3df16c5)))))) (q (q (q (q (q (w 0x20cc61085dd198a 0xf7c14985c50bb6 0x1f42e2890f00fa 0x26ec29545c787be) (w 0xa0c4ac839504d2 0x1d5e4b08375070a 0x1fa616487f10579 0x17143ab8379189a)) (q (w 0xafc1e383df0bba 0x1d5e1e682930792 0x1d5c06480cf06e9 0x1dbc1e388eb09a6) (w 0xf7c14987550b8e 0x2743a7859f079a 0x9b21baccb10926 0x299c2d9459f974e))) (q (q (w 0x186a2d8c5bf0b62 0x315a2e3c62b12ea 0x9422284490f32 0x26242498269005a) (w 0x24c57385c70386 0x2740fa807d06ea 0x1f42d88bab0926 0x16c61ba809315ce)) (q (w 0xc3c2a08a211705 0x23e42d889f70626 0x2b9c3db84930e9e 0x285a2d8c3750126) (w 0x23043abc26902de 0x70c3f8c9a30462 0x7d42d8809d0e9e 0x260c2e345b18926)))) (q (q (q (w 0x70c03e80930286 0x15042528b808287 0x116401580cf0e9e 0x50c3b78029188e) (w 0x124c04e80cf0052 0x16c405d837503ea 0x16c604980108287 0x171e36c850f0d95)) (q (w 0x70c3a785b10fe1 0xdd4249809d03ea 0x268a2d8c14307a6 0x2e4438c45538aa6) (w 0x2edc5af811e8fe3 0x24c247490f848a 0x18e430d448f80fa 0x243c0a785528c73))) (q (q (w 0x18e41e383850732 0x324067848f0ede 0xf4c2d880bb013a 0x7d42498143079a) (w 0x10b430c414386ea 0x18ac4f2850d0e92 0x940f5862701ca 0x99c016818d003e)) (q (w 0x2f5c311828304d2 0x44c07b84930bd2 0x53e0fa81430216 0x42c0a780c90bd1) (w 0x50e0fa81430226 0x27dc18989350e4d 0x2b9c3968b070df2 0x222a0a7c09d0dd2))))) (q (q (q (q (w 0x258c077872d07de 0x1c9c5e6816f03d6 0xa0c4ac826904ce 0x7d637c89430c0e) (w 0x16f40fa8cc5183d 0x1f40a7862914b2 0x1c54390809d0e9e 0x13bc4d986f8829f)) (q (w 0x101c205896283eb 0x221c1344375805a 0x1cb431481f506ea 0x178c120814f0ede) (w 0x1abc3a784930ebe 0x307a0a7c1430e42 0x18a45dc89f7061e 0x1f40498c8f15ce))) (q (q (w 0x1820fac6af013a 0x6ec46380150236 0x9a43ab801f004a 0x2c0c1228c630506) (w 0x1b8c39343758e2a 0x123e39689f70626 0x23fc2a9c50d0e4d 0xde44e487730a82)) (q (w 0x9a451780dd0996 0x1cb4277874f1986 0x1dbc247822d17be 0x2c0c122809d0e42) (w 0x256439340dd8e2a 0xde442e882d0506 0x23ac1e683c7016a 0x123c1168bdf01ba)))) (q (q (q (w 0x1dbc396862906ea 0x2c0c0a7824503ea 0x1abc249809d0e9e 0x50c39084ef0e2a) (w 0x1dbc03e894281bb 0x18a430386f918c6 0x37404e80c9019e 0x1abc65a81430926)) (q (w 0x145c49b40dd8286 0x53e3a786ab0287 0x111434f840b103d 0x305c49b41f5940e) (w 0x32f21bac9a30482 0x16ac3ad86a3198a 0x173c30a83df11f2 0x123e03e86a90d06))) (q (q (w 0x1a4c312875b0de9 0x174a31cc3750b63 0x17742e28cc51066 0x1f427089a30482) (w 0x20cc6628c2089c3 0xf7c2ee85c50bb6 0x123c31c84e100fa 0x124c04e874f012e)) (q (w 0x24da247c07d01ba 0x1d6c36544e19812 0x32e41d145db8d0e 0x20cc2ed854118e6) (w 0xf4c2d888f909c2 0x2e1c65c8bfa89c3 0x298c2a045b19162 0xc4c1878c9b07a6))))))) (q (q (q (q (q (q (w 0x441e984e10cbe 0x1f424780930f6e 0x374249809d0e9e 0x15341ad8bda891f) (w 0xf7c03f8449088a 0x1a0c0a186a289c3 0x2720a1c74f0d56 0xdd604e873706ea)) (q (w 0xd341a98a3d18b1 0x150463983a30892 0x31ca2edc4ef11f2 0xe8c1a6835d147a) (w 0x1274234897c8bbb 0xc44164862f0896 0x316231cc3a3057e 0x30241bd86390886))) (q (q (w 0xf2415f89371822 0xf341e98011078e 0x279401c44438bb6 0x18e603181d3002e) (w 0x1e0c026811b0066 0xd4c369870f069a 0x1b8e4d486030892 0x1cde2a085011345)) (q (w 0x1a4c37a85170dc6 0x1d3c0a183750886 0x3742478493013a 0x29b456b869e8dc7) (w 0xf241bc82bf0fd2 0xf341e98011078e 0x197a0fac6a903ea 0x25ac2fb4757861e)))) (q (q (q (w 0xc4c203840b0842 0x1d5c34385150daa 0x13bc2a0844906a6 0xf1c1bf88a08eaf) (w 0xf341e980110eb7 0x288436947578eae 0x1d7e4aa8407061e 0xdfc39185110e6d)) (q (w 0xf341e98011078e 0x7d43ab86930ebe 0x2743a7848f0dc6 0xaf20fac0dd0926) (w 0xd8c1b089e5176a 0x123e019804d0c72 0x50c0858c0918bd 0x26ac35641438e9e))) (q (q (w 0x17cc21084070626 0x1aac341861501fe 0x24da31cc1430e9e 0x1084203831317f6) (w 0x44c08586250bd2 0x1d3c0fa81430c72 0x1a7a0a1c0dd0926 0x11241a68353147a)) (q (w 0x173a0fac8f90b56 0xf4c1ef80111402 0x1ab435881f5079a 0x145c28a85110d46) (w 0x420fac6831976 0x18e61e683d3078e 0x1a8a1fbc9ad07ed 0x3fc2f980cb029e))))) (q (q (q (q (w 0x1d3c0fa86830c2a 0x7d65f28614829f 0x279415e819d00b1 0xb24033806303a6) (w 0x1e0c369811b068a 0x11244c9834d06a6 0xdd42a087a7188a 0xac37a89a90c06)) (q (w 0x24dc3878023003a 0x124c3a78143029e 0xdfc622405981ba 0x255420085410f4e) (w 0x1d3c0a1802b00b2 0x2743a787370926 0x124c06e8143029e 0x305c049844280b3))) (q (q (w 0x176c1e983df0022 0x3bc2e241d3990a 0x16c21bac9a30482 0x1f41ba8093121a) (w 0x145409585ba86eb 0x192221cc6f0b5e 0x8aa032c95717be 0x102c252840109aa)) (q (w 0x14444b586d50db2 0xd1c34385f70a2a 0xd4c1ba844300ca 0x23e42248231069a) (w 0x7401580bb1346 0x1640e980cb0052 0x27406e814f0046 0x1960a184930e9e)))) (q (q (q (w 0x17146038c371851 0x443ad807d0126 0x1941e683d307be 0x2743a7805903a6) (w 0x317a02cc49301ba 0x53c02c810b0e9e 0x1960a1849301ba 0x74e60480cb0bd1)) (q (w 0x164089810b00ca 0x3742498143029e 0x19608d848e80b3 0x233c2038c8f12a9) (w 0x1be4393872d0626 0x24dc28b85150a22 0x37434b84930e9e 0x1c820a1c0590e42))) (q (q (w 0x242c457414f9322 0x1c540958a83071a 0x145439385170df2 0x4ae34b85110e5a) (w 0x18a409589a10dad 0x2ec0158023029e 0x164249809d0286 0x1643578cb501ba)) (q (w 0x28cc541873c80b3 0x1a8c4d784cc81bb 0x1134223840b0822 0x1a7c35683530a1a) (w 0x1ac40a289df1616 0x75c35585f314fe 0x61c13681eb08b2 0x28cc55f873c8257)))))) (q (q (q (q (q (w 0x5142348b028287 0x53e0c38b0b093e 0x9bc15081bb0efd 0x2c0c0a2818704d2) (w 0x50c2a0814f0fe2 0x7ac22c8c470256 0x9b4141827d0502 0xe3a095c18704d2)) (q (w 0xa7c15181fb0b2a 0x8b426482310a0e 0x18bc09c845f13b6 0x7ee24287430fba) (w 0x31c077808109c1 0x8ae00a81368103 0x16e459a811b0071 0x8c411688f9028a))) (q (q (w 0x31145de84ef0546 0x8ac03043758f4e 0x16e4019811b0072 0x8ae38781bb039a) (w 0x2ef4277803d06ea 0x177c14a87a7188a 0x103c20886030102 0x31c4da84450816)) (q (w 0x1c3435f86410dea 0x21344ae408189de 0x101404984210bbe 0xdd6387837f1676) (w 0x734115804b0b71 0x102c20886030546 0x2ef431c836d12fe 0x20428087550126)))) (q (q (q (w 0x13bc5eb83750dea 0x15043d38c45187e 0xdaa040c12b1976 0x1d2401784ab00b6) (w 0x128c02881b5068e 0x28cc39e818b0622 0x62c29084a280b7 0x1ab4115c313080e)) (q (w 0x1a0c28b85150d46 0xd4c2ee8c5886eb 0x8ac5fd438f8892 0xc4c1878bf48887) (w 0x11141a9840b080e 0x183c614448f8892 0x123c1c744e1980e 0xf2415f81fa891f))) (q (q (w 0x14b46428c170126 0x141e0c58b5683f7 0x18e41bf845917e2 0x440fd84e10126) (w 0x123c1e683d307be 0x4ac02d808106ea 0x1b4a040c0590926 0x4ae1a6835311a6)) (q (w 0x140415181bb14e5 0x24dc09584490a82 0xa402c84931976 0xdec26d412b8102) (w 0xaf427481e7091f 0x1c3c255845915d2 0x128c252882513be 0x12cc06e8a730e92))))) (q (q (q (q (w 0x8c0158a330e7a 0x29145c044e18052 0xa401580cf129e 0xf4c3bc869e8a03) (w 0x2cf4350879906da 0x1a8c35686b10c1e 0x1a0c28b85150a22 0x8c01586a90a02)) (q (w 0x129449f8b7c8b2b 0x1404232846b0de6 0x1406014802b019e 0xf4c1ef81fb0021) (w 0x2e220fdc38f079a 0x2fc44f68bef039e 0x159c252438f88ae 0x1e6409c8145071e))) (q (q (w 0x12142968a730372 0xd2c15f87dc871f 0x132a2d8c0230056 0x2fc41bf853b044a) (w 0x183c22c45db88ae 0x4e42d885db094a 0xa4011802b0372 0x14042ca81fb0a5a)) (q (w 0x124c02c84e10256 0xf4c1c741fb8102 0x8c01581fb0022 0x138409585010052) (w 0x27c20fdc0590102 0x32140658a73109a 0x14040fd86930d56 0x20401484e10256)))) (q (q (q (w 0x131c151408180b2 0x1434358412b8892 0x145c35141fb8d5a 0x1444343438f8d06) (w 0x4ae0958540898f 0x7d4089810b0bd1 0x18622cacad903eb 0x10122d8c69f0216)) (q (w 0x16c49b45db8842 0x1aac085862480b7 0x164249805b0bbb 0x3240fa45df8102) (w 0x1a8c495869e8c83 0x24dc2ee46e38d5a 0xbcc05744e189c2 0x13842ef40af8166))) (q (q (w 0x2ce24980590102 0xdd408584431811 0x42c1c742f38b2a 0x190406581d306eb) (w 0x2cc0fa82f301a6 0x1be2059c0590102 0x18a069c6970a2e 0x16c39041d3802e)) (q (w 0x16e05980590926 0x1164396814f0aa5 0x53e0c3826d03d6 0x145437c822b0e4d) (w 0x16c0a786970a2e 0x24c202dc0b300b2 0xaf409b81e706f6 0x1d2425584ad08b2)))))))) (q (q (q (q (q (q (q (w 0x37425184a513be 0x24dc51987b30e7a 0x124c01580230052 0x2cc390871500b2) (w 0x6ec4ec40dd80b6 0xa40658a730c0e 0x140434b85170df2 0x164249805b01ba)) (q (w 0x1abc65a80b30d5e 0xa343a340598166 0x311c0f58cb280b7 0x70c146872500b6) (w 0x1cba059c72f0cca 0x16e33286b300b6 0x1a6c33281c31229 0xd8c0a0834481bb))) (q (q (w 0x39c20589e50592 0xf4019806500f2 0x27b459b8b310b82 0x115c395888d0af2) (w 0x70c39284b30e3a 0x1edc359872f0cca 0x1702032c69b188e 0x126c2bc40799742)) (q (w 0x1d244f282bd0a56 0xcc0268761005e 0x123418883f300f2 0x18b4623871d00ca) (w 0x16c3db80dd0c16 0x1c9433286b30d36 0x27f436d88c10e5e 0x1a6c0e1828d0c5a)))) (q (q (q (w 0x1acc05986fd0cca 0x2d42032c0590e5e 0x1b6c446862d0092 0x194467830f0626) (w 0x1c9402d87b7188e 0x1cbc33281c3051a 0x16e02c86b30166 0x1504359828f0c59)) (q (w 0x16439787250966 0x1e64798c4680cb 0x19602d818700ca 0x1a6a059c05918fa) (w 0x47400d40dd9202 0x5f400f8ae1177a 0x1dfc0da85c1028a 0x182c06e81bb039a))) (q (q (w 0x28544eb401b8d66 0x265a00fc445079a 0xd1c51d82c9060a 0xda411640dd8692) (w 0x115c4f68137028a 0xdc017817d0316 0xf241bd833f057a 0x14406e87db078e)) (q (w 0x53e139854e8283 0xf340a0807d0eb9 0x3741a686b30892 0x14400d871d00a2) (w 0x1edc032805b0e5e 0x6e02c80b3188e 0x161c2a6807f07c1 0xb4c16b82b10aea))))) (q (q (q (q (w 0xa5403e80470792 0x191c22483cd0eba 0x13ec359871b0d8e 0x103420783530e4a) (w 0x18b400d86db0f72 0x19434d80b30f6e 0x6e02c86fd0e5e 0x260c05f84210c15)) (q (w 0xdfc59d840500fa 0x1edc623862d0036 0x1a6c144871d0166 0x1cc200dc05900ca) (w 0x145c287869b15ce 0x1434189872a80b7 0x1bf4573873113ee 0x2b44332406580b6))) (q (q (w 0x6ec0e681c30b82 0x101c210860b122a 0x19434d8bf90626 0x1cbc359805b0dfa) (w 0x1cc202dc01b00b2 0x145c287869b12a6 0x1caa032c6fd17fe 0x233c398850d089e)) (q (w 0x143439840b3861e 0x1244202872b06fe 0x19405986db1316 0x2fe46558c928167) (w 0x6c02d80650166 0xea200dc0590e5e 0x191c37680ef011e 0x128a02dc71b0d8e)))) (q (q (q (w 0x7c02d40658a46 0x182c37e828f0822 0x1acc06480cf0c5a 0x6c05d80590e5e) (w 0x1edc5a1869a80b7 0x18b2059c7250966 0x1a6c14486fd003e 0x1cbc00d80b30176)) (q (w 0x271200fc05900b6 0x1cbc02d8725188e 0x320c47540dd80b2 0x1a6c332875d00fa) (w 0x16c37e872b0c5a 0x1cfa0a0c0590d66 0x1d741e6807d137e 0xd34143852b0892))) (q (q (w 0x234c57081bb0ad6 0x8c35989df036a 0x8ae34d82890052 0xf3403e8aaf078d) (w 0xbec1a984490eba 0x50411586db0dfa 0x2ec22b872b13da 0x1cbc359805b0166)) (q (w 0x6c208860b0816 0x16437e801f01ba 0x1d741e68b288283 0xd3415e844906f6) (w 0x128c46987490956 0xa4011802b0e3a 0x1bf434d8bbf0457 0x1fc57942f38c5a)))))) (q (q (q (q (q (w 0xd4c2f3844907ba 0x2ba436d875d177a 0x6e441281450456 0xbcc33284a5036a) (w 0x103c31680dd0282 0x191c37e801f081a 0x8c015871b0d8e 0x6c02d80b30052)) (q (w 0x7e02c872f0d66 0x25bc12c807d0f0d 0x9d4316828901de 0x32c359869b0c16) (w 0x2ec02c805b003e 0x194132401f8036 0x7ac5ff802b0052 0x7c37e850f0e62))) (q (q (w 0x6c06780590036 0x1fe024843680b7 0x12940dc844b10fd 0xd4c160807f0cca) (w 0x12cc3768a830db6 0x1f461b407f8e4a 0x22bc20082b311aa 0xa4316807f06fe)) (q (w 0x1cbc38e802b0046 0x2fe464985170dfa 0x14cc296805b0d36 0x6e02c801b003e) (w 0x6c00fc10b0c59 0x133200dc0590d66 0x1ab202cc125024e 0x1d8a02dc6ab0972)))) (q (q (q (w 0x31c4eb407f805a 0x376543869e8167 0x496391850d0e3d 0x50631284b90c4d) (w 0x8ae01580230f31 0x1aa2179c3751811 0x241219fc6230216 0x14da1b1c30d0682)) (q (w 0x61c13643758482 0xf76273848e8753 0x2b221f0c0cf13ed 0x33c203444382ee) (w 0xc3c4f5448f8612 0x10f623d843c8927 0x11d223dc9251379 0xc3c1f04475889a))) (q (q (w 0x21e04387e089c3 0x1c82280c4910d0d 0x1506330867d0f9e 0x1cca2a9c93d0545) (w 0x61c518456b911e 0x165638a82bc8b0f 0x12722efc3130f19 0x1ea320c46508d2)) (q (w 0x1ee05880b7040e 0x1c9a103c8890cd1 0x2d42330cb6b096a 0x14c630466582ee) (w 0x1cfe65283c68e1b 0x1d0e08380fd0b41 0x1d5630e8b950c31 0x1d523abc05312fd))))) (q (q (q (q (w 0x13bc369475b97ae 0x2a7455b475f8db6 0x2f8a2ebc6a30bae 0x165c30f476380a6) (w 0x187a3bcc7051642 0x45608a85d9165e 0x1ab22d8c5b10d99 0x1a8a3c1c7050216)) (q (w 0x189a3c3c61d0216 0x3f42fd47cf8f06 0x3e430a47dd8c3a 0x170a07cc5f30b9e) (w 0x14c22247e18206 0x21fe08587b89067 0x29da443c9b10c09 0x12ec356488980a6))) (q (q (w 0x1e1c377488b8d3e 0x230659187049163 0x231e36684330e09 0x1aaa2b7c8610add) (w 0x1b5246ac6b309de 0x1d52330cb6b0cc2 0xa244cc490d8eae 0x24560298b42921f)) (q (w 0x24ae39084fd0cf9 0x111a498c4fd0b4d 0x3f43f0493580a6 0x2306460861e8fc3) (w 0x174a4a1c4ef0e41 0x189a4aac69f12c6 0xd4c37c49219242 0x266444349618d96)))) (q (q (q (w 0x1862443c0530512 0x189a4b1c6cb123e 0x221c219836d0e7e 0x1c7a219c0531656) (w 0x41c2d7471f98e2 0x245a39fc69f0c32 0x221e232812f08ce 0x20ea4b7cca10bf9)) (q (w 0x1b9660c8ba30dca 0x1c142fe83730c3d 0x10ce21981f512eb 0x1fd42e980930165) (w 0x186413a8b4312ba 0x1b3434f86db0bee 0x30b2059c0530512 0x230402983f700a6))) (q (q (w 0x2cac12583a30dca 0x3f430f43f78866 0x7d60fa86a50bfa 0x92c1d183f70165) (w 0x1bba059c1f50cc2 0x2cc36583f79856 0x1c7a059c40b03ea 0x100a219cbd71646)) (q (w 0x1b961b683c70126 0x92c1d182891219 0x24c22b84028e3f 0x1c7c1b683c70ade) (w 0x14c1258779185a 0x258c62e89e49183 0x1d5c490490d8da2 0xdb4486875780a6))))))) (q (q (q (q (q (q (w 0x108c12583a30ade 0x1d7a486c40b084a 0x102c460890d0866 0x1d5a219c423084a) (w 0x1094205856f06da 0x1b9465844238846 0x15be12587790e3e 0x2f5c46a810b1939)) (q (w 0x16c421184570ade 0x92c1d1840b0866 0x1e1c3dc40b38166 0x2cc36586ef0df2) (w 0x192c3e640b38816 0x10ce02980ee8847 0x24ca2b7c9430e5d 0x31ec5e3464b8a42))) (q (q (w 0x1c2c05982890c96 0x109a372c51700a6 0x24cc22a832d0af2 0x120613a8480865b) (w 0x25a2372c6e50ddd 0x14c00d471f8566 0x145c6158c588eaf 0x1cf43ab87c3168a)) (q (w 0x92c144840b0c96 0x24523bcc6e50166 0xd4c31448c18a2e 0x31ac38e490d8c32) (w 0x250e3dc872e9243 0x258e02989b10bf9 0x1cf428b875717e5 0x2cc14486e50c96)))) (q (q (q (w 0x1de4372878700a6 0x192e4b786cc8167 0x1112372cbd90d3d 0x243c366477983ea) (w 0x2adc2e9490f8e0a 0x266438849698d3e 0x1dcc2eb496f8da2 0x1c122ebc6f30dde)) (q (w 0x181a325c40b0c96 0x1b9421686af0226 0x1aba372c053088a 0x1de432547a98f52) (w 0x14c05983cd0816 0x1dac4a082588c97 0x1c0c061827506da 0x1a942fe870712c6))) (q (q (w 0x1d7a061c5170e16 0x1b9412cc56f12f2 0x145c325832d0186 0x2cc1e682890816) (w 0x25ac2fd40c380a6 0x102c06186a30dde 0x30e02980b3079a 0x1da430f810313f9)) (q (w 0x20ec2778703108e 0x1764366824b121e 0x3202325c0530e16 0xbc4172864b157a) (w 0x1a9438389e50ee6 0x2cc14487010e16 0x14c28b80c3084a 0x303c21689548c97))))) (q (q (q (q (w 0x25bc22287730dcb 0x30623afc053079a 0x1dae02987f512f2 0x6e02988470035) (w 0x14c2058c150889 0xbec536858c8ef3 0x1da43bc86ad0d5e 0xb943b589690036)) (q (w 0x92c20583e705e2 0x6e029839b079a 0x218449083bd0879 0x1d7c00d877308ca) (w 0x109405982890816 0x6e32585170186 0x14c1e686e50889 0x1b44216871485e3))) (q (q (w 0x962178c2f10ee6 0xf3420583e7157a 0x248212cc0530736 0x9643b984691266) (w 0x145c325801b05e2 0x109405982890816 0x30c21285d70186 0x17a200dc0b30816)) (q (w 0x3e43f085c5021a 0x30e191898c8167 0x169a07cc28d1381 0x251a086c5b9027a) (w 0x14c078425980a6 0x1a34085861281e3 0x14c1fa42f18d06 0xef605d80f08647)))) (q (q (q (w 0xa7c0dd826f14e9 0xe541cd897287cf 0x19cc43f86108737 0x19f21fac66d0cfa) (w 0x1a5a212c721027a 0x1a1c20582f10f72 0x3c200dc01b0d1a 0x14c4a545d78092)) (q (w 0xf6404485828c97 0x1114077831705ba 0x18640608053088e 0x1b3c36586db0bee) (w 0x1c12077c6cd1716 0xdcc30342dd8226 0x14c2238353121a 0xdce0fa897516ba))) (q (q (w 0x3bc1b981f507ed 0x132420583a703ea 0x19a40898b5a81df 0x3bc33685ef0ce6) (w 0x2f2c33840ef8816 0x3be3a580ee86e7 0x43e2f4810f0b45 0x2f441fbc9a30dad)) (q (w 0xf9e1f382a2888b 0x1c7c1cd80c3084d 0x6c0778521065a 0x3be03e843a8187) (w 0xcb6385838b0e0d 0xe6e37c89990e4d 0x19422c1c4f30f72 0xe6a222c4450ada)))))) (q (q (q (q (q (w 0x107c397439b8716 0x15b404e832d0736 0x2e3408587548737 0x1c2a20fc5b109e6) (w 0x42c308401f803e 0xe2c36b46518ce6 0x250c36d45838b06 0x15b404e832d0b06)) (q (w 0x148449982830816 0x6c20583f500a6 0xe6c222432d8186 0x30c141832d0f86) (w 0xdcc029840b0036 0x30c00d8283088a 0xa0c4ac832d0f86 0x107a196c0c30036))) (q (q (w 0x194400f85211266 0x42c3ad4373865a 0x7c27985b1171a 0xcb4328837312b2) (w 0xcb6061801b0506 0x1ab21b9c0531239 0x15b4428837312b2 0xa0c19686a31072)) (q (w 0x1dd2196c0c30036 0x30c141832d0ada 0x197433840c38036 0x7ac292882a865b) (w 0x288200dc0c30036 0x1d0c08740c3984a 0x13cc27c8730821f 0x19fc276868086e7)))) (q (q (q (w 0x12ec395439b86e6 0xccc22343f58db6 0xcce02983f900a6 0xeca079c05301e5) (w 0x14c22443b380a6 0x3d602980f487f3 0xeea1dcc0530771 0x14c1db43bb80a6)) (q (w 0xfee02983fa876f 0xce21dac0530769 0x14c19d433980a6 0xcde02983368677) (w 0x1e0219ec0530679 0x14c47c441f80a6 0x111e0298928888b 0x217a224c05313e9))) (q (q (w 0x14c04e458380a6 0x3e029800e813b 0x26da32ec0531059 0x14c44846e580a6) (w 0x1d0e029895e8e3f 0x2bea3aac0531739 0x14c5b2475b80a6 0xc5e02983168ebf)) (q (w 0x25223b4c05314b1 0x14c080476b80a6 0xf5602983d48203 0x1d1a3bcc053126d) (w 0x14c076474780a6 0x1e06029894481db 0x1b8a3f0c0531881 0x14c04046e380a6))))) (q (q (q (q (w 0x4ae029812a8103 0x197a39bc0530e6d 0x6d404e405380a6 0x20b605f80f08cbf) (w 0x21e2ea80870c21 0xeea428c2c10679 0x271c30e485f86da 0x224616083ba90c3)) (q (w 0xce247cc07d01e5 0xbec33d490f85ee 0x10cc48f8b2c923b 0x24ce01f80f29253) (w 0xcea49bc083083d 0x8444d14941857e 0x26e419d42118386 0x251601980e09287))) (q (q (w 0x251e0e781d1026d 0x107a4a4c1cd0fcd 0x14e4151494b8092 0x257e3dc870892ab) (w 0x2724b1c0bb0865 0x3ca4b4c1bb16e6 0x3e44b4496b807a 0xf420f49698542)) (q (w 0x2494418845a92df 0x8bc46e8aeb02c6 0x3ca46ec14b0f9a 0x250e29a85391286) (w 0xf4024883f0db1 0x25ce0e186b0907f 0x14d429c87370e61 0x18ac358810b0a5a)))) (q (q (q (w 0x12419d49758e12 0x25d64ba872c92f3 0x107a4bec35d00ad 0x58c50e497f80fa) (w 0x18ac658841e9313 0x1f344c6c07d0126 0xf443986b10e12 0xdcc33f8c471092)) (q (w 0xdcc4c6867e9323 0xa8a4c6c6b10e12 0x29bc0e785bf0232 0x2634117816303fa) (w 0xf40dd89910462 0x1c2429c88490366 0x311c0a588730d62 0x31da4c6c3730cfe))) (q (q (w 0x62c3bf898908b6 0x311c0a5898d030e 0xfe21b9c3730cfe 0xd341fc497592ea) (w 0x2646085862a931b 0x1baa4cbc6b10e12 0xd344ba49a1959e 0xdcc33189970e12)) (q (w 0xe44035887a92eb 0x25d441f8c4680d7 0x268431583730cc6 0x265c03e853901e6) (w 0x55c3c443918c56 0x6ac0d4806d001a 0xa840fb80f301e2 0xf344a141578546))))))))) (q (q (q (q (q (q (q (q (w 0x198c0248acf0dd6 0xfe20fbc62b06e6 0x14b429a85390e6e 0x179412089548e6f) (w 0x315422d82c50ee6 0xd4c36c8161059e 0x1cc41fc8873069a 0xe4435887090e32)) (q (w 0xdcc331872d12e6 0x1c241a981f686e7 0x26820fbc3730e5a 0xf340fb86d918aa) (w 0x7de623839106e6 0x7da1b9c04902ad 0x7de38486b11322 0x2d121c8c4b71689))) (q (q (w 0x1d1405c478983ee 0x1345e1483f81c2 0x250e25a8b4490f7 0x25ce04e81bb15a5) (w 0x2d124a5c0911295 0x1241d04975851a 0x70c4cb83728743 0x1b1432285330a5e)) (q (w 0x70c39649918e2e 0x26a625b89749343 0x26ae17582e51209 0x20ca4d6cb4107a9) (w 0x12dc10149af879a 0x2bac55442039682 0x1b8a4d8c71914de 0xeec198853301d6)))) (q (q (q (w 0x12341f486150a72 0x12c5bb40eb8582 0x26d61b883ba9367 0x25024dbc3570675) (w 0x11642d5884706ae 0x225c01e804b02ce 0x51429e879d1062 0x61c35789df0d3e)) (q (w 0x1d2c42982890d06 0x101c29288e69373 0xd5c19c82fb0d46 0xf401180270b56) (w 0x14f40d981b903a2 0x1abc4ef869f028a 0x214c1448683030e 0x10fc4dc86ad0e96))) (q (q (w 0x214c1448683028a 0x1aa458149b98e96 0x26ee14486830e96 0x1a0c4dec27d17c1) (w 0x10407649bf8512 0x2bac0d881cf0b56 0x2cc4df8265044a 0x26ec01180c90be6)) (q (w 0x61c3a586150d52 0x1f442982890d06 0x6c60678b0281db 0x1aa404980ed0d46) (w 0xa2434189b90e96 0x8c42486aa81db 0x1a8c1b889bb01d6 0x1aa407686a10362))))) (q (q (q (q (w 0x1a0c0c389b90e96 0x3ae35888530512 0xa2434189bd04c9 0x6cc51581b881db) (w 0x6c60c3822515d6 0x9b40118af91125 0x1aa407586ad0362 0x1a0c0c389b90e96)) (q (w 0x2b92075c8530512 0x1134266836d06e2 0xac35184a50d5a 0xcc429c8533019e) (w 0x75c3e684590d56 0x61c35880eb0452 0x1d2c42982890d06 0x26e4354874b1606))) (q (q (w 0x3b2075c2890d06 0x1a0c0c380eb03d6 0x26e43a588530512 0x6e411280ec81d7) (w 0xa24341818700a2 0x1a7c4dc874b10a6 0x11d435641b181d6 0x67454b849f0056)) (q (w 0x8a4358845915d6 0x1440dc81390f42 0x14e4354818710c6 0x26e414486830a7a) (w 0x1f3435580eb0d3e 0x3ae3a588530362 0x23740d8c7570d49 0x1d2c14486830d52)))) (q (q (q (w 0x23cc075881d10a6 0x8c3a58853030e 0x3b2226c2890d06 0x2a643a581b9043e) (w 0x1a0c0c380eb089a 0x1a0a076c8530512 0x3b411082891602 0x214c0dc80eb0e96)) (q (w 0x3ac3a580ed0446 0x214c1448683030e 0x3b60c48a3081d7 0x2d1210fc3570671) (w 0xbec1fd42218a1e 0x11d61a689c6889b 0x16d43828b370c3d 0x20760ef89948f43))) (q (q (w 0x234c03f8051005d 0x24f41034853861e 0x87e10f85aa840f 0x27246ec0410671) (w 0xfc07849b98fca 0x27458c8b449377 0x26fe3f0809c937b 0x1a2a4e0ca9301d5)) (q (w 0x1c12386c70d1252 0x14445a249298972 0x6241f349c58512 0x275e5e8869e9393) (w 0xcf607a83af0679 0x20ca1d7c9c11689 0x84c4aa49d98816 0x25561ae89348427)))))) (q (q (q (q (q (w 0x11fa4f5c17b07cd 0x6e40b3803d1282 0x29424a0c1470e9a 0x1e541a383490602) (w 0x3c401e879c8603 0x1e7e260879e93e3 0x6ac0d68c751151 0x24645d7813904da)) (q (w 0x1dd41a08ae3013a 0x134011814d133e 0xf41a18887004a 0x143c35147758696) (w 0x5d443e48a98d62 0x10cc078825b000e 0xf442ba41758512 0xdfc0f7425b879e))) (q (q (w 0x27d6016834a90fb 0x1d5a1b7c36f0765 0x1d5c38349f78f9a 0xfaa503c14b1403) (w 0x8b21f5c27d0502 0x41c151422d940e 0x12c0dd85bd0d5e 0x18a411881b90366)) (q (w 0x27045038187045a 0x281e0b1877e845b 0x1dfc0dc804b03a9 0x1abc4e08a10942f) (w 0x18a41378a730376 0x28ae07e84329423 0x9b40648a110c0d 0x18a408387e69423)))) (q (q (q (w 0x12c0dd85bd0d5e 0x284411281b90366 0x206a3f3c22d04de 0x994134881b844a) (w 0x8b60c3822d0fce 0x1a0a3f3c7dd0d45 0x2d12508c69b0472 0x182a51dc9c1108a)) (q (w 0x2d12522c6b301fa 0x31c34b4a5189e2 0xe2c3984a598df2 0x1a92531c67f0d62) (w 0x13e448a4a779826 0xdae175836a950f 0x20ca549c4f503ed 0x11cc3754a9987a6))) (q (q (w 0x2aa61c8809c9543 0x2a82557c4bd1229 0x2a8638c807d0122 0x2ade188818b0949) (w 0x1faa0d4c52f0351 0x93e02481a9049e 0x93a55fc2990549 0xc343fe424f8386)) (q (w 0x2b2614480f08ffb 0x2882127c289049d 0x108457a4acf87a6 0x9a45c0802d15af) (w 0x2b96064828312b2 0x2fc4573c42113f1 0x1d22572cae51822 0x143c6114af3861a))))) (q (q (q (q (w 0x143c6274a6f94de 0x14cc1b94af58b8e 0x56c3ce43738a5e 0x182257dc189036a) (w 0x14cc5638b0195ca 0x19fa583c7090df6 0x26c413287310e82 0x62457d813104fa)) (q (w 0x2c1c01e879d0272 0x2a3a3a0cc111702 0x1d0409b8a9515f2 0x1c64583803d15f6) (w 0x18ac6088b810312 0x42c3a186fa8e83 0xa823a1c7090c56 0x26924d8c10b0a66))) (q (q (w 0x1d0c1a689b104de 0x1bec608841115ea 0x14cc3a0809d1342 0x2c04384862b0216) (w 0x22a45c08c11031a 0x148c0118a428df7 0x2e042c682f7106a 0x143c37786f91822)) (q (w 0x171a2c6c03d0df6 0x29ba2c6c58d00a2 0x1d06608827d0502 0x15dc338881b13ed) (w 0x290c13281d71042 0x2bec3ce81390e82 0x2e0445481890b1a 0x143c37e86ef1822)))) (q (q (q (w 0x22c44d1458d8df6 0x1f7453247418df2 0x8c134826f0506 0x163404e86fb0a1e) (w 0x2ad460888a90a66 0x1d0e6088b81031a 0x1ae4378852f02ad 0xef42cf47dd8c76)) (q (w 0x167e0e1852f0a66 0x208612282431845 0x27437e82390e81 0x19c445485330b1a) (w 0xfe23a0c6fb0a1e 0x14cc3bb49a187a6 0x2ad23bbc1c30206 0x22a437c81c30fba))) (q (q (w 0x1e1c299858d013a 0x1f7637d850f0dde 0x128c256882110ad 0x2e04608818d0622) (w 0x1bec28787410de6 0x163404e80490b8e 0x1d043ab8ab50a66 0x208637d850f0dde)) (q (w 0x1f4188842b0695 0x1d0c5c0852d1042 0x143c37786fd07a6 0x1f7402485c70df6) (w 0x2ad4299858d013a 0x10ac3bb8c1a8857 0x2ad4299858d013a 0x143c37e86f91152))))))) (q (q (q (q (q (q (w 0x70c52e442b8df6 0x163404e88a90df2 0x143c37787870a66 0x20840ab45c78df6) (w 0x1b742e38c1b0126 0x1bbc0e187870856 0x2ad445487410df2 0x1ae431d858d013a)) (q (w 0x14cc37d850f0de2 0xbdc4e9442b8a5e 0x70c02485548a1f 0xf2416680808b1b) (w 0x24c20e88010ee6 0x2e0c28885008103 0x14bc299858d0db2 0x10ac00880810126))) (q (q (w 0x65c53a8bf08a03 0x22ec29584ad033a 0x9141218397026e 0x1a0a121c09313ee) (w 0x7ec35885110922 0x124460243978856 0x2741cb85011792 0x10ac29980810486)) (q (w 0x62404e40818022 0x188c24f8a710b1a 0x11a43f886a90da2 0x4d4232812f0266) (w 0x1d5a121c52f0a66 0x163404e839794fa 0x2cfc22d81fb1706 0x44049852f0a66)))) (q (q (q (w 0x2cfc5e445018856 0x90c040842b0a02 0x2522040c0110126 0xa6c0794243820e) (w 0x171e2158b448a03 0x29da311c74f1689 0x176430f86dd8206 0x216438145d99962)) (q (w 0x20cc40c83b68df7 0x1d0e1908ac28e83 0x18a23bbcb411689 0x2ae436b47dd95b6) (w 0xcfe19f87009033 0xd561aa8adf0e0d 0x208607b806114d1 0x216c468831108b5))) (q (q (w 0x127e0c4849e90af 0x1d1a42cc4ed1689 0x145c37748a989de 0x23d648e88f49293) (w 0x24760ae8879026d 0x212207acabf01e9 0x212411549a58316 0x17c46949b18052)) (q (w 0xc841a4405f95a6 0x12dc43249d38696 0x27de38387350c3e 0x29762d48b1f0c25) (w 0x9b2532c26f12b9 0x1b32537c07f11a6 0x146c4d34a758eae 0x1ffc04e81c30462))))) (q (q (q (q (w 0x1a7c4e0822303d6 0x2c4a111ca750dae 0x5244d3828104fa 0x17dc51586188a37) (w 0x270413680bb0192 0x28ae03e869f03d6 0x1cfe07b88750e7d 0x2f7c4ab81c30542)) (q (w 0x9bc5158187013a 0x8a434f86d71382 0x20ac28d81eb0446 0x3e404e422383d6) (w 0x58c0b48a070e7e 0x81451581951626 0x77421f882b04de 0x270436b869f0446))) (q (q (w 0xdb41da416983d6 0x44148851f169e 0x1f45b6845711a2 0x11f416a4223934e) (w 0x9140498ae90916 0xd2c3a482bf0446 0x6540c68025005a 0x88e4d389e3087e)) (q (w 0xa7c16ac4330c29 0x9b405d80c903ea 0x9bc21f82310446 0x88e03e81eb134e) (w 0x18a415080f912e5 0x269c13781f50866 0xb521dac0c90176 0x2ec06483b503ea)))) (q (q (q (w 0xf0c48942d580fa 0xed61a5879908ae 0x1364105846b026d 0xed40a484790417) (w 0x654012802d0696 0x88c16a88f312a6 0x209a111c9a703d6 0x65448e82d595d2)) (q (w 0x8140ae81eb11e6 0x146e28f84d8876b 0x1144474451f83d6 0xd2c28f847915d2) (w 0x8141da802b0046 0x88c117822902ba 0x27040b481eb134e 0x8bc1da8a1882d3))) (q (q (w 0x16aa111c1eb0452 0x4c454743b59266 0x24c62a80808a3f 0xf7c1e985e50022) (w 0x1cb44cb8531079a 0x4943ab86568103 0x14c622d84e102c2 0x2022f2cb8117e2)) (q (w 0x1cc4396875706a6 0x20638485e51706 0x4e409e8ad50249 0x75c0f78577025a) (w 0x204531412588b6 0x257a040c9970e5a 0x17964cb872d0816 0x179420380270371)))))) (q (q (q (q (q (w 0x2c0c0a289df1706 0x33c3f887c7030e 0x14cc040809d1702 0x25a4393408197e2) (w 0x9bc29987050eae 0x1434141860505ba 0x17965f881fb0102 0xa7a088c2b50221)) (q (w 0x14cc395823905ba 0xa0c30281fb04de 0x14342f2867b17e2 0x14cc55942dd8102) (w 0x2f243c189a28bcb 0x274395867b0472 0x143439381fb0a66 0x3bc2c6473f8102))) (q (q (w 0x1b52077c52f0a66 0x2e043c180ef0a62 0x143439381fb17e2 0x1cfc298cbc90102) (w 0x12ba2c6c533013a 0x5ec269852b064a 0x9a41338405080e 0x12be22d8396864b)) (q (w 0x2e042c680cf0649 0x283a192c2dd17e2 0xe5c16e8bf1030e 0x204286870508b6) (w 0xe5c298809c872f 0xe2c33d45318a66 0x44c1cb809d0a62 0x14cc19284210c0a)))) (q (q (q (w 0x1cac39381fb1702 0xc96040850d0e0a 0x1c140fd810b1791 0x20aa1cbc0810a1a) (w 0x1cac16e8bf1024a 0x496040850d0cf6 0x1434395889b0cf5 0x20629981fb0102)) (q (w 0x27404081bb16e1 0xb745f88533024a 0x20aa040c39703f6 0x2fc4192808103ca) (w 0x9f44d3808185ba 0x7ee22b851a824b 0x8c4122898f0bc1 0x5240fd42dd8a66))) (q (q (w 0x2c4430282dd087e 0x20414082830d5a 0x2044d3826f024a 0x14cc07e843a824b) (w 0x9842328b0283f7 0x82c0a48081134e 0x654130843f0292 0x5a2105c081134e)) (q (w 0x17ec351861d03f6 0x13641418527080e 0xb404e820b08ae 0x144c2998261030e) (w 0x8a44d3807d024a 0x24c08e41fb8102 0x115c2d9855f00c2 0x56c0af81491132))))) (q (q (q (q (w 0x253c09b86a3013a 0x1874379827d0502 0x1fb40678023003a 0x269c13781fb11e6) (w 0x204299843f0452 0x47609285130496 0x14cc35187e7053d 0x92c3f680cf04de)) (q (w 0x144c04087a511e6 0x7ee08e8231024a 0x1a8a0cbc469032d 0x14cc04b8b05053e) (w 0x47411881250a26 0x7ec04089a704de 0x2044d382830166 0x82e16a81368167))) (q (q (w 0x65410582450165 0x2040fd89a7040a 0x14cc37340b3823a 0x1eb435241958a5e) (w 0x2cc067822283f7 0xa0461142058102 0x5a2122c7a51516 0x4e4299809d032a)) (q (w 0x574122816f0c3a 0x204059811d03ba 0x65610281250a26 0x52c105845713cd) (w 0x2cc0ee815d02f6 0x9140ca811d0102 0x2cc0ee815d040a 0x2040928513023a)))) (q (q (q (w 0x1a0c28a86ac8167 0x4961b688ee823b 0x441e98c970d11 0x5ee29683b682bb) (w 0x115c166880111c9 0x14ec1bf873308ca 0x2cc1d18081032b 0x136c1e688ec83bb)) (q (w 0x6ac0e18c02840b 0x6b62978533035a 0x1245fa830f0695 0x11e40d683a3007a) (w 0x4745fd82270272 0x115c3be809d0166 0x145434641ad8a66 0x82e08e87830216))) (q (q (w 0x89e2d485150b75 0x2fe41e681dd02b9 0x14b428441dd8166 0x2fe40d682458462) (w 0x2fd20d6c1dd0166 0x27423c80ef0f92 0x82c29987ff045e 0x115c61a8bfb023a)) (q (w 0xeda077c0b30746 0x77429680ef00fa 0x136c1bf86c906da 0x2041d181ad09be) (w 0x326410589d90166 0x3be0ee80b317f6 0x57426f82450f61 0x3bc29d8bf909b2)))))))) (q (q (q (q (q (q (w 0x6b605980810746 0x2fe4296815d076d 0x14ec36484dd06da 0x2cc04083a301de) (w 0x82c5fd40b3835a 0x17c428a860481df 0x7761418a08835b 0x1bba077c0ef03ea)) (q (w 0x144c3e7420b96fe 0x3bc10582458f0e 0x26e04d86dc81df 0x1e7a130c4c312f1) (w 0x130c1d042d5852e 0xc96144882c85bb 0x24da1cbc4b5136d 0xa343ec43a18206))) (q (q (w 0x143608385368877 0x1f82088c2bb0221 0xa64219451b8536 0x14c614486648533) (w 0xee2110c4f70441 0x98c40d453789ee 0x16ce01189b08b1b 0xf522ddc2890ea9)) (q (w 0xa240d443d5820a 0x1996075875e8bc3 0x108a364c0eb172d 0xa3c0ab44238512) (w 0xa36146855482af 0x192a147c4b70875 0x4144d6443b820e 0x192e07587628aab)))) (q (q (q (w 0x29ba36ec57b0021 0x332435646e78f2a 0x5ee1e9817a8e7f 0x1d5636085150d09) (w 0x32623afc57b0d01 0x2fec048836d02f6 0x5720bdc0b31802 0x136c26f8509074e)) (q (w 0x204296823902f6 0x2fe40598c01023a 0xa0413e8ae882bb 0x1b6c37385c082f7) (w 0x1c742cf8049007e 0xea606783a88b3f 0x14cc397859f013a 0x1acc316815d01de))) (q (q (w 0x167e0408bff06fa 0x1c2a373c1590cd1 0x3bc472840b1066 0x2ffa3b1c3cd17fe) (w 0x167c26d851d11ca 0x1eb430f451d8102 0xf4c0778a208b3f 0x201c11c867d0a3a)) (q (w 0x1e7e28e80b30f07 0x1e7c1e98a210d5d 0x1474059880701de 0x1eb645386108f3f) (w 0x51c0e8896f036d 0x10ec2da89eb15d2 0x1424048853307a6 0x14b42998b61013a))))) (q (q (q (q (w 0x10ec40185088877 0x167c1d3852d03f6 0x3bc059852d0f3e 0x13a426e845709be) (w 0x2040ae851d09b6 0x10ee54c867283f7 0xedc26ec3d30d49 0x230a26fc0910a5a)) (q (w 0x137c299857b0176 0xdb428e815d01de 0x2de433944df83f6 0x137c1d3880309d3) (w 0x187a26fc0ef0166 0x3bc26f87dd07a6 0x14743c184df8a3a 0xf4c0ac45098166))) (q (q (w 0x1eb428486690d4a 0x2cc0fd836d09be 0x3bc4e841fb8a3a 0x1a9226fc0b30cd2) (w 0x1474077840b1532 0x2cc37344df89be 0x137628e84dd09be 0x2cc40189d5103d)) (q (w 0xf4c36683a701de 0xeda1d3c1fb0a3a 0x19b4048852d13a2 0xe9c0fd80ef0166) (w 0x14b4092815889bf 0xe9c28e81258102 0x1dec1a684928a13 0xe9e26f83a709ba)))) (q (q (q (w 0x137428e82390a11 0xe9e05983a70ce6 0x147407780b30875 0x49221dc3a70816) (w 0x147426e843b0472 0x9dc00481e2824b 0x10d42bd8461132a 0x1aec2fe84df853e)) (q (w 0x1324299812507a6 0x57412580ef0102 0x10ec11c83a70842 0xd7a092c51d09ba) (w 0x25dc2a785810392 0x104c18d8b990562 0x7241ad86288393 0x185c3068a9907f2))) (q (q (w 0x184413b83d30c42 0xa7c151819103f6 0x4943d685330c2a 0x187c07780b30a3a) (w 0x57409281dd0bd2 0x189c289861c824b 0x7761418bc08393 0x57407789510c0a)) (q (w 0x4940e480b3065a 0x1ae426f41fb8a26 0x1182158c5330472 0x1324158435f8eb6) (w 0x57412580ef0102 0x147439f80b3065a 0xac609281fb0392 0x3bc15881dd0bf5)))))) (q (q (q (q (q (w 0x2cc19681c902ba 0x42092c12503f6 0x5760408125032a 0x14cc14f81bf0745) (w 0x200424740ef81de 0xcb40ae83e50ee6 0x20a410382391802 0x20405981250022)) (q (w 0xdfc102815c832b 0x20409280110a5a 0x65407741bf832a 0x144c2fd40ef837e) (w 0x3bc39f41958c0a 0x6fc0678266837f 0x72429388e48393 0x494008837f09b6))) (q (q (w 0x3bc08e81bf0102 0xdfc3b1815c81df 0x2ffc04081250022 0x26741a340ef81de) (w 0x156437e415d8e92 0xe8a0dfc60b0b82 0x11c2059c0b303d6 0x7263848a930df6)) (q (w 0x77631284fb0c35 0x1c0a0fdc3210629 0x9c1a041c98392 0x1b2435142058046) (w 0xac644b8afa84cf 0x2d12068cca701a1 0x59c3a6431589e6 0x31c34343419086)))) (q (q (q (w 0x11321d3c6190d96 0x24c42dc443b818e 0x11c60ad8984889b 0x78a247c1091111) (w 0x136e10e821b03e6 0x7d226ec0831571 0x1aca26fc0f701ca 0x1eb4316401f803e)) (q (w 0x147650886668a13 0x19f435782390e5d 0x1acc2ce85ce8a9f 0x1c1a2acc6a50d56) (w 0x2b7c46e45819346 0x187c36687070b6a 0x1bbc366870505f6 0x270428482a28b3b))) (q (q (w 0xfb419c459f8c2a 0x20c40b1843e87db 0x259c30f4145828a 0x1b260e1859e887f) (w 0x174a373c11f1101 0x1b5a37dc66d115a 0x38a3adc6290092 0x12fc39240d181a2)) (q (w 0x144c38847638db6 0x268c5e6477b8de6 0x7ac196873f0472 0x3bc105824517fe) (w 0xf9a3c1c42b0746 0xcb439f8239030e 0x82c1228bff03d6 0x27421583a301de))))) (q (q (q (q (w 0x2ffa105c5330f06 0x1022122cbcd0716 0x3ca3c1c40714aa 0x65c252479f94d2) (w 0xc3c5164197893a 0x1ec627e8b448f5b 0x1f2635784b30d55 0x1f6633c80910c49)) (q (w 0x1f7633385110cfd 0x4d4097813314e1 0x1bcc28b86908fc3 0x1abc1a9869e8de7) (w 0x1fb618989fe8fcf 0x1f623f8c4551125 0xedc1d98159154a 0x195e32b870282b3))) (q (q (w 0x5661d98159153d 0x1f6634d85170df9 0x18b240dc18b142d 0x2a0240fc5c50482) (w 0x2ac4413c1cf03a2 0x2045a2482d825a 0x20b45e7856c9063 0x12cc387456d83ea)) (q (w 0x19f447a85a6905b 0x1a5c25886949087 0x30459585f09103 0x192a444cb1b0d16) (w 0x9d434f48998e7e 0xafc130489b8bee 0x230e0838c94914f 0x2f1246ecbb10ce1)))) (q (q (q (w 0xcf41fd48e98092 0x1244e0851305f6 0x90612085f291db 0x170a477c8cf0035) (w 0x7a407742418482 0xb8402b45c38102 0x21cc3f887b685c3 0xdec1f183c68fe3)) (q (w 0x244e606867291eb 0x1f5e3eb89ab0579 0x24035c2df00d5 0x10cc05280a30436) (w 0xfe4419831b0fc6 0x18d434e86a701d6 0x173c041809b07be 0x2610386690d66))) (q (w 0xeda04dc4c91415 0x115444b42df87a6 0x247619285f2876f 0x96a498c023161d) (w 0x2b2c1a784410872 0x3ac01e869f086e 0x185431a869d0d4e 0x1a7c6a509f6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231652358),(2,1188999232510689289),(4,6715299454851333226527),(7,807172572689278726433099333704),(8,1753174),(13,1094496220117393614),(15,983073),(28,8117346603139205382289),(33,16308363294),(41,8080583716078418067488),(44,549504033443430435),(45,128658296397888),(47,932341340938920081),(50,129206173802666),(53,16617236411973846406574652797659193350),(57,113811266068650),(60,8486344547653435736183),(61,65289816399338940839149704),(63,13960339627),(64,16242262139),(66,684612570140893207),(67,117659959230487),(77,842273197286178931),(78,11677450286),(87,55616786528941771532173456),(89,1094503366942711931),(97,56220658931238753836417056),(104,66498963705999737239085204),(105,119859250684016),(109,4243188036150737166358),(110,1035945575864393792),(117,524351),(118,8671005645374336917646),(119,15704932475),(120,279240771163602958),(121,279240771163570190),(122,247715023680618510),(124,508942496047685664),(125,10470162465),(128,220377507796802436481744510990),(134,8486322008206566809616),(135,85771571175457),(136,120410953392282),(138,10201727009),(142,128655343706176),(146,128654806835287),(148,8194393095520625958989047787683869),(149,2474746159650508610282520186388512),(160,128658296397854),(161,126459005190255),(162,8966176068551893704873),(166,1040455772025569454),(167,1012665177679282912195445588002),(170,129206509232294),(171,18278913346430690420807794767205490702),(172,69520835506119555154632786),(174,8744783628215493673102),(176,1089998118585032911),(180,133603213631566),(184,549504033309417534),(186,1193225992035504769351963476334033625973735442),(188,6044430440735662447284741625708582),(189,124807254859944),(194,1040455772025569327),(202,1053962170042114076),(203,1058470170803470504),(207,129206173802669),(212,4538178291700880195598),(214,1053944577856069660),(216,15436537920),(222,117269494144196338226946082),(223,539789010548593539012337336351),(228,73148646198799955554730022),(233,62871558931738411075223692),(236,247607957310063223078939590662),(238,126458199466014),(240,11289920813158069854226),(241,34456821090472030252523526),(250,1277985),(251,16241320050),(252,2454463750349346649189708462620738),(253,1053962173599563979),(257,508932599234945041),(258,1026941125591105679),(259,12215058489),(260,13960339654),(261,15705260155),(264,294663884419202946561789394975),(265,4390617853758443618327),(271,43525498965726703334719502),(272,517974436394754110),(273,1094477526070411414),(275,1053944577050763280),(277,126458200187035),(278,102816619552880),(285,8966104026902922125513),(288,702645112874147868),(289,508942496047554577),(290,70730203781850436070662176),(295,304567404733485990960005644319),(299,806211407535628330),(300,4058720588815631900689),(301,123314123386405015691821122),(302,549471593488007194),(304,360331405596942367),(307,8043483012865754128398),(324,516155),(325,544971292731113504),(326,453131393155261185790444830734),(327,508942495175229478),(328,10201276503),(329,14362542169),(330,409860003831472142),(332,247715573772009494),(338,516126),(344,1058470169796796585),(353,8966176092743230144678),(354,1058460275534569670),(355,14352080331592878678034),(360,73450914556265487358607560),(362,463901001410535466),(366,355825057190502431),(367,4464643543925894299670),(368,26901551294266455890206734),(371,1094502817254269082),(376,12482723873),(377,981886981603336225),(380,8929264583050610270409),(382,684613670324084766),(383,1486246157188956235),(384,69823878784447326914224270),(389,532374064255357168497080418354),(394,549505682375163959),(395,4501442453181932240922),(398,4501501008774590865485),(401,549489738181656650),(402,265729972281516046),(406,1053962171786944566),(409,302090920856209824533436432410),(411,495439944778072134),(412,495439944778072078),(413,495439944778039310),(414,2231280483056645078669690939850766),(415,1876001),(416,1040455770481967273),(423,7600702629745737220160),(426,13825605713),(431,26296424225115143525359631),(433,71032804604059206840533146),(435,14027440272),(436,12416573609),(437,119311039037584),(439,19608141404119561020420062722006466566),(441,20438908871767922594345081297543888927),(442,4464404825654161514513),(443,12470512451469814947858),(453,4464621008333423632416),(454,1094495120404390089),(455,119859250683968),(456,549504033309048879),(459,508950193299922958),(461,16241836151),(464,292764214429425678),(465,128657491705979),(467,981897980947316763),(468,120409074057391),(471,8188248174),(472,4390716941745265041422),(473,531473140380483654),(474,43523690968617102679990294),(475,133606435250319),(476,531473140380385302),(477,531472590289027094),(478,698092029250625550),(490,35666890756857259314372633),(494,133605092925618),(496,1089991520709853371),(499,56523739193057387202674720),(501,103916399558768),(502,37178527655730861717446670),(505,134706483552362),(506,128656685858927),(507,7600409874877156548640),(508,53332220182560),(509,549489187821797402),(510,8412701699742960402574),(513,1094498968359354550),(523,247616118703174372530829410332),(525,1026942225773822109),(527,292751570045681678),(529,571983612963129057768741756960),(530,1035927977369919527),(532,1099011915513651410),(533,16242131067),(534,4501537040870077489214),(535,436881601528569878),(536,517963990832963654),(537,279240771163602966),(538,391843406298734606),(540,1012661248707267142652436668430),(541,36876185511350615042121759),(542,127008761389254),(543,113256140496911),(545,33249407935400490742177806),(546,508960090112655377),(547,265729972281516054),(548,8295777898883607280199393268129810),(550,1035927979517992976),(551,129208053096635),(552,102816284008621),(553,194621209395299),(555,15705358563),(556,16242229475),(557,16242262243),(560,391843957598109727),(567,1035927981598662798),(568,100617193595030),(569,8523422700980246069390),(570,941311152100073542),(571,4243192539750297198647),(573,8929264587446643253417),(576,292766415130460189),(579,1058472919918108847),(580,4058765631409378418702),(581,15638003880),(583,436899746691670033),(584,129207382007995),(585,120960977600719),(586,3984978655114472939567),(591,1062978719843836079),(592,119309226336310),(596,129206509478058),(599,1089999764966465633),(611,927843786075037774),(613,1035946125889749142),(617,16443400371),(621,19608425295949151091703738587020443654),(622,2914833287466285522969),(623,990895282450432033),(624,1089991520709894331),(625,977343248056573984),(626,8929215044004330725581),(628,819703515995095072),(629,134706416484532),(640,211686776753012750),(641,15369650290),(642,2203913),(643,129207784661167),(644,12214280222),(645,4464580493531110973495),(646,292764765259030545),(647,120402764980251),(652,14610375311811408511034),(653,65893320006336896987029526),(654,102266795671609),(655,1089973926376087722),(664,3947959048583220944910),(667,517962341498273814),(669,1094498968963571890),(671,1058470169864003759),(672,69519950026376870955065394),(673,1751936541212688390),(674,4464503913093844484121),(675,1769950939722170374),(676,14315123789751604543522),(677,1823994135250616326),(678,1842008533760098310),(679,12214730809),(681,6715299425711926149152),(682,35666890756857258307739673),(683,129207314645179),(684,126454038265912),(685,3187015),(686,113811198918822),(687,1094498968896454834),(688,9039999101135031689382),(689,114363102445583),(690,11031603344631304355874),(691,8375353294700285845542),(693,601708682971479263127449272524),(694,842269347316768798),(695,15436013680),(696,752167662586880050),(697,14942313105852063088706),(698,15052993570294320398402),(699,544971292731129894),(700,133605831139541),(701,391843406298734618),(702,14351864157160289329175),(704,432381302113951776),(705,63229301415995),(707,1035930730847658126),(708,120960977551517),(709,3579078213603831308302),(710,6899906540717217112215),(711,153824247165813226898073070772647151149090),(713,120410416423054),(714,116561924391024),(715,414381198463688735),(716,3579024168757156331537),(717,396364600662482975),(718,8634058124474199162976),(719,100058779615262),(722,8966176092744169619654),(728,13825064993),(729,963884131993116827),(733,29319845736439718850330655),(737,128655411290235),(739,1089990964510834750),(740,1094504467595583695),(746,963870386016215063),(747,2914864812663677116442),(748,1245217),(749,120410617389210),(750,126450683093025),(751,1094503916833038551),(752,4538164780901998084110),(754,4538444013425616412704),(775,133606435152087),(785,1035923579995078718),(791,544997684231815238),(796,945838393240854617),(800,15772459210),(804,63173938059685388611739663),(805,100063746310208),(808,100059920646177),(809,517946946456313882),(810,1026919682966651047),(811,15436046432),(812,927841585306673206),(813,121508585619610),(814,63229100089406),(815,792727002435534894),(816,15705161839),(818,927837185045168150),(823,126458199982199),(836,117660227149882),(868,6715123785325451935774),(878,963800558974787610),(879,1089988770051088473),(881,70730204155680543035883546),(882,517974437468495934),(883,55617229232785142051897480),(889,125908712636539),(893,510086307918688286936800813088),(902,65893320060388338852683798),(911,64878568890427),(921,1094495120471548102),(922,783705507583754289),(923,299617459219596615550576746528),(924,133605830910133),(925,508960089509019718),(926,15436726383),(927,128657491189824),(928,542264285204920222572702072854),(929,129206643695786),(930,125359158403281),(931,549504033309384766),(932,113813011112078),(933,1491007),(934,1040428282691272873),(935,15436464239),(936,463901001410535438),(937,680086977596620831),(938,128655343706179),(939,15436537953),(940,8966135553749580988598),(941,113257214238735),(942,8043618151645263175702),(943,6715155322616464793626),(944,1058459725644046478),(945,126457662603375),(946,1058459725644292241),(947,1040450275608510671),(948,292759816382890001),(949,2914864804417272725521),(950,837722313356206107),(951,8966153550553756844182),(952,8670996655768945770638),(953,1026940026482163865),(954,601708682639383818907426406574),(955,67078129041455),(956,549505682375499838),(957,128658230165627),(958,1040432681274720431),(959,11812593830),(960,4058720588815631785998),(961,1089991520709853338),(962,79171347423262),(963,119853277724705),(964,1089938187684266046),(965,1040456873416392902),(966,1094495670428688586),(967,1040449725382910150),(968,1026940026280878283),(969,8412692695292820635790),(970,1026937277300465809),(971,3948013091778883608607),(972,1035945575932575886),(973,981870488190722141),(974,1058448728514674830),(975,648552433282367502),(976,8633724797622929457199),(977,124807925784691),(978,1094478076094898346),(979,126458199482487),(980,85769423659067),(981,114363101986887),(982,1026941125456887965),(983,932355637073027214),(984,549499634591449143),(985,15435948139),(986,968388282986971311),(987,15436791927),(988,508960090381475872),(989,963872580207853600),(990,126456051916854),(991,12214788183),(992,14362787959),(993,15436529783),(994,761200153763561526),(995,1089973926376104090),(996,15435948096),(997,1040440377856114857),(998,1040432681274695830),(999,15704342561),(1000,129208119345182),(1001,9664208929),(1002,896278454763905098),(1003,8670996655769617293516),(1004,119859250684024),(1005,118211527385238),(1006,1089973376619864118),(1007,4464643552723061112888),(1008,133056276414587),(1009,436879402505281550),(1010,1044962122311065775),(1011,113256207884352),(1012,68916852360328629752225946),(1013,292766965087731744),(1014,1094503916765896861),(1015,1040449725382910154),(1016,129206978830455),(1017,129200737411102),(1018,113261912449102),(1019,117659958960192),(1020,117659958960158),(1021,851243555451494426),(1022,1058471271926030543),(1023,1040432131183337622),(1024,125359158419656),(1025,117659958714422),(1026,4169243410226689130510),(1027,12214599737),(1028,14362271840),(1029,963869287847886934),(1030,14315123807345938333762),(1031,117660227395642),(1032,14362271774),(1033,7986405406),(1034,12214788126),(1035,13825335326),(1036,7600562987367271751702),(1037,1058442131243597990),(1038,4243142982560129671199),(1039,83567246254110),(1040,792711609139134497),(1041,292766414593564689),(1042,129206173704365),(1043,810745251450986526),(1044,16309330098),(1045,12617998514),(1046,126459206049903),(1047,129207784399021),(1048,1089999760603856958),(1049,53332488683552),(1050,1062978718233223343),(1051,16241320000),(1052,12214788160),(1053,12214788192),(1054,1094504467595583658),(1055,37887237359087562859652910133361606792),(1056,968388282987126926),(1057,70728875710867016419557407),(1058,15704383518),(1059,1044962120432017583),(1060,1040432130981970062),(1061,7896143326083057901743),(1062,8486340029205837258813),(1063,8929061886975671803965),(1064,4058747614811778531342),(1065,986402681496395916),(1066,1040450824424702118),(1067,8929264581400738447502),(1068,549505682711101502),(1069,1040455773166624934),(1070,116560246309013),(1071,950324398400258070),(1072,8043262345283260432414),(1073,113812004274351),(1074,4058499894839288782862),(1075,15704383591),(1076,1035930179346415643),(1077,977394931881607310),(1078,15704899695),(1079,113812809629815),(1080,14295900304),(1081,16242098295),(1082,792727553399988360),(1083,113812742193233),(1084,102816753819802),(1085,7674777867757506666632),(1086,8080642294215360282803),(1087,4169401060405050613791),(1088,128655343607866),(1089,128649974456375),(1090,797172872333721632),(1091,127008962429102),(1092,981886983817388059),(1093,128656685785152),(1094,1053944579064004651),(1095,8523422700980582056135),(1096,4353895519991332724758),(1097,15772434587),(1098,1058466322848465038),(1099,15772434575),(1100,1053962171786838080),(1101,927827290380279867),(1102,299617156619161784526542594073),(1103,8523413693780991590574),(1104,8929260061856581927062),(1105,96216797241383),(1106,4169256927623446388768),(1107,896260311613825055),(1108,549505682576826430),(1109,36876591447815424003498039),(1110,4169256924873861890073),(1111,1026941125658230984),(1112,14630469665),(1113,4464643520833666670617),(1114,125908511481958),(1115,3357699267022003896351),(1116,8412692696942356586638),(1117,103915594293390),(1118,96218677321870),(1119,7785075503138874343474),(1120,64878568759355),(1121,2914878330059561844753),(1122,95667175825457),(1123,8634004020802041372698),(1124,1103448437078949944),(1125,819702965232467994),(1126,972895730905194646),(1127,1094495120404332698),(1128,1040449725315760270),(1129,13960339611),(1130,15436013632),(1131,8412710711340798976150),(1132,118211594494102),(1133,99517681959056),(1134,8043618185727237677083),(1135,120410617782426),(1136,1044962121573064870),(1137,120960977617099),(1138,14765744338),(1139,103366643802266),(1140,27505977274564523627634717),(1141,1035928531555958934),(1142,272379150766157629824814014490),(1143,8966113033551817031834),(1144,4169459592354651783182),(1145,1094477526070542490),(1146,1094492921246458006),(1147,119311374598343),(1148,680077630741143566),(1149,113812742299790),(1150,1094495120471548054),(1151,129207314784410),(1152,292766414593589277),(1153,553978492321464352),(1154,1058466322915647686),(1155,6715263390866586460175),(1156,6715398548333900587023),(1157,968389930844643440),(1158,113256207884318),(1159,914291202865094670),(1160,3579060197554175295513),(1161,819707914578296858),(1162,67078129041467),(1163,8560329705972183711912),(1164,127007620407462),(1165,4464621029227030569039),(1166,5755672413811272572942),(1167,409860003831472150),(1168,15436914807),(1169,481939042305957930),(1170,1040455771153162409),(1171,2914864804417272758289),(1172,128650310377568),(1173,126456051982448),(1174,8412701704141745504456),(1175,1040449725517127830),(1176,14698561679),(1177,2287607951916737413137),(1178,53332488618016),(1180,129207784661197),(1181,129207784562893),(1182,100065759207481),(1183,1099011914909311159),(1184,69821923208875485950509135),(1185,549504033309188158),(1186,8117288054694580748433),(1187,1026919682966675601),(1188,119855022604347),(1189,26297051454946046162239519),(1190,1094500068475076762),(1191,1094500066327453871),(1193,1094503914618151066),(1194,508960090381090833),(1196,129205234262173),(1197,120410617757883),(1198,4464548950739855573017),(1200,981897974974726225),(1201,698092029250625558),(1202,1094503917570941109),(1204,69822218100018308717183008),(1205,644048833722179606),(1206,4353683833214512390166),(1207,644050482989621270),(1208,64987511112390551941013536),(1210,549504033107746863),(1213,7933054830278254051511),(1214,34155733288653949279256584),(1215,680079280008585230),(1216,1058448728716075162),(1217,3578947591070816616470),(1219,120410080518298),(1220,8929061901823307538601),(1221,995357646566055968),(1222,114905475383328),(1224,599200157689443801897040732191),(1225,1094492921246490777),(1227,16241279009),(1228,531483586009358398),(1229,15839617250),(1231,1094503917571096746),(1232,544988887064903712),(1233,508942495779250208),(1234,1058472918307430542),(1235,133603280773303),(1236,549504033309073455),(1237,1058466323519627465),(1239,119303521927200),(1241,102816082665617),(1242,4353949565386219896854),(1244,8560329705972249903150),(1245,2287607951916737445905),(1246,8634112150076065235006),(1247,539798078599153370196915511318),(1248,63),(1249,972895730301067417),(1250,64878904459323),(1251,481935193277063238),(1252,71031291772808704465240096),(1253,36876591452328370553708631),(1254,3210012709596625575950),(1255,252563344724350999822212415494),(1257,113813212414094),(1258,698105774689484831),(1259,113261912113209),(1261,1089973376687325334),(1262,15772115101),(1263,113811198918825),(1264,8670965121224363294874),(1265,103916131229862),(1266,125359158263965),(1268,8929206035155875692742),(1270,133605830877365),(1271,1094504467595583690),(1272,581888342203303770540000665626),(1273,1040450275608436886),(1274,113812742430862),(1275,6420115508776977874958),(1276,129207382007965),(1277,118761685434439),(1278,3357663238224448061471),(1280,15436537968),(1281,129207784521915),(1282,127008761258150),(1286,819690870336127006),(1289,65288746528717261354746001),(1290,5571353593511147724826),(1293,102816485294234),(1294,8929061902373466005673),(1295,1044962122311327951),(1296,508960090113040416),(1297,1058472920455176334),(1298,113813011087505),(1299,127008023118031),(1300,6715425585332478287929),(1303,120409073991837),(1304,1035927981598785678),(1305,15705358447),(1306,355810761995763743),(1307,13893156945),(1308,133605831155925),(1309,128651048697886),(1310,129206576603281),(1311,56221765636780341953028118),(1312,6604483882421463040082),(1313,1058449279075868826),(1314,85769960300575),(1315,133055538471123),(1316,129206509420686),(1317,1094503917571219669),(1318,113813011087535),(1319,3357586662186302021646),(1320,549505682375368766),(1321,69823878784447326914666650),(1323,1058472370632253615),(1324,981886980864598043),(1325,1035927976296177703),(1326,56220363769801333044273190),(1327,126458401571015),(1328,129207784546474),(1330,6973414248747798872089),(1331,517963990832963606),(1332,1179681),(1333,102265051283483),(1334,113253993013263),(1337,96768768688283),(1340,6899915550115629490349),(1341,133055739748507),(1342,127008761110703),(1343,98967590600768),(1344,98967590600734),(1345,1058472370632253582),(1346,1094503917571063974),(1347,549502383840256055),(1348,1094503917638443174),(1350,101716571013289),(1352,121510666354899),(1355,842269349196808334),(1356,544988887400505376),(1357,702645111263797276),(1358,981868288160776281),(1360,599232802117798418224710410263),(1361,103366643630223),(1363,1094495120403939471),(1364,783693413291532350),(1365,100066027626524),(1366,1058470170803527855),(1367,549504032906371119),(1368,102816149790865),(1369,4464404833902378016800),(1371,129207784562863),(1372,355810211233259542),(1373,15638143161),(1374,1094503917571219657),(1375,516151),(1376,819740898450939932),(1378,927841582420713487),(1379,3579078211952684802062),(1380,265729972281491470),(1381,4353895520541424107599),(1382,436899747497443360),(1383,4464621025927757422624),(1384,129204428857489),(1385,11812593819),(1386,127008760987814),(1387,120410080764061),(1388,12550791325),(1390,127001244287006),(1392,98967590600824),(1393,8634098664021563957402),(1394,16241631355),(1395,15772377245),(1396,124806650757288),(1397,8412557571359201657000),(1398,111613048217770),(1399,1058449279075877039),(1400,1099011914909573335),(1401,1058466322848489614),(1403,129207314825403),(1405,1058448728514699406),(1406,103366643761295),(1407,8375664084311025746090),(1408,133049162285084),(1409,1026923531659968666),(1410,133605361377451),(1412,1040432130981970075),(1414,968374535332282392),(1418,8486430115490425069607),(1419,549472143847800858),(1420,128658296397871),(1421,981870484633411611),(1422,481917598943272974),(1426,128655343706227),(1427,8633913996085943459883),(1433,963869287847886937),(1434,1035926881885814886),(1436,1035927977906790439),(1437,8966144560948835467414),(1439,15772377231),(1440,516143),(1442,67078129041470),(1443,4501275802401721540637),(1444,9664077871),(1445,128656685785135),(1446,34155954712645875041427470),(1448,2914864813214439653390),(1449,4464648029931456340016),(1450,644064778452729887),(1452,963869287847886967),(1459,119854217388122),(1460,644062579161038879),(1463,126456051982423),(1465,127005875372207),(1466,6863017558368784269427),(1467,842269349196734606),(1469,7600567518458448183328),(1474,6715119293819445829646),(1479,13825335343),(1481,54408008319258495233228832),(1485,837748703783444496),(1487,62679277158430),(1488,3357573159633824243729),(1489,100066028085276),(1490,3579060199205053390874),(1494,103366643785882),(1495,133605897912431),(1497,584374197137547170308611612812),(1501,133054732361806),(1505,7674566196924947480712),(1510,128657491189872),(1513,103915124400186),(1514,292766964349526048),(1515,15436013598),(1518,62871558931740610635374734),(1523,3948040130970779901981),(1524,102262836715584),(1525,1026919682966642856),(1526,126456051982451),(1527,8633913994994351669371),(1530,1053955574985613390),(1531,119858982215770),(1532,128655343706232),(1533,128655343706142),(1534,927843781712404495),(1535,128657491189880),(1536,1053944579600900150),(1538,133053390217246),(1540,119859250683934),(1541,102266796171322),(1547,981886983549706264),(1548,12214788208),(1550,981886985562972214),(1552,927825092632322126),(1554,837753100084912186),(1555,1094503917571096749),(1559,119861129699418),(1560,117658214129692),(1561,14362271856),(1562,128655343706224),(1564,8154384211972057055372),(1565,1040455773166624918),(1566,8966158069548157657238),(1567,126456320417850),(1569,119310770569368),(1571,16242229367),(1572,114363102445713),(1573,129206509420689),(1576,7986897008),(1577,126451824091248),(1578,1040450275608486038),(1580,981897980947685454),(1581,968390482211307670),(1586,810742502202245148),(1587,65289853522526062416937096),(1588,117655731068958),(1590,702640713217220636),(1593,981886983012835344),(1595,1040455771018879144),(1596,4464630033127280664598),(1599,1035907085977919535),(1603,126456320352314),(1604,15435948128),(1605,133053390217312),(1606,102262836715632),(1607,14362214489),(1608,102262836756595),(1612,128655343706208),(1615,7785332210516859183202),(1617,896282853884354658),(1620,15436021871),(1622,1094495120404119727),(1623,4464621008332886638617),(1626,61579161247777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a421a87570cd1 0xdb4352834f009a 0x11b430a803d1262 0xd3c1db86aa869f) (w 0xd3c55386a0869f 0x1345a4434f8046 0x4c2828030876f 0xb84050831f01b2)) (q (w 0x4e0c7897d00aa 0x16dc2d681570b45 0xa841fc89350026 0x4ec09f81230546) (w 0x2d04534803d0356 0x2861888a4c8027 0x2af415e40d9859e 0x2684359413b9496))) (q (q (w 0xb8606383fa827f 0x55a18fc33102d1 0x2c221bc1c1007e 0x272c37040b18726) (w 0x118c22f86f10e2e 0xf4c1d943938856 0x117e0d086228883 0x118e2de803f0c51)) (q (w 0x1c1a059c0b30855 0x1b8631485b78216 0x2c2498c2551375 0x95456440b18732) (w 0x187c34685e104ab 0x20cc12a86888bc3 0x1e14009862884ab 0x17843a782550c4a)))) (q (q (q (w 0x4e04e803d118a 0x170434d89310c59 0x2fba12ac1a91532 0x1a322f0c12f0266) (w 0x24fc37949319292 0x149424849378856 0x155c18f80810856 0xc7e18f842b0102)) (q (w 0x12440c680cf0cb5 0x196e3ab89308aaf 0x196a4a4c139051d 0x31543c14951863e) (w 0xc3c57989ab0046 0xafc36f83b292af 0x8c23988950022 0x22bc400836d080e))) (q (q (w 0x1f843fe845912ae 0xc3c18f852d0102 0x257e4cf8a8292af 0x1e54078803f044d) (w 0x2fec0d680fd0926 0x8c04e895f023a 0xdf405d80cb0052 0x1e3420084070b66)) (q (w 0x89e187831f1382 0x27446282550021 0x293401e804d187a 0x44c3ab82cb0e92) (w 0x200421081ad1932 0xc7c4e080ef023a 0x255c113840b061e 0x43c00981a884ab))))) (q (q (q (q (w 0xf42058421076e 0x2704028809d009a 0x8c1a78b3b0027 0x235a087c7fd08aa) (w 0x1dc41a38a8307fe 0x9543fe8455021e 0x255c187831f044e 0x11a424e8bee821f)) (q (w 0x4d4232812f0266 0x43e18f830f021e 0x5b41eb80b5182d 0x5244928a890766) (w 0x44541836d0732 0x139c2bc8a3909ae 0x65c1a5815d057e 0x14b44f68897093a))) (q (q (w 0x10ac18f86f30fb2 0x2d608780b30622 0x10ac05a84550cb5 0x2d618f810f0166) (w 0x1584008885f09ad 0x524542885b057e 0x14b422a8965026e 0x10ac37980b500fa)) (q (w 0x196c18f80b3095a 0x17244a8410f863e 0x43e21580b3021e 0x26ac1a7823b0025) (w 0x1ff422a880115e6 0xc7c113830d0c82 0x4e087830d0c82 0xc340d4cb3f11a1)))) (q (q (q (w 0xafc42f88ae84ab 0x1e0c011889515e6 0x4c22c82550022 0x14b418686410ffa) (w 0x4e08780b500fa 0x1d5c16589190685 0xc7c11388011932 0x43c05a830f044a)) (q (w 0x1784009808101de 0x4c04080ef03ce 0x1442c34013863e 0xd403f802e816b) (w 0xd602688d3060a 0x1fe0dd81c30cbd 0x762087c1f50541 0x4e42bb821b011a))) (q (q (w 0x2ac43bf85f10bd2 0x72c0e3809d0b42 0xa740dd81c3039a 0x17fc2f78ba31582) (w 0x43a0e3c60b0bea 0x43e0c3802300fe 0x71a0ecc12d11b5 0x270413e882b03ca)) (q (w 0x128c0138afa844f 0x15c40dc4255830e 0x71c4a784ae863f 0xa042918c6504aa) (w 0x61c113810f04d2 0x43e4e085fd0c02 0x30c458d88cf0c11 0x16845a288c309da)))))) (q (q (q (q (q (w 0x8c013804b0bd2 0x182c0e387571092 0x43c2f889c10bfa 0x12b432a4227896a) (w 0x2cfc25181b9036a 0x145c0d685fb0626 0x43c2f88601044e 0x1d5c12b877c84ab)) (q (w 0x6b463281c706d2 0x9540b7818b02fa 0x43c2f889c10bfa 0x17ec4678c3082fb) (w 0x112c22d8923168a 0x6b40e3875714fa 0xa4016818b0c0a 0x43c4e085fd02de))) (q (q (w 0x1d5c0a841c7896a 0x17ec40d8313133e 0x144428b81ad0c12 0x4b409881c7044e) (w 0x17f408785f102fa 0x112c48d8602821f 0xc4c2fc84a5133e 0x145c30485fb0c1e)) (q (w 0x182c2f881ad0a22 0x267c2918aec825b 0x7d407c417d907a 0x43e4e0810f013a) (w 0x17bc30581f50715 0x89e39b8974838f 0xf2415f82610bd1 0xf4c54d80110126)))) (q (q (q (w 0x7d41fc860b079a 0x17f20e3c1c70bfa 0xc7a0e3c1c706a6 0x20ac13481d70046) (w 0x4b212ac60b030e 0x2d14096c1ad0316 0x2aac2f7826f04aa 0x43c0e385ed1746)) (q (w 0x24c3e64255896a 0x30c415182310482 0x2c2447342578c16 0x95c5a2812d030e) (w 0x1d5c0a5877f0376 0x12d44e085fd03ea 0x71c2f6810f04de 0x652087c5f304aa))) (q (q (w 0x268a096c30f0622 0x5f405a809d03ea 0x10ac28b85f1031a 0x2b044e085fb032a) (w 0x43c2fb80130be6 0x1fc0fa82a2832b 0x180459f83fd0052 0x4c2f98ac11382)) (q (w 0x65408785f7025a 0xff42928aa280ff 0x1fc0d680cf080e 0x17dc300812d032a) (w 0x31b4113407f821e 0x144026809d01f6 0x43c2fb89c10c16 0x4b62f985fd00fe))))) (q (q (q (q (w 0x180c0aa8479156d 0x12c425985ed0c0a 0x55608785f7096e 0x65630587790c05) (w 0xd2c0aa807f1382 0xfe20aac10f0bee 0x23442fc83d303ea 0x182c1a3834d02aa)) (q (w 0x5562fe810f0bee 0x14409684b70139 0x43c2fb89c102aa 0x5562588194825b) (w 0x1814258807f075d 0x43c2fb812d0622 0x6b60fa870c832b 0x11cc479807d0bd2))) (q (q (w 0x13b45d18c310c12 0xc443028155032a 0xac0168027061e 0x27042fb807f025a) (w 0x181c3058601021e 0x11f40b58ad480ff 0xbd40b6848a821f 0xa8c1af8434825b)) (q (w 0x2bc4293826882ab 0x5b61bf84050806 0xd220cac9d30579 0x83c3e141c796aa) (w 0xb3c45a819484ab 0x95e3b3837b032b 0x1c2a17ac1e70abd 0xa84358431f8eae)))) (q (q (q (w 0xd7e4e08788869f 0xdd21dbc5470aa1 0x4c5a24117822e 0x198c4c886b086eb) (w 0xf4550842e87af 0x1ff405f84591592 0x265c38487190d32 0x4c33f842b0102)) (q (w 0x1dc2201c3d70db2 0x2042158719019e 0x13420183d70db2 0x2d1458083d70db2) (w 0x198c4e081f7096e 0xef4487840887af 0xf5e1eb872c8807 0x191439684b7086d))) (q (q (w 0x1ac44cb87170d8a 0x18ac33183d70b7e 0x10be572884e87af 0x1baa249c3df0255) (w 0xfe41eb83d301b2 0x1cc425a86d9132e 0x12be39684b30e46 0x1bac1c483d303f1)) (q (w 0xd2416582cf057a 0x13142df804f0eca 0xd341ae835b06b2 0x7dc38c86c5095e) (w 0x1c8c39884b50db2 0x7e61eb872d0966 0x33c52143898e12 0x9bc215842f095f))))))) (q (q (q (q (q (q (w 0x7dc5a283d70d62 0x270415083891382 0x12c448a43898d62 0xe240408729085f) (w 0x7de0dd872d03ee 0x28841a983ab0675 0x7f60fe87fe8713 0x8e433f8b730ead)) (q (w 0x1cc44cb83d70902 0xd7c34c8ae50c12 0x52c22744818d62 0x6cc4c081ff03de) (w 0x1204577818914e6 0xf5c1af80810856 0x265c4e0834e83df 0x12bc13781ef0376))) (q (q (w 0xd7c215808107ae 0x7bc4cb81f683ff 0x1cb20f7c1ff0d32 0x7ba0fbc7290962) (w 0x7be0f781f703f2 0x7de0b3815b08fd 0x2bfa0f7c1ef0e11 0x6cc3be82650332)) (q (w 0xbdc10f41f98296 0x58c5758825039e 0x6cc3ce803d0d52 0x52c2ae869f096a) (w 0x1daa0ffc1890d5e 0x12c14185ab01f6 0x1f3403e858d1486 0x157434f861503fe)))) (q (q (q (w 0x6240a5879d01d6 0x26040fc889283ff 0x7520ffc18903fe 0x2a340a581b3104a) (w 0x2124013804b0efa 0x12d44e2421f8316 0x4c6098881a869f 0x87c0a5898903e2)) (q (w 0x19345b9864d03fe 0x29fc0ce883c83e3 0x79c5b9816717d6 0x87c0a586a91512) (w 0x2b520f8c64d03e2 0x7c422d814b08f6 0x98c47341ff8c9a 0x7fe32681ff04be))) (q (q (w 0x116c0ff810f0ef9 0x7fe326814b03e2 0x7c422d834115a9 0x7fe326814b03fe) (w 0xec210fc0510c99 0x1a8c39986a114d2 0xe5c15f8b450912 0xd5c30a80eb1576)) (q (w 0xe5a12fc5ab0d5e 0x97c4238263857e 0x7540cc87a5023a 0x222c35681af02c6) (w 0x1abc32681ff03e2 0x1dfc2d5821f0d3e 0x1e7a0d7c64d0296 0x18540d787cd00fa))))) (q (q (q (q (w 0x4fa0d7c64d01d6 0x16ac352835d14d2 0x98c34f82cf0d42 0x1abc0ea8167108e) (w 0x6dc42481930b56 0x6be326814b035e 0x1aba10fc0410d3d 0x47434186ad085e)) (q (w 0x6bc01e8849030e 0x1a8427881f10c9a 0xb3c10f425f8d66 0x6dc0b388470c2a) (w 0x97c0ea814b007a 0xf442481b70326 0x19340a585ab035e 0x1a8c491869e8327))) (q (q (w 0x5bc0168b0511a2 0x7c4356804b1092 0x1df40a5810f0896 0x74453f81ff03ce) (w 0x6be0c9864d039e 0x1acc0d78a510d41 0x29fc25881e701de 0x3ac0e781d10d5e)) (q (w 0x7fc0f886ad0c9a 0x3ae3268b730326 0x2d120c9c4b70f92 0x12c438f41af89f2) (w 0x1034207880c83e3 0x97e29d81ee843f 0x98e2e080410db5 0x18b42e081090e15)))) (q (q (q (w 0x16d401f89f686bf 0x28fc338439794b6 0xb3c0158a4c8763 0x1bb4522875e87af) (w 0xf5c31680c90b66 0x2ab439543d78176 0x5a40f784590cba 0xcc44e0802b016a)) (q (w 0x1ca1ebc3d70e4a 0x286c1348ae10332 0x311a039c3d713be 0x20ea1ebc8f31092) (w 0x1cac30586fd17ce 0x1b6c424839b133e 0x324067802300e6 0x2b4a207c62d0056))) (q (q (w 0x7c359826f110a 0x103c3e18c470f4a 0x29e4570440f8a72 0x79447c84710f9a) (w 0x12c2e08107007a 0x7960d080eb0c5a 0xf5c0a581b304da 0x6fa1ebc40f0a72)) (q (w 0x9fc4d98cad148a 0x25020cccae10332 0x74439785c106ae 0x286c13481990e9a) (w 0x1a041cd87c11026 0x14e403986db07ae 0x1f0a0ccc40f0a6a 0x1e6207819900f2)))))) (q (q (q (q (q (w 0x170435982430e5d 0x9a413781b90096 0x2ffc5a241998c5a 0x132c26a82b1037f) (w 0x1cc3b1807900fa 0x1dac04886ed119e 0x18b413686db020e 0x6d40138681157e)) (q (w 0x5440ad8ab10b82 0x1acc039819911e6 0x270403c85c6820f 0x54608380730ec6) (w 0x27040a885071061 0x1164039876300f2 0x2a5c5704107820e 0x5460c48a1b15f6))) (q (q (w 0x9a45708027033d 0x56e0a881891436 0x2a243e389c103c9 0x56c3a6814702ce) (w 0x624083826d02a2 0x1b940f741518046 0xdfc013895a82b7 0x1e60c380788333)) (q (w 0x27040cc8081168a 0x1caa0ccc15107ea 0x5441fa89c102b6 0x1a020adc1990dda) (w 0x1dac03e80910446 0x664376815b077a 0xf402585c106be 0x56e36d862d1382)))) (q (q (q (w 0xfd44e08079037d 0x1e6028815b02a2 0x4b4245816b0171 0x2dcc0f388268173) (w 0x24b43ca41518efa 0x1c3c3cc83470e92 0x56e369830f009a 0x18b20b5c83d03dd)) (q (w 0xdfc0f7419985fa 0x6d60f481ee833f 0x7ba0dfc4d903dd 0x132427541e588aa) (w 0x7a6264845a83cf 0x7ba121c4d103dd 0x133c0f742b189aa 0xd5e264838485fb))) (q (q (w 0x7ba1afc4e703dd 0xdec0f7437f87e6 0xdf61be81ee86f7 0xe1a1c1c4c90705) (w 0x7ac0f743858992 0xe1e264883683d7 0x11621ebc8cf03dd 0x254c0f743f38992)) (q (w 0x10be26489e8881f 0x7ba22ac57903dd 0x27bc0f744599326 0xbe626482f888b7) (w 0x7ba23fc73303dd 0x28e40f744818b4a 0x8ee11d81ee8913 0x7ba245ca4b03dd))))) (q (q (q (q (w 0x132445044af8eb2 0x133e26489da898b 0x29ea268c4c90f8d 0xb440f744d58992) (w 0x135e57881ee85a3 0x7ba26cc94d03dd 0x1e940f744e7927e 0x149658281ee89d7)) (q (w 0x7ba29cc8fd03dd 0xe340f742e785ce 0x14ee59d81ee871b 0x7ba2a3c73903dd) (w 0x157c0f7455192ca 0x15864cf81ee8abf 0x7ba021c04303dd 0x13244394571975e))) (q (q (w 0x161e61381ee8af3 0x5822c6c4c9188d 0x13245dd41618992 0x10a621481ee8b4b) (w 0x322a2dfc4c91439 0xf740f745c78992 0x17262648c0487bb 0x7ba2f6c94f03dd)) (q (w 0x132423d45f3995a 0x17e626486de88f7 0x13821f0c4c907c1 0x13241cd44e18992) (w 0x6e00d81ee8737 0x7ba2fdc78d03dd 0x15ac0f74605934e 0x182647981ee8ad7)))) (q (q (q (w 0x7ba307c4c91311 0x1dd40f7462b9512 0x139626484e48c83 0x7ba0b4c16903dd) (w 0x132452342238446 0x72626481c88c8b 0x202215c4c90855 0x132442b40818992)) (q (w 0x195641481ee8c9b 0x1e0a28fc4c90a3d 0x177c0f7465f8992 0x198e47781ee8bbf) (w 0x2b9233fc4c90fb9 0x1fb40f746998992 0x1ac63b781ee8d53 0x7ba362c4c90fc1))) (q (q (w 0x5f40f74145828a 0xbd617a81ee82fb 0xe4a09dc13b03dd 0x95c0f743938992) (w 0x1b6647a81ee84af 0x7fa0b6c16d03dd 0xb0c0f741ff8992 0x5460a881ee8587)) (q (w 0x7be60e82390fb1 0xc0c2ca882d0579 0x1326519873d032e 0x2d122cac4f51689) (w 0x12ec34a46df8102 0xe6c5a246eb8d0e 0x14f425e809c8ddb 0x1c262088a988a7b)))))))) (q (q (q (q (q (q (q (w 0x21da37bcb670ded 0xd6c2c74717807a 0x1c6625086ec8b1f 0x1ed238fc8330ce5) (w 0x28841fc866d069a 0x3f4339867d079a 0x1c8e33485ef0c22 0x4a2394c35b07f1)) (q (w 0x19f433487290ae6 0xf3433586310cea 0x26bc20a84130d02 0x2704391809d0bde) (w 0x104e08986688253 0x4a633985ef0252 0x1b7a159c2b31885 0x288433684e50fae))) (q (q (w 0x12841e686770cfa 0x4a400884f71382 0x17bc20886710816 0x20ca094c5ef0826) (w 0x4a42f783cd0826 0x1c62094c6990ce6 0x87a094c1290e96 0xfe441982d90a86)) (q (w 0x104e533808b011e 0x19a2056c0ad00c5 0x10d400844158ca2 0x4f450286248943) (w 0x223c0a644e58272 0xb9617288548ae7 0x12ba328c4b7150d 0x14940b646df819e)))) (q (q (q (w 0x238c2fd416d8dbe 0x105438f46df833e 0x1c6636f840b079a 0x199c30884470bdd) (w 0x1f420a8af70d52 0x111e0cf87190a72 0x5b422b82cd1001 0x1b7c33b871908fe)) (q (w 0xc643dc416d888e 0x1cec224857f05fe 0xfa420a866b0c62 0x19f41a984b5091a) (w 0x19cc0b680110116 0xeac20a84e885ff 0xbfe17f816d0022 0x2fb2007c371001d))) (q (q (w 0x13a43364319913e 0xa32223c803082a 0x119449b444980fa 0xc3424e447f88d6) (w 0x2a0224ec46908ca 0x18fc22e833f06e6 0x4d40978a7f0d7a 0x119424f809d0266)) (q (w 0x127436889c108d2 0x119424f809d0386 0x4bc53f89c108d2 0x127638a8133026a) (w 0x1b441688acb1669 0x2ccc1b681ed0026 0x135c32a85031016 0xadc232849d0d8a))))) (q (q (q (q (w 0x4d4097846708d6 0x1c72168c52d0266 0x27459a813d0aee 0x127c33b888703ae) (w 0x10ac379847f0caa 0x29fc234846505a2 0x27040998135025e 0x28a459987de85a3)) (q (w 0x4d40998a7f0e3a 0x1c542968b35025e 0x4bc099877b09ae 0x1194235808109ce) (w 0x11fe09a82d10bc2 0x2f4c30081131565 0x145438089c104de 0x29fc38e86770e22))) (q (q (w 0x20409a85e109ce 0x4cc23282d108d6 0x239c48b4113825e 0x11fc089852b07fe) (w 0x2042f0850309ce 0x119409a82d10ef6 0x11a4233846b025e 0x130427a8b450227)) (q (w 0x1952168c9c1013a 0x26e223fc13503da 0x119409a84c9096e 0x119c15d812f056e) (w 0x11f215bc7151382 0x119c23282bb9292 0x4cc09a812f14fe 0x2484557447d8e2a)))) (q (q (q (w 0x266c388817708fa 0x1a44089846908ca 0x22a223ec9c1013a 0x1c54089849d9382) (w 0x119423387e5166a 0x4d4097813308fe 0x4aa23ec47d0e3a 0x2e4a23fc23907a6)) (q (w 0x27040998135025e 0xa2c2c789348993 0x9bc138852b0816 0x11ac09584c907b2) (w 0x1af431f846908ba 0x1c5408987011382 0x29fc514871d09f2 0x4cc107812f026a))) (q (q (w 0x1f942c18b3487b3 0xcfc1ec8677056e 0x4cc0978465026a 0xade23e869108ce) (w 0x119416882bb0e1d 0x4d40978a7f08ce 0x2740bb87150266 0xadc4cd87111382)) (q (w 0x11f4348846908ca 0x139c276871c825f 0x4ce097846b08ca 0x4cc33b84f30e39) (w 0x127c0b887108267 0x44c4e0846908ca 0x2aa4099812f0e2a 0x44c4e081330e2a)))))) (q (q (q (q (q (w 0x46608c89548227 0x184a097c04d14d1 0x31a40b48add0886 0x18542d181c1075e) (w 0x2b7432f83848267 0x8c01e81330a7a 0x4ce4e0809d004e 0x4cc58681170c59)) (q (w 0x168c30a80130eae 0x14419889c1013a 0x5a42708384822f 0x1d5c30f41338662) (w 0x18b440882de826b 0x187c1b6807d0c36 0xade276862c8383 0x18a4316881f0925))) (q (q (w 0x2c3430a80131382 0xadc04985d90c3e 0x312215bc1c106f6 0xb4608982bb8f2a) (w 0x212404e82270c59 0x211416887850eae 0x2704188802d004e 0x176430f86150026)) (q (w 0xf0c15b86290126 0x45c1a542df8382 0x7041e182df0c3e 0x1343ca8344822f) (w 0xadc16f8117067f 0x45e08981c10786 0x14020e0c9c112d5 0xf4049807d0bb2)))) (q (q (q (w 0x45c02889c1013a 0x16540b442b78696 0x16e418784c10a36 0xb7e00983311382) (w 0xb7a1a2c58d02d1 0xb7e4e083b50ed2 0x11b4326891904ad 0x894136851a876b)) (q (w 0xc3c016802b076a 0xadc1a48a6905be 0xb7e03e8117077e 0x1bd45a284ef0df9) (w 0x110e00983d99382 0x247c22ecc3f075d 0x110c581801314d2 0xb4015884913be))) (q (q (w 0x270416f809d061e 0x44c03e8117056e 0x119649487028887 0xb44248a330885) (w 0x270416f809d0622 0xb7e15b8027056e 0xd1437a891f0d25 0xed43a78b4509ea)) (q (w 0x1f419889c10372 0xd161bd83bf0026 0x1c1c38184850391 0x4e451987570e16) (w 0xdec0f4834502c2 0x45c1a487950bb2 0xc3c16f804d0126 0x44c15b802d0622))))) (q (q (q (q (w 0xade2b180f28393 0xb7e187812f0695 0x29a401988fb01c1 0xd160fa80f7025e) (w 0x110e010802b01c1 0x2a441c083990689 0x8942af42df85be 0xe1442481b908ae)) (q (w 0x9c01683110392 0x110c08d851a868b 0x27041a2809d0e1a 0x45c04b82df00fa) (w 0x4cc1c083991522 0x289428d43458392 0x119e4e08a4d013a 0x119a234c96b0695))) (q (q (w 0xb7c03e8133068a 0xcfa099c1170392 0x2704234433f8226 0x72408b82df00fa) (w 0xff2099c133061e 0x44c1ff830f0382 0xba443d8a688383 0x3dc0fa87ad05c6)) (q (w 0x10ca0e0c1130382 0x101c05d80cb03ea 0x70618789c10382 0x7020e4c4f70775) (w 0xd16099811700fa 0x1c321ffc11b1289 0x10cc05d83ff02d2 0x5a2233c3311382)))) (q (q (q (w 0x7c23344698662 0xe04008839909e2 0xafc1dd8a91070a 0x26fa233c01106da) (w 0xad443889c11096 0xe14233846914d2 0x45c03e83450702 0x45e09983c3012e)) (q (w 0x1bd2099c13f0d49 0x1aca09fc6f90966 0x45c04c43458eba 0xdec1e182ba8703) (w 0x16e215dc1130702 0x3cc20a81090ea2 0x18a2084c03d1382 0x4243088625169a))) (q (q (w 0x2745a4803d1382 0x532084c9c100a2 0x20120a6c0d903ca 0x4243838a5b0e6a) (w 0x1f44e08051013a 0xe041e1814d0576 0xf0c524803d022e 0x21c410441098702)) (q (w 0xefc1e18109085e 0xe041e18c4b0702 0x3ec49a89f68213 0x246420581390842) (w 0x8141f9809d080e 0x27043fe80a10046 0xd3444a803d061a 0x24143ca8113120a))))))) (q (q (q (q (q (q (w 0xf0c084819f06f2 0x2d12084c1130702 0x2704526886d0632 0x7a404083c3022e) (w 0xc3c0848381033e 0x18443d88624829b 0x5040a6820b022e 0xb1a0a0c9c10212)) (q (w 0x1c410f81f304a6 0xfec191821b043a 0x287c2258813092e 0x4e417b82d705da) (w 0x27041da88d1032a 0x187c30b862106da 0x1c61bd846d0c3a 0x14404e88130721))) (q (q (w 0x2704422862900e2 0x18440a6820b00fa 0x1e3c0848627022e 0xe040a083c3077e) (w 0x1c40f4816080e3 0x1c608483810282 0x54a0a0c9f51461 0xffc0d684d1113e)) (q (w 0x21c4026834b0056 0x1f44e080950412 0x4240f48071022e 0xf0c21783950732) (w 0x6b60a68381077e 0x81607b844303e9 0x26f402889f50371 0x5341e1820b1382)))) (q (q (q (w 0xe040d6885b17da 0x6b608b810903d2 0x1142d6810d09b5 0x2d404e8909007e) (w 0x1132086c24b1382 0x43407942bb9266 0x2d404e82bb0866 0xac4136410d9382)) (q (w 0xb41768a1f0577 0x1e3c236834b04ae 0x9415d889e84af 0x23ea12bc25700a2) (w 0xb4408682570046 0xdec03883bf00fa 0x45c1c083c3035a 0x45c0a68bf6821b))) (q (q (w 0xaee48f8c0a84af 0x45c038810d04ae 0x270415b425780fa 0x50404e42b780fa) (w 0x2704079803d0a36 0x220c12984968283 0x94e10e821b0a3a 0x94c37b80c71101)) (q (w 0xec450f844b0866 0xed417b82ed0272 0x27040288a4d032a 0xdec3ca814108da) (w 0x1e544df81130416 0x27040868257056e 0x4240a683bf00fa 0xf0c0d6837b00e2))))) (q (q (q (q (w 0x1c608981170702 0xc1401081d30579 0x44c3ca804d067e 0x1c407b8a690213) (w 0xdec1e18117012a 0x1852038c381035a 0xf8c3c9410d941a 0xf120a0c1130782)) (q (w 0x30e4072414d80e2 0x1a645a24037806e 0x6b608982bc832b 0x1dca0e9c1130f21) (w 0x44c46b42538226 0xade089880084af 0x4da15ec1130f15 0x44c3a241378226))) (q (q (w 0xb46089841a858f 0x279216bc1130901 0x44c23942ed8226 0xc6608983fc860b) (w 0x22e2191c113115d 0x44c52943818226 0xec608984d8870b 0x2c0a1dac1130a75)) (q (w 0x44c1b143bf8226 0xf0608987e886c7 0x20fa1e1c1130ad5 0x44c5f543fd8226) (w 0x10be08987948837 0x572221c1130ff9 0x44c3d6415d8226 0xc060898300889b)))) (q (q (q (w 0x4ea233c1130ee1 0x44c3eb413b8226 0x11ae08985ec88d3 0x15ca239c113128d) (w 0x1d406f41138226 0x28c03580a488fb 0x13045cf406b8636 0x28e152809d0a7a)) (q (w 0x15407880d50061 0x1b41db80048063 0x3c402b8121001a 0x111408081ab01e6) (w 0x1414018400d838a 0x111449a809f000a 0x80c0b9805701e6 0xa6c00682af0356))) (q (q (w 0xf40e281a10a7a 0xc610a8b44800b 0x26a402ac4ed0d8d 0x1f4018866b0446) (w 0xa6c34e841f0d3a 0x1b614d83bc80af 0x44446f82530785 0x1adc35f85d110fa)) (q (w 0x19ac21a813d0742 0x144c2e181eb0d72 0x15c34e80ef0102 0x1a140d5848d00da) (w 0x68429e829b163a 0x1d9c0388c5480af 0xa9c16e861680db 0x1444455409f8552)))))) (q (q (q (q (q (w 0xb8206ac2ab055a 0xb72080c2ab0552 0x5ce35a82a9054e 0x71615582a70881) (w 0x95a080c5170201 0x40430b4203942a 0x35606a86848203 0x1aea10ac4831191)) (q (w 0x13cc36342578216 0xa5c12b82a28537 0x8e430b86c30386 0x95e327869d0d8e) (w 0xa5e15482a70e75 0x1aea152c73b0d75 0xaac15383b307a6 0x227a157c6b709fe))) (q (q (w 0x26ac11d42dd83ca 0x8ee0cf830d0646 0xab4153862f0d8d 0x1afa170c6c30d7e) (w 0xa9c152431b8e8e 0x1ad41d0c6c30552 0xc3406c83e08767 0x10ac34283a10d6a)) (q (w 0xb8412b85110102 0x20bc1a0813681b3 0xede0f281890a8e 0x1b1c35c84af055d) (w 0x7941db86850a2e 0xc62157c257041e 0x8e41f343bd861e 0x2b640c3869d03ea)))) (q (q (q (w 0xabc3aa86c704ae 0x366170853301b2 0x2ec1fd80cf0d71 0xabe15582a91302) (w 0xabc0b8c1710d81 0x95c06c8abf0d86 0x36415582ad1482 0xaac15684cc855f)) (q (w 0x35615780d487c3 0x3540f28ab704ad 0xa9435a40d585c2 0x1b0c15482a701aa) (w 0x2afc36180d902e2 0x7941db84ae81ab 0x35614d80d481b3 0x7d434289010be9))) (q (q (w 0x5c634e80cf0196 0x354335829702d1 0xdd433542578d76 0x121c360429b81aa) (w 0xa6c25b84b10c9e 0x4c18d80d50cd6 0x1a1414482970d6a 0x1aec06a866b04ae)) (q (w 0x95c27886c684af 0x5c212bc6b70d86 0x80c429864f0386 0x74065861703ea) (w 0xc3c47283d70176 0x67c1d089c10d6a 0x1aec34e86c304ae 0x19ac1d08168803b))))) (q (q (q (q (w 0x404342417181aa 0x7600e86b902e2 0xe44361417187c2 0x7160e286c684af) (w 0x2d1a144c5350d6e 0x270412b429784ea 0x13dc0d486b684af 0xc34170801d04ae)) (q (w 0x5cc34281010d72 0xb1c3f741018c2e 0x101c27081a980da 0x1ad4067830d003a) (w 0x95e08082e1013e 0xa6e0368645125d 0x17d2152c2e1003a 0x42c363870913ba))) (q (q (w 0x1ae435d869d0c2e 0x27c35a82a50d6e 0xdaa04fc10104ae 0xd2c1048257809a) (w 0x1b416783110952 0x2ae2152c18d05c2 0x1aec34e86170216 0xa940e486b6855f)) (q (w 0x40400e82ab054e 0x27c03e82af0d6a 0xaac15381c8813f 0x26341044101803a) (w 0x1adc03682cf079a 0x185c085807d0202 0x72617086bb0d3a 0x185c08581c300ad)))) (q (q (q (w 0xf436186bb0d3a 0x15e17086c1060a 0x15c35b84f70389 0x27c35d801d0392) (w 0x7202bc61702e6 0x1f44b5405580aa 0x75c0b787ff1092 0xaa402a8171092e)) (q (w 0x185c08589c1055a 0x1aec06a866b0d3a 0x15602b864f05c2 0x12ec35a885b0511) (w 0x7424681e900aa 0x15c327814b0d76 0x15606a866b05c2 0x1f3411889c9099d))) (q (q (w 0x185c08589c1003a 0x193c0a586bb0d3a 0x35433582e100ae 0x193202ac0550d82) (w 0x40407986b7007a 0xe8435a805500fa 0x7402b864f0296 0x1a7430b810b1382)) (q (w 0xb8435d80d50cd6 0x7400983b2803b 0x6b200ec0d50cd6 0xb422d40558606) (w 0x27e116869680af 0x20206ac14b13e1 0x171a080c42b0a0e 0xfcc08041718eae))))))))) (q (q (q (q (q (q (q (q (w 0x5ce04984ce8203 0x171c51085f9184a 0x52c06a84c7013e 0x4c28880810202) (w 0x14445fe80f081ab 0x35606a809d0026 0xfca080c6391441 0x2ff4186844311a2)) (q (w 0x2042158533013a 0xa620e2c03d0a22 0x15242be8543017a 0xa8c0c882770396) (w 0x131c07e80471566 0x32345f4851d0cfe 0x141c1f9884911a2 0x14cc30981c50316))) (q (q (w 0x2042158313007a 0x17c434786331922 0x64600e85110d32 0x12420e2c9d71345) (w 0x6440c680cf13c2 0x646040842b0626 0x2bec54b8a1b026d 0x11540d641898312)) (q (w 0xf5a0e4c4ab0936 0x21643164289861a 0xa96024897e8533 0xafc167859b0021) (w 0x18ac10a81be854f 0x75c09c80ef03ca 0x6fe27982190436 0xed446c802b0645)))) (q (q (q (w 0x27ca10ac20b033e 0x2982154c1ad0276 0x115415484ab00ae 0x85610a805783ca) (w 0x20cc1fc841112c1 0xaae00e857c8553 0x44156c07d0609 0x6960d282a2855f)) (q (w 0x94c162898d0e0d 0x4462a82cf079a 0x1f404180910bc6 0x21b40d280f30cfa) (w 0x117c2a781a112ea 0x31400589ce834b 0x3cc21983bb07a2 0x741b884f714ce))) (q (q (w 0xb8644583ae858b 0xd44181c57d043d 0xc6e00e83f91066 0x15ec01e80bb0311) (w 0x270410c4351886a 0xdd64b1840e8433 0x34c3548a6b0865 0x270435786290206)) (q (w 0x18a4081807d06ea 0x270404985e30d5e 0x10ac2ab8c8c86eb 0x30d21bac3750743) (w 0xece04080ef03d6 0x15c0f5822d11d5 0x14aa1ddc3b306ea 0xe742f1849914ca))))) (q (q (q (q (w 0xc1c0d682530912 0x236415b83230e0e 0x34c485872f0a72 0xecc1ba86af0776) (w 0xdd61d983a11382 0x10ac2b080ed02a5 0x9b401180cf0056 0x128a0a9c375031a)) (q (w 0x1244189826b0a52 0x9ae215818d019e 0x293a1cec42f1479 0xe7423143a19382) (w 0x1e7404e83a10eb6 0x324011860703ea 0x1be40c6862904da 0xeee4e0837b033e))) (q (q (w 0xe842de839d0eb5 0x7d43ce809d0a1a 0x1abc06480230c0e 0x1be41ee826d0a9e) (w 0xdd40c68af70c52 0x54c13589c10776 0xd0c12b83c482a7 0x115408942578696)) (q (w 0xedc0b581e50956 0x1abc2a0872e8227 0x54c0eb83750226 0x9c0328afc82a7) (w 0x634089815301da 0x1961ba8bcd0856 0x44e4e08c191689 0x1d6c085831b01e5)))) (q (q (q (w 0xf3438986430c52 0x1abc4e083310cfa 0x270404e87070df2 0x9ae167843c82a7) (w 0x1c1a18dc9c11221 0x3fe303862901fe 0xdd6314875b1709 0x181a1d0c9c10cb9)) (q (w 0x2da423343bb864a 0xf9e51983ae87c3 0x2aca1fdc9c11139 0x1d3c21b440f9382) (w 0x110600e89c1013a 0x13e434b81df0431 0x19f45d286ae888b 0x10ce4e0843288c7))) (q (q (w 0x34a181c01d0605 0x27040d5406580ca 0x69e4e081a68357 0xa82151c9c10545) (w 0x270414e42a19382 0x3ce4e080f2853b 0x86a078c9c101e1 0x270414f421b9382)) (q (w 0x85e4e08216853f 0x166210ec9c10439 0x27044c144819382 0x10b64e0842c8907) (w 0x2244c9c11331 0x742a54001803a 0x125e00e854c8927 0x10e64e0801d0871)))))) (q (q (q (q (q (w 0x15d220bc01d082d 0x742a14499803a 0x127e4e089268937 0x272263c9c112b9) (w 0x27044e6409d9382 0x13364e086e48993 0x5e226cc9c10a89 0x27045a841799382)) (q (w 0x78e00e81e289b7 0xf52273c9c10ed5 0x270456343d59382 0x14064e0877889d3) (w 0x154a095c9c10255 0x740ab45039382 0x8864e0822082af 0x5d2282c9c112d1))) (q (q (w 0x27044dd4175803a 0x96e00e825a8a1b 0xc521b9c01d06e5 0x270419e43159382) (w 0x10de00e8436867b 0x188a1c8c9c10721 0x27040aa451b9382 0x100e4e0840282ab)) (q (w 0x175a294c9c11285 0x7410f45339382 0x14ee4e086ec843f 0x165223fc9c108fd) (w 0x27040ca45419382 0x104e00e8412832b 0x1aa2a1c9c111d1 0x2704006406b803a)))) (q (q (q (w 0x2704018400d803a 0xc64e08202803b 0x3520d7c9c1035d 0x270414c40d59382) (w 0x6fe4e081be8407 0x69214cc9c108bd 0x270416241a59382 0x117e05a851a858b)) (q (w 0x109410d451b9256 0x1516495867d013a 0xeba2a3c0cf0769 0x1f4219454b80ca) (w 0x154e0eb82188a9b 0x27450d84730be5 0x1b8412c85bd1572 0xc3c33086d70c52))) (q (q (w 0x1f42928af705ee 0x1c1c06785470812 0x146a12cc19f0d5e 0x15bc1d742f782d2) (w 0xcc403682f68a37 0x151e65a86ae85ef 0x19417b45578e0e 0x1f141f542f784b2)) (q (w 0x13cc0f5822f0c0a 0x1224397846d1832 0x1be416980570e4e 0xf2417b86d704b2) (w 0xb3439e851a87d7 0xf2417b806507d6 0x88c0a942f784b2 0xaa430380c915b2))))) (q (q (q (q (w 0xf342ab870704b2 0x2720a9c6d705ee 0xc140288629034a 0x2d404e42a99832) (w 0x1abc154845e85ef 0xcc40b48c1900ca 0x54e2ab825902a6 0x2d619881690169)) (q (w 0x1f405a854f0a89 0x2d6198816902a6 0x19444f85710225 0x2d4198816904b2) (w 0x254028814087d7 0x5a405a806d07d6 0x198205ac1530662 0x44a1f5c73d076e))) (q (q (w 0x2d41f5825900ca 0x130c12c854a80cb 0x27460c80b50dae 0x40c079406580ca) (w 0x2742f186290eb6 0x2d4032822d0126 0x196357815300fa 0x40c11688190139)) (q (w 0x1f42f186af0c52 0xc443a182568207 0x8240b081e9031a 0x1940818071059e) (w 0x44e0c6817c8207 0xfea0a9c4f9155d 0x2dbc0ac417d89de 0x95e25a833a82b3)))) (q (q (q (w 0xeba12cc4f108fd 0xe6c00443fb89da 0x117e25d88ec8013 0xe2223fc8151475) (w 0x314c1d74389896a 0x24c08184898e9e 0x40e05a822d0026 0x8b4009829b0911)) (q (w 0xeba05ac103016a 0x40e00986e909ee 0x8b63a78a571465 0x197c23c80231129) (w 0xc3c0a5886d0886 0x10bc469422d845a 0x2ec314850d0b7a 0x16e214dc5b3013a))) (q (q (w 0x180c0ad8c7f1046 0x32c19886930d56 0x2720adc5b3013a 0x9d434d448981f2) (w 0x44278848900fe 0x1a9401f800c80ff 0xd3403f85ab0c2a 0x13ec0ad83470602)) (q (w 0x12dc0118011061e 0xdf406581f50536 0x16cc04e833102d2 0xa6c25b83af033e) (w 0x2741be80cb03ea 0x36009819f0b66 0xfe30a891d0d05 0x180c03fc4c1086d))))))) (q (q (q (q (q (q (w 0x56e2d085ff0bd6 0x1a3c349863300fd 0x1fe0ad83250b52 0x1fc05181dd075d) (w 0xfe04e81f5007e 0x704003808b092d 0x96c2d58439067e 0x24d4419835906ba)) (q (w 0x101c205840906fa 0x18d418783d70022 0x1a9435786150d4e 0xcc174806280ff) (w 0xb7c097842f089a 0x1fc07b8a6903ea 0xc3c204837d07ae 0x4bc2178bdc80ff))) (q (q (w 0x7d422687d30bb2 0xc3c4c340a381ee 0x268c120860a82b7 0x29745ea87a904ea) (w 0xbbc48c807b0272 0x15841a1886d058e 0x27401f88c50596 0x4c01e802500a2)) (q (w 0x13408f833102d2 0x45c1eb815b077a 0x10241be807f0146 0xfe1d8830f080e) (w 0xc8c01f80230b25 0x36187803f001a 0x75201fc0f30c3d 0x1c4262407f8c1e)))) (q (q (q (w 0x45e3ed83428147 0x187c31e86ff0881 0xcfc3ab86a50b6a 0x11c41e081a910c6) (w 0x444203807103ea 0x33c4ad8ad7077e 0x56e006830f09c2 0x1c415b83c1022d)) (q (w 0x44620484070222 0x45e006830f0cbe 0xb241a482eb0789 0x10020d4c4d5056e) (w 0xc3c46881a90146 0x45c011815b001a 0x8b41c881028147 0x13dc04e8013099e))) (q (q (w 0x28c20080710022 0x1c6187800d02b6 0x8c0388749056d 0xeba038c30f022e) (w 0xfcc0a180a38b1a 0x14418c80291092 0xc3c009800d00e2 0xc3c468846e801b)) (q (w 0xc3c18c800d00a2 0x1754219407180a2 0x91c092847f0dce 0x3ec00c81d903da) (w 0x441a38749085e 0x26406780cb0176 0x110c56988bd001a 0x293401481b908f2))))) (q (q (q (q (w 0xc3c02880710f32 0x21c14885368033 0x44191837d0162 0x64438805f00ba) (w 0x2641a382bf0e92 0x1c45268ad3001a 0x14418c830f00a2 0x25542d34019861e)) (q (w 0xeba02ec67d0ce6 0xe5c30f405f8102 0x4bc1de4071813a 0x3ee58c805e8163) (w 0x12081c30f0221 0x169c33e867b06ba 0xa44029803e800b 0x297c174807b010e))) (q (q (w 0x44058803d070a 0x40c1de800d0132 0x108415b8409072a 0x168a01fc30f080e) (w 0x12029c62912aa 0x1904038805316d2 0x274210811f007e 0x2c41de804d0032)) (q (w 0x40c32f800d0022 0x1618784070816 0x17201fc0530c3d 0x1401f801107c2) (w 0x2c408184070816 0xc3c00683bd009a 0x57420c85fa800b 0x110c2518a8307e6)))) (q (q (q (w 0x140118029061e 0x2fb4257866e807f 0x19f40f8866680a7 0x4421980910cf6) (w 0x115c02980bb095e 0x3400280cf007e 0x2c5c13a866880bb 0x2ec59385ef0cce)) (q (w 0x140678b250196 0x6404e803f001a 0x54c1d0869280e3 0x2a1c34a407b964a) (w 0x174592807100f6 0xfc00c809d1632 0x245202ec005019e 0x2c64038c61317f6))) (q (q (w 0x8aa029c45700a6 0x33c01f8457095e 0x1a52058c00d000a 0x2c4592865100f6) (w 0x14c02e841501fe 0x6404e800d007e 0xfe00280cf0196 0x14e00280cb03e9)) (q (w 0x110c22588bf0645 0x17240a981df0c4e 0x18443a48019013a 0xfc468800d0ff2) (w 0x33c3098023061e 0x2fec557405d800a 0x184c02e856115ba 0x6404e800d0ff2)))))) (q (q (q (q (q (w 0xfc46880cf0052 0x6618780050046 0x4400c805313a9 0x14011830f11a2) (w 0x200c1fc4019807e 0x14c00c867300bb 0xfc4688347069a 0xc3c00680050046)) (q (w 0x3cc19a83b8800b 0x6603e80f2801b 0xeba01fc19f0809 0x10ac2a040538986) (w 0x2c605d80f080f7 0xeba07fc03d01e1 0x205c1d741038f6e 0x45e25f83ae8223))) (q (q (w 0xeba0a1c42b075d 0x11120a9c4f910ce 0x420adc2370106 0x15ec15741a9860a) (w 0x1c820e0ca59088a 0x19841d7415382a6 0x13e40a9816103ab 0x15ec0088c8d03d2)) (q (w 0xc035415394b2 0x10cc3f1883307f2 0xf7c0418105014a 0x2d406d86e88007) (w 0xf7c0828ab90dae 0x27c04e83e914b2 0xf52035c629018e 0x1ac03286e91866)))) (q (q (q (w 0x120c1f4862914b2 0x792035c629020a 0x1054252844b08ee 0xb3c42487870022) (w 0x2840c580050622 0x12dc04e856d0c26 0x158204fca690a8e 0xc440488787136a)) (q (w 0xb3c008818b000a 0x10540508535057e 0x27404f810b0326 0x29a40268547096e) (w 0x29625a8546813f 0x105204fc09f0b62 0x2ba40cb40b5950e 0x1241a9840281b7))) (q (q (w 0x65e00983ae820b 0x21420eec099016d 0xacc23441f1897e 0x12d437c422b80da) (w 0x7f43e6422d8d96 0x15dc451825c83fb 0x97624f85bc8483 0x87a148c1df1165)) (q (w 0x11c079429b86b6 0xabe0e18156808f 0xace35180c70d05 0x2c16d849b043d) (w 0x3141f783370672 0x316299809c8017 0xeba165c0770359 0x13e41c842db84aa))))) (q (q (q (q (w 0xba61c8809c85bf 0xeba177c20b075d 0x12dc4e24301971e 0xc140a0806c861f) (w 0xc6616681ac8283 0x1c0a192cbed00bd 0x58c20d43358bba 0x24c219bc1b70372)) (q (w 0x16240fa42f385e6 0x271425a8706867f 0x27121a1c5b105e2 0x16c41788343014a) (w 0x32c19f80050cc6 0x13b400f40a583ea 0x140658663014a 0x872052c33f03ea))) (q (q (w 0x12427c81df09ca 0x1f404984db082a 0x58c04e80b702ee 0x5c03081bb08e6) (w 0x7a412981ad026e 0x1dc2d880390f9e 0x9c184803f00ea 0x81400280cb0626)) (q (w 0x176407b84210066 0x2941788a6903ea 0x32e1e6806c814b 0x184a0bbc8d90359) (w 0xd5a07ec5f101fa 0xae41b242058572 0xc2602b83570573 0xa161438285026d)))) (q (q (q (w 0xc24143c9c70f9d 0x16c405288b1069a 0x24c17182d3057e 0x11d445843098bb2) (w 0xcfe15f85b1014a 0x15c4cd8479099d 0x94c194833f0f9e 0x17640498309078e)) (q (w 0x7a184c2e305a6 0x12d42ab433f89e6 0x266c0f281950687 0x105419f89c70f9e) (w 0x22c42d8834d057e 0x2940fa82e305a6 0x6541948364832b 0x14aa0cac2e30612))) (q (q (w 0xac417e87cb050a 0x127450042fd887a 0x105417e801f066a 0x7d41e58205062a) (w 0x94c19482c7003e 0x6ec41042058bb2 0x8e41378023053a 0x2a420a80d101c2)) (q (w 0x3dc10280ab0126 0x7c0ca81f5014a 0x1764129832b058e 0x16c2054c5b10686) (w 0x105419f83af0686 0x65405485d91386 0x2ae1c3842c8153 0xb5c37141958d4a)))))))) (q (q (q (q (q (q (q (w 0x7c24e8334840b 0x25ec41c842c853b 0x65414e820506da 0x185405282b30d4a) (w 0xf942d880a90d5e 0x116c14341958bb2 0x2ac2d888b1040b 0xca40ca82bf05a6)) (q (w 0xd341f281d304a6 0x1a942d880a50bb2 0x2d2055c0a90d5e 0x2941ab83c70126) (w 0xca410286af096a 0xb8c16981ad0642 0xbc42ec834d057e 0x2a405285b11162))) (q (q (w 0xcfc20a40b58156 0x2d405585d91386 0x2a435784b5075e 0xad415c40a98b62) (w 0xb6c20a40a98152 0x1f2421786d90126 0x17641b0825300da 0x1f2403d80a914d2)) (q (w 0x94c0368335014a 0x2a42ec8a6906c2 0x42c5eb83ae80f7 0x2ae19a85470966) (w 0x13d420a80930db1 0x1b405540b589fa 0x65625983ae8157 0x1ec05a80ab0e0e)))) (q (q (q (w 0x10bc129806d066a 0x2a42ec8a6906c2 0x2a6027809c80f7 0x2ae19a8501003d) (w 0x2ac25c8a3d0f9d 0x2d619a807b14d2 0xcd400f84ef022d 0xbb205ac0b50b62)) (q (w 0x294036801b05f2 0xeba08bc1f5016a 0xa1406841d3870e 0x284c1e3835700ee) (w 0x7d405280f70126 0x1fea102c11714d2 0xa1e07080d10176 0x8c197852301c9))) (q (q (w 0xf1c0538063004e 0x3dc03b8357035a 0x29a40fa803300f6 0x2d405282f9022e) (w 0x3dc1028415050e 0x7d401982f1014a 0xa12102c11714d2 0x8c143c063002a)) (q (w 0x1ec07b80e101a2 0x29a40fa8033014a 0x14c43e740e1822e 0x9c012809d0ac2) (w 0x18c0dd8473007a 0x1ec07b80a700d2 0x2d403685b105e2 0x1d41028a690066))))) (q (q (q (q (w 0x2da053c1f501c2 0xa1400a806902c6 0xcc03d80f7014e 0x2eca034c1f514d2) (w 0x5c09b81ad033a 0x8c0318067002a 0x1d403b806909be 0x29a4019811701c2)) (q (w 0x19e03d80f703ea 0x137c07480230159 0x1a653481f501ee 0x1a40fa83e505d9) (w 0x29a40fa803300f6 0xbb40fa406980ce 0x12ac24a87ce814f 0xbc4053832f094e))) (q (q (w 0x27453481f50066 0x4bc013804b0b62 0x6b405288b100f6 0x19c53483e307ca) (w 0x29a40198069050e 0x176403d80f703ea 0x144407e8be880cf 0x1aa43e740698d32)) (q (w 0x7d417882f30a2a 0x2f0a033c06700d2 0xb4400b838d004e 0x3dc066803f07ae) (w 0x19c53481f50bb2 0xcc00d80e4802f 0x19c07b80c9073a 0x7d453480170506)))) (q (q (q (w 0x7d42ec845900ce 0x1ee14184de80d3 0xbc09780a58036 0x29a401980c9002e) (w 0x37a017c1f500ce 0x292053c07504f6 0x58c1fe8077085e 0x4dc00a887500c6)) (q (w 0x29c00b8181004a 0x7d40648a690066 0x29607b80670bb2 0x58c217807707f9) (w 0x54031806103f6 0x42416481ac80c3 0x37c01b801b00ee 0x18409b827f01ca))) (q (q (w 0x29c052802f004e 0x5c064803300d2 0x7d42ec806701ee 0x3245d6401794d2) (w 0xbe0fa806704fe 0x19a01bc26900cd 0x284a030c1f50506 0x18401b40698126)) (q (w 0xde03381f50192 0x4f419a8ad705f1 0xbac0348415034e 0x7d42ec806701ee) (w 0x5e25e801714d2 0x5c0d6832700f5 0x6ec0b183fd00ee 0x21d404e87cf00c6)))))) (q (q (q (q (q (w 0x61c0c6802d004a 0x4dc00a803702de 0x19c07b80c9014e 0xbc53481f50bb2) (w 0x560fa8a690066 0x27ea00bc2370435 0x12dc157402d879a 0xf241c083ca805f)) (q (w 0x1865aa8140806f 0x6ba031c0bb0e81 0x12c41d740678102 0x1de4d1809c80d3) (w 0x27203dca970139 0x15e41d740a595f6 0x2b61a8809c814f 0x185205ac4f1075d))) (q (q (w 0x131a004c6a50012 0xda412440b784de 0x38640483ae81bf 0xfe2072c4630085) (w 0x62404e400d801a 0x4260df83ae81fb 0x27208bc73f075d 0x104c218412f876e)) (q (w 0x3c2ad821e82c7 0x20cc1fc843105b2 0x6063b686ee801f 0x18a20c4c47b18ed) (w 0x69e30a85090256 0x125a0fdcc87075d 0xc5c12d808b011e 0x42102c00f058a)))) (q (q (q (w 0x139c2e042378442 0x19cc46e82048493 0x10ac27b837100b2 0x15ec162818084b7) (w 0xe4c02c825b0122 0x441b8842b09ee 0x182c20885ba80b3 0x13c4404869b0dfa)) (q (w 0x9d4282425b8022 0xa1619b87cc84f7 0x1b6a143c7c9075d 0x9264d0862d0492) (w 0x18b436d82630675 0x9241fc89a10756 0x24417f866c8493 0xa761d683f884c7))) (q (q (w 0xad622984970b21 0xa160a581fd0509 0x3c403e82b9807a 0x2d400842c58866) (w 0x1a6a169c015016b 0x15c00842d787f6 0x10cc16cc07d0122 0xab2171c0c705b7)) (q (w 0xc1411b42ad807a 0x247c14a807d007a 0x32e065801085d7 0xab648f82ad0529) (w 0x179a0b9c1731841 0x1c2c24182530106 0xbfe03e848285fb 0x36a184c4f1155d))))) (q (q (q (q (w 0x79418882f50b0e 0x1444fa884885eb 0x71e16781c68643 0xb12190c2cf0641) (w 0x89c49a809d0016 0x1a5c25a83531442 0x18cc343869b0d1a 0xc9e215868b0d1e)) (q (w 0x314194c0c70589 0x2e3c11340c5818e 0xcde03e87fe8657 0x269219dc2c50139) (w 0xca4174433f8096 0x31436b85a50653 0xd462d283908687 0x133a19dc5330675))) (q (q (w 0x27400880930296 0x288419589a1153a 0x1bf437c86ef06a6 0xc9c1a1842b0d96) (w 0x14a434b43278856 0xd761cd83438d0e 0x3421b2c2ab0a91 0x46c1e383570732)) (q (w 0x3a410681e681a3 0xf8c255803b0a56 0x16f408d80d104a6 0xebc199840b0902) (w 0x9bc3d4807d0022 0x54c222857b0bc6 0x19f42a7815b0ca6 0x14a421580c70736)))) (q (q (q (w 0x46201dc42b0736 0xbb406885af0606 0xf341ed807d05f2 0x174c137889b0022) (w 0x194c12c812b0432 0x19b44eb81df0522 0x1b5c36786370db6 0xd74063839b0076)) (q (w 0x1c1a01dc42b064e 0xec36680d18a52 0xee193839b0856 0xec074c22d075d) (w 0xee21583270736 0xf418282050021 0x1b4344415380fa 0x121c04e415b879a))) (q (q (w 0xb5c25b888103cf 0x7645ba42058d2e 0x10ac102420d96e6 0x3fc43542058076) (w 0xb5e02789a48523 0x5840f48b551445 0xec27685790dfa 0x54c48f42f9840a)) (q (w 0x31c198846d052a 0x1c6c323870b02a7 0x190c38981528607 0x42193c42b0e0e) (w 0x4ac1e683d300da 0xa8c0e685b50667 0xd5c118820c86af 0x6240f482d70296))))))) (w 0xc9c17584b7013a 0x81401d842b0606 0x20585f2 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,218255339962374),(1,299611716231472974372593197081),(2,1794255),(4,100065759617088),(5,149740858762784251280161513721583334842395),(6,292183168969494213206999293974),(7,19608445667501923806216076131916431392),(8,1753174),(9,13893034107),(10,1761313),(11,4353724365610353369110),(12,83015275634702),(13,995415378846400626),(14,549499631370035223),(15,983073),(22,118207567044679),(23,279804674422274725315143262222),(24,547234484875516184432147161114),(26,114363102503057),(27,968387732626915470),(28,8117346603139205382289),(29,571994192207910975418723991583),(31,990912328974418034),(33,7651319838),(35,355801964828868615),(41,67078128787503),(42,1058462474557808840),(43,1058472920454709362),(44,36225803781362843976263949142540419103),(45,128658296397888),(46,7896026172011552620576),(47,128650780237934),(48,571993285550291120612016652319),(49,542253404097739906864235372566),(50,118210050277488),(51,128650578870327),(52,67078129066091),(53,55312820863891613140852758),(54,127008090284239),(56,1053944575305826334),(57,932347938948333688),(59,783688461931970592),(60,102816082419832),(61,842268248410013742),(63,56221802917644587175641203),(64,15704481907),(66,684612570140893207),(67,117659959230487),(77,842273197286178931),(78,1425454),(79,1058472913474953249),(80,129206509420719),(81,126452025417838),(82,1058448728111824942),(83,117655932395630),(84,113809185431598),(85,126452025376801),(86,71031291376486438624559135),(87,55616786528941771532173456),(88,85214298890254),(89,128657491681403),(90,117655932444782),(91,851246856536596505),(92,8597155625830064529556),(97,56220658931238753836417056),(98,69822218000946813294870559),(101,127007485272150),(104,67078128926799),(105,119859250684016),(106,56221802674417212552634394),(108,71032915284528045936205938),(109,1058456975187476648),(110,1035945575864393792),(111,101716906598552),(112,117655932354656),(114,55010331154578620898009114),(116,981897976652677210),(117,127005874454574),(118,8671005645374336917646),(119,15704932475),(120,17594266632206),(121,17594266599438),(122,247715023680618510),(124,508942496047685664),(125,1053968764561678383),(126,1058448727105191982),(127,78617229123610),(128,63474140097987828366565408),(129,126458199490670),(130,4442367672172428807261993669230623),(131,8486344543255389225080),(132,571964872509834101765802745878),(134,100059584921630),(135,127008761127078),(136,113257885909022),(137,129208119943282),(138,10201727009),(139,1053962167491870784),(140,508960090381361169),(142,128655343706176),(146,128654806835287),(148,119309226369078),(149,302093037066712476841127903264),(150,1908873),(151,1058472918575366190),(152,1058445429979807910),(153,47834125041696),(154,15436537886),(155,12081004712),(157,1058472920589369458),(159,126458467835994),(160,1040449725315358862),(161,119854687215726),(162,8670811988390866919538),(166,972895730905170071),(167,1012665177679282912195445588002),(168,69822255308818908762226718),(169,2576017844503218054704756853764961962731765791),(170,3210026233591257890847),(171,2231312664056356490545854004060174),(172,8486430115491096485970),(173,1040445325859037242),(174,1067469673812541582),(176,1040455773166624883),(177,2332724721747608004249684594130975),(180,102816619053134),(181,1062978720179241074),(182,986406528108871734),(184,1035930181158527091),(185,4361228152303097585893918357790798),(186,145657469609199642671983077534381105168402),(187,968390482211733654),(188,737845512785097024938428432422),(189,124807254859944),(190,4464575984431777832985),(192,981886979790856219),(194,1040455772025569327),(196,8523413677836462317683),(200,118205755318287),(201,100612898152512),(202,67078129066087),(203,113811735363694),(204,83569393999902),(207,120410953375858),(210,4198909435006787090463625127919647),(211,55010626329497700829233182),(212,1040445323443552342),(213,495422350444249102),(214,14228750536),(215,67077927714871),(216,15436537920),(218,102816485367922),(222,117269494144196338226946082),(223,69820004526785198222139414),(224,314457132696751623769314557118927138455583),(226,62266394833945875982966816),(227,571993285587427803139313762335),(228,8744815155061682692210),(233,67077927714880),(234,128656685875318),(236,12148154512),(238,65289890294415920855195784),(240,11289920813158069854226),(241,4206118886174890352646),(242,129208120270962),(243,1058472919918108718),(244,15705333875),(245,102816619585650),(247,8043618185731868467257),(248,463918595677175822),(250,1277985),(251,127006882013353),(252,69823841746828046554751146),(253,1035930177064845370),(254,1040432131384664214),(255,1040432126954569774),(257,67077927714846),(258,4685776416522466932106894673969183),(259,12215058489),(260,13960339654),(261,15705260155),(264,294663884419202946561789394975),(265,4390617853758443618327),(266,1040449721489907826),(267,531455546046693414),(268,531455546046693398),(269,531455546046595094),(270,531454995955236886),(271,14315123814493904920648),(272,63229301317719),(273,842273745968218226),(275,2474753587291223978450729214271520),(277,8671010166568365187224),(278,119860592762970),(283,117655462592603),(285,1058466323385409650),(288,3549773292486901275267282929860634),(289,134705409581170),(290,70730203781850436070662176),(292,62264992867895922012061728),(295,304567404733485990960005644319),(297,119311441690777),(298,15436013623),(299,508950743660150798),(300,302093943761077187263253110816),(301,65894353213216138293674015),(302,5313166739819473395738),(303,1017933926738837618),(304,360331405596942367),(305,581898014753630906328421752855),(307,8043483012865754128398),(309,1040455773300908239),(317,69822218100018308515627037),(322,1040432130981806222),(323,126452025442368),(324,8670956121173276180594),(325,544971292731113504),(326,453131393155261185790444830734),(327,508942495175229478),(328,65591863557932041686474778),(329,14362542169),(330,409860003831472142),(331,4501298320399858393117),(332,126452025442351),(333,117269973917192983598030929),(334,4390761986540853002263),(335,35738154893344),(336,35738154827808),(337,35737886392352),(338,5571272530368129138719),(339,8523328116583991533599),(340,4685768995229055036956933569912864),(341,1751930493898842135),(342,69823399114991684550918175),(343,2292184662246825320349705143836686),(344,124808731189362),(345,981886977643372571),(346,4206335084794386464774),(347,14832853192),(348,1040432130981806095),(349,56221765762901472484515862),(350,127008761249990),(353,8671010163818981802098),(354,8523220016995036815386),(355,14832836817),(357,918844285683703957),(360,121510733349021),(361,67078330368033),(362,463901001410535466),(363,8671010159969147674769),(364,8671010108833265868823),(365,71032914811562114064572442),(366,71032915266509249380204658),(367,549502384041549871),(368,1053955570690605120),(369,581901638136478982848580419615),(370,127008157278374),(371,1049459124130234482),(372,95665699864689),(374,14832697501),(375,128657491148910),(376,12482723873),(377,119859250683937),(378,581901641973955774306785230962),(379,1035941726299537454),(380,4685776416522466950134487322984479),(382,537330964339471369891859390490),(383,680096872194629658),(384,113257885909039),(386,1040449725315334286),(388,4501550548369753464879),(389,532374064255357168497080418354),(391,531487985532100655),(394,67078330368055),(395,4501442453181932240922),(396,1040449725651321031),(397,436896994691334169),(398,4501501008774590865485),(399,15436537976),(400,1040449725315604655),(401,120410617757896),(402,1053968768856645742),(404,4685689741374505755916803040870431),(405,4178478472296005184516548727267360),(406,1053962171786944566),(409,38385657139171345671491877038555856928),(410,15435874337),(411,1040432131183337495),(412,495439944778072078),(413,8523219964218478682138),(414,272373105841875619952715841550),(415,1058472918307430545),(416,1040455770481967273),(417,927843786007953466),(418,981886981402009622),(423,531487985532264507),(424,7600608060752377004079),(426,13825605713),(431,16443416690),(433,8670956116774760267930),(434,247604632505755320172889235479),(435,14027440272),(436,12416573609),(437,119311039037584),(439,19608141404119561020420062722006466566),(441,2494983993135695768517623094181919),(442,7600878275079006707744),(443,12470512451469814947858),(445,118211795902578),(447,134704066871402),(449,117661972979827),(451,7986896960),(452,34155733464320174276665358),(453,4464621008333423632416),(455,119859250683968),(456,67078129066031),(457,981902374430728293),(461,12214788211),(462,129206845038737),(465,128657491705979),(467,981897980947316763),(468,120409074057391),(471,8188248174),(473,128655142379632),(474,986406526230118514),(476,531473140380385302),(477,5755888586593386356750),(481,69823546729544850863652978),(492,1035947769250824282),(494,118211795632242),(499,128658296488054),(501,927844339320504431),(502,37178527655730861717446670),(505,15436898419),(506,128656685858927),(507,7600409874877156548640),(508,53332220182560),(511,8117274542246364086417),(513,542281209871170356056636514318),(519,544971293066715168),(522,12214255649),(523,30226576990133590396829724),(527,292751570045681678),(529,571983612963129057768741756960),(530,1035927977369919527),(532,1099007517198532722),(533,14630740083),(535,116562259992721),(537,17594266632214),(538,391843406298734606),(541,36876185511350615042121759),(543,113256140496911),(545,129207784661199),(547,117661570089014),(548,453119302236781511120410304526),(551,129208053096635),(552,102816284008621),(554,124259244089458),(555,15705358563),(556,968391028410359922),(557,1062978720179503218),(558,1035930177064779834),(559,32342123373969347006685210),(560,391843957598109727),(561,6715119299320694956058),(562,128658296397920),(563,1058466322848104590),(565,102816619552882),(569,98967926202513),(574,56826191963904516446953612),(575,128655075262494),(577,436866758121570326),(579,1058472919918108847),(581,1058472920589443186),(583,436899746691670033),(584,129207382007995),(585,222653386473478),(587,224852409729030),(588,1837523629186318408),(589,213857293451270),(592,963800558974787598),(596,129206509478058),(599,8338914727845095194738),(612,391830761847857166),(613,1035946125889749142),(614,63229301448791),(615,837770147146154099),(616,842273197621723251),(617,16443400371),(619,1099002568590942322),(620,544983387358937113),(622,2914833287466285522969),(623,990895282450432033),(625,977343248056573984),(628,436899193714614286),(629,846779546565165170),(640,67078330368103),(641,819738699427610656),(642,8523219982912391184416),(643,129207784661167),(644,12214280222),(645,4464580493531110973495),(647,120402764980251),(652,14610375311811408511034),(654,102266795671609),(655,842273197487636595),(658,120410953048178),(660,67078129066063),(665,355810211233259546),(668,986407080079573106),(669,100063746351214),(670,11677851755),(671,1058470169864003759),(672,67077927714919),(673,3357663241522982936605),(675,7516987425),(676,14315123789751604543522),(678,83015275634714),(679,12214730809),(680,1058472918307479666),(681,806209208243904534),(682,35666890756857258307739673),(683,917537),(684,126454038265912),(686,113811198918822),(690,11031603344631304355874),(691,8375353294700285845542),(694,842269347316768798),(700,14362271859),(701,391843406298734618),(704,432381302113951776),(705,63229301415995),(707,1058472919582482546),(709,3579078213603831308302),(710,15436013683),(715,414381198463688735),(717,396364600662482975),(718,8634058124474199162976),(719,100058779615262),(722,113257684557902),(728,13825064993),(731,61577013501983),(733,29319845736439718850330655),(735,6863017558368448749683),(740,102262836715550),(748,1245217),(749,120410617389210),(751,1058466873409724530),(754,4538444013425616412704),(770,103366643867762),(772,842273747041992818),(789,1058473471284396146),(804,63173938059685388611739663),(805,100063746310208),(809,517946946456313882),(811,15436046432),(812,927841585306673206),(813,1035947773546389627),(816,15705161839),(818,927837185045168150),(823,126458199982199),(836,117660227149882),(844,10537099379),(856,8486344547653704138866),(868,6715123785325451935774),(876,968391028141899890),(878,963800558974787610),(879,120960977657970),(885,1053955574985515066),(891,128657491091546),(893,510086307918688286936800813088),(907,113812741693455),(916,508960090112991264),(923,299617459219596615550576746528),(926,15436726383),(927,128657491189824),(928,542264285204920222572702072854),(934,1040428282691272873),(935,15436464239),(937,680086977596620831),(939,15436537953),(941,113257214238735),(944,1058459725644046478),(946,1058459725644292241),(955,67078129041455),(959,11812593830),(960,4058720588815631785998),(962,79171347423262),(971,3948013091778883608607),(973,981870488190722141),(974,1058448728514674830),(976,8633724797622929457199),(977,124807925784691),(979,126458199482487),(980,85769423659067),(981,114363101986887),(983,932355637073027214),(985,15435948139),(988,508960090381475872),(989,963872580207853600),(990,126456051916854),(991,12214788183),(992,14362787959),(993,15436529783),(996,15435948096),(998,1040432681274695830),(999,15704342561),(1000,129208119345182),(1002,896278454763905098),(1004,119859250684024),(1007,4464643552723061112888),(1011,113256207884352),(1013,292766965087731744),(1016,129206978830455),(1017,129200737411102),(1018,113261912449102),(1019,117659958960192),(1023,1040432131183337622),(1025,117659958714422),(1027,12214599737),(1028,14362271840),(1031,117660227395642),(1032,14362271774),(1033,7986405406),(1035,13825335326),(1038,4243142982560129671199),(1039,83567246254110),(1049,53332488683552),(1050,1062978718233223343),(1052,12214788160),(1053,12214788192),(1056,968388282987126926),(1057,70728875710867016419557407),(1060,1040432130981970062),(1062,8486340029205837258813),(1070,116560246309013),(1072,8043262345283260432414),(1074,4058499894839288782862),(1076,1035930179346415643),(1078,15704899695),(1079,113812809629815),(1080,14295900304),(1084,102816753819802),(1087,4169401060405050613791),(1088,128655343607866),(1092,981886983817388059),(1093,128656685785152),(1094,1053944579064004651),(1096,4353895519991332724758),(1097,15772434587),(1099,15772434575),(1100,1053962171786838080),(1101,927827290380279867),(1106,4169256927623446388768),(1107,896260311613825055),(1110,4169256924873861890073),(1112,14630469665),(1115,3357699267022003896351),(1117,103915594293390),(1118,96218677321870),(1120,64878568759355),(1123,8634004020802041372698),(1125,819702965232467994),(1126,972895730905194646),(1128,1040449725315760270),(1129,13960339611),(1130,15436013632),(1132,118211594494102),(1134,8043618185727237677083),(1136,1044962121573064870),(1138,14765744338),(1139,103366643802266),(1144,4169459592354651783182),(1147,119311374598343),(1151,129207314784410),(1153,553978492321464352),(1155,6715263390866586460175),(1158,113256207884318),(1161,819707914578296858),(1166,5755672413811272572942),(1167,409860003831472150),(1170,1040455771153162409),(1175,1040449725517127830),(1178,53332488618016),(1180,129207784661197),(1181,129207784562893),(1182,100065759207481),(1189,26297051454946046162239519),(1196,129205234262173),(1200,981897974974726225),(1206,4353683833214512390166),(1207,644050482989621270),(1208,64987511112390551941013536),(1210,549504033107746863),(1221,995357646566055968),(1232,544988887064903712),(1233,508942495779250208),(1236,549504033309073455),(1249,972895730301067417),(1250,64878904459323),(1258,698105774689484831),(1259,113261912113209),(1263,113811198918825),(1265,103916131229862),(1276,129207382007965),(1278,3357663238224448061471),(1281,129207784521915),(1282,127008761258150),(1289,65288746528717261354746001),(1293,102816485294234),(1296,508960090113040416),(1297,1058472920455176334),(1299,127008023118031),(1303,120409073991837),(1304,1035927981598785678),(1305,15705358447),(1306,355810761995763743),(1307,13893156945),(1310,129206576603281),(1318,113813011087535),(1324,981886980864598043),(1328,129207784546474),(1332,1179681),(1333,102265051283483),(1334,113253993013263),(1337,96768768688283),(1342,127008761110703),(1347,549502383840256055),(1350,101716571013289),(1356,544988887400505376),(1358,981868288160776281),(1367,549504032906371119),(1371,129207784562863),(1372,355810211233259542),(1376,819740898450939932),(1378,927841582420713487),(1382,436899747497443360),(1383,4464621025927757422624),(1384,129204428857489),(1388,12550791325),(1393,8634098664021563957402),(1395,15772377245),(1398,111613048217770),(1399,1058449279075877039),(1406,103366643761295),(1414,968374535332282392),(1418,8486430115490425069607),(1420,128658296397871),(1426,128655343706227),(1436,1035927977906790439),(1445,128656685785135),(1449,4464648029931456340016),(1450,644064778452729887),(1452,963869287847886967),(1466,6863017558368784269427),(1467,842269349196734606),(1469,7600567518458448183328),(1479,13825335343),(1485,837748703783444496),(1488,3357573159633824243729),(1524,102262836715584),(1526,126456051982451),(1530,1053955574985613390),(1531,119858982215770),(1532,128655343706232),(1533,128655343706142),(1534,927843781712404495),(1536,1053944579600900150),(1540,119859250683934),(1541,102266796171322),(1548,12214788208),(1550,981886985562972214),(1559,119861129699418),(1561,14362271856),(1565,1040455773166624918),(1576,7986897008),(1580,981897980947685454),(1581,968390482211307670),(1587,65289853522526062416937096),(1588,117655731068958),(1593,981886983012835344),(1596,4464630033127280664598),(1603,126456320352314),(1604,15435948128),(1607,14362214489),(1608,102262836756595),(1612,128655343706208),(1615,7785332210516859183202),(1617,896282853884354658),(1620,15436021871),(1623,4464621008332886638617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561523 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa0a1c2f90285 0x14442481b702fe 0x1bdc04e82d70296 0x81437c8143096e) (w 0x2d540e0407f8076 0xec33e86970a9e 0x4ac346414380fe 0xf34156817f8a3a)) (q (w 0x10ac236805900da 0x1fc1cd803b0662 0x56c0bf40598286 0x32e065812a8287) (w 0x32a0adc1cd0545 0x1bbc33882590472 0x10ac02c86fd0df2 0xee03f839b0076))) (q (q (w 0x12d411040598b6e 0x5400885b11162 0x8da02cc0590076 0x121c3e7407f802a) (w 0x1fc25b84b1013a 0x207203fc10b0e0e 0x22c403f8415100e 0x54085801105e2)) (q (w 0x1a7a01dc0590076 0x50202cc42b0a52 0x3fc0a0407f807a 0x10ac0a986a48197) (w 0x1a0c35186a70c6a 0x64c110405980b2 0x1a8c02c80150022 0x3fe01d83870d5e)))) (q (q (q (w 0x540088c790d49 0x4407f84150122 0xe1c3578059002a 0xee01d86a30d66) (w 0x37a02cc25d0dad 0x27f404e87cd03fa 0x1a5c2f1806b00fa 0x1cbc60c87070df2)) (q (w 0x274025828480d7 0x1ac049804b93fa 0x1b5c60c8c3300b2 0x16652c86f90d2e) (w 0x19f41d782e30cc1 0x1a5c36b80590676 0xec52c86f901a6 0x43c158810080b3))) (q (q (w 0x52c34d87cd0ffe 0x1ac04980c280d7 0x203c1a9832b013a 0x14b4343869b0d1a) (w 0xce415c809c80d7 0x42061c2fb13fa 0x30c3958057053a 0x1c2c1a9891f00fa)) (q (w 0x1aa061c5350db6 0x6743bf40df923e 0xda412181370a56 0x7f43ff826f021e) (w 0x2740a584230f9a 0x3fe29683530656 0x15c07f804b0b39 0x6c29a80df00fa))))) (q (q (q (q (w 0x1ac06184f10022 0x78424985688097 0x70c3cb8b5300de 0x15c36a8285013a) (w 0x247c01e800700fa 0x440258637052a 0x83c03580c309e2 0x16141bb843a8097)) (q (w 0xbec2cb840d092e 0xb6404680890e56 0x14b432386810576 0x302c3fa883b0f7e) (w 0xf343ea83c880d7 0xbec510891f00fa 0x247c03e80570cf6 0x1f04605806b09e6))) (q (q (w 0x12e025883b0fea 0x2882035c1e514f9 0x25bc142406f953a 0x25c2037c06f0126) (w 0x1f343ff810f0562 0x2740a5806f00fa 0x30bc5fb89610656 0x12c36586fd0dde)) (q (w 0x2c49a404b8a5a 0xd4c25a833b1442 0x2ff41f6887e8017 0x18cc005868c80df) (w 0x272005c0c50d1e 0xb14174408980d6 0x12c00583a718b2 0xe8c12780888017)))) (q (q (q (w 0x2c365868b01d2 0xb640df400b8096 0x14a4046c3a30113 0xec34d86670a3a) (w 0x2c02584b51182 0x1982049c03b00b2 0x316433683af05b6 0x2c0258093074e)) (q (w 0xeba049c03b00b2 0x1bf43388239011a 0x12c0058093045a 0xaba005c0590076) (w 0x1f4142404b97fa 0xf403e803680b3 0x1c1c16782950906 0x23634b8a591866))) (q (q (w 0x274049ca37044d 0x203c16783210187 0x14d4009869b0d1a 0xe45098b58818b) (w 0x214205811b0aa2 0x96c3f8813b0b76 0x170402b87610022 0x162c5d0807d007a)) (q (w 0x1c2c035809d068a 0xec005808d018a 0x216135806c8073 0x79401c84f10022) (w 0x87a01cc00b0076 0x16ec045849b0e52 0x1c1828011075a 0xd142c5807d007a)))))) (q (q (q (q (q (w 0x31438d86470e16 0x17f2003c00b011a 0x9d4015802101ce 0xf43f588d104de) (w 0x1e842178295073e 0xd340e18737058e 0x1b419081c7013a 0xe400384f10022)) (q (w 0x1e005808d018a 0xb3c19080c30ddd 0x1c37e86f9185e 0x1e00580130a6a) (w 0x4b403e8c670bc5 0x18ac241831b0852 0x2494008848b06be 0x36c468815d0292))) (q (q (w 0xc4444b858708b6 0x8638381e50aa2 0x296402880590865 0xe4557809c8073) (w 0x1a5c52c80210e4e 0x1ac17440218026 0x22041d740398026 0xe4194801300a3)) (q (w 0x2c009803b0042 0xe437c4021800e 0x16637b83ae8073 0x2c009803b0072) (w 0x252003c021000e 0x8602783050282 0x1a0201cc86f0521 0xd341b0873705fa)))) (q (q (q (w 0xe4010809d038e 0x1f040368c191076 0x2c6058bf7018e 0x2240a14021800e) (w 0x1a6c333851d0d2e 0xec01080070016 0x1c171867c8073 0x2a044c0390076)) (q (w 0x23601d81e5156e 0x30e33988030255 0x22404689a90139 0xe601080390a2e) (w 0xe41d1802100a1 0x247c03e82a880a3 0x22423180108113 0xe8c003800b0e0e))) (q (q (w 0x22602880c70072 0xf403e80910351 0x1a04046c295123e 0x186030893c818b) (w 0x18409580690e09 0x5d2030c06d079a 0xd6c0458499029e 0x268448f8317081a)) (q (w 0x19d4318867b0b76 0x8e4403823d047e 0x22dc06140db818e 0x314030801101b6) (w 0x84003800b0112 0xe602880390746 0x14600881bf04b1 0x79416c86ef010a))))) (q (q (q (q (w 0x18637e82390df2 0x19c403083a300b1 0x2c00380210072 0xacc19d40078076) (w 0xe3c34f84b50c96 0x1a92005c0070d5e 0xa5401e830505fe 0x4cc14d85ba8043)) (q (w 0x22c24d86a70d4a 0x4414a891f008a 0x1a8c31a80eb0042 0x1c35786830566) (w 0x23433440218016 0x1a8c341800b0042 0x2e1788007800e 0x1240d581390585))) (q (q (w 0x1c1c04e84b50386 0x42c00a806b0b62 0xa403a83fe8043 0xf40db884908e6) (w 0x102c04e833d0296 0x231c17d845f0876 0x16c42ec8a690f9e 0x145c06380150022)) (q (w 0x25c4f1847c8073 0xa1423980290066 0xa60a581b71092 0x2c01086610071) (w 0x1c085803b03ea 0x342005c0071162 0x543e085b105e6 0x1c085800b000e)))) (q (q (q (w 0x281416580b88017 0x8609d81e50c56 0x4dc0b784ad02d5 0x154409c8149051e) (w 0xd61b080348073 0x27401a80390041 0x1ac2ec8a690e0e 0x42c01d81f501ee)) (q (w 0xa201cc00b000e 0x1a43e74029809e 0x54383880900b3 0x2c00980070216) (w 0x4e401040398072 0x3d401e876108c2 0x29a40c088070122 0xec0fa80f70bb2))) (q (q (w 0xe420a800b0216 0x2e00380150022 0x1f0408580590e0d 0xe400583a3002a) (w 0x13c4294400b800e 0xe3c34f80150022 0x1c00586b30d5e 0x840a482f48073)) (q (w 0x7d400a80f7006a 0xaf2010ca690bb2 0x3d4153803d0f5e 0xf4c01084150122) (w 0xec0f28a690d4a 0x4400586b30566 0x8601c8007002a 0x8435684b105a5))))))) (q (q (q (q (q (q (w 0x2c1c786b30d5e 0x143c3c04007800e 0x16a419d8041091e 0x272005c6870d1a) (w 0x12d4005832b067e 0x1a1c34683530d36 0x35c3dc400b8d2e 0x35434c85f10043)) (q (w 0x1a3400585050d2e 0x14a2005c6970d0e 0x120a01ac69b09da 0x72c2a480210556) (w 0x103c151827904ee 0xd434c85f10043 0x1c00586670a3a 0x1a3434d86330d1e))) (q (q (w 0x182a005c6970d0e 0x1cbc282827515ce 0xe65738a6a806b 0x1534267403b800e) (w 0xec299809d0296 0x1c01a84ed0a52 0x1ea201ac00b0a22 0x19f401c865315ce)) (q (w 0xd41cd834f000e 0x5cc00840358016 0x4c201dc6db07a6 0x4ac1188b750b7e) (w 0x169436b814b0076 0xa5c57385f68077 0xec33681df0a22 0x1b5c2d2830f013a)))) (q (q (q (w 0x2c2888007006a 0xee0c4809c806b 0x1b3425a84ed1389 0x2c01a87070e16) (w 0x18cc347804a8017 0x1a241fc4035896a 0xd404e806b01b2 0x1c346869706a6)) (q (w 0x13c402940358016 0x361e9800c8083 0x1c6c32382af0e5d 0x11541e1404b8092) (w 0x93c01c80f080a7 0x4ec02980110082 0x12400381e51272 0x2e3c025806b013a))) (q (q (w 0xd4005806b013a 0x12c283809c806b 0x340f2872f096a 0x12bc00887c104c6) (w 0x2c0f28007006a 0x274024802e801b 0x1c1c37f863d00d6 0xb640df8528806b)) (q (w 0xd441d8673100e 0x2c006870b0e0e 0x18ac44982e6801b 0x79402b825f044a) (w 0x1414573889a806b 0x3400386870dae 0x12bc16c80508073 0x1b5c01c866d13ae))))) (q (q (q (q (w 0x79400686db0d9a 0x42005c0070016 0x14005400d9532 0x229c4e1400b800e) (w 0x2a1c334403983fe 0xf7c00885cf0072 0x2fa45108133079a 0x1a943f386b30d06)) (q (w 0x2c34f86af096a 0x12e09980108073 0x1a943f38007006a 0x12a01ac0390016) (w 0xe40f28035095e 0x2c35280070fce 0xd8c05d80ca8017 0xd603682cf07ca))) (q (q (w 0x2e00380050015 0x42201cc9a90dad 0x10840fa404b8472 0x2c0fa800713f2) (w 0x146276805e8017 0x23c2029c27b0d35 0x1b6c397888d0092 0x10fc0174059813a)) (q (w 0x624028805880c3 0x20429d800b03d2 0x14600586610016 0x204028888b03a5) (w 0x133400840518016 0x1d60b080a680d7 0x21639584b10e5d 0x146003800500a1)))) (q (q (q (w 0xf3c49a831d082d 0x1b7c0088a2107a2 0x182c53e84210896 0x1cbc02c805306a6) (w 0x1c1f486db07ea 0x2fe400f871b00a2 0x14005872b0e16 0x262c36f4053800e)) (q (w 0x14a436d870b0f82 0x14400386db0e5e 0x14c0058bf9003e 0x102c05d803e80a7) (w 0x24bc03e88330866 0x166036819f079a 0x14e003800500a5 0x2ff404e85251091))) (q (q (w 0x1a1c0cf8403007a 0x1a5c1a987bb0dd6 0x14400586870d1a 0x1d4c46c4089800e) (w 0x2360cf88e505a2 0xadc20c82e50785 0x25e0cf88e5083a 0x10143a082b1066d)) (q (w 0x20cc162840b0176 0x25c00884f107a6 0xeea053c14b14fa 0x2e6024840306a6) (w 0x2e444d88a50dad 0x108447240b98cc2 0x2e60cf80b9033e 0xe627880410071)))))) (q (q (q (q (q (w 0xe45fa824f0765 0x29c04e80b90022 0x14c028800b000e 0x25c07040398112) (w 0x18f403040418296 0x10404e40618dfe 0xe464c870700c2 0x14400580070cc2)) (q (w 0x145400a80e08073 0x1f3c2d8810b0976 0xe6005803905e2 0x8540eb807d0431) (w 0x12a020c31501de 0x8e4020404b8122 0x111a020c16d09e6 0x10400887c10096))) (q (q (w 0xe40298051000e 0x10ca01cc00b0cc2 0xa3c321404180c6 0x1401c404b8242) (w 0x8040f64039800e 0xf4c0204053874a 0x2472030c0910083 0x1a0c0038051011a)) (q (w 0xe40758a6d0d3e 0x12f408e86b3016a 0xe4075800b0d5a 0x54184801080c7) (w 0x3ac08e86b300c6 0x2c01c86ad0d06 0xb82031c007000a 0x2c0318839023a)))) (q (q (q (w 0x18400840898072 0x20e4044805900c3 0x1acc35280630cd2 0x1e01c800700a2) (w 0x2c028c11d075d 0x18e01c80631072 0x1c03184b10a8d 0x2c01c86ad0d4a)) (q (w 0xe62bc8196800f 0x7ea031c0070145 0x22621580070b1a 0x902031c42b00c5) (w 0x1ef40ef8295007a 0x31c3a7842b0eae 0x18c6548c89027e 0xeba031c0070112))) (q (q (w 0x82044c58d1922 0x17c40b886670a3a 0x163434383af0d32 0x1a5c319868f0112) (w 0x18c1f98443000e 0x1c2c689c5000e 0x844e2868c8043 0x1cf2010c0070b1a)) (q (w 0x18c0108089800a 0x28cc02f4021800e 0x1c2c6802100bf 0x845f483ae8043) (w 0x1f22031c0070b1a 0x860108063000e 0xf62031c00708b9 0x2360038063018e))))) (q (q (q (q (w 0x182c210803f0205 0x21a204bc0bf0176 0x1e9c277819f0bb6 0x18c04b83af0176) (w 0x2360108007011a 0x25e009887f0d0d 0x11641d1839d0035 0x1ee41ce8686814f)) (q (w 0x4642e68c7308b2 0x25c333851d0006 0x18cc34783a30042 0x222434583f114b2) (w 0x1f64006808d0fb2 0x1a34046868b07e2 0x1c3ab8180801b 0x25c20788dc812f))) (q (q (w 0x23400682510fb2 0x1a1c0238000801b 0x115c24682890a32 0x17c405e8757095e) (w 0xed42ed807d0d1a 0x18cc05d83e9033e 0x1a5c567868c8003 0x400880130d0e)) (q (w 0x84046800d0d36 0x142c3464047800e 0x11c3338697090a 0x1a6c34980010022) (w 0x2340068021000e 0x11e3ab86568003 0x2d60468097800e 0x1b6a05ccac11205)))) (q (q (q (w 0x1a0418680911122 0x2f6296872517f2 0x562061c6591341 0x103c33d40c587a6) (w 0x19ca062c0c5061a 0x4405e80c50bca 0x176c203803f06da 0x94405a80b90842)) (q (w 0x340008515017e 0x8400380bb011a 0x1a1c1a9806e8003 0x7345688c72801b) (w 0x34151809d0376 0x195c34b83a30d16 0x1a3c00185cc801b 0x28f2001c69b0c66))) (q (q (w 0x29c213837b0062 0x21040d640318746 0x14c1ee403f885e 0xc401f837b06be) (w 0xe8c3b2804f04a6 0x1b740ad8c7300ee 0x3434686670006 0x4023851d0d2e)) (q (w 0xe00380630042 0xc7c006c7c3075d 0x1d5c3814031800e 0xc400383af09de) (w 0x862018c007001a 0x9c413981cb06ca 0x14b420782a3049a 0x34c28b86f10c76)))))))) (q (q (q (q (q (q (q (w 0x196c60e81ef0fb2 0xe0018031000e 0xc201fc3070645 0x102c2ef4047812e) (w 0xfc129404f8f72 0x10cc03e84ca807f 0x10ca029c331033e 0x14c008806384c6)) (q (w 0x11c00080070662 0x174a029c0210006 0x20c29c88d9007e 0x5b411d843300fa) (w 0x84031403f833e 0x14c01f8011000a 0x8400180470002 0x300425786dc807f))) (q (q (w 0xc4023803f08ae 0x8400380010006 0x40038c868003 0xfe16480548007) (w 0x2132023c7571911 0x14aa029c7a90966 0x28c416481c905da 0x3c403e803d006e)) (q (w 0x9bc029837f0866 0x1ecc3a7873d053e 0x1ef411c80c71466 0x4412c80e4806f) (w 0x32a42978c89006e 0x400387bd0042 0x11c09f8003018e 0x2001c0070002)))) (q (q (q (w 0x600180070112 0xe12988cd0359 0x10d405d803d08cd 0xe3c14340378af6) (w 0x11e003800111aa 0x1f9c4d0804f0021 0x1acc010869f0d5e 0x1400086a5008e)) (q (w 0x16c0284021808e 0x1c00088d50042 0xbcc00380aa8003 0x195c01840218002) (w 0x322400380010216 0xc600080070216 0xf4c2cd87570829 0x37400886b30d4a))) (q (q (w 0x40188007002a 0xc43e48021000a 0x72c1514001800e 0xe240794007846a) (w 0xf241bc83188043 0x1c5c1fc4031878e 0x13e153804781e6 0x272018c2530061)) (q (w 0x2adc04e40518142 0x15629e87ce80a7 0x16e00880050185 0x78a031c1270569) (w 0x11410e821b03e6 0x138c1e4406f827a 0x94c0a6800280ef 0x1154001c1ad0592))))) (q (q (q (q (w 0x1bc07940899276 0x204c088408d8866 0x2860c5809c812f 0x272053c1b30139) (w 0x61c04e40ab8372 0x2e60a5809c816b 0x27205ec1a10e9d 0x74404e40bf828e)) (q (w 0x3160e7809c8187 0x272063c1a110d9 0x22f404e40cb9176 0x34e41a809c81a3) (w 0x27206ac4d10139 0x29cc04e40d78e9a 0x36e546809c81b3 0x27206ec79d0139))) (q (q (w 0x68432440df91ce 0x396228809c81c3 0x272073ca7d0139 0x68433240e993be) (w 0x3fe5bb809c81eb 0x272080ca4d0139 0x14fc04e410395a2 0x42e577809c8213)) (q (w 0x272087c3a90139 0x157404e41118ada 0x46e0d086b08233 0x27208ec3410139) (w 0x7e404e4121828a 0x41e083809c824f 0x27203cc0790139 0x1cc04e412b88d6)))) (q (q (q (w 0x4b656c809c80e7 0xb72098c1510139 0x3b404e41338342 0x4e61f5809c81db) (w 0x27202ac1a100a9 0xa404e413b8642 0x27600a80108053 0x4fe25985830c25)) (q (w 0x177c13a84210bd1 0xf4c04e861b081e 0x4fc0ca8c090fbe 0x187c30982550c52) (w 0x142430a86250c5a 0xa09fc20f0002 0x275400841438db2 0x51e0058612828b))) (q (q (w 0x18b430f83d3034d 0x14616780508297 0x1a9435183d3001d 0x52c008414d8d66) (w 0x2c40981470a22 0x4fc028820f027e 0x7340818b9a80a3 0x1a5c1a182a30376)) (q (w 0x25a081c6830a3a 0x40c288813f0016 0x4fc005881300a2 0x2b3c34f4051841e) (w 0x25e35986a50d5e 0x204c30f809f075d 0x4fc00585c900a2 0x18a42e4839080a3)))))) (q (q (q (q (q (w 0x140a6409f9026 0xf4c04b8a210207 0x1abc35286b30d4e 0x2c04f8050828f) (w 0x2c3e84051827e 0x612005c051027e 0x1aba028c3b9057e 0x4309409f96f6)) (q (w 0x1abc03486ac827f 0x12c412c8704829b 0x38c1cc8382829f 0xf9a071c4210bb6) (w 0x2fec00088130016 0x5320a8c0010016 0x53600088130016 0x12c411c83330e09))) (q (q (w 0x5341d78661010a 0x54400088130016 0x2140008628810b 0x44098068810b) (w 0x18a400580850f9e 0x2c0008bfb0002 0x14e1f980528017 0x2c94034c58d07cd)) (q (w 0x4c280405380a6 0x184402186250c5a 0x10e02980010016 0x400581e70c21) (w 0x1433840538086 0xe6c0088803001e 0xec0b086750ce6 0xcc4005805303d2)))) (q (q (q (w 0x4c2029c04308da 0x268419987850462 0x187c09d80111022 0x18a45fd862d0c2a) (w 0x10c02987d10c22 0x7d2029c00b0002 0x5407b8a690052 0x14c021800b082a)) (q (w 0x400586108053 0x1c0c27782988087 0xa400987570e16 0x26a431440538086) (w 0xa430880130fe6 0x431686150016 0xb3c0498628810b 0x26a440880938c3e))) (q (q (w 0x1844009862d0c52 0xa40428627097a 0x430a800b00a6 0x4c1c8802880a7) (w 0x54408800b0c22 0x4314800100a6 0x9601284a88053 0x26a2029c5830d55)) (q (w 0x1fcc1d7408598d2 0x431688170b92 0x1f443ab41318052 0x2c00086110c3e) (w 0xf2400841318262 0x8403e83cd057e 0x185407a8a2104c2 0x1f9c0148a6d0d3e))))) (q (q (q (q (w 0x536195862c8277 0xa433080eb00a5 0x14c09d86ae80a7 0x10c014813f0d4a) (w 0xec3ab40538262 0x7a402180010c3e 0x187c1a9814d0262 0x14c00086190c52)) (q (w 0xee0148131164a 0x270c29c82bf10c1 0xf341ef8199161a 0x4431683531442) (w 0x189c1a9862d1342 0x10c30c86290c3e 0x401481310076 0x10e32c805c8077))) (q (q (w 0x14e33688031441 0xec00581350829 0x27143e8400b8002 0x1c40148613102e) (w 0x205c01d80151022 0x600580290002 0x644078400b8496 0xee17b80008053)) (q (w 0xc9202ec44f0001 0x35400040719466 0x3ae0da800081ab 0x2098c27d0001) (w 0x634000413b8306 0x33e0678000827f 0x2066c0cd0001 0x99400040c98192)))) (q (q (q (w 0x5461348000829b 0x20a9c2830001 0x7ac000415984da 0x2d605a800082b7) (w 0x20aec2810001 0x1244000416b84fe 0x5ce4ac800082e3 0x2069c0d30001)) (q (w 0x1ec00040dd81ba 0x5d6517800080f7 0x20bfc8790001 0x2bb400040df81be) (w 0x60e27580008303 0x20bcc00b02f1 0x3fc00040e581ca 0x61e302800081ff))) (q (q (w 0x20c4ca030001 0x424000418b8c12 0x42e08580008213 0x2052c0a50001) (w 0x43c000416982d2 0x5ee0bd8000821f 0x20c6c2230001 0x147c000409b8136)) (q (w 0x44608880008327 0x20cacafd0001 0x484000411b8236 0x44e08980008243) (w 0x2093c1270001 0x286c0004107820e 0x1e603c8000832f 0x2095c12b0001))))))) (q (q (q (q (q (q (w 0x4b4000407380e6 0x4be0978000825b 0x2076c0ed0001 0x2b400040fd81fa) (w 0x1960328000815b 0x1ba000c1390001 0x2c046406f8016 0x23606881368017)) (q (w 0x1c203dc19700f6 0x1f0c1f3407180ba 0x37a09cc05d01a3 0x135c06788e50a4e) (w 0x1740388457033e 0x14241e987de80e3 0x37e31486250c5a 0xf4c13785e5013d))) (q (q (w 0x15ec05d810702a2 0x44296804301be 0x9bc05d81508087 0x1c2c35285e51226) (w 0x1c400880430ce6 0x10e00280b50272 0x10c05a817503e9 0x2040ad80ee8087)) (q (w 0x43a034c06900e3 0x174021806902b6 0x4415088ca8087 0x1a63ab846480bb) (w 0x10c050820b01a1 0x148c01380d2813f 0x1cfa069c0fd01a3 0x34069832d081e)))) (q (q (q (w 0x9bc083803b0e7a 0x544021815303ea 0xf4076409f813e 0x37e05d80d381e2) (w 0xa8c13781bb0215 0x18442848615081e 0x34c31640df81be 0xbbc04f80bb01be)) (q (w 0xec39e87c30086 0xb042cd8110813f 0xcd42d88a6907a6 0x27c20a809d003e) (w 0x195c006401f8076 0x3f2006c01f1912 0x7e1f98893112e 0x4840c1817b1125))) (q (q (w 0x34050801f0316 0x1a405983ae803f 0x16340068043003e 0xee1e98162803f) (w 0x36006801f0255 0x29a00fc0a901fd 0x562021c16502be 0xe6c0ea4069816a)) (q (w 0x201c0aa409f8102 0x11fc04b84470492 0x25e1aa80110cc2 0x1c1c339814f075d) (w 0x5740a840a78d4a 0x210c5fb40b3816a 0x99c1d7828b0fea 0x9bc096820b021a))))) (q (q (q (q (w 0x6ec03c803d02a2 0x2fc08c80010186 0x1ec06b802715c6 0x2cc09b811d025e) (w 0x3406a806901d6 0x23dc0ee4001816a 0x46406181f7022a 0x2fc06b80db0086)) (q (w 0x540fa816b026e 0x3ac0a8800101ee 0x3403480b501aa 0x9e03e896c8003) (w 0x19c43398803001d 0x441cd857b0cea 0xe6c008846d0296 0x4643d1834a801f))) (q (q (w 0x10e08481950302 0x59c0dd88e100b9 0x4c409b80bf01ae 0x10c13780bb0326) (w 0x10e05a8001001a 0x29202ec0cf0001 0x1f418540698046 0x2b422340798866)) (q (w 0x1e8c2cf80790022 0x6540dd81d701ba 0x2ec0bd810b029a 0x224c225842b0736) (w 0x2d4021806900ba 0x20400740438002 0x1740f481610662 0x3400080bb0086)))) (q (q (q (w 0x2007c043013e 0x7d2021c0b501b2 0x3c000805d8192 0x3ac098814c801f) (w 0x7c054808d00d3 0x2bc0438482803f 0x264072885d014e 0x91c438886f0022)) (q (w 0x234c08088d1011a 0x2ec015802301d2 0x76408f847f00e6 0x82c00f80c901b2) (w 0x3c09780b5019e 0x4da00fc001001a 0x10c06180c500d2 0xf12015c00f016a))) (q (q (w 0x6b404a82cd07ca 0x14ac269835f02ee 0x25c1b3801b065e 0x6740cd812f0416) (w 0x4dc0658181029a 0x10c0ec80ab017e 0x33c00f802b0046 0x2d40078001001a)) (q (w 0x542000c00100ba 0x7a406e80a101a2 0x3400080b901ce 0x2e40f480dd0046) (w 0x3e006800101ce 0x3c0ad80b5024d 0x6006800101ce 0x17a006cbed0532)))))) (q (q (q (q (q (w 0x19b2007cbed027e 0xe2c000401b86e6 0x2ce451a86da803f 0x3c04d401f803e) (w 0x63c2b28178801f 0x76c11982168047 0x10e0a980e28057 0xa2c0de82ab0435)) (q (w 0x275c36786370056 0x1852015c04914da 0x17e314805d8d92 0x2ec0148145001d) (w 0x3e2014c00f001a 0x70c003828f0046 0x185431489a30466 0x188431284c1027a))) (q (q (w 0x123400080290c1a 0x3c40028ac4800f 0x1c308800d0856 0x3ec00780bb0002) (w 0x18d2003cbed0002 0xa2a006c1230096 0x1a7c36d802b0346 0x19a007c04909f2)) (q (w 0x6aa011c001018e 0xbc334401d803a 0x19f400086750c62 0xae01186110053) (w 0x12e27b83910001 0xac562806d00d5 0x8c094867b097a 0x2011c0070002)))) (q (q (q (w 0x4fc251402b80be 0xc04000405f8626 0xc405888fe80cf 0x268c21585e30063) (w 0x3cc000807d0106 0x191c38d815680d3 0x1a42a782390386 0x13e40338001171e)) (q (w 0x128400380230056 0xc42e740678056 0x10ac079807d0106 0x45c7802b035e) (w 0x1284003802300ce 0x4015800f0056 0x5040128252801f 0x1c03680230012))) (q (q (w 0xd41154009801e 0x70c00e80f2804b 0x9421581a5096e 0xe440d2401d89f2) (w 0x4004801d0322 0xac27c80070046 0x11b40814009801e 0x1c353833109f2)) (q (w 0x260048011001e 0x1421582df0349 0x3c01584f90002 0x2ae400040098012) (w 0x45628028801f 0x19f200ec0090c22 0x44002842b0096 0x24094801d00da))))) (q (q (q (q (w 0x148402f4007800e 0x54c0b9400982e2 0x1bf4274860b003b 0x10ac024830109da) (w 0x8e215800106a2 0x10fc37f802f0d49 0x2400080230c7a 0x150c00e86068047)) (q (w 0x8c36b86af0df2 0x1be2011c0090002 0x96383872f0076 0x2884130807d0059) (w 0x2ae2014c3531572 0x4da016c0490892 0x5640bf81490276 0xb2018c229045e))) (q (q (w 0x24215402d8386 0x187c486862d0656 0x8c31486150002 0x1a9401086a08047) (w 0xa4357869f14da 0xd42010c69f0d4a 0x840408b8f005a 0x860118001000e)) (q (w 0x2e3c0108c51075d 0x8601180810002 0x80a00cc0190519 0x840118081171e) (w 0x70c00c40218002 0x24bc2258c9e8033 0x8e0098c3b0062 0x340a3802f0049)))) (q (q (q (w 0x8c00880050726 0x3cc03e80f10176 0x84003846d0002 0x314400c8386801b) (w 0x360038001001a 0x3401e8a230071 0x1d2006c021000e 0x84006801303d2)) (q (w 0xc440c4400d800e 0x4c00680a28033 0xdaa006c0070042 0x4fc02682090952) (w 0x8451182cf00da 0x3400080bd018e 0x2b3400e879a8047 0x1437c8707191e))) (q (q (w 0x12dc01080c70046 0x18b2006c001001a 0x185401080130126 0x3431484b7000e) (w 0x431480850002 0x8400686150026 0x13042a04023800e 0x4c00080230c4a)) (q (w 0x1e003800d0042 0x3dc0fa80cd0085 0x155a006c007002a 0x27427b80010722) (w 0x1e006842b000e 0x268a006c1c30a05 0x5c2e94013900e 0xb340c24015962a))))))))) (q (q (q (q (q (q (w 0x5e003800103ca 0x1562010c09500ad 0x19401080239346 0x42ec8207000e) (w 0x40f280508043 0x963e08011000e 0x81c2ac89a306e9 0x21c14980250bb2)) (q (w 0x8600080210022 0x185433484dd0d3d 0x1c08940258b9e 0xb64d180008053) (w 0xb440f82a50235 0xb600381690002 0x1d6c2f184c90dd1 0x6c401680650c52))) (q (q (w 0xb600380010bb2 0x3c403e80bb0319 0x1c0b480011572 0x84014802c8063) (w 0x402480308043 0x2016c00702d2 0x3c1fb403181ea 0x1c3e880010062)) (q (w 0x176401280008063 0x75c013816c804b 0xebc077820b042a 0x1c0008b4b040e) (w 0x19b445686d6804f 0x9c043800f0ba6 0x942ec80010042 0x1a0432c8736804f)))) (q (q (q (w 0x19400082111076 0x403286fb000e 0x2b140794035800e 0xd4008808709fe) (w 0x942ec8001004e 0x316c0cf82ee804f 0x11545a5800f00fa 0x1c010802708ae)) (q (w 0x2a010c5d90002 0x174c33686d30106 0x176400080070042 0x8601387c3004e) (w 0x19b201ac087001d 0x21c3378035002a 0x176400080270042 0x22b43144015804a))) (q (q (w 0x9400a85c50c22 0xb400ac0010bb2 0x2dc0c340218bb2 0x187c2e280070c5a) (w 0x5600a80210c2a 0x1aac04184fd0015 0x4cc30a85cf0cd2 0x4003833102d2)) (q (w 0x4032800d002a 0x1c00a833102d2 0xd1c01f8348801b 0x155401b86a28043) (w 0x173c33486a50fee 0x5a400880010c2a 0x9600380150662 0x178c397842509b1))))) (q (q (q (q (w 0x444d180278cfa 0x1c0f28018806b 0x9410380348033 0x1c19881690002) (w 0x3600680150032 0x19a4355817d0d65 0x4410389a30b9e 0x1a940418046804b)) (q (w 0x5a430a85cf0cd2 0x1b41e682cf0662 0x81c00080651346 0x1c00a833102d2) (w 0x81c0118000806b 0x1c00a833102d2 0x8e0038065006a 0x1854334804f0d49))) (q (q (w 0x49201ac33102d2 0x406389750aa6 0x19f46578680806f 0xd401b80010b96) (w 0x3404380110526 0x5a401187c1040e 0x3600380150662 0x40068025004d)) (q (w 0xcc40b480230022 0x362ec8007002a 0x56003800b0001 0x40188ab913ad) (w 0x9640385808047 0x1c000806f0af5 0x5438140278122 0xde0488014806b)))) (q (q (q (w 0x5c0d6813f14c1 0x5e00381e508aa 0x1c3e880910045 0x8e00b80110032) (w 0x6401180530ce5 0x2440184023802e 0x44011867d0a9e 0x1c3e88019002e)) (q (w 0x3cc03e8076802f 0x1a7c3f38257057e 0x159c044401994da 0x4f4242800d0032) (w 0x405e80070d56 0x44048800a8047 0x1a9435986ab0046 0x1f0c00080070cd2))) (q (q (w 0x70c00f4023802e 0x40058724803f 0x41c580070f86 0x7e00f80008017) (w 0x5bc1c582d50e49 0x1f400f81430952 0x5c00680070016 0x2e00080230386)) (q (w 0x1c9459c802710c9 0xe2c00081c30f86 0x5c05e800b0022 0x6a005c0010046) (w 0x6e33a86310386 0x11642f780c10905 0xe00680070006 0x200c21983f11065)))))) (q (q (q (q (q (w 0xf448387610006 0x19d43188001055e 0x55c00040038ce6 0xf40708020803f) (w 0x436c8143003e 0x19d4318800d000e 0x18c651401f80fa 0xd340ab803d0692)) (q (w 0x200c045808f07f2 0x6c001801f0022 0x19c433c86810eee 0x2c31886750ce6) (w 0x123400380230386 0x1f0c00080bd0012 0xe000805d002e 0x19f439080370021))) (q (q (w 0x1f0c003862900ca 0x4d2001c0170006 0xe0018029005a 0xe001801d03e9) (w 0x2004c1050001 0x84c20f400b92ea 0x402c8018802f 0x1acc3578061000e)) (q (w 0x275a00cc6a51072 0x70c00482a3000a 0x1c0008065033e 0xa8c4a589d68037) (w 0x3c36b401d8386 0x140488001003a 0x4063801b0022 0x3e00c8001004a)))) (q (q (q (w 0xc00080c71131 0x1fd403f80168033 0x1f0460c82110386 0x3c00c82450016) (w 0xc00080c7001a 0x1c0b6805a8017 0x3600586810ce6 0xf402287ab06dd)) (q (w 0x443e08803005e 0x19641ad8359144e 0xcb43388227069a 0x19cc340867d001a) (w 0x2c31886750cd2 0x2e0018001018e 0x1c0cf80090d5d 0x34002869e801b))) (q (q (w 0x240e2400d8d4a 0x67c03280130002 0x458c8007001a 0x26002800b0006) (w 0x1f0c02080150e49 0x4404880350122 0x2600587c30012 0x20cc0f8850f0a65)) (q (w 0x19cc0008ac50cda 0x200c008800b0cf2 0x14004800702da 0x458c8116800b) (w 0x1400587c30006 0x2410589748013 0x1f0c00180011632 0x1601580050016))))) (q (q (w 0x24341134009805a 0xcc4261862d0c52 0x187c000800702d2 0x1403880090c2a) (w 0xcc26f40058006 0x54c45880cd0842 0xc3e781f50a26 0x1541d7800514d2)) (q (w 0x105427f80030002 0x61a000c005013a 0x140fa800102a6 0xe) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h69 h79 h95 h126 h128 h184
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2561523 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3954⟩,⟨Z517,(R u126 Z1535 126),(R (R Z2646 u119 119) u123 123),(R Z4048 u124 124)⟩,⟨Z782,Z1880,Z3081,(R Z4134 u112 112)⟩,⟨(R u69 Z1057 69),(R (R Z2112 u73 73) u97 97),Z3690,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1370,(R u126 Z2365 126),(R Z3973 u79 79)⟩,⟨Z585,(R (R Z1630 u64 64) u160 160),(R Z2749 u119 119),(R Z4068 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R u128 (R u126 Z3217 126) 128),(R Z4154 u120 120)⟩,⟨Z1129,(R u98 Z2160 98),Z3896,Z1129⟩⟩,⟨⟨Z309,Z1413,Z2453,Z4005⟩,⟨Z622,Z1763,(R u63 Z2824 63),Z4093⟩,⟨Z938,Z1997,(R (R (R u63 Z3247 63) u64 64) u191 191),Z938⟩,⟨Z1190,Z2205,(R Z3916 u124 124),Z1190⟩⟩,⟨⟨Z400,Z1481,(R u34 (R u18 Z2557 18) 34),(R Z4030 u120 120)⟩,⟨Z719,(R u34 Z1814 34),Z2968,Z4116⟩,⟨(R u82 Z1000 82),Z2041,Z3500,(R u82 Z1000 82)⟩,⟨Z1259,Z2247,Z3935,Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3958⟩,⟨Z524,(R u63 Z1557 63),Z2683,Z4054⟩,⟨Z786,(R u69 Z1887 69),(R (R Z3094 u64 64) u188 188),(R Z4138 u112 112)⟩,⟨Z1064,Z2117,Z3745,Z1064⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1390 u95 95) u123 123),(R u63 Z2385 63),(R (R Z3977 u79 79) u120 120)⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),Z2757,(R Z4072 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R u126 Z3223 126),Z4159⟩,⟨(R Z1153 u151 151),Z2174,Z3902,(R Z1153 u151 151)⟩⟩,⟨⟨Z320,(R (R Z1446 u96 96) u124 124),(R (R Z2460 u64 64) u176 176),Z4017⟩,⟨(R u69 Z652 69),Z1777,Z2912,Z4103⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),Z3321,Z952⟩,⟨Z1199,(R (R Z2221 u111 111) u123 123),Z3922,Z1199⟩⟩,⟨⟨Z405,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z4035 u96 96)⟩,⟨Z723,(R u98 Z1829 98),(R u126 Z2998 126),(R Z4120 u120 120)⟩,⟨(R u82 Z1010 82),(R (R Z2062 u112 112) u120 120),Z3560,(R u82 Z1010 82)⟩,⟨Z1268,Z2276,(R Z3940 u79 79),Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1350,Z2333,(R Z3964 u79 79)⟩,⟨Z531,(R u63 Z1566 63),(R Z2721 u181 181),Z4058⟩,⟨Z792,(R u69 Z1894 69),(R u63 Z3137 63),Z4144⟩,⟨(R u18 Z1087 18),(R u34 Z2135 34),Z3774,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1394,(R u63 Z2394 63),Z3983⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),(R u63 Z2808 63),(R Z4076 u96 96)⟩,⟨(R u82 Z910 82),Z1958,(R u63 Z3239 63),(R Z4165 u124 124)⟩,⟨(R Z1176 u95 95),Z2190,Z3907,(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z342 69),Z1457,Z2512,Z4022⟩,⟨(R (R Z667 u73 73) u79 79),(R (R Z1794 u67 67) u97 97),Z2947,Z4107⟩,⟨(R (R Z967 u67 67) u81 81),Z2016,Z3352,(R (R Z967 u67 67) u81 81)⟩,⟨Z1214,Z2228,Z3926,Z1214⟩⟩,⟨⟨(R u1 Z423 1),Z1501,(R Z2616 u179 179),Z4040⟩,⟨(R Z748 u143 143),(R u98 Z1839 98),(R u63 Z3024 63),Z4125⟩,⟨Z1025,Z2076,Z3635,Z1025⟩,⟨(R (R Z1286 u73 73) u81 81),Z2286,Z3945,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1364 u155 155),(R u126 Z2361 126),(R Z3969 u79 79)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u63 Z1572 63),Z2732,Z4062⟩,⟨Z797,(R u34 Z1910 34),(R Z3149 u62 62),Z4148⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3866,(R u82 Z1113 82)⟩⟩,⟨⟨Z287,Z1401,(R u63 Z2401 63),Z3995⟩,⟨Z617,(R u98 Z1739 98),(R u63 Z2817 63),Z4083⟩,⟨Z917,(R Z1982 u167 167),(R u63 Z3243 63),Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2195 u171 171),Z3912,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z391,(R Z1470 u157 157),(R (R Z2538 u81 81) u97 97),Z4026⟩,⟨Z691,(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),Z4111⟩,⟨(R u18 Z973 18),Z2025,Z3489,(R u18 Z973 18)⟩,⟨Z1236,Z2235,(R Z3931 u112 112),Z1236⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1514,Z2636,Z4044⟩,⟨Z778,Z1854,(R u63 Z3031 63),(R Z4129 u120 120)⟩,⟨(R Z1048 u5 5),Z2091,Z3644,(R Z1048 u5 5)⟩,⟨(R u18 Z1303 18),(R Z2300 u173 173),Z3950,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1323 82),(R Z2324 u111 111),Z3955⟩,⟨Z518,(R u126 Z1536 126),Z2647,(R Z4050 u96 96)⟩,⟨Z783,Z1881,Z3091,(R Z4135 u112 112)⟩,⟨Z1058,(R (R Z2114 u73 73) u97 97),Z3697,Z1058⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1375,(R u126 Z2374 126),(R Z3974 u79 79)⟩,⟨(R Z588 u140 140),(R (R Z1631 u64 64) u160 160),(R (R Z2750 u119 119) u125 125),(R Z4069 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R u128 (R u126 Z3218 126) 128),Z4155⟩,⟨Z1135,(R u98 Z2161 98),(R Z3897 u79 79),Z1135⟩⟩,⟨⟨Z310,Z1423,(R (R Z2456 u64 64) u176 176),(R Z4009 u120 120)⟩,⟨Z628,Z1768,(R u63 Z2826 63),(R Z4095 u120 120)⟩,⟨Z941,(R (R Z2005 u111 111) u119 119),Z3317,Z941⟩,⟨Z1191,Z2211,Z3918,Z1191⟩⟩,⟨⟨Z401,Z1490,(R u34 (R u18 Z2561 18) 34),Z4031⟩,⟨Z720,(R u98 Z1826 98),(R Z2990 u62 62),Z4117⟩,⟨(R u82 Z1007 82),Z2044,Z3506,(R u82 Z1007 82)⟩,⟨Z1260,Z2253,(R Z3936 u120 120),Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1332 82),Z2329,(R Z3959 u124 124)⟩,⟨Z525,(R u63 Z1560 63),(R (R Z2699 u120 120) u124 124),Z4055⟩,⟨Z787,(R u69 Z1888 69),(R (R Z3096 u64 64) u188 188),(R (R Z4139 u112 112) u124 124)⟩,⟨(R u69 Z1065 69),(R u34 Z2119 34),Z3756,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1391 u123 123),(R u63 Z2388 63),(R Z3978 u79 79)⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),(R u126 Z2787 126),(R Z4073 u96 96)⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R u126 (R Z3228 u125 125) 126),(R Z4160 u124 124)⟩,⟨(R Z1154 u151 151),Z2179,(R Z3903 u96 96),(R Z1154 u151 151)⟩⟩,⟨⟨(R u69 Z329 69),Z1447,Z2488,Z4018⟩,⟨(R u69 Z653 69),Z1778,(R Z2933 u185 185),Z4104⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z3325,Z961⟩,⟨Z1200,(R (R Z2222 u111 111) u123 123),Z3923,Z1200⟩⟩,⟨⟨(R u1 Z411 1),(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z4036⟩,⟨Z736,(R u98 Z1836 98),(R Z3015 u124 124),Z4121⟩,⟨(R u82 Z1011 82),(R (R Z2063 u112 112) u120 120),Z3613,(R u82 Z1011 82)⟩,⟨Z1274,Z2283,Z3941,Z1274⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1351,Z2342,(R Z3965 u79 79)⟩,⟨Z548,(R u63 Z1568 63),(R Z2722 u181 181),Z4059⟩,⟨Z793,(R u69 Z1898 69),(R u63 Z3138 63),(R Z4145 u120 120)⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3848,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z275 69),Z1395,(R u63 Z2396 63),Z3985⟩,⟨Z614,(R u98 Z1735 98),(R u63 Z2811 63),(R (R Z4077 u96 96) u124 124)⟩,⟨(R u82 Z912 82),Z1961,(R u63 Z3240 63),(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2191 u171 171),Z3908,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1464,Z2513,Z4023⟩,⟨Z671,(R (R Z1795 u67 67) u97 97),Z2948,Z4108⟩,⟨(R (R Z969 u67 67) u81 81),Z2019,Z3353,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2229,Z3928,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z1502,(R Z2619 u179 179),(R Z4041 u112 112)⟩,⟨(R Z749 u143 143),(R u98 Z1840 98),(R u63 Z3025 63),Z4126⟩,⟨Z1027,Z2077,Z3639,Z1027⟩,⟨(R u18 Z1290 18),Z2295,(R Z3946 u96 96),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1366 u155 155),Z2362,(R Z3970 u79 79)⟩,⟨Z565,(R u63 Z1573 63),Z2733,(R Z4063 u124 124)⟩,⟨Z814,(R u34 Z1916 34),(R u128 (R u126 Z3214 126) 128),(R Z4149 u124 124)⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3868,(R u82 Z1114 82)⟩⟩,⟨⟨Z288,Z1404,(R u63 Z2402 63),Z3997⟩,⟨Z618,(R u98 Z1742 98),(R u63 Z2820 63),(R Z4085 u112 112)⟩,⟨Z924,(R Z1983 u167 167),(R u63 Z3244 63),Z924⟩,⟨Z1182,(R Z2196 u171 171),Z3913,Z1182⟩⟩,⟨⟨Z395,(R Z1471 u157 157),(R (R Z2539 u81 81) u97 97),Z4027⟩,⟨Z703,(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),(R Z4112 u124 124)⟩,⟨(R u82 Z997 82),Z2028,Z3495,(R u82 Z997 82)⟩,⟨Z1239,Z2240,Z3932,Z1239⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1532,(R (R Z2641 u119 119) u123 123),Z4045⟩,⟨Z779,Z1866,(R u63 Z3035 63),Z4130⟩,⟨Z1051,Z2093,Z3649,Z1051⟩,⟨(R u18 Z1306 18),(R Z2302 u173 173),Z3951,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3956⟩,⟨Z519,(R u126 Z1545 126),Z2652,Z4051⟩,⟨Z784,(R u69 Z1882 69),(R (R Z3092 u64 64) u188 188),(R Z4136 u112 112)⟩,⟨(R u69 Z1059 69),(R (R Z2115 u73 73) u97 97),Z3706,(R u69 Z1059 69)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1381,(R u126 Z2375 126),(R Z3975 u79 79)⟩,⟨(R Z590 u140 140),(R (R Z1632 u64 64) u160 160),(R (R Z2752 u119 119) u125 125),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R u128 (R u126 Z3219 126) 128),(R Z4156 u124 124)⟩,⟨Z1139,Z2166,Z3900,Z1139⟩⟩,⟨⟨Z317,Z1428,(R (R Z2458 u64 64) u176 176),Z4011⟩,⟨Z631,Z1769,Z2865,Z4097⟩,⟨Z948,(R Z2006 u111 111),Z3318,Z948⟩,⟨Z1192,(R (R Z2217 u111 111) u123 123),(R Z3919 u79 79),Z1192⟩⟩,⟨⟨Z402,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),(R Z4032 u124 124)⟩,⟨Z721,(R u98 Z1827 98),(R Z2991 u62 62),Z4118⟩,⟨(R u82 Z1008 82),(R (R Z2058 u112 112) u120 120),Z3517,(R u82 Z1008 82)⟩,⟨Z1262,Z2258,Z3937,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1334 82),Z2330,(R Z3961 u79 79)⟩,⟨Z529,(R u63 Z1562 63),Z2700,(R Z4056 u112 112)⟩,⟨Z789,Z1892,(R u63 Z3135 63),Z4141⟩,⟨(R u69 Z1069 69),(R u34 Z2122 34),Z3765,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1392 u95 95) u123 123),(R u63 Z2390 63),(R (R Z3979 u79 79) u124 124)⟩,⟨Z606,(R u34 (R u1 Z1669 1) 34),(R u126 Z2788 126),(R Z4074 u96 96)⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u63 Z3237 63),(R Z4162 u120 120)⟩,⟨(R Z1155 u151 151),Z2180,Z3904,(R Z1155 u151 151)⟩⟩,⟨⟨(R u69 Z330 69),Z1454,Z2499,(R Z4019 u96 96)⟩,⟨Z654,Z1780,(R Z2938 u185 185),(R Z4105 u112 112)⟩,⟨(R (R Z964 u67 67) u81 81),Z2011,Z3327,(R (R Z964 u67 67) u81 81)⟩,⟨Z1202,Z2223,Z3924,Z1202⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2594,Z4038⟩,⟨(R Z746 u143 143),(R u98 Z1837 98),(R u63 Z3019 63),(R Z4122 u124 124)⟩,⟨(R u82 Z1012 82),Z2064,Z3632,(R u82 Z1012 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2284,Z3943,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z184,Z1361,Z2344,(R (R Z3966 u79 79) u96 96)⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u63 Z1569 63),(R Z2724 u181 181),Z4060⟩,⟨Z795,(R Z1899 u97 97),(R u63 Z3139 63),(R Z4146 u120 120)⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3849,(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 Z277 69),Z1399,(R u63 Z2398 63),(R Z3987 u96 96)⟩,⟨Z615,(R u98 Z1736 98),(R u63 Z2814 63),Z4079⟩,⟨(R u82 Z914 82),Z1965,(R u63 Z3241 63),(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2192 u171 171),(R Z3909 u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z377 u136 136),Z1467,Z2525,Z4024⟩,⟨Z680,(R (R Z1796 u67 67) u97 97),Z2958,Z4109⟩,⟨Z970,Z2020,Z3375,Z970⟩,⟨(R (R Z1234 u96 96) u120 120),Z2230,Z3929,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z497,Z1503,(R Z2620 u179 179),Z4042⟩,⟨(R Z750 u143 143),(R u98 Z1841 98),(R u63 Z3029 63),Z4127⟩,⟨Z1032,Z2083,Z3641,Z1032⟩,⟨(R u18 Z1297 18),(R Z2297 u173 173),Z3947,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z1367 u155 155),(R u126 Z2363 126),(R Z3971 u79 79)⟩,⟨Z571,(R (R Z1628 u64 64) u160 160),(R (R Z2747 u119 119) u125 125),(R Z4065 u96 96)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1922 34),(R u128 (R u126 Z3215 126) 128),(R Z4150 u124 124)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3869,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1407,Z2446,(R Z3999 u112 112)⟩,⟨Z619,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2821 63),Z4088⟩,⟨Z935,(R Z1984 u167 167),(R u63 Z3245 63),Z935⟩,⟨Z1184,Z2198,(R Z3914 u120 120),Z1184⟩⟩,⟨⟨Z398,(R Z1473 u157 157),Z2541,Z4028⟩,⟨Z716,(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z4114⟩,⟨(R u82 Z998 82),Z2031,Z3496,(R u82 Z998 82)⟩,⟨Z1247,Z2241,Z3933,Z1247⟩⟩,⟨⟨Z512,(R u126 Z1533 126),(R (R Z2642 u119 119) u123 123),(R Z4046 u120 120)⟩,⟨Z780,(R Z1875 u5 5),(R u63 Z3036 63),(R Z4131 u124 124)⟩,⟨(R u69 Z1052 69),Z2096,Z3651,(R u69 Z1052 69)⟩,⟨(R u82 Z1316 82),Z2307,(R Z3952 u112 112),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),(R Z3957 u120 120)⟩,⟨Z522,(R u126 Z1546 126),Z2664,Z4053⟩,⟨Z785,Z1886,(R (R Z3093 u64 64) u188 188),(R (R Z4137 u112 112) u120 120)⟩,⟨(R u69 Z1063 69),(R (R Z2116 u73 73) u97 97),Z3726,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),(R Z3976 u79 79)⟩,⟨Z593,(R u34 (R u1 Z1663 1) 34),Z2753,(R Z4071 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R u126 Z3222 126),(R Z4158 u120 120)⟩,⟨(R Z1151 u151 151),Z2170,Z3901,(R Z1151 u151 151)⟩⟩,⟨⟨Z318,(R (R Z1442 u96 96) u124 124),(R (R Z2459 u64 64) u176 176),(R Z4013 u124 124)⟩,⟨Z634,Z1770,Z2869,(R Z4099 u124 124)⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),Z3319,Z950⟩,⟨Z1197,(R (R Z2219 u111 111) u123 123),Z3920,Z1197⟩⟩,⟨⟨Z403,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z4034⟩,⟨Z722,(R u98 Z1828 98),(R u126 Z2997 126),Z4119⟩,⟨(R u82 Z1009 82),(R (R Z2061 u112 112) u120 120),Z3553,(R u82 Z1009 82)⟩,⟨Z1265,(R (R Z2275 u112 112) u124 124),(R Z3938 u124 124),Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,Z2331,(R Z3963 u79 79)⟩,⟨Z530,(R u63 Z1563 63),Z2717,Z4057⟩,⟨Z791,(R u69 Z1893 69),(R u63 Z3136 63),Z4142⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3773,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1393 u95 95) u123 123),(R u63 Z2392 63),Z3981⟩,⟨Z612,(R u34 Z1715 34),(R Z2802 u120 120),(R (R Z4075 u96 96) u120 120)⟩,⟨(R u82 Z909 82),Z1955,(R u63 Z3238 63),(R (R Z4163 u120 120) u124 124)⟩,⟨Z1158,Z2185,Z3906,Z1158⟩⟩,⟨⟨Z336,Z1456,Z2511,Z4020⟩,⟨(R u69 Z664 69),Z1789,Z2946,Z4106⟩,⟨(R (R Z966 u67 67) u81 81),Z2013,Z3328,(R (R Z966 u67 67) u81 81)⟩,⟨Z1211,Z2224,(R Z3925 u96 96),Z1211⟩⟩,⟨⟨(R u1 Z420 1),Z1500,(R Z2615 u179 179),Z4039⟩,⟨(R Z747 u143 143),(R u98 Z1838 98),(R u63 Z3023 63),(R Z4124 u112 112)⟩,⟨Z1023,Z2065,Z3633,Z1023⟩,⟨(R (R Z1285 u73 73) u81 81),Z2285,Z3944,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z185,(R Z1363 u155 155),(R Z2354 u62 62),(R Z3967 u79 79)⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u63 Z1571 63),(R Z2726 u181 181),(R Z4061 u120 120)⟩,⟨Z796,(R u34 Z1906 34),(R u63 Z3140 63),Z4147⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3854,(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 Z282 69),Z1400,(R u63 Z2399 63),Z3993⟩,⟨Z616,(R u98 Z1737 98),(R u63 Z2815 63),Z4081⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1979 u167 167),(R u63 Z3242 63),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2193 u171 171),Z3910,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z378 u136 136),(R Z1469 u157 157),(R (R Z2537 u81 81) u97 97),(R Z4025 u112 112)⟩,⟨Z681,Z1799,(R (R Z2959 u123 123) u125 125),(R Z4110 u120 120)⟩,⟨(R u18 Z972 18),Z2021,Z3488,(R u18 Z972 18)⟩,⟨Z1235,Z2233,Z3930,Z1235⟩⟩,⟨⟨Z498,Z1512,Z2623,Z4043⟩,⟨Z777,Z1852,(R u63 Z3030 63),Z4128⟩,⟨Z1038,Z2088,Z3642,Z1038⟩,⟨(R u18 Z1299 18),(R Z2299 u173 173),Z3949,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1369,Z2364,(R (R Z3972 u79 79) u112 112)⟩,⟨Z574,(R (R Z1629 u64 64) u160 160),(R (R Z2748 u119 119) u125 125),(R Z4067 u96 96)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1923 34),(R u128 (R u126 Z3216 126) 128),Z4153⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),Z3895,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,Z1412,Z2448,Z4002⟩,⟨Z621,Z1746,(R u63 Z2823 63),Z4091⟩,⟨Z936,Z1985,(R u63 Z3246 63),Z936⟩,⟨Z1187,Z2200,Z3915,Z1187⟩⟩,⟨⟨Z399,Z1478,(R u34 (R u18 Z2551 18) 34),Z4029⟩,⟨Z718,(R u34 Z1812 34),Z2965,(R Z4115 u112 112)⟩,⟨(R u82 Z999 82),Z2034,Z3498,(R u82 Z999 82)⟩,⟨Z1248,Z2242,Z3934,Z1248⟩⟩,⟨⟨Z513,Z1534,(R (R Z2645 u119 119) u123 123),Z4047⟩,⟨Z781,(R Z1877 u5 5),(R u63 Z3037 63),(R Z4133 u112 112)⟩,⟨Z1053,Z2102,Z3670,Z1053⟩,⟨(R u82 Z1319 82),Z2309,Z3953,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
