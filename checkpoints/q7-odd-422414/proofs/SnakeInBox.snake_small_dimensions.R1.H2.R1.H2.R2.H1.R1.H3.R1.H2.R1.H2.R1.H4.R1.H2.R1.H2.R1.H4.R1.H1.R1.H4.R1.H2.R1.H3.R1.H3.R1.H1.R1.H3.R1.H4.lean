import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2568059 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (lf 87971601793166) (lf 103916399599773) (lf 1876195)) (node (node (lf 95118293082253) (lf 128653061865496) (lf 95118293082253) (lf 95118293082253)) (lf 88859811084653856798556166) (lf 129206509478091) (lf 1657386792527921200)) (node (node (lf 1812111379) (lf 16912449571) (lf 1812111379) (lf 1812111379)) (lf 1360113478899417126) (lf 8855446076609906966728) (lf 942139)) (node (node (lf 101715094462613) (lf 14362034262) (lf 101715094462613) (lf 101715094462613)) (lf 12685058197) (lf 136903762043033) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 2214830097) (lf 680003) (lf 1044962122311188646)) (node (node (lf 81605370651179753903570950) (lf 126454307012636) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3825606697) (lf 15906513101) (lf 7718199347)) (node (node (lf 14161240211) (lf 138550143057966) (lf 14161240211) (lf 14161240211)) (lf 7583703087) (lf 6241853525) (lf 139104597409980)) (node (node (lf 17044376608779) (lf 16241279066) (lf 17044376608779) (lf 17044376608779)) (lf 12282388631) (lf 6107586587) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (lf 123705863905425) (lf 98531217785703672605851654) (lf 9150666052579048063176)) (node (node (lf 113811198828687) (lf 10604027934) (lf 113811198828687) (lf 113811198828687)) (lf 90068884532266470469812234) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 47830836387863) (lf 113262180548666) (lf 47830836387863) (lf 47830836387863)) (lf 1080961229026295952) (lf 1761367) (lf 3514795)) (node (node (lf 837755303000948874) (lf 16108003440) (lf 837755303000948874) (lf 837755303000948874)) (lf 101717107875993) (lf 123709890928797) (lf 3293509))) (node (node (node (lf 5033517067) (lf 133050571571216) (lf 5033517067) (lf 5033517067)) (lf 1384611) (lf 7047028745) (lf 68727060930637)) (node (node (lf 97316511015049) (lf 14362001443) (lf 97316511015049) (lf 97316511015049)) (lf 4094042157) (lf 123709085573325) (lf 66527500640313)) (node (node (lf 100615582834823) (lf 15435874371) (lf 100615582834823) (lf 100615582834823)) (lf 3825639475) (lf 66526426882121) (lf 3391773)) (node (node (lf 121506572181645) (lf 133057014022256) (lf 121506572181645) (lf 121506572181645)) (lf 103366643826858) (lf 123709622460577) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 18144022470681) (lf 139100905906333) (lf 1892455)) (node (node (lf 1171471) (lf 138548666662936) (lf 1171471) (lf 1171471)) (lf 127005338443943) (lf 1679437) (lf 132507057856689)) (node (node (lf 3422740499) (lf 11677491246) (lf 3422740499) (lf 3422740499)) (lf 97318524510375) (lf 1728595) (lf 13946297028757492023354)) (node (node (lf 88520954912905) (lf 126458199326806) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 136904298930377) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 53328528744465) (lf 1679561) (lf 66527500755017)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 7046766601) (lf 15906480269) (lf 134706483716275)) (node (node (lf 46731190542357) (lf 117659958689846) (lf 46731190542357) (lf 46731190542357)) (lf 7583703081) (lf 7852433429) (lf 1139544861982818492)) (node (node (lf 50029859659795) (lf 15369764960) (lf 50029859659795) (lf 50029859659795)) (lf 66524279136309) (lf 53332555817045) (lf 3277117))) (node (node (node (lf 110511187435657) (lf 95667175669776) (lf 110511187435657) (lf 110511187435657)) (lf 319523) (lf 127008023109831) (lf 7315742819)) (node (node (lf 7600842271574581174410) (lf 131951999451166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129205167038635) (lf 53331750412361) (lf 2040051)) (node (node (lf 30238650327059) (lf 12483076154) (lf 30238650327059) (lf 30238650327059)) (lf 63225475784723) (lf 47834326425623) (lf 3293449)) (node (node (lf 51129237020685) (lf 16644874360) (lf 51129237020685) (lf 51129237020685)) (lf 1116994424628740248) (lf 139103053717661) (lf 3244363))) (node (node (node (lf 10403045515) (lf 86871619387416) (lf 10403045515) (lf 10403045515)) (lf 1482921) (lf 13490512009) (lf 132507057873101)) (node (node (lf 97316510998665) (lf 15033172003) (lf 97316510998665) (lf 97316510998665)) (lf 7315234829) (lf 132505178595529) (lf 1693419987324829752)) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (lf 4094107701) (lf 66526963769417) (lf 3473695)) (node (node (lf 8117414157133615939724) (lf 138554706460786) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 102816283967642) (lf 123709823778976) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (lf 18144022437905) (lf 3825606689) (lf 1612345848116068390)) (node (node (lf 43432789811215) (lf 100066027552796) (lf 43432789811215) (lf 43432789811215)) (lf 127005338427527) (lf 5436448781) (lf 132506990739632)) (node (node (lf 5570453523) (lf 123156980039726) (lf 5570453523) (lf 5570453523)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 8389501021)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (lf 88521357631633) (lf 1876173) (lf 136905372803303)) (node (node (lf 113810124972175) (lf 95668115193886) (lf 113810124972175) (lf 113810124972175)) (lf 15637749927) (lf 1504246261309030414) (lf 1099011914909499570)) (node (node (lf 99516339658901) (lf 15369420854) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 14295916693) (lf 3227907)) (node (node (lf 87421711769747) (lf 133055940280416) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 51133398229021) (lf 3440961))) (node (node (node (lf 1138699) (lf 113259361976336) (lf 1138699) (lf 1138699)) (lf 1368227) (lf 1035945575462789254) (lf 130307900334251)) (node (node (lf 82208726765350394861289480) (lf 11677319203) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 129205167022219) (lf 62127843434513) (lf 1990887)) (node (node (lf 47830836371463) (lf 131953878499386) (lf 47830836371463) (lf 47830836371463)) (lf 102816485367955) (lf 1540278906820018198) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 131956831289446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4094124059) (lf 1843297) (lf 3457359))) (node (node (node (lf 13624369291) (lf 102264782405656) (lf 13624369291) (lf 13624369291)) (lf 1876149) (lf 15638143177) (lf 139104396091597)) (node (node (lf 6493974569610265067656) (lf 15704342563) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218155) (lf 132505178595473) (lf 136905641107641)) (node (node (lf 7896026202252887867526) (lf 123159127523406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 93091568025198314593337364) (lf 123709622509781) (lf 3195173)) (node (lf 1288047087694594062) (lf 4094074909) (lf 133606435250403) (lf 3440993)))) (node (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (lf 6509830175) (lf 175925618933792) (lf 128108608413863)) (node (node (lf 43433863536651) (lf 117658213859356) (lf 43433863536651) (lf 43433863536651)) (lf 1384489) (lf 14832738507) (lf 7852679267)) (node (node (lf 10403111059) (lf 128654538260526) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1744981) (lf 139104664527037)) (node (node (lf 7969822190145161576584) (lf 1876058) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957927) (lf 51133398278171) (lf 3309875))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 123705863954577) (lf 56630687899719) (lf 136905372803273)) (node (node (lf 113811198697611) (lf 113260301500446) (lf 113811198697611) (lf 113811198697611)) (lf 12416524425) (lf 114363102478534) (lf 139104933028083)) (node (node (lf 1237015) (lf 133053121708086) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 16443482325) (lf 3326211)) (node (node (lf 102814874558603) (lf 15436914790) (lf 102814874558603) (lf 102814874558603)) (lf 8120639529) (lf 68725987057741) (lf 3547567))) (node (node (node (lf 1812062219) (lf 15369109520) (lf 1812062219) (lf 1812062219)) (lf 434217) (lf 5973352521) (lf 129758144512170)) (node (node (lf 79724190736521) (lf 12482723875) (lf 79724190736521) (lf 79724190736521)) (lf 3288703019) (lf 53331750363153) (lf 1892535)) (node (node (lf 100615582834835) (lf 13825065027) (lf 100615582834835) (lf 100615582834835)) (lf 133603213598867) (lf 66526426882133) (lf 3293461)) (node (node (lf 103914386186389) (lf 131957099724906) (lf 103914386186389) (lf 103914386186389)) (lf 103916399648939) (lf 1585320401323098144) (lf 3342675))) (node (node (node (lf 24740957921293) (lf 10201284632) (lf 24740957921293) (lf 24740957921293)) (lf 30239724199943) (lf 50033081294923) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850312) (lf 16241279011) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 132506252353737) (lf 1024091)) (node (node (lf 48932092846103) (lf 131955220676686) (lf 48932092846103) (lf 48932092846103)) (lf 16443154611) (lf 136904298930391) (lf 3326245)) (node (lf 87421577519247) (lf 8389107741) (lf 827491) (lf 3539297))))) (node (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (lf 87971601760398) (lf 139100906021037) (lf 1908965)) (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 88859811120682653817520134) (lf 129206509461643) (lf 1657386792527724592)) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (lf 1360113478899417102) (lf 8265082710607389065360) (lf 876635)) (node (node (lf 119307280507029) (lf 123159664394326) (lf 119307280507029) (lf 119307280507029)) (lf 16443220149) (lf 136904298930389) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (lf 53328528777233) (lf 811075) (lf 1908841)) (node (node (lf 87420906365067) (lf 128653330300956) (lf 87420906365067) (lf 87420906365067)) (lf 7046832169) (lf 14027432077) (lf 16443662563)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688721) (lf 7852466261) (lf 139104597278908)) (node (node (lf 32437673631771) (lf 16643981402) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 6107521051) (lf 3473719))) (node (node (node (lf 92918464454791) (lf 85771570872336) (lf 92918464454791) (lf 92918464454791)) (lf 725166411895472272) (lf 118211393167559) (lf 8855486620552901755048)) (node (node (lf 6420178585566483398790) (lf 15369224222) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102816082665643) (lf 1712209) (lf 139104664330421)) (node (node (lf 30238247673863) (lf 117660227125306) (lf 30238247673863) (lf 30238247673863)) (lf 1080961228892078224) (lf 48934106587207) (lf 3547567)) (node (node (lf 837756402512576650) (lf 16241279077) (lf 837756402512576650) (lf 837756402512576650)) (lf 136901614280857) (lf 139103322218701) (lf 3342661))) (node (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (lf 1417379) (lf 14027399367) (lf 68727060930605)) (node (node (lf 97317584773263) (lf 14362632278) (lf 97317584773263) (lf 97317584773263)) (lf 7315267629) (lf 132505178595533) (lf 1693419988130267224)) (node (node (lf 118207768879239) (lf 15704342595) (lf 118207768879239) (lf 118207768879239)) (lf 4094074931) (lf 66526426882073) (lf 3359007)) (node (node (lf 6936696433977169445004) (lf 136355548954736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103366643826842) (lf 123709823844560) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (lf 18144022470673) (lf 851282596235411612) (lf 57731273252903)) (node (node (lf 25839664226315) (lf 86871887822876) (lf 25839664226315) (lf 25839664226315)) (lf 100616656707719) (lf 6241755211) (lf 132507057660081)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 97318524510351) (lf 50033618231379) (lf 2072701)) (node (node (lf 101715631349909) (lf 128657222615126) (lf 101715631349909) (lf 101715631349909)) (lf 31339772796967) (lf 123709622395033) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (lf 6509830169) (lf 1745097) (lf 66528037642313)) (node (node (lf 96216999387271) (lf 138548935098396) (lf 96216999387271) (lf 96216999387271)) (lf 11879653543) (lf 1695823) (lf 16309313747)) (node (node (lf 10182981059645284720658) (lf 12214550582) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7583703057) (lf 14564368595) (lf 3162371)) (node (node (lf 50029859659787) (lf 126458870415456) (lf 50029859659787) (lf 50029859659787)) (lf 3825655849) (lf 53332555817037) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 100065222246416) (lf 110512261177481) (lf 110512261177481)) (lf 352291) (lf 118211393151111) (lf 7315742795)) (node (node (lf 7600842271574581174406) (lf 133051511095326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 102816082649227) (lf 62127843434569) (lf 2040039)) (node (node (lf 47830836371475) (lf 15369453626) (lf 47830836371475) (lf 47830836371475)) (lf 63225610002451) (lf 1540279456911474758) (lf 3326217)) (node (node (lf 51131384569877) (lf 16912449637) (lf 51131384569877) (lf 51131384569877)) (lf 1116994424628641944) (lf 139103053652125) (lf 3342667))) (node (node (node (lf 11476787339) (lf 10939990040) (lf 11476787339) (lf 11476787339)) (lf 1876137) (lf 14564335817) (lf 132507057873069)) (node (node (lf 114910844559501) (lf 15033720928) (lf 114910844559501) (lf 114910844559501)) (lf 11879686315) (lf 114912858284177) (lf 16712114409)) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (lf 7852204085) (lf 53332287234073) (lf 3490079)) (node (node (lf 8117414157133615890572) (lf 138555109113976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 123709555343520) (lf 3539291)))) (node (node (node (node (lf 89070240874630) (lf 3342701) (lf 89070240874630) (lf 89070240874630)) (lf 2214846489) (lf 175925887434800) (lf 1612345298024710182)) (node (node (lf 43433863553039) (lf 102265050841116) (lf 43433863553039) (lf 43433863553039)) (lf 8486285992611741450374) (lf 7315628109) (lf 132506990543024)) (node (node (lf 10134659219) (lf 11677769774) (lf 10134659219) (lf 10134659219)) (lf 96768768688270) (lf 133604958691475) (lf 8389369917)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (lf 123705863954589) (lf 125358554317000) (lf 132506789404873)) (node (node (lf 113811198713999) (lf 100066161770526) (lf 113811198713999) (lf 113811198713999)) (lf 12416589993) (lf 1504245711217672206) (lf 2007157)) (node (node (lf 117108525703317) (lf 126456051843126) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 14832836821) (lf 3260675)) (node (node (lf 87421711769739) (lf 136354475212896) (lf 87421711769739) (lf 87421711769739)) (lf 3825639449) (lf 68725718605853) (lf 3473729))) (node (node (node (lf 1812045835) (lf 117657408552976) (lf 1812045835) (lf 1812045835)) (lf 1400995) (lf 1646665) (lf 130307900137643)) (node (node (lf 82209907429036952849072140) (lf 11678277678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 6862972516324592599178) (lf 62128917192781) (lf 1990871)) (node (node (lf 47832447049751) (lf 133053390143546) (lf 47832447049751) (lf 47832447049751)) (lf 133603213615283) (lf 972895731106496662) (lf 3457297)) (node (node (lf 103914654638235) (lf 133056342933606) (lf 103914654638235) (lf 103914654638235)) (lf 3959840811) (lf 53332555800657) (lf 3490127))) (node (node (node (lf 13624500363) (lf 10201096216) (lf 13624500363) (lf 13624500363)) (lf 1026919682631073954) (lf 14564270217) (lf 139104396091565)) (node (node (lf 7674566190327676371080) (lf 15704809578) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685025453) (lf 132506252353741) (lf 1121530463204868280)) (node (node (lf 7896026205551422750854) (lf 15369617486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622771) (lf 136903762043093) (lf 3227941)) (node (lf 1288047087694561294) (lf 8389107765) (lf 1053968771944571042) (lf 3473761)))) (node (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (lf 18143888220177) (lf 1441184869865881632) (lf 15504007367)) (node (node (lf 25840603750407) (lf 10469720092) (lf 25840603750407) (lf 25840603750407)) (lf 3288670247) (lf 15906480331) (lf 7852679251)) (node (node (lf 12013723795) (lf 131953073193006) (lf 12013723795) (lf 12013723795)) (lf 3288719405) (lf 5973385299) (lf 139104664395965)) (node (node (lf 7969822190145161560200) (lf 15435874394) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639155) (lf 6241869899) (lf 3326259))) (node (node (node (lf 40133852274697) (lf 3342715) (lf 40133852274697) (lf 40133852274697)) (lf 88521223381137) (lf 56630687948871) (lf 136905372803241)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (lf 15637881001) (lf 936862535504150670) (lf 139104664576213)) (node (node (lf 17044108140563) (lf 136351656640566) (lf 17044108140563) (lf 17044108140563)) (lf 797232803100295312) (lf 14832803989) (lf 3350935)) (node (node (lf 102815008776339) (lf 15704342629) (lf 102815008776339) (lf 102815008776339)) (lf 8120639513) (lf 53332555702301) (lf 3178821))) (node (node (node (lf 2885804043) (lf 126453501706256) (lf 2885804043) (lf 2885804043)) (lf 434221) (lf 7047094345) (lf 129758144315562)) (node (node (lf 97316511015053) (lf 12483584058) (lf 97316511015053) (lf 97316511015053)) (lf 4094009387) (lf 62127843385361) (lf 1761463)) (node (node (lf 87421443301511) (lf 14362001475) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3424537)) (node (node (lf 121506572230805) (lf 133056611369066) (lf 121506572230805) (lf 121506572230805)) (lf 103916399648923) (lf 1585320401323032608) (lf 3359063))) (node (node (node (lf 42333143965709) (lf 123155503644696) (lf 42333143965709) (lf 42333143965709)) (lf 56628540203047) (lf 58829979639883) (lf 9298240007367613317292)) (node (node (lf 7674638256168252833928) (lf 16241680498) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 123709085524113) (lf 1024059)) (node (node (lf 84628054252200188107210772) (lf 133054732320846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 123709622509721) (lf 3162407)) (node (lf 720663361889681550) (lf 95509714816837451367415836) (lf 860261) (lf 3162467))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457383) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 87421510402190) (lf 139100906021021) (lf 1941733)) (node (node (lf 918828891648401546) (lf 133051108442136) (lf 918828891648401546) (lf 918828891648401546)) (lf 100617059377319) (lf 113263389532298) (lf 1657386792259289136)) (node (node (lf 5570207763) (lf 100067235512366) (lf 5570207763) (lf 5570207763)) (lf 1360113478899384334) (lf 8855378520966094717072) (lf 876603)) (node (node (lf 101715631349911) (lf 14362124374) (lf 101715631349911) (lf 101715631349911)) (lf 16443154581) (lf 123709622493337) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (lf 6509830173) (lf 696397) (lf 66528037642343)) (node (node (lf 96216999387275) (lf 131951865233436) (lf 96216999387275) (lf 96216999387275)) (lf 3825541129) (lf 15906611405) (lf 16443662547)) (node (node (lf 15944596496403) (lf 12214362166) (lf 15944596496403) (lf 15944596496403)) (lf 7583703085) (lf 5973385237) (lf 139104060407996)) (node (node (lf 50029859676187) (lf 16912449626) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 12765561280206010400794) (lf 3506487))) (node (node (node (lf 92919001325703) (lf 86871082516496) (lf 92919001325703) (lf 92919001325703)) (lf 1008894837821505680) (lf 127007486189767) (lf 9150634525732254580904)) (node (node (lf 7600770206283894702214) (lf 126454441230366) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129204361732267) (lf 53331750412365) (lf 9298276040563618513076)) (node (node (lf 47830433718279) (lf 12482986042) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 48934106587159) (lf 3211529)) (node (node (lf 1286173) (lf 16242221170) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 123709890863261) (lf 3162439))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (lf 1482915) (lf 14564270279) (lf 110016824868412175078228012)) (node (node (lf 114909770817679) (lf 737315) (lf 114909770817679) (lf 114909770817679)) (lf 4094009357) (lf 114912858316945) (lf 1693419988130267192)) (node (node (lf 118209782161559) (lf 16107044931) (lf 118209782161559) (lf 118209782161559)) (lf 3557187605) (lf 66526963769429) (lf 3408159)) (node (node (lf 8117288054694580748428) (lf 138554572243056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103366643761306) (lf 1013430876934635680) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (lf 2214846493) (lf 1135011022027194524) (lf 1612345848116297798)) (node (node (lf 25839664226311) (lf 10940022812) (lf 25839664226311) (lf 25839664226311)) (lf 100617059360903) (lf 7315497035) (lf 132506789224625)) (node (node (lf 3422773267) (lf 117659421818926) (lf 3422773267) (lf 3422773267)) (lf 97318524477583) (lf 63228026216531) (lf 8389566557)) (node (node (lf 119307280490633) (lf 131955757547606) (lf 119307280490633) (lf 119307280490633)) (lf 31339772698647) (lf 136904298930329) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (lf 6509830161) (lf 1876169) (lf 108807456308923179341512744)) (node (node (lf 113809185431687) (lf 10603487262) (lf 113809185431687) (lf 113809185431687)) (lf 12416524455) (lf 1504246261309063238) (lf 16309313715)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 14832804051) (lf 3187075)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (lf 3825655833) (lf 68725987057755) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 102264245534736) (lf 110512261243017) (lf 110512261243017)) (lf 417827) (lf 127007486173319) (lf 7181262891)) (node (node (lf 7600842271574514024582) (lf 136350046027806) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 129205167055019) (lf 62128917192783) (lf 2040023)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 92487031319405306755432466) (lf 1540279456911474710) (lf 3293453)) (node (node (lf 85837127537679366701088780) (lf 16913309820) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1531963) (lf 1008927826794610844) (lf 3359055))) (node (node (node (lf 13624270987) (lf 95667712540696) (lf 13624270987) (lf 13624270987)) (lf 1482925) (lf 15638077641) (lf 139104127639757)) (node (node (lf 97317584773257) (lf 15435874339) (lf 97317584773257) (lf 97317584773257)) (lf 12684992683) (lf 132506252353743) (lf 16712114393)) (node (node (lf 118208171532423) (lf 117661569302606) (lf 118208171532423) (lf 118208171532423)) (lf 7852236853) (lf 66526963769369) (lf 3522847)) (node (lf 1302559) (lf 4094124061) (lf 1859683) (lf 3318163)))) (node (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 53328528793625) (lf 175925887434784) (lf 15638257891)) (node (node (lf 25840603750411) (lf 10469531676) (lf 25840603750411) (lf 25840603750411)) (lf 8486322021408760414342) (lf 7315496973) (lf 132506722107568)) (node (node (lf 10403094675) (lf 15369355310) (lf 10403094675) (lf 10403094675)) (lf 96768768655502) (lf 117661972979858) (lf 68727329366077)) (node (node (lf 7969822190145161576596) (lf 15033172058) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396146674501730326) (lf 9150562459341049888920) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (lf 88521357598865) (lf 1630279) (lf 132506789404841)) (node (node (lf 96217938911371) (lf 102265185058846) (lf 96217938911371) (lf 96217938911371)) (lf 11879653513) (lf 114912858300615) (lf 68727597867093)) (node (node (lf 117110136316053) (lf 128655075131446) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849681) (lf 16443449557) (lf 3285391)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 68725987057749) (lf 3506497))) (node (node (node (lf 2885787659) (lf 9664413712) (lf 2885787659) (lf 2885787659)) (lf 1466531) (lf 5436416071) (lf 129207851638955)) (node (node (lf 82209907429036952849072136) (lf 12214255651) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8633859947400709554314) (lf 62127843418129) (lf 1990839)) (node (node (lf 47832446984199) (lf 136351925076026) (lf 47832446984199) (lf 47832446984199)) (lf 102816619585683) (lf 1777753) (lf 3490065)) (node (node (lf 121506840682651) (lf 136354877866086) (lf 121506840682651) (lf 121506840682651)) (lf 3959840795) (lf 53332555800609) (lf 3539279))) (node (node (node (lf 7453250302387237781643) (lf 113259898847256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1368103) (lf 8560262142083443769480) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 16107044899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686285) (lf 123709085556881) (lf 1024115)) (node (node (lf 1253401) (lf 126457662455886) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 119311441764505) (lf 3260709)) (node (lf 1288046537603203086) (lf 4094009373) (lf 1089997568963535010) (lf 3490145)))) (node (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 2214830105) (lf 581699) (lf 15504007335)) (node (node (lf 43432789794823) (lf 123155772080156) (lf 43432789794823) (lf 43432789794823)) (lf 3825541159) (lf 13758980237) (lf 7852679219)) (node (node (lf 14161207443) (lf 133052584837166) (lf 14161207443) (lf 14161207443)) (lf 3288719401) (lf 7852433491) (lf 139104127525053)) (node (node (lf 1269787) (lf 15704342618) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 6241869851) (lf 3424565))) (node (node (node (lf 9740205152083120300038) (lf 3416479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 123705863938201) (lf 47834057990151) (lf 132506789159081)) (node (node (lf 113810124955783) (lf 10603937822) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123400) (lf 114363102478478) (lf 139104664576181)) (node (node (lf 30238247673875) (lf 138550679928886) (lf 30238247673875) (lf 30238247673875)) (lf 1080961229026328744) (lf 16443416725) (lf 3449251)) (node (node (lf 102815008776331) (lf 15705350250) (lf 102815008776331) (lf 102815008776331)) (lf 101717107974297) (lf 68725987057693) (lf 3195205))) (node (node (node (lf 5033287691) (lf 128652524994576) (lf 5033287691) (lf 5033287691)) (lf 827437) (lf 7047159881) (lf 129207784521898)) (node (node (lf 114908697059469) (lf 1335363) (lf 114908697059469) (lf 114908697059469)) (lf 3020251149) (lf 62128917192721) (lf 1117025763931635894)) (node (node (lf 100615985504407) (lf 737347) (lf 100615985504407) (lf 100615985504407)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3522841)) (node (node (lf 103914386186381) (lf 136355146301546) (lf 103914386186381) (lf 103914386186381)) (lf 103916399583387) (lf 1585320401054597152) (lf 3424599))) (node (node (node (lf 9887797121271134789642) (lf 10201374744) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 56628003266567) (lf 50033081278475) (lf 1974385)) (node (node (lf 1204243) (lf 16643981347) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 132505178546321) (lf 942187)) (node (node (lf 84628054252200188107210760) (lf 136353267253326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 136903762043081) (lf 3211559)) (node (lf 720663361889681550) (lf 103916399665309) (lf 893029) (lf 3309923))))) (node (node (node (node (node (lf 1138823) (lf 3506535) (lf 1138823) (lf 1138823)) (lf 1318945) (lf 139100905971869) (lf 2007269)) (node (node (lf 918828892453707914) (lf 136349643374616) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218610196615) (lf 128656552321162) (lf 132507057856721)) (node (node (lf 1812127763) (lf 102266258800686) (lf 1812127763) (lf 1812127763)) (lf 1360112928808026126) (lf 8855446076609772716176) (lf 745531)) (node (node (lf 119307817394327) (lf 15369683030) (lf 119307817394327) (lf 119307817394327)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (lf 2214797329) (lf 11953940565911115726914) (lf 62129454243913)) (node (node (lf 113809185431691) (lf 133051376877596) (lf 113809185431691) (lf 113809185431691)) (lf 7046897705) (lf 14832738445) (lf 16443662515)) (node (node (lf 29139004497941) (lf 113261912113206) (lf 29139004497941) (lf 29139004497941)) (lf 3288670225) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 15033213024) (lf 50031738724379) (lf 50031738724379)) (lf 3825655861) (lf 1810525) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 10939924496) (lf 92919001391241) (lf 92919001391241)) (lf 1008894837687255184) (lf 113812943986823) (lf 1925227)) (node (node (lf 7600842263877932630150) (lf 128653464518686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102815948431499) (lf 62127843434573) (lf 9150688575524852891828)) (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 63225610018867) (lf 48934106488855) (lf 3260681)) (node (node (lf 51131384569883) (lf 16643981413) (lf 51131384569883) (lf 51131384569883)) (lf 1116994424628740264) (lf 139103322218653) (lf 3293511))) (node (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (lf 1417385) (lf 15638012103) (lf 139104396091627)) (node (node (lf 114910844559503) (lf 1335386) (lf 114910844559503) (lf 114910844559503)) (lf 7315365933) (lf 123709085573321) (lf 1693419988130136120)) (node (node (lf 100615985488019) (lf 16241279043) (lf 100615985488019) (lf 100615985488019)) (lf 7852171315) (lf 53332287332377) (lf 3440927)) (node (node (lf 8117414157133615939732) (lf 136355683172466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 123709823844512) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (lf 53328528793629) (lf 4094107697) (lf 1612345848116297766)) (node (node (lf 25840603766799) (lf 95667980976156) (lf 25840603766799) (lf 25840603766799)) (lf 127005875364007) (lf 7315529805) (lf 132506990739664)) (node (node (lf 5570256915) (lf 11677679662) (lf 5570256915) (lf 5570256915)) (lf 792729753094504590) (lf 50033618214931) (lf 8389566525)) (node (node (lf 119309428007061) (lf 133055269191766) (lf 119309428007061) (lf 119309428007061)) (lf 30239992635415) (lf 136903761928345) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 88521357631641) (lf 1745101) (lf 108807751456828358694338600)) (node (node (lf 96217938927759) (lf 10940039198) (lf 96217938927759) (lf 96217938927759)) (lf 11342766217) (lf 1504246261309063182) (lf 16309182643)) (node (node (lf 117108257235091) (lf 12214640694) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 16443416787) (lf 3195139)) (node (node (lf 85232590957988797898440714) (lf 131956428636256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 8120639543) (lf 53332555816989) (lf 3408193))) (node (node (node (lf 900812294115631238) (lf 9664225296) (lf 900812294115631238) (lf 900812294115631238)) (lf 811043) (lf 1035941177416278150) (lf 130307900334283)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 129204361715851) (lf 53331750412305) (lf 2039991)) (node (node (lf 30238650327047) (lf 128655343566906) (lf 30238650327047) (lf 30238650327047)) (lf 102816619602099) (lf 1540279456911376406) (lf 3211535)) (node (node (lf 85837127663781805736280084) (lf 128658296356966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124083) (lf 1135028616360984732) (lf 3440975))) (node (node (node (lf 11476885643) (lf 100065759117336) (lf 11476885643) (lf 11476885643)) (lf 1876141) (lf 14027399305) (lf 139104127639725)) (node (node (lf 114910844690577) (lf 15436374118) (lf 114910844690577) (lf 114910844690577)) (lf 11611234445) (lf 123709085573265) (lf 136905641238745)) (node (node (lf 118209782210711) (lf 13825163342) (lf 118209782210711) (lf 118209782210711)) (lf 7852171285) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 1288047087694594070) (lf 8389107771) (lf 106994141370980030466244642) (lf 3375457)))) (node (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (lf 2214846481) (lf 175925887369248) (lf 128108608643239)) (node (node (lf 43432789794827) (lf 113260167282716) (lf 43432789794827) (lf 43432789794827)) (lf 8486322024707295297670) (lf 14027432139) (lf 1990771)) (node (node (lf 12013707411) (lf 126455514972206) (lf 12013707411) (lf 12013707411)) (lf 96218677297294) (lf 133055135768722) (lf 139104664527069)) (node (node (lf 7969822186296669536392) (lf 827482) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146124410372118) (lf 6241869907) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863954585) (lf 47834058006599) (lf 128108608430249)) (node (node (lf 113810124955787) (lf 10603749406) (lf 113810124955787) (lf 113810124955787)) (lf 15637815465) (lf 114912858300559) (lf 112434676543674628493180980)) (node (node (lf 954862087519248530) (lf 131953610063926) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833297) (lf 14564368533) (lf 3293443)) (node (node (lf 102814874558611) (lf 15435874405) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 53332555767837) (lf 3522881))) (node (node (node (lf 5033271307) (lf 123154966773776) (lf 5033271307) (lf 5033271307)) (lf 1859747) (lf 4899528713) (lf 129758144512202)) (node (node (lf 82209907429036952849055752) (lf 12215148598) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 62128917192777) (lf 1892567)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 133603213631667) (lf 53332287348821) (lf 3522833)) (node (node (lf 86322065875085) (lf 138553901154406) (lf 86322065875085) (lf 86322065875085)) (lf 3959775259) (lf 1585320401323098192) (lf 3244369))) (node (node (node (lf 15944059559947) (lf 117657945423896) (lf 15944059559947) (lf 15944059559947)) (lf 30239724216359) (lf 1663051) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850316) (lf 16107462768) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906250925) (lf 132505178579089) (lf 1024107)) (node (node (lf 48929945346057) (lf 128656685744206) (lf 48929945346057) (lf 48929945346057)) (lf 12148170901) (lf 123709622509769) (lf 3309861)) (node (lf 88521357615247) (lf 8389107757) (lf 1089999767986790562) (lf 3514795)))) (node (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (lf 53328528777241) (lf 614467) (lf 15503777959)) (node (node (lf 43433863667727) (lf 15369207836) (lf 43433863667727) (lf 43433863667727)) (lf 2751782921) (lf 14832771277) (lf 7718330419)) (node (node (lf 12013756563) (lf 136351119769646) (lf 12013756563) (lf 12013756563)) (lf 3288719377) (lf 5704933397) (lf 139104597410012)) (node (node (lf 17044376608787) (lf 16107044954) (lf 17044376608787) (lf 17044376608787)) (lf 12282388647) (lf 6107586635) (lf 3359031))) (node (node (node (lf 9740205152083657170950) (lf 3383707) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123705863938193) (lf 98530627489893313900199942) (lf 136904835670185)) (node (node (lf 113811198697607) (lf 123155906297886) (lf 113811198697607) (lf 113811198697607)) (lf 1400875) (lf 114363102445710) (lf 139104933028053)) (node (node (lf 30238650343447) (lf 12482797626) (lf 30238650343447) (lf 30238650343447)) (lf 1080961229026328720) (lf 9003002018649834406036) (lf 3482023)) (node (node (lf 711654513434574986) (lf 16107044965) (lf 711654513434574986) (lf 711654513434574986)) (lf 136901614297269) (lf 139103322218709) (lf 3227973))) (node (node (node (lf 2885902347) (lf 131951059927056) (lf 2885902347) (lf 2885902347)) (lf 10773348927599370633250) (lf 5973286921) (lf 1941613)) (node (node (lf 88520417992841) (lf 13825761358) (lf 88520417992841) (lf 88520417992841)) (lf 7315234859) (lf 101553310987325458780586000) (lf 2039929)) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 53332287348761) (lf 3244315)) (node (node (lf 121506572230797) (lf 138554169589866) (lf 121506572230797) (lf 121506572230797)) (lf 102816351084699) (lf 123709890896033) (lf 3473751))) (node (node (node (lf 86321394720907) (lf 126454038577176) (lf 86321394720907) (lf 86321394720907)) (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 1657386792527921232)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (lf 25841409253391) (lf 132506252353681) (lf 942171)) (node (node (lf 84122774184073) (lf 138552290541646) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 119311441666201) (lf 3309863)) (node (lf 87971601793174) (lf 139100906021045) (lf 958565) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21224f6c5fd0cc9 0x12b24f7c32b0642 0x11ac21949f1899a 0x130423184bc93e7) (w 0x27de4f7868493eb 0x20024fcc08f0605 0x27f63d689fb907e 0x1eb44ffc83f0ec5)) (q (w 0x1064501c1ef1403 0x200c417878c940b 0x26ac31289b2940f 0x282e2b6887e9413) (w 0x20fc3d64a0d8c4a 0x26bc2b68882941f 0x6b40f74a1193c6 0x285603580c29427))) (q (q (w 0x12f250bc11907c5 0x1d0c3db4a1989ca 0x1d9a50dc4190f6f 0x26aa50ec803105e) (w 0x1ed2505c9d51416 0x287e3b584190e82 0x1ec4510c82f1059 0x1064512c6e51447)) (q (w 0x28a64178818944f 0xcac20c4a2b905a 0x15fe2bf8432945b 0x20aa517c83f0f15) (w 0x1fc2518c1f313fe 0x1774519c82d105e 0x177251bc6e7146b 0x18943714a398432)))) (q (q (q (w 0x28f64ff87ee9477 0x1c1c4aa4a3f83e6 0x1c1c45a4a419346 0x20fc4154a43917a) (w 0x1cf441686e6948b 0x292641f87ee948f 0x2542525c9fb1055 0x293e4cf8a4d8e0e)) (q (w 0x29464cd87071299 0x294e4e884dd10b5 0x97c3e087ed0eed 0x8b42ee4a55884e) (w 0x1b9c511841894af 0x296e39f880494b3 0x1e7a3c5ca0f0f15 0x125c4f94a0f948a))) (q (q (w 0x205a52fc4bf14bb 0x13ac2194a61907e 0x16842a54a6389ca 0x1d8e3b187db03e2) (w 0x1db2532c497090d 0x20a44084a678e86 0x97c332877314d3 0x199453487be94d7)) (q (w 0x1fdc3aa4665884e 0x29a616683168eab 0x205a536c27b0601 0xc8420c4a6f945e) (w 0x267c2d788a494e3 0x1e3c40e876894e7 0x29de0a98a1294eb 0x226a53cc3ed1149))))) (q (q (q (q (w 0x1c1c4a34a7b87da 0x22c416688b494fb 0x2a06383899494ff 0x2512541c15b0405) (w 0x7c2542c7030e0a 0x297c2604a87835a 0x27de31289f694bf 0x2a2610c821710ad)) (q (w 0x21dc2d7822f1131 0x176c2ae856d1302 0x1a12545c2070bba 0x205c20c85dd0dc2) (w 0x4a370c7ad0fde 0x266a546c25506b2 0x12fa547c9810892 0x8e41014a9189de))) (q (q (w 0x1e5641b87949527 0xe4254ac16f0409 0x29844004a97875e 0x1a0254dc67f1533) (w 0x196a54ec6e91456 0x7c254fc31300da 0x4fc0f94aa194ea 0x199c3474aa3842a)) (q (w 0x2a9e41487be954b 0x105c554ca0103e5 0x2ab62c585ea9557 0x802557c4ed0bd5) (w 0x238c0094ab18182 0x249a55ac0b51567 0x4a55bc9050182 0x2ae64818921016a)))) (q (q (q (w 0x1fd255dc3c10321 0x2afe3da8abd8fee 0x20743e84ac18bb6 0x2b1627c85ea9587) (w 0x1e44563c7f70fa5 0x1cf639e87a09593 0x1f9a3d0ca3d0bb5 0x2b2e3f787e7907e)) (q (w 0x2b364a286f912ad 0x6e4473c8e70025 0x105a567c945036e 0x240c0094ad19582) (w 0x23ae475801295a7 0x10ca46dc8db0025 0x2b562e185bf09ce 0x12e256bc5e70bd6))) (q (q (w 0x13842f44ad98892 0x162c2c284330b86 0x16fc2194adb95ae 0x15d42bf4add8b86) (w 0x266456d896e8aeb 0x243c060896e8aff 0x239c05b896e95bf 0x1e3e39f878e95c3)) (q (w 0x10ca571c7b3060a 0x20fc3cf4ae589c2 0x2ba651186e695cf 0xe54575cae70f59) (w 0x2bbe3a087a495db 0x1c7a578c76b072a 0x1f72579c6050c0e 0x2bde3b38af5905e)))))) (q (q (q (q (q (w 0x20fc3ed4af98a9e 0x1d9a57ec82b15f7 0x1d0c4104aff8e7a 0x2bbc1cb4b018d0a) (w 0x235c0094b038ed6 0x1d0e3a18792960b 0xebc4c84b07860a 0x157449d4b099252)) (q (w 0x1fba585c92d1252 0x1d043b54b0d95f6 0x24b41d789b28ed7 0x1d043fa85da961f) (w 0x6f405b82008e83 0x249c56d893c9623 0x3041894b139262 0x2c5e0de8012962b))) (q (q (w 0x1dd41a687350f2d 0x261c47182728e6b 0x2c6e3dd84269633 0x2c7630286070e41) (w 0x240e4e6890304e5 0x1cee12f873b0ef1 0x7fa3bcc0b50401 0x2c7e0dd89cd82ae)) (q (w 0x1fba471c8e3162d 0x2c861828b17945e 0x248c46b8b1f0025 0x2c8e55f841691af) (w 0x2c960de81bb11cd 0x812593c2cd0621 0x4a594c1bd016a 0x196a595c1bd0376)))) (q (q (q (w 0x3041024b2d859a 0x2cc62f88658965f 0x1f32599cae3082d 0x2cde3f78b35907e) (w 0x1fa259cc4f915b9 0x2ce446447e9907a 0x24da59dc8c3119e 0x2ce6498893d1672)) (q (w 0x12c459ecac30ed1 0x232c28688bc967f 0x242c59f81f29683 0x1c1c4ce4b3f9162) (w 0xc5a542ca85129e 0x18943084b43851e 0x2d1e50f81f2968b 0x4da5a4c8d30025))) (q (q (w 0x2d2e08a853b03b6 0x4da46fc8df0025 0xb2c1894b4d86ee 0xc1453a81f2969f) (w 0xa4e128829296a3 0x1a4c348846d0c89 0x11ac238869496a7 0x11ac24b850696ab)) (q (w 0x206a5abc4bf0982 0x196c2fb4b598e7e 0x157448f4b5b80e2 0x16cc4ca4b5d921a) (w 0x141a2d9c89d136a 0x1ba25afc42b085e 0x12fa515c67f1456 0x9a41e4444d889a))))) (q (q (q (q (w 0xc7c20c43c98796 0x29be53786808797 0x2d86133826d078d 0x266a5b1c2b30675) (w 0x2d9e4958b6584f6 0x12fa5b4c34507c1 0x181433c4b6b8986 0x1b5c36989d28cf3)) (q (w 0x2dbe368898e96db 0x2db65b68b719312 0x2dce1b9837b07c5 0x1dbc5bac8370e55) (w 0x1b925bbc25f000a 0x2c44264b798c46 0x215245ac941116a 0x1b9a5bdcb250152))) (q (q (w 0x14dc09b4b7d8ada 0x2e06366898e96ff 0x1b4c4c84b838d92 0x2e1e5c189e7170b) (w 0x2e2649486d5131d 0x2e2436d86d31271 0xc0c3c584169713 0x1cb439580049717)) (q (w 0x1cb623184508e57 0x1ba25c6c033097d 0x12f25c7c395141e 0x1052396c4c10e5a) (w 0x94c18b4b9187d6 0xebc4434b9384a2 0xebc4824b95875a 0x2e662748432972f)))) (q (q (q (w 0x2df25cdc3b10dcd 0x9ec3094b7d8762 0x95c30085f4973b 0x2e8605e8202973f) (w 0x19725d1c73f0f45 0x19625d2c06f00e2 0x1b432e4ba78cbe 0x2bac54b4ba980d6)) (q (w 0xebc20c4bab8832 0x2ebe31286e8975b 0x1f325d8c6670cb1 0x2ece3428a6194c2) (w 0x1c7a39fc73f0f65 0xb341894bb58d66 0x1cfe39f881a976f 0xfac3914bb98832))) (q (q (w 0x199c38f4bbb8d66 0x1b3c3668928977b 0x1b2c36485f4977f 0x1b5436c85f49783) (w 0x29be53783029787 0xe4a5e2c5350d8d 0x2f2620a8bc795d6 0xc4a5dac65f1769)) (q (w 0xc4a5e5c2ed05e6 0xc414a4bcd8556 0x2f3e18983170556 0x1c82402cba31009) (w 0xdd41ad4ba38d66 0x2f4636a87230d62 0x19da5e9c4e9097d 0x55c0094bd58d16))))))) (q (q (q (q (q (q (w 0x18cc3474bd782b6 0x2f6e29c872497b3 0x178a5eec6b30dcd 0x3045a44bdf89da) (w 0x2f45414be1817a 0x2f8e35f87229507 0x2f9623484670579 0x2f9e48d831f10bd)) (q (w 0x2f9a5f4c2fd0642 0x2bec40b4be793de 0x2fb622284be97d7 0x12f25f7c82f1005) (w 0x29143e64bf18182 0x9b41a14a458dce 0x1a4c15b864497e7 0x14d42194bf58d1e))) (q (q (w 0x15c42bb843297ef 0x2fee11985e897f3 0x10ca5fec5890865 0x20ac5ee4bff88ca) (w 0x30062b186e697bb 0xd061a08267067d 0xe52601c34507d1 0x2b92402c611100a)) (q (w 0x3042604ae589ce 0x301e27684b8980b 0x4a3c9cb010f25 0x1cf41c9486b90d6) (w 0x145ba87ba9603 0x9840094b75884e 0x302627c843284c3 0x802605c46d0865)))) (q (q (q (w 0x127c2f34c0d8146 0x10a421785950bd6 0x30461ab83e8981f 0x304e2f4846b0bcd) (w 0x80260ac5350e3d 0x103260bc0a30472 0x17ca60cc71b0706 0x12c21945f38c02)) (q (w 0x2c8c2ec404b84d6 0x307626e85dc9837 0x27dc60fc7f7103d 0x1b4c48647d38fa6) (w 0x1b5448281471843 0x21b448786ff123a 0x308e09c81ff046e 0x2f241d786c9123d))) (q (q (w 0x1014482888f0442 0x21241a2835707d6 0xb4460b83e907ca 0x1c0c48c86ff123a) (w 0x308e61186f91242 0x1ba2612c237163d 0x153c48b891f0c16 0x2b5c2aa86d10d92)) (q (w 0x1be437f8921123a 0x157c2ec4c27922a 0xe4c57584189853 0x30ae482891f172e) (w 0x2414616c08f1095 0x30c63918920985f 0x1a7439ac73504bd 0x2bdc2a64c3386ce))))) (q (q (q (q (w 0xba452a4c3583de 0x30e60a081ee986f 0x17d636986d70be9 0x30ee23c847d16e9) (w 0x30f61c98aff03e5 0x105261fc3f90829 0x8fc2824ae995d2 0x10bc21585e30bce)) (q (w 0x310e59b85d69883 0x1772622c6310d29 0x1f5a623c54f161a 0x137e26f8427154e) (w 0x1f5e287850b16e9 0x2a9e2c585850865 0x1ba418c86230d29 0x2ff2624c3bb0832))) (q (q (w 0x13cc6044bfd8b06 0xde41c183e09813 0x28f651e85dc9897 0x1ba2626c1a303dd) (w 0x28d6312856d146a 0x12f25e6cbcd062d 0x13a627c07100d2 0x8d410142b98572)) (q (w 0x307e60f87f498a3 0x13741168c1d13ee 0x135c33f4c539092 0x1be44874c558c4e) (w 0x3166383890698af 0x1aec62dc6f91241 0x28c11a81fa98bb 0x2cde59b84ac98bf)))) (q (q (q (w 0x2bbc3f04c618bba 0x2122577c54f0726 0x16842a84c63845a 0x20743b487df03ea) (w 0xf8c4834c658fa2 0x31a61a2839298cf 0x7bc635caff0725 0x1be4333892098db)) (q (w 0x31c62d0854c98df 0x20fc3b687db03de 0x1db63fc87ef0f72 0x7ba639c3e9120d) (w 0x2be40f74c75947a 0x16fc62d4af982a6 0x31e626485dc98ef 0x31ee3fe85ef0c19))) (q (q (w 0x248263ecc6f0a0d 0x320635d8c7f98ae 0x320e54682f105a5 0x2484642c405111d) (w 0x30c4643c5ad0b5e 0x65a618c5a70b5a 0x1f0c2134c89826a 0x183452586e88f87)) (q (w 0x322e48b891b0c4a 0x322a3cfca490f3d 0x130c2ed4a49972e 0x323e5cb8392991b) (w 0x320a54dca9b0c19 0x320e356865d00d6 0x30c03483e918b1 0x15342cc85d69923)))))) (q (q (q (q (q (w 0x1da43ef87f303ea 0x189433f881b103a 0x54c64884f11236 0x22448b865f1162) (w 0x2c463e45998986 0x320c35886510b32 0x2d7462e86d5120a 0x243421788d30ba2)) (q (w 0x247c22884b90982 0x54c64745998d92 0x197263ec9051162 0x1aec351867b05e2) (w 0x81c6134c8f885e 0x31f40a9838b03e6 0xe2e48280891162 0x8dc0ca82b90325))) (q (q (w 0x15542b1886d025e 0x1ba2097cb970dd2 0x21b42b182b98762 0x2dc009812f17ae) (w 0x1ac42f6860f0716 0x1b546418905191e 0x1da43d187df1002 0x205c40e883f1062)) (q (w 0x246c312867f1036 0x16644888c0709de 0x12e426186c9123e 0x1b4c48684510982) (w 0x245c32f891511a6 0x1334515412f921e 0x8ac623438b8c4a 0x133454d4599828e)))) (q (q (q (w 0x1fdc3f04a2b8c4a 0x28ec38586b697af 0x20dc418867b1046 0x19743fd881d05e2) (w 0xea42f685ef1036 0x13341c58a2b0cfe 0x2344484891b0c4a 0x197c32389151226)) (q (w 0x24146378519085e 0x10ec34b8b5d0daa 0x17921d4c91f121a 0x1344424824118ee) (w 0x20fc40b867f0986 0x1554312860d1002 0xd6c00682d28bcb 0x2b74391837507b2))) (q (q (w 0x1ac432e82f10cf6 0x301c2f68a48980f 0x309e217891511a6 0x804102823702e1) (w 0x31746378c2698fb 0xea4488891f0876 0x242c369890d0d92 0x1b5448b890f025e)) (q (w 0x2440a98b3e98bb 0x8dc26188491162 0x179c2f182070482 0x17b42f24b3f9216) (w 0x2454469891b180e 0x2cfa2f2c42f0cbe 0x15542b1886d18ee 0x244436a890518ba))))) (q (q (q (q (w 0x10ec364891f0752 0x4bc48586d3121a 0x1ba2097c917121e 0xe2c48543a9972e) (w 0x241c5468b970906 0x2484333891b0e0e 0x245c32f891118ae 0x243c364891f0daa)) (q (w 0x4bc3278c810d62 0x1e9e3dc87a68717 0x22c40a9820d1791 0x10146118b97111e) (w 0x1c1c4838a8d07b6 0x248456e872307d6 0x241448a838b0df2 0x1b2448f890d0daa))) (q (q (w 0x1ac41a286d3121e 0xe2e097864f1902 0x904139833f0579 0x19041ba81890316) (w 0x19bc391853f0bce 0x1be44908add0cce 0x2d742b1891110da 0x3204358838b0aaa)) (q (w 0x4bc3278915121e 0x243446986d5052e 0x4be364891f0da6 0x24440c4cb3f10d9) (w 0x62e2aa8b5d0ac6 0xcfe25e802f0971 0x2b426084351535 0x189419f84c30a0e)))) (q (q (q (w 0x242c21d8a2a8717 0xe2e488891b0716 0x175a29fc33f1215 0x14fa320c67f183e) (w 0x30c432084c3099a 0x17b432e82f105a6 0x234c48d838b0c4a 0x244400389170cbe)) (q (w 0x247c486842f18de 0x2d74487812f1902 0xe2e36986c91222 0x10d43fe85ef1491) (w 0x2b43e084bf0fda 0x13742698849084e 0x234448484c309ae 0x14fe48d86471226))) (q (q (w 0x16b46188bd11241 0x19023fec8d30b4e 0x197c48d853f0c4a 0x1ff4637853f922e) (w 0x2d741c5864f090a 0x146421786971222 0x247c36a8009000e 0x243c0978c810d92)) (q (w 0x31c40fa438b8da6 0x20743b487df0ffb 0x19fc458881b02a6 0x13042618089017a) (w 0x10d421d890b067e 0x197c48d8c270c4a 0x243436a8905122e 0x4bc64086c9123e)))))))) (q (q (q (q (q (q (q (w 0x28ae1c586d3121e 0x28aa524c4ed067d 0x31ca515c90f18de 0x22c40fa819d035a) (w 0x151c2608089017a 0x1da4400860d086a 0x206c40b881d107e 0x189419f84c30cfe)) (q (w 0x242c21d85e48a8f 0x17b435686510a8e 0x2454469891b180e 0x1b5448b842f0cbe) (w 0xe2c487812f1902 0x2434515856310da 0x31bc364891f0da6 0x10c07a4547921e))) (q (q (w 0xc645f384c3015a 0x1ec440c84130cfe 0x21c374882d105e 0x1c8c1f58405172e) (w 0x24843378add04e6 0x2454469835318ae 0x179648d80070cbe 0xdd433d8add0e45)) (q (w 0x18942f2835b04da 0x245c48a88d31236 0x1b542178c6f0012 0xd6e48786c9123e) (w 0x30aa2f2c2371505 0x28ae103824117ce 0x24545158adb18b5 0x1794458815318de)))) (q (q (q (w 0xd141ad856310da 0x151c32784850d62 0x1c217890f0716 0x1b4c48686d5120a) (w 0x4bc64086c9123e 0x15542b18188825f 0x4be368812e8313 0xd6e42480b11161)) (q (w 0xe2e25c833f08a1 0x17622a3c4cd0d05 0x19b462d45e58aaa 0x243c48a812f0866) (w 0x19fc5f5854a825f 0x242a515c4cd0876 0x246c3128a2b0a7e 0x7ba54dc65f122e))) (q (q (w 0xeec3744b3f82a6 0x20dc3dd4bd19056 0x1ad42f784270ff6 0x19fc51d860d0996) (w 0x1fdc40b882b100e 0x152c3ed87e1107e 0x31fa265c43b0c4a 0x1fb441246b58cce)) (q (w 0x1eee21386b70f82 0x1b8c37484d306d6 0x205c4158c550cfe 0x189430647e18c4a) (w 0x1f74514867e97d7 0x10ec265854b098e 0x1efc21344cb8c4a 0x10ec0c584ca8f7f))))) (q (q (q (q (w 0x12841c589211216 0x242424d866d094a 0x197c323891311a2 0x246c48f890d122e) (w 0x16b454d80128317 0x19bc32e89210906 0x317a265c8d305e2 0x14fc62980131656)) (q (w 0x21b445889071862 0x4e40a381530e0e 0x1f8441f87db0a9a 0x242c265867b0e16) (w 0x234c4848b5d1456 0x241432f89151226 0x247c48d8625121a 0x9044f744cb922e))) (q (q (w 0x1ba42b1886d0832 0x20743d98831172e 0x81c261867f1036 0x132c48885e70bc6) (w 0x144c295852d121e 0x18940c584330a32 0x197c34b89151236 0x4bc35586a50a12)) (q (w 0x1b5448286d1122e 0x1b2448f86d3121a 0x1ae438f412f8d6a 0x132e240838a8317) (w 0x31ea289c43315ca 0x1f5c39b86270fda 0x11f4287801d000a 0x27c4258854b0a9e)))) (q (q (q (w 0x20fc40387cd0fb6 0x175c3fa87ef0fee 0x21b229fc4cd0876 0x175a313c54f0282) (w 0x109a355c54f161a 0x16b448746b58f82 0x175c2cd89f08f83 0x20fc41787ef0f9e)) (q (w 0x1f5e26688011006 0x10523eec2e30cc9 0x8b41ad47e1972e 0x3214483435b8432) (w 0x12ba400c1ad034a 0x30ea401c5db0b36 0x18a4010850f0a16 0x183430984ad0a96))) (q (q (w 0x20fc40387cd0fb6 0x1aac3fa87ef0fee 0x7c2314c43b0bae 0x1f363e8881d0ed2) (w 0xe4a3e8c0910962 0x1cc24247db82a6 0x105240dc6590cae 0x1c7a469c6e91446)) (q (w 0x2a6e35d8a298b7e 0x2cae4878a2918b5 0x169c2d6871f1241 0x23444848629180f) (w 0x309e4878c239226 0x1a12595c12f1655 0x14cc2f54c2b8986 0x17b46114c318bd2)))))) (q (q (q (q (q (w 0x2e5c11288d29847 0x1c7c2e483eb111e 0x189437c89210e42 0x1b5448b812f1236) (w 0x2cac4888b5d123e 0x206a629c6d30d92 0x1a42611c90b1846 0x1ba418c8c558c46)) (q (w 0x20cc5cb822d0832 0x175c3fa87f70f6a 0x13c442485ad0feb 0x243421784c31846) (w 0x314c48a8bf5122e 0x2cac48886d316ba 0x4bc36a86c9123e 0x1c7c2d387f48fef))) (q (q (w 0x13c442487f71242 0x314c5fa84c31846 0x1b5448b812f122a 0x2d74217891f121a) (w 0x1b4c3648b2b1222 0x170c62d47f5921e 0x245c485843b0312 0x2cae56e871e8fef)) (q (w 0x308e48a812f18fe 0xe2c24f871f18b5 0x301c29f890b0902 0x191c48988d11212) (w 0x245c48d8489121a 0x17b46134c53921e 0x138c24b890b0cae 0x2d746298bf50986)))) (q (q (q (w 0x1fd42198c231222 0x245c0978697122a 0x1b2448f86d3121a 0x245c27789f68feb) (w 0x12b2611c4c31236 0x308c4858c278876 0x20b441787cf1032 0x178c2618b970dca)) (q (w 0x189435985350a72 0x1d8a611c9171236 0x22c4424883f0122 0x28ec11b82411056) (w 0x10ec3fb82070b2a 0x242c48785e90bc6 0x10cc2898499092e 0x245c48a891b1846))) (q (q (w 0x247c48686d5120a 0x195c23b86b30d92 0x4bc36987f50d46 0x62452284ac8ec7) (w 0x14e4485843b172e 0x2fd42618c0909da 0x241448b89150ec6 0x1b2448f890d0daa)) (q (w 0x1a8c32b84770d66 0x62609786d30fea 0x10ca3b1c43b13e1 0x242c24087f79902) (w 0x20b441787cf0ec6 0x11dc35989151476 0x2fd424b87f6905b 0x24445ae882d1236))))) (q (q (q (q (w 0x1fd435186570312 0x243448b812f122a 0x1b4436986c9123e 0x626318868e825f) (w 0x7c23facafd0a95 0x10d425847f78122 0x20fe1d68418905b 0x17ca522c1171699)) (q (w 0x94414b45f384ae 0x1b1e30386c6852f 0xd722fbc2570bed 0x94c169435d84aa) (w 0xb5612982d485a7 0x1b1214ac2510529 0x181433b46c58c0e 0x190e30186428cef))) (q (q (w 0x191233dc6050cf5 0x2dc5f046458c06 0x2f163038bc4969b 0x2f0a5e0c2571781) (w 0x95c2fa4bc384ae 0x18b62fd862c8beb 0x11fa35bc5ff0d6d 0x92c160447f883e)) (q (w 0x18be2fd862e8583 0x9fa1a6c24d0699 0x1084288427f8492 0xa0e12482828a23) (w 0x1102140c2490501 0x107421f4441883a 0x17be12785ee887f 0x2f3a5eac60517a9)))) (q (q (q (w 0x17046204b939726 0x2f862ff8c32979f 0x30ea5adc25716b5 0x157c2cc4c23883e) (w 0x18a62ae86288b33 0x1239bc7370009 0x1cbc00247398e72 0x1cc639880048e5f)) (q (w 0x97a002c7330009 0x1dc412f47338ede 0x1dc63b9825e8edf 0x97a3b9c77504bd) (w 0x1e741b8425f8eee 0x109e3de842686e3 0x1d82384c83b0e11 0x20bc3ad4761907a))) (q (q (w 0xdc641783708eb7 0x1d5a3a9c81d0ea5 0x1ee43ae47578f72 0x1dd641b87fa8ebb) (w 0x1dea3bbc8370f89 0x20dc3c1477b906e 0x1e7641c880e8f07 0x1dba397c8390e5d)) (q (w 0x20e4213476f9072 0x1cc64148730884f 0x1efa3b8c8290ee1 0x20543a347b99052) (w 0x1640a80048e8f 0x1d223b9c8150ee5 0x1fb43a647498fda 0x1d663f687588e9b))))))) (q (q (q (q (q (q (w 0x1cda3dec7ed0f8d 0x1fb435a47378fda 0x1d2e3d5874a8d6b 0x1e223c0c7ab0f01) (w 0x1eac3cd47898f56 0x1ce63d587388f37 0x4a128c2510025 0x95c009426584ca)) (q (w 0x94e129801284af 0x4a12ac2550025 0x2374009426384c6 0x1efe45780128f57) (w 0x4a3e2c8ef0025 0x23dc00947c791f6 0x1fee44680128fdb 0x4a407c8ff0025))) (q (q (w 0x211c009481591e6 0x2e00582728027 0x9ca007c00f04e5 0x108c2f740118022) (w 0x18042fb42738bf2 0x17de2508bd48bdf 0x2d6a2fcc24d17c1 0x156435a481d80de)) (q (w 0x1fd451d48298ac2 0x20be01a82508feb 0x1a5241bc47b184d 0x19e417b82670c8a) (w 0x2464381890e9073 0x95241ec12f1077 0x1052423c00f0016 0x1294349488d87da)))) (q (q (q (w 0x23760158170915f 0xf8a477c06f05a9 0xbb416a48f3837e 0x1a0a47bc3e907c6) (w 0x23fe20b88fb8e7e 0x15325adc7370f31 0x2cfa5eac6e715fa 0x19c45fa4be1834a)) (q (w 0x12e40368486984f 0x1c0c48c4c33897e 0x1a5417b86789877 0xbe433b4c418d1e) (w 0x315e5148c538e46 0x1cea62dc1b507c5 0x18c0f243f787ee 0x1a0a62ec1b30402))) (q (q (w 0x31c62688c6f96b2 0x171427a823f0bd1 0x31de03582d498e7 0x1064511ca230dd1) (w 0x1a3c18c862318f7 0x2c5a44c818d26 0x12ba641c00f0022 0x240e047cd8f9a)) (q (w 0x24426887cc990b 0x32460d28c38991f 0x243a5eac14717a9 0x20f4649c91d0dfe) (w 0x1c22884be992b 0xe2c2438c9780da 0x326e20287229933 0x153264ec65f0e49))))) (q (q (q (q (w 0xb41284c9f828e 0x2f561d88bd49943 0x10f621e84371845 0x1b9a611c6671035) (w 0x20ac651c4151776 0x1f8c57d87b7194b 0x1dbc405862c994f 0x202e05482028c5b)) (q (w 0x80a654c2111871 0x314c38f4cab8272 0x32b60ce8b3e98a7 0x1a12657c66b0d21) (w 0x1c92658c4190e7e 0xe0c3634cb38706 0x7fc0c181e48707 0x1c7c1c18724996b))) (q (q (w 0x32de24c86568707 0xc6427b8c63082d 0x295a65cc6910d1e 0x13dc3da8849157a) (w 0x320a52bc68f1972 0x130c52b4c83922a 0x102464186350d1e 0x301c39286bd07d6)) (q (w 0x16bc44785a70ce2 0x301e1128c1a94af 0x1c9265cc2f31905 0x152a65dc5a7190e) (w 0x172c2194b0d961a 0x80c4584cbd8b92 0x14cc60a4cbf8432 0x1a3a660c383182b)))) (q (q (q (w 0x1a42661c46708c6 0x195a662c69308da 0xdac35b4cc78be2 0x1ce2664c6e30dd2) (w 0x12c4256805d003a 0x153c085851080bb 0x1743ec4ccb8a96 0x152c2a7810b0a22)) (q (w 0x1a1424987dc80bb 0x2032085c6250cfe 0x2afc2ec47dd8e76 0x28ea666c415101b) (w 0x1b1a667c54b0d36 0x11dc2574cd186f2 0x335634d854c99a7 0xb5266bc70f0829))) (q (q (w 0x2f2266cc3e90806 0x1a8c32c4cdb82a6 0x1af431e8cb899bb 0x2ef45528725198a) (w 0x130c266891b0cce 0x337e31e868e9973 0x18a448b4ce197ea 0x32e440d86d10bda)) (q (w 0x242448986671976 0x10a448784ab11a2 0x175c5198cc89973 0x1be437f85970a16) (w 0x1c9c64385d69977 0x2bd4359865f0fe2 0x32ec2a587f51456 0x183413987751046)))))) (q (q (q (q (q (w 0x245c21d86250fae 0x32e448d84cd0da2 0x24743838907025e 0x246437c89210dfe) (w 0x2d7448f890f0e06 0x1a8c39047d7921a 0x1fd625586671036 0x245c29f84790ec5)) (q (w 0x175c3f78b350da2 0x10143fa891b099a 0x4bc214842b0b9a 0x174446889091226) (w 0x1c1c4838b5d121a 0x1be449086ff123a 0x169c48787031232 0x1b4448b453f8fae))) (q (q (w 0xd723fac43b0faf 0x28ae1f2882386ea 0x10946644c8787d2 0x1cec409882713da) (w 0x1ba417182a106d6 0x2d6451086851476 0x175c32087f30fe2 0x1e840f742e38c4a)) (q (w 0x11ac2388aa486d7 0x24141d88392884b 0x3322320c34506ae 0x1ad440c88251442) (w 0xb8c2d585a90216 0x289420a42e38c4a 0x1bfc369891c9027 0x106229fc53f121e)))) (q (q (q (w 0x6e41f248198f5a 0x17a265dc2d11973 0x162c3134ce39812 0xa6c39d46278aaa) (w 0x245c21d854e99cb 0x1b5448286d1028e 0x194632886b099cf 0x2e7a674c4251589)) (q (w 0x2a9440d8ceb8c66 0x33a461d4ced8cce 0x2444649883d121e 0x2e5a677cc7f0a7e) (w 0x20843db84190daa 0x21244fb89ef0442 0x130c27d86d1122e 0x20f460985c7111e))) (q (q (w 0x51413f4cf19236 0x18443c08329028e 0x27ec3ff84190a9e 0x20ac13987b715f6) (w 0xeec3748c8b106a 0x246c48b8625043a 0x1b4448b843b028b 0x15dc2c5890d10da)) (q (w 0x1c0c67885eb0aaa 0x171c4478697123e 0x324c41e8c13121e 0x33bc63f853f1222) (w 0x66c089813684ff 0x158c0a241138332 0x1af42018c82828b 0x2a945de87250c7a))))) (q (q (q (q (w 0x1c0c48389190cce 0x13e463f890f0e0e 0x14fc4888c93107a 0x2eee5dd84148f03) (w 0x8dc447814510d9 0x1f4c25841458466 0x10ec0a288b10122 0x247c32386d1122e)) (q (w 0x1e0448d827f0d2e 0x20f427d88490986 0x51629f89111926 0x69426887f50fa1) (w 0x8f4120888f1092 0x81c649853f1222 0x5142f147d184fe 0x244448787031232))) (q (q (w 0x5166498c210a7e 0x2d643738bb50d05 0x10643d887b31442 0x21244f784d10776) (w 0x2f423e9c2070472 0x189421d862715f6 0x246c2aa87d31162 0x247c63f827f0f02)) (q (w 0x162c4368577121a 0x2444649883d028a 0x51664987d70a7e 0x339a313c6671901) (w 0x2f9c20c87ad15f6 0x81c64985630c4e 0x243c38189190bbe 0xeec11c8c7f028a)))) (q (q (q (w 0x9fc11b886d123e 0x324c610853f1222 0xc645cb84188f03 0x27fc34986d50f5a) (w 0x212448d87f70cce 0x324c48f82410fa2 0x246413f85df040e 0x1e0445881a50e06)) (q (w 0x51448785c7111e 0x1f4663f853f1222 0x1d9c57a87f50a9d 0x21b42b181411872) (w 0x81c649891f0fa2 0x1e0445881a504fe 0x51448785c7111e 0x51663f853f1222))) (q (q (w 0x308213fc73b104d 0x10ca0a2cc93028a 0x175a29fc57d0ae6 0x10ca2b9c5b50aae) (w 0x27ca2bec58f0b0e 0x1a3a3c0c533093e 0x19b421947d18cd2 0x19bc20187248fa7)) (q (w 0x1b041ff87228faf 0xf9408f835c8feb 0x188c308491987c2 0x3086204872497a3) (w 0xbac19d4ce78cde 0x32562158c9499df 0x1d02678cc091549 0x10246414cf38986))))))))) (q (q (q (q (q (q (q (q (w 0xfbc60d4c83880e 0x33d6261869487df 0x17723e8cc090fa1 0x2040784cf7957e) (w 0x33ee339872099f3 0x5160a286c91925 0x80267ec7750e65 0xe2a67fc0b10462)) (q (w 0x10ca680c4b908ca 0x29c5a44d038902 0x157c64f4b49815a 0xcc0148196993f) (w 0x307c3414d0588a2 0xe0a684c5db1a0f 0x1762685c4330cda 0x10ac2e64a339466))) (q (q (w 0xc94194873a9a1b 0x22c40ce81f09a1f 0x344e0a981f29a23 0x32fe1038139197d) (w 0x12f268ac0890979 0x120450c4d178906 0x183c011843e9433 0x10fe24d868e8047)) (q (w 0x2e6268cc4810971 0x10a426544e389c6 0x1ccc086872a8997 0x109460a84329733) (w 0x286c3fc4d1b8cce 0x20e624d88389a3b 0x2fd221fc43f1881 0xd641f448399072)))) (q (q (q (w 0x22c40a987fc9a3f 0x1ff604480b1121e 0x12fc65f84350a9d 0x2bec55e85d90ffa) (w 0x20d4415883314ce 0x13744248b970dd2 0x24140a2890b0986 0x1b4c5ae890d0daa)) (q (w 0x1b4448b891b0c4a 0xea2690c6c9123e 0x175c1d4c7f11442 0x1b5448d86251a42) (w 0x1b4c5ae86d1122e 0x1762690c6c9123e 0x1a3c1ad86230752 0x4bc66184e9097e))) (q (q (w 0x1b4c5ae86d50cce 0x1f821d4c6c9123e 0xea441d47e187d6 0x31fc0a2890b1a42) (w 0x20921d4c9111926 0x6b4633483b8d6a 0x1772633c19d1002 0x15742ee4d21983e)) (q (w 0x349621a8b6a9a47 0xea448887c11241 0x24141aa8c668f83 0x7c45438aa3120e) (w 0x4b411d81e69243 0x24840f8886d1002 0x344404480b11162 0x20060448b490162))))) (q (q (q (q (w 0x248621786710705 0x1832543c4a10865 0x13a455240238046 0x1c94641812f0c7a) (w 0x16bc44785a70cce 0x10d440084be9547 0x2e5c41a8c8b14ce 0x209442482731992)) (q (w 0x1ad426184dd0eea 0x114c31282e31636 0x1b240978917123e 0x2a8c48d86d50da2) (w 0x234448489130c8e 0x1c2c2d381451216 0x16ac3e08c930d2e 0x243c2d7888f0b52))) (q (q (w 0x2fd2097c9110752 0x62e21986710316 0x62c64b842f090d 0x30ea0c5c6d30716) (w 0x2d72097c90f025e 0x244409786d30d92 0x307c342412f9926 0x200626e8c1d05c7)) (q (w 0x1532468c447097d 0x32fc2a649138a1a 0x3cc15a8c8296bb 0x313c03f81e901ee) (w 0x165c3fe8b5c98cf 0x20d44158a6715f6 0x247c3128b970dd2 0x1b4c3648905121a)))) (q (q (q (w 0xea409785d50daa 0x245c0a2890b1222 0x324c631891b0da2 0x1ff6488890f025e) (w 0x24542148a570315 0x62e4878aa30b4e 0xd6c25e8c67090d 0x13c46498aa30316)) (q (w 0x223c3fe822d1092 0x514485890f0b5e 0x4bc2ea82070b4e 0x4be3e089110752) (w 0x7fa0c5ca8d07c5 0x51c1ca435b82ce 0x175656e8d0a8753 0x30ca3e0c4651865))) (q (q (w 0x1ff62148465084a 0x21b42c483bb123d 0x223a52bc83d0b16 0xf8c3f084050436) (w 0x2c45a681bb1092 0x15342d081f51162 0x1b5448281470c82 0x1e9c57d8707120e)) (q (w 0x20d441587b714ce 0x245c3128a570dd2 0x2b9425f80890da2 0x24540a2890b192a) (w 0x155448d8c7f121e 0x15dc486891f08ca 0x20f42c5886d0b12 0x1942320c12f1926)))))) (q (q (q (q (q (w 0x1c8416881bf0242 0xd1435983e107c6 0x1eb41c986e50fc2 0x1d9c4ff873d1442) (w 0x243c4588be102a6 0x31ea328c905111e 0x8e443689ef0ac6 0x245c3128651046e)) (q (w 0x1b2448f8b970da2 0x243438389070daa 0x246c649890f0da6 0x178c2e385eb040e) (w 0x245464a8ae50c82 0x31fc09781451216 0x1f02320c90f1876 0x31623e0c4291a36))) (q (q (w 0x189a328c90f0ca2 0x194411b886d0ac6 0x17ac10386d5172e 0x243431185e30b8e) (w 0x247c57287c10da6 0x245464a8cf10c72 0x242c6498641107a 0x30ec63f812f028a)) (q (w 0x162456e412f921e 0x30f20a2c5eb0bd2 0x1af43904627827e 0x1c7c377868e8c83) (w 0x341c60e46518ce2 0x17b430746ef89ba 0x24f437c892a8f83 0x20f6383892a8fc3)))) (q (q (q (w 0x101444848499246 0x21b62d685af127a 0xfba447c7031269 0x6c458243ef8b5a) (w 0x242e15f8302920f 0x24f2487c1bb1091 0x16f460d49158df2 0xb3468f491787f2)) (q (w 0x24ea48dc9351272 0x1bfc495491f8776 0xfa2551c93914af 0x1bc1294b4d859a) (w 0x241e0d9890696bb 0xfa25cbc2211121 0x1c0c4954c3b85a2 0x1bdc49a4c59926a))) (q (q (w 0x15b41dd8ccc98c7 0x31fe3c5830298cf 0x320e0d481ab0e6d 0x2b2e2ed8acb0b49) (w 0x322e2e285c10865 0x324e1f2837507d1 0x24c4008800f1609 0x32fe2df8724992b)) (q (w 0x3252683c4cf1095 0x10143924c958016 0x344605583149a17 0xc4a693c2cd07c9) (w 0x2e42604d29865e 0x14ae29585149a57 0x34b65e68295062d 0xc5a697c3750e45))))) (q (q (q (q (w 0x8cc1004d31806a 0x30425f4d33836a 0x17cc35886dc9a6b 0x9fe13f86b68be7) (w 0x34de0de81bb1609 0x197432c849b0909 0x20ee41d8cc89a73 0x17a264ac9311929)) (q (w 0xd641f14cc989de 0x12fc24c8bfe9a77 0x6dc0f34bff897a 0x2efc49d4d3d880a) (w 0x31ea5dfc56d0abe 0xa5263dc3210c4a 0x292c308461f8c3e 0x34fe3128a4b8dd2))) (q (q (w 0xbcc6a0c2f70e49 0x351615882949a87 0xf82144c2890621 0x1a4a6a3c3e5023e) (w 0x2bc6834d4985e6 0x7c2482c905156e 0x14bc3634ab7834a 0x1bec35b452f8d4a)) (q (w 0xd9c3cc8825069a 0x12b4246867e8d4b 0x205c4038ac7098e 0x2b425f448d93f6) (w 0x9d41824d078896 0x353627484b89a97 0x1a0a6a7c37906b9 0xac12a4d518cbe)))) (q (q (q (w 0xcbc5a94d538236 0x1e4c1824d5584ce 0x2bb657684188f27 0x12fa6abc11b04a9) (w 0x35666028a6594ca 0x321a6adc2db16ed 0x94418b4c878596 0xeb45764d5d84a6)) (q (w 0x5b40b488e695db 0x358611588789abf 0xc7c4d784f110ad 0x9ec1824d638642) (w 0x359e0b481fe9acb 0x1c8c39084a50b99 0xe5c15f8c029ad3 0x1e0c3994d6b8602))) (q (q (w 0x35be1908aec9adb 0xc0241fc321107d 0x2b9c1c84d718f16 0xfac5c54d738f5a) (w 0x5ac0b38ab29aeb 0x336666c83e29aef 0x5c6003800d02e1 0x2f4a6bcc27b1355)) (q (w 0x119c25f4bd3888e 0x31062748c411af7 0x35f60ab815b11cd 0x1c926bfc0bd0899) (w 0x111456e4d818cea 0x1dc03c8b769b07 0x1e631c868e80ef 0x361632c849b0cb9))))))) (q (q (q (q (q (q (w 0x2112537c32114dd 0x21426c3c093013e 0x36266c388b9011e 0x362e4da86f91329) (w 0x25fc6c6c6f912dd 0x364621d84b09b1f 0x267a6c9c4d10d09 0x24b26cac9e50df2)) (q (w 0x54c2a64d799af2 0x366641f88769b2f 0x275a6cdc27b15d9 0x7fa6cec99b0df2) (w 0x4fc5a34d9f836a 0x81c07d8a889b43 0x36960a98c3c9b47 0x369e46786f91179))) (q (q (w 0x1f1a6d4c4cd095d 0x36ae4e2800f0016 0x252c007800b11b5 0x36be05d82029b5b) (w 0x1a46504db182b6 0x36b2650c3130622 0x6f41f24dad8022 0xf946a38ca09b67)) (q (w 0x2c00787be9b6b 0x36de46180111186 0x36e639085390d8d 0x1a4434a84a10cf1) (w 0x55c0dd82048cf3 0x36f651986e69b77 0x80c5d080c10525 0xdcc1cc83c69b7f)))) (q (q (q (w 0x2f0c69c4399855a 0x370e1bd83e09b83 0x371615982ad0621 0x100c3378db90fad) (w 0x371e11a880a9b73 0x24626e4c9fb0c1d 0x2f6c3634dcb8806 0x35563398d5497b7)) (q (w 0xb146e6c66f0cb1 0xb0c5e583e49b9f 0x370e1b98dc29ba3 0x25e2362cbdb0d89) (w 0x22aa5edc4cf09ba 0x23aa6e9c5ad0b5e 0x37564a381bd0376 0x2d4a6ebc2370405))) (q (q (w 0x21e2335c26f0cd6 0x1a526ecc9a30ada 0x16bc4494ddb9812 0x2cd42574ddd928e) (w 0x378633386909bbf 0x359a6f1c47b095d 0x128c0f54de58362 0x359a6f3c5c50bd2)) (q (w 0x2d40094d678376 0x8126f4c0bb015e 0xd741f14deb8176 0x355c06382049bdb) (w 0x226c2de89a49bdf 0x1ac1f24dd39ba6 0x37ce0de82011be3 0x354e1008d5307c5))))) (q (q (q (q (w 0x249a6fac6b90e41 0x37cc6a94df78876 0x6645bf81909aa7 0x19da5bfc15b008a) (w 0xffc1f04df9894a 0x37f608a81909bf7 0x17ca6ffc2cd1a71 0x10ac2e74e018da2)) (q (w 0x374c2d94e038852 0x374e7018c128b67 0x37e63908df90e45 0x19e618882cd0cf1) (w 0x36dc688c2871a21 0x381616182cb04a6 0xc4405580a504a1 0x1efa702ce050626))) (q (q (w 0xc3a703c0ab014a 0xc3e19882870156 0x13d627a84fb0865 0x3826199832f1b6d) (w 0x32f424f8add0b99 0x6401f4e0b8a72 0xacc348401988be 0x29c05687be9c1b)) (q (w 0x384626685da9c1f 0xc84709c6250d01 0xcdc19c8db69c2b 0x38663548b9e9c2f) (w 0x386e46586ff1179 0x12c422f801b007d 0x6e26780d50bba 0x117e3338cb31779)))) (q (q (q (w 0x32ce3908e0b0e49 0x231a318c6310d21 0xffc3904e0b8e06 0x382c45e4e1d8d82) (w 0x387e70e86671c17 0x388636486fd1195 0x1a5438b82b30de5 0x1624711c63b0d1e)) (q (w 0x1c2c4618add1676 0x1bf44634b3b8cfa 0x1e04713caa51c4b 0x2c1a714c63b1186) (w 0x176c27187f91b12 0x1bcc116827b0d7e 0x382415988451162 0x18ec46183191c2e))) (q (q (w 0x3892458c4c31166 0x38a471188b11bc2 0x1b2436588cb118a 0x169c59d88bf0d9e) (w 0x388446348b18c76 0x178a583c63b1bc2 0x389c4654b3b9812 0x10ec2cc88689b13)) (q (w 0x342c45c82450226 0x3624261868b09c6 0x1bcc35f8b3b117e 0x2c1c70b82b3056a) (w 0x1b24458863b1186 0x1b3445d86cf1166 0x3892122c6cb118a 0x232c12286ed177a)))))) (q (q (q (q (q (w 0x232a122c8b10d92 0x9146db45999c4a 0x199c39042459c3e 0x9161228a429163) (w 0x286a583c4fd0865 0x101c3914d898632 0x388656483049c3f 0x1c925eac56317a9)) (q (w 0x158c4384e238b4e 0x158c4374e2592aa 0x158c43d4e279276 0x157c4d94e298aba) (w 0x21da714ce29110e 0x1412715c9830ada 0x2642716c42b085e 0x277a714ce291c56))) (q (q (w 0x157c4d84e2b88f6 0x19dc3944e2f910a 0x13a33bc42f0b7e 0xb3c54f446f88de) (w 0x19425480848e53 0x1960f381eb0e4a 0x2a7e2148aa71589 0x3102718c6d11195)) (q (w 0x121c4fa4c418852 0xd441f14e338852 0x175c38886829c6b 0x38de59a87ef102e) (w 0x1f2a388c7110bad 0x38e623f82c10f12 0xc0c37c86fb00c2 0x198c38887f90e86)))) (q (q (q (w 0xb02330c6830cc2 0x1f2c3dc878904ba 0x1842dc847f0f92 0x1be437d85730bae) (w 0x207c3a18abd0606 0x107c21b86611042 0x133471b84af0962 0x211411688be84bb)) (q (w 0xb3462544379512 0x19866f38aa68ae7 0x249a331c66d0e49 0x21a388c937099a) (w 0x2fe42f5478980ce 0x2a26098819a8f93 0x17726f3c09f124d 0x8945684e37899a))) (q (q (w 0x15f41e18a889c77 0x55c0ad8b049c7b 0x2f063008bc09c7f 0x17d25e1c6011785) (w 0xbdc2fb45f58c02 0x2d260598b488bef 0x187a0b7c16f1aed 0xa7c00c461f806a)) (q (w 0xa7e0588e0e8033 0x211a6bbc15d1c7d 0x1a7435248478022 0x1e627480788d4b) (w 0x35526e3c15b1b8d 0x180440e4d5584de 0x8261048c90903b 0x36e23fec46b0ff9))))) (q (q (q (q (w 0x14cc5ff4c9184da 0x245e112891697ff 0x2dfa335c2670cd5 0x9c471e4b7f84d2) (w 0x32400380ca9b73 0x32e3c08bfe8193 0x2dfa643c00d190d 0x10a46764b7f8012)) (q (w 0x319e1158c6699db 0x12c26acc0c11ab1 0x383e21d84cf0126 0x38f630e86ad173d) (w 0x121a668c6a719a1 0x252c6d64e3f80e2 0x32160038c849b5b 0x186601a86191a89))) (q (q (w 0x39064bf84cf10c9 0x390e42184cf112d 0x1212722c43b0c21 0x18143484e47892e) (w 0x10ec4eb4e498c06 0x38cc2284e4b92fe 0x1cb2727cd591c9b 0x5740ff4e5180e6)) (q (w 0x195c03982d29ca7 0x1f7431742d38cb2 0x1f7605e8bd28c5f 0x395642b84d112e1) (w 0x1efa549c0af1525 0x19ea72bc0bf0172 0x279a33dc6591b0a 0x357272cc9d30c4a)))) (q (q (q (w 0x444074e5b8022 0x39764e4800b001e 0x120e00384830e59 0x6fa72fc2cd1b69) (w 0xb141884e618232 0x399603480c49cc7 0x2408c82930745 0x19cc3628cfa9ccf)) (q (w 0x39ae1618db49cd3 0x2c007801104ad 0xd3c4234e6d8c02 0x94600882509cdf) (w 0x39c643084d112f5 0x2cb23d4c7730f51 0x188c3794d519aa2 0xf9403881be9ce7))) (q (q (w 0x389c4944e759a8e 0x39e60a08b889cef 0x2e7a73dc6250dc9 0x49c03b4e7d8522) (w 0x49e0e881cf024a 0x39fe0d0819f0e71 0xc4a740c28b0745 0x2d0c5cf4e83866a)) (q (w 0x3a1e05583169d0b 0x1efa744c4770cb5 0x1b143904e8b80d2 0x3a3e21d85509d1b) (w 0x3a2a748c35507c1 0x2ea45344e8b8056 0x19ec17b86589d27 0x3a5e312860e9d2b)))))))) (q (q (q (q (q (q (q (w 0x17274cc43b1171 0x51c5c7405d8876 0x39b274dc3b10ac6 0xf8a74ecdc31b8a) (w 0x2b8c2094e9f87fe 0x3c00588149d43 0x351a751c9bd0022 0x2c1294ea58586)) (q (w 0x2c46f4ea78022 0x25ce4b98011001e 0x3aa64ba827b124d 0x226a503ca070609) (w 0x25ea0d1c1ad0346 0x1bf44a74eab8126 0x4fc43b494f8e02 0x9ec4024ead82a6))) (q (q (w 0x4400588ea900b 0x88c0094eaf801e 0x87c4204eb18ff6 0x6b44454eb38446) (w 0x69444941a7834e 0x21bc0a089289d6b 0x26a47574ead9d5a 0x4400587c49d5f)) (q (w 0x36aa4dcc9b9001e 0x9ec5a84dab8022 0xc0c56484ae9d6f 0x24ec13d89d49593) (w 0x250c0a989229d73 0x28fa75dc6d30daa 0x12ca51fce11013e 0x3afe21d8ebd813e)))) (q (q (q (w 0x3852760c1530729 0x104a761c3211772 0x3b16190827b1ae2 0x1a6637286990c1d) (w 0x3b1e4d687031329 0x26525dccbb91b25 0x3732764c9b10dfe 0xc8420b4dcd8592)) (q (w 0x3b360a38aec9d97 0x3b3e1d682130829 0x26c2768c09f16a1 0x23c5a34ed38e02) (w 0x1e6c4134ed5863e 0x10ec23d89ce8f37 0xcf276bc4b1095e 0x17145534ed98566))) (q (q (w 0x3b6e2bd89871132 0x3dc07982b50679 0x21fc10988c481ef 0xeb45e3883e9dbb) (w 0x3b7e0578e82978f 0x2602556c2371559 0xa6452a4ee18e0e 0x3b8e4ff81ee94ab)) (q (w 0x7c2772c2870629 0x23c45d4ee7811e 0x3bae37c89809dd3 0x1bd44c74eed9326) (w 0xfce1f983f69ddf 0x36c41fbc1b31565 0xfde1fb82009de3 0x26026a9cd5303fd))))) (q (q (q (q (w 0x3bd64c78ef38dfe 0x2602687cd0f104d 0x16c1604ef78e06 0x3bbe77789929df3) (w 0x16d62dc85b50f85 0x3be61808ef90609 0x243263cc56918f1 0x7c1414efb8642)) (q (w 0x34ca141c3010606 0x3b844a14efd815e 0x3bfe37e898e9dc3 0x262a780c1b519fd) (w 0x6dc5594f038dee 0x1b9438a86809e0b 0x27360d889cc8e2b 0xa0e399877b0505))) (q (q (w 0x10623bdc0ad0899 0x2bc1004f079612 0x199624986649e13 0xc4a5a7c0a5169d) (w 0x6cc6064f0b8172 0x3c3e32984bc9e1b 0x3c46199832f1631 0x19a4789c4810cb5)) (q (w 0x3c5e0408b189e2b 0x13d278cc4ef0bd5 0x3c6e2f585e70b82 0x226478ecc73154e) (w 0x85c106898310a6 0x21dc4c382070432 0x17b45d34f1f8426 0x3c8e1958d929e43)))) (q (q (q (w 0x88443b89cd1131 0x2d44298ab3044e 0x3c9610380af0176 0x7ee0ab81b103f5) (w 0x2262793c275072d 0x89c11088771de2 0x81c10182010232 0x22418a4ef19e4a)) (q (w 0x27fc3f78e109e4b 0x3cae3648b089e53 0x1caa796c275152d 0x13845534f2f829e) (w 0x3cce31a8de09e63 0x1a0c2ed865f1c45 0x1ecc3da8b59157a 0x3cd63fb896c9c47))) (q (q (w 0x351279bc61f097d 0xf3c5804f39805a 0x2ad2580c1ef0ece 0x2ad60ff820102ae) (w 0x7ee0fd8db107ed 0x2ad405a81b11565 0x7ee1178db103f6 0x1c8a1fbc53703d5)) (q (w 0x161427a45378a6a 0x28d255ac5e70bd2 0x12942194f3b899a 0x2de25aac69316aa) (w 0x5247974b799442 0x3cf613986129e5f 0x17145728bfd0bd5 0x17145fe4f3f8b82)))))) (q (q (q (q (q (w 0x138a2e2c5e90bd6 0x1b244c74f418d7e 0x26c04a87369e87 0x3d1e35d87229e8b) (w 0x38527a4c6670d25 0x17a27a5ca2f102e 0x22ea7a6c23909fe 0x14cc5aa4f4f9d5a)) (q (w 0x3d46276869496ab 0xc0a7a9cadd0bcd 0x1f942b74f5594ea 0xbdc32d4427884e) (w 0x13dc583456f85d6 0xce419b8b188fcb 0xdfc1bd8720960f 0x3d662d789809eaf))) (q (q (w 0x2aca7adc4dd1c45 0x148c35b4f5d82b2 0x2f8a7afc6e50dd2 0x1cfc70a4be3997a) (w 0x3d866bd8bf48e7f 0x179a7b1c63d0865 0x90455a4f6597fa 0x3d9e1de8a88956b)) (q (w 0x3da618f80930605 0x3dae4ee86f713d5 0x3db637c86f71339 0x22427b7c3af0829) (w 0x1be44d14f71875e 0x1bd44d04f7393d6 0x1bfc4f44f758df2 0xd324f4cf75134a)))) (q (q (q (w 0x16b44d14b5b96b6 0x318c49e4f7793d6 0x3de63868ae898c7 0x20345d6c31f1759) (w 0x3dee37c88e6901b 0x215265cc2cb1971 0x3b027bec8650df2 0x133c4be4aff95fe)) (q (w 0x3dfe2ec85db0aba 0x6be398875f035d 0x1d7e0f98a75060d 0x26b27c0c6f513cd) (w 0x2fc18a4f838dee 0x3e1e0478b509f0b 0x7c206bc03f01ad 0x1bd41a64f899402))) (q (q (w 0x107421085509f17 0x3e3e166812e9f1b 0x2d6a7c8c315025d 0x4ba5adc24d021a) (w 0xc9c20c4f939942 0x2cfa7cbc3ab1f2b 0xfea635c15318d6 0x165c61a43fb8f52)) (q (w 0x30d605c8bcc8f53 0x2e727ccc08f1555 0x11c0cb4f9b8876 0x3e7e37a88ca9f3b) (w 0x3a1a7d0cdd1025d 0x2fc18b4e87859a 0x3e6618f8f989f47 0xfa418883451e4d))))) (q (q (q (q (w 0x3cf63ba8f3c9e4f 0x218a7d2c55d0bb1 0x3dfe7bf85d90aba 0x390e4548e431a45) (w 0x16f44f58e411a45 0x217a2decf7f1c86 0x2f6e5ed8851099a 0x176426e855d13c5)) (q (w 0x26c6414e438bb6 0x3dfe2ae89a29907 0x2f227c0cf8113d5 0x26927d3c3ad028e) (w 0x277e7b689df0e06 0x3db6161832d0625 0x2f1a7d4c0830865 0x379c4594fab828e))) (q (q (w 0x233c37b88c69bcf 0x2e5448f886e9f5b 0x3ab40a38868923f 0x1be44444faf8a82) (w 0x27c0f94fb190f2 0x3a9a7dac1411f67 0x1bf44d04ea7801e 0x19b4789499d933a)) (q (w 0x4400781be9e27 0x1bfc38189da9f6f 0x340e68186569f73 0x1bfc7dc8cbb0f8d) (w 0x1f4e3e98d029f77 0x3aba4cecfb91339 0x264a7dcc40307fe 0x1bfc4c74fbd8df2)))) (q (q (q (w 0x3f067978b1a9f7f 0x1c0c4c54fc3812a 0xed41fa825e9f8b 0xc8453884170772) (w 0x3f262788c809f8f 0x228a7e5c36716b5 0xce47a44fcd8e06 0x1bf44f04fcf89e2)) (q (w 0x36ae4e28daa9fa3 0x1bfc4cf4fd38dfa 0x1bfc4bd4fd593c2 0x1c0c4bb4fd792de) (w 0x24c5c54fd992de 0x1bfc4304fdb863e 0x218c1d7884a9fbb 0x3f8655f8bac9fbf))) (q (q (w 0x105c20a831f1fbd 0x31be63787689fc7 0x36427f2c6fd1271 0x151a7f3c7ef166a) (w 0x1bf44ec45478642 0x151c60f8e109fd3 0x45429e8136983f 0x3c0e78189929fd7)) (q (w 0x6fa281c49f0a05 0x2afc5384fed80d2 0x3a9c1f44fef9c22 0xa741fd4ff1908e) (w 0x12ba7f9c36905b6 0x299c59a81f10b46 0x267c38189d89feb 0x16ec2db87c29fef))))))) (q (q (q (q (q (q (w 0x3f367e6889a9ff3 0x258a7fdc3f10829 0x262a7fec95d0e06 0xc7c7be46fd8dfa) (w 0x400638188549fff 0x26527eecfdd10a9 0x1bec4d24a7d94fa 0x2152566cacd0e0e)) (q (w 0x281c30850038e0e 0x9ec7108d90a00b 0x15741d78ccc9c43 0x401e08885f8999b) (w 0x1b8e2ff85fb0dc5 0x40264c081531255 0x1cca805c4051f79 0x3b02806c72b054a))) (q (q (w 0xb8c2ed500f95d6 0x1ea62ce87a885c7 0x15f4272808301e5 0x864807841889cb) (w 0x3de63898f78a023 0x1db63b687a90bb1 0x229a3d4c4f11e91 0x6e478250138b5e)) (q (w 0x405626180f29e0b 0x6fa80bc08103d1 0x1f1a80cc0070012 0x4076473901b8dfe) (w 0x407e0078e6f1d3d 0x6ba4bbc6f712ed 0x1c1c4cc502180be 0x1c1c46d50239296)))) (q (q (q (w 0x6b449148db91ce 0x405e2049016a04b 0x409e098840703cd 0x40a60dc81b711d5) (w 0x2bae1c98aeb0825 0x210a815c07f01e5 0x1efa816c225045a 0x2bec02e502f82b2)) (q (w 0x9ec722405d966a 0x279437b89d89c8b 0xebc2ae86e893cb 0x40ce7e28980a063) (w 0x32ca81ac43b0c25 0x37847a4866708da 0x10041fe8db6a06f 0x40ee3c081e4a073))) (q (q (w 0x40f620b8abf1c21 0x22a281fc3fd1631 0xebc4d14f719ee2 0x249c1d7897ca083) (w 0x32541d78e5ca087 0x411e1d28feea08b 0x240e48186f91331 0x412620484071b59)) (q (w 0x225a62fc1b318bd 0x188c3e0504b844a 0x413617b80f08f83 0xe5a827c6f91369) (w 0x414e1f09051868a 0xadc82ac2eb1d4d 0x254c38289daa0af 0x1bf44c74705929e))))) (q (q (q (q (w 0x16bc3d08ab68dfb 0x416638189a2929f 0x1c0c4cd505b93ba 0x1d2c00d505d939e) (w 0x54c49c401b9ff2 0x1bfc3838952a0bf 0x251438089a092a7 0x8ac434506192a6)) (q (w 0x1c1c43850638432 0x1bfc442506590f2 0x157c3b6506790f2 0x2c473476d8282) (w 0x28f2834c011001e 0x10ec4e84a3d899a 0x21d42b6897ca0d7 0x41a64cc9068a0db))) (q (q (w 0x210a837c56d12a9 0x8a675988670452 0x264a759d06f10e1 0x2842837c8890abe) (w 0x17642ed906d099a 0x24c42a4a118ba2 0xc8c182507192de 0x41ce4cf885520e2)) (q (w 0x87e441821f1149 0xaf2169c66705a5 0x133c43050758c76 0xfac0f3507792f6) (w 0x1fbc2678ddea0f3 0x3c00582509bbf 0x2504383896e84a3 0x37766ee8944a0f7)))) (q (q (q (w 0x189426e83230d09 0xa4e01a8292a0fb 0x226a400c3231001 0xc0a626cc4d1426) (w 0x1bd44c94aa19542 0x3aae7558860a0ff 0x38fa840c0b70409 0xe147f54e3f8932)) (q (w 0x395e0608e56870b 0x3eba745c1f91d15 0x10148244faf8712 0x3c361188f0c9fd7) (w 0x285a3e8c4310fa1 0x39245a94a178236 0x315e2df8c5696a7 0x39a2317c5fb0c5d))) (q (q (w 0x47c7334e6984da 0x19962fe86649ccf 0x254a78ec23b1e39 0x85c7cc4fbb9f76) (w 0x3b5610b8ed49f33 0x49a41dc6e31075 0x46474541278436 0x10b62168a9e9d17)) (q (w 0x2d5254fc6bb18ad 0x83c4a74b559c92 0x253e26784ae841f 0x59e0b5816704a5) (w 0x210a62bce13133d 0x3a9a824c8550b5e 0x127c5fa508385e2 0x1c8429c85cd0852)))))) (q (q (q (q (q (w 0x2152842c2710e4a 0xbac16a508789ba 0x3a6674c88c4a113 0x3642801d0031099) (w 0x30c42ca508b9586 0x303c282908d8bd6 0x42467128942a11f 0xfde2e083f70bcd)) (q (w 0x22f442a821110f1 0x424e1058ab68423 0x21844d088a7011e 0x161467150959196) (w 0x10ec4cd50978bce 0x3642489c54f1226 0x3e344ad509989a2 0x262c2b188809f1b))) (q (q (w 0x42761428b26a137 0x23ce1d1815911e5 0x250e4a1855d128d 0x427e4c4856310fd) (w 0x11be2f5846f0335 0x264a26dc4db0d69 0x136a850c9b50aba 0x315c4d144d589aa)) (q (w 0x315e56e872489b7 0x36b4851c7011b55 0x3b4e7698946a14b 0x26ba380c70112a1) (w 0x429e4f1898d0aba 0x268a854c94312a9 0xb0c75350ab8b5e 0x1ca632f8728a15b)))) (q (q (q (w 0xd6a857c3bb18f5 0x8b46f450b18376 0x6f4115886a9bd3 0x418c1038de90402) (w 0x42c610390632162 0x27a2859c22b10e1 0x1bec4a250b58daa 0x37a410150b78df2)) (q (w 0x2c7a85cc20702ba 0x2c7c85c50bb846a 0x1c3460d50b9840e 0x2bc62850bd8e1e) (w 0xf94201901ea17f 0x430e85c90b0a183 0x407a7cec3c11f39 0x274a80fd0c1058e))) (q (q (w 0x31ec860c99b0dfe 0x4bc36a90670776 0x1b542b69066a18b 0x6d46a950c5a18a) (w 0x219c864c405218f 0x81c112822b20c6 0x35d2862d0b5218a 0xfa41f18d75857e)) (q (w 0xf94168899ca197 0x101465d899ca19b 0x28ec5da8e14a19f 0x1ecc2d38a2116b2) (w 0xfac20b8c1b0f62 0x430419090cd1477 0x2ed685a86d5025e 0x28ec1f183552039))))) (q (q (q (q (w 0x430436a812f0642 0xd54129501d8daa 0x4072866c3e507c6 0x26725dad0b5176a) (w 0x1bc5cf80710cba 0x43465da901d8daa 0x406e0dd901b1649 0x3a34180865f1e95)) (q (w 0x23cc15f826904ea 0x6fc1aa8e911cce 0x3eec56748f38642 0x31ec1d288f3036e) (w 0x28ec36a83cd025e 0xc8436a901b2182 0x42d45da90d1025e 0x5947ae48f3a18a))) (q (q (w 0x1b5436d8ef482cb 0x1662479c8f30aba 0xf8c86682d106ae 0x394c445840507ca) (w 0x89410390c5216a 0x222a2ccc8f30432 0x40ba51dc1bd0372 0x6d43fd4bb582ba)) (q (w 0x6dc3df47fb8376 0x166451d87fb1116 0x166647982250432 0x16662cc86d51fa9) (w 0x4182479cd71082d 0x34843424a3b8daa 0x35c60538d169a43 0x2a1426184dd2006)))) (q (q (q (w 0x157436d8ee09ca7 0x4b411d81909ccf 0x16662cc8a3a9e97 0x3d76521835b11b5) (w 0x21ac3df8bb503fd 0x6cc0ae886690d7 0x6ce52180690406 0x260444c85af1c21)) (q (w 0xa14302901e976b 0x406e1658e930cb2 0xfa41ab8b9f133a 0x394c83d501f8596) (w 0xc643944e53899a 0x1fcc5ac86850cfe 0x29443128e530bba 0x42d480f8e67150a))) (q (q (w 0xfa2394d01d0b32 0x1f1a729c2cd06aa 0x399e47386ff0daa 0x236c12a825307d1) (w 0x40be36a899ca03f 0x166480f8a3b1ca6 0x37141d150c18e52 0x100c3028011050a)) (q (w 0xb346a3865907fe 0x47c36a8b9f133a 0x399c51d82858232 0x166485a87292182) (w 0x89410c888a8e53 0x32e410c886a9ccf 0x42e40ba8e67080a 0x22e2860c2072162)))))))))) (q (q (q (q (q (q (w 0x86446250c58432 0x21ae115886aa1a3 0x399a869c4052199 0x42c685890b90372) (w 0x399c0db82190f7d 0x430e8618a3aa173 0x430486ac2191485 0x8647ae50c1801a)) (q (w 0x399c10390c121a6 0x42c410c81b29ebb 0x28ea0d9c1c5040e 0x5d47ae81b32172) (w 0x1ca486190631cce 0x3ca0d9c599216a 0x406c7f44a3b8092 0xfa41ab8b9f13c2))) (q (q (w 0x3f427aeca4f0596 0x1fb472989d90daa 0x166485a8f5d149e 0xa143f64f5d8366) (w 0x42d47ae8a4f203a 0x279a0d9c1b30b32 0x6cc4d186ff0daa 0x6ec0de880e8367)) (q (w 0x16662d587c2850b 0x3e527aec0a51d05 0x309c2194f958772 0x10c424d8bf4984f) (w 0x3f4661984b90852 0xf046f082b10745 0x306c833831902b2 0x36ac2d78fe998ce)))) (q (q (q (w 0xd541f583ff114e 0x94c2ae90cd21a6 0x32445d88b8905a2 0x2e7c4a989e9133a) (w 0x6cc36a86ff0712 0x26747f489e892a7 0x419a7f4d06106aa 0x2ba409183bb02b2)) (q (w 0xe0c359852f0a7a 0x15747f485a7177a 0xfac1ff898120d2 0x239c86686db06aa) (w 0x2ec4648866705a2 0x2e7c83089e9133a 0x2ec417682d28247 0x254c36a812282b3))) (q (q (w 0x95466c41238366 0x254e1bc8d2e8a5f 0x34be4ff8089156d 0x3fa65d88ba504a5) (w 0x2ec41ee90851d19 0x3fa40db8b9f0cce 0x6cc2e8899d173e 0x1fe2091c9e90246)) (q (w 0x48c8304d899b12 0x1c4034872c8247 0x48e36a81229fd3 0x210280dc4b70909) (w 0x303480ec22d0456 0x386a606c20702ba 0x303443550858432 0x81c0f6835b03fe))))) (q (q (q (q (w 0x369a1adc123210a 0x8943fd486b8432 0x48c83087fb837a 0x6e485c4c0d86b6) (w 0x303483090859cce 0x35c2091c12306b6 0x1b54091435b89e2 0x303684290d48247)) (q (w 0x230a858c0b31d05 0x327470950b58432 0x43061098874a173 0xc5418b82b32159) (w 0x10a43368b2aa15b 0x434e0608d5ca187 0x205c41587150825 0x1c5640489fb0f6e))) (q (q (w 0x3b0a86bcadd0bc5 0x180c21f50d98776 0xb3419d443f9072 0x180c302868e9073) (w 0x29c41908ae28c07 0x345e05b8d16a1b7 0x32c286ec3210d01 0xe9473950df8656)) (q (w 0x15de2bb85d49ce7 0x2b927a7cfaf1e9d 0x3ebe27684e1153e 0x39d2870c65f1d85) (w 0x88442050e38e3a 0x202e0b6880aa1cb 0x21d2873c15f217d 0x89c42150e98ac6)))) (q (q (q (w 0x439443350eb843a 0x43b60b88204a1cb 0x21a877cd5703fd 0xbac41c42f585ea) (w 0x1a4c32c868f056e 0x6ec0de87ec9073 0x43ce1658d2ca1e3 0x80287ac1bd182d)) (q (w 0x2f410250f79752 0x3a545db50f982da 0x43ac87250fb859a 0x85c1068842a1cb) (w 0x43f60488864a1d7 0x26b2862d0c512e1 0x8b442850ff8432 0x8b442a510192e2))) (q (q (w 0x441610c88bca207 0x226a87fd0ff118d 0x442643c9107843a 0x442e45e820d1135) (w 0x26f2886c21310cd 0x280a887c9990e06 0x176a767cecf027e 0x377e26780931bbe)) (q (w 0x407443d822710ad 0x44468828994a03b 0x1e8626787a10fed 0x444e19c833720d1) (w 0x2fd2457c49f115d 0x22ba88ac49f094a 0x4432457c4990ade 0x9042f5510d841a)))))) (q (q (q (q (q (w 0x85c428511789f6 0x83445f51199172 0x7ba733ce67113a 0x199c662511b95e2) (w 0x34362148d0ca23b 0x447e45c84cd1191 0x226a890c22110a9 0xc842095123844a)) (q (w 0x449e5f588c4a24b 0x222a894c91f0831 0x44368868869043a 0x22aa895c2bf1541) (w 0x694550512d841a 0x44c613d8b32a25f 0x44ce42d827b1095 0x211a89ac09315c5))) (q (q (w 0x62a89bc3530586 0x44dc1f1418b9972 0x2a3447b513787ca 0x3a8648f8ea091ef) (w 0xf8289cc1b704ad 0x62c54681b704a6 0x6e489c418b9972 0x44ee11990c6a273)) (q (w 0x36d289ec2cb04a5 0x44fe20a831907d6 0x450625284991659 0x24da8a1c2171189) (w 0xc848a2c9d104f6 0x452638189cea28f 0x452e18f8ae31759 0x17aa578caf11f65)))) (q (q (q (w 0x2ee28a6c4fb0472 0x19247094bb98656 0x453e3ad87b08c93 0x454638182251145) (w 0x222e44582211089 0x1062628c15f18a1 0x412c4b8513fa27e 0x26cc10c88cca097)) (q (w 0x24b410c88b2a2a7 0x4006800885ca2ab 0x455e440870310f1 0x2c743338cb317e9) (w 0x456e5008ecaa2b3 0xc5a445d0eb1115 0xd541ce82550056 0x19463288bfca1d7))) (q (q (w 0x3ab67568f4f1165 0x15427a7c6011811 0xb414a4af795ee 0xc4479c8312a2bb) (w 0x11ec76b898a9e73 0x7bc5098eb49daf 0x24a475b89889427 0x3ba44294eb59176)) (q (w 0x3ba67db8ff09d6f 0x19727f8c09103e5 0x18ba8afc2cd1cea 0x18be342868305ce) (w 0xbea8b0c08f03e5 0x1a43e351638586 0x459610181ff0242 0x159e2b3856b0f85))))) (q (q (q (w 0x17aa8b3c5a90cc9 0x124c3414b5596aa 0x134c3f788170bb6 0x45a604f84b08927) (w 0x45ae26285ab0bb5 0x7aa8b6c4dd01a9 0xcac430516f997a 0x45ce7118418a2e3)) (q (w 0xa0a7aacf5503e5 0x12940f5428387ea 0x164c21981870952 0x12a651e8fb2830f) (w 0x164e538914f02f5 0x14c17280172019 0x34c06a81f1020e 0x14e1b4808f03e6))) (w 0x17c010829d1ab5 0x7c41828303020e 0xda4533874303e6 0x147b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1188999232510689289),(13,17678366104435189346673272208154565777410110947572537050144782),(17,886463599420017561080559157320),(37,954875282531164297),(41,26127374804763130214761429541334613198299161944081),(46,562165413741641321675455296180960576946210),(50,626464157735231702525732356240),(59,16616688715103144019930474951534026758),(60,1121528814205788361),(100,927837191354318991),(101,1026942225639661710),(107,370271081356612996638333846223948859146246),(123,594274089419844137426158207116),(133,4103505916690493054526937070523963172245274690),(137,534854176828936409132123234440),(145,9150620989088540336225),(147,3166841946425577600608726120151796729356886022),(151,1425454),(162,9335174022963675136160),(172,76473450479738993235148974),(178,6752197464743073595478),(179,824252750724522122),(183,824246153117778006),(184,963870386017198219),(195,322625571382726615346034586043228563366036),(196,1121528814205984976),(197,8965964399368870273158),(209,85765866643483),(211,711654509138894875),(215,1825580289944514897476308764278790),(217,9150666050926625734753),(253,7895994680904189681750),(260,10551947485558790660121),(263,3579078221848289452046),(264,711652313672663073),(271,8855139800492855271457),(276,702645114417979425),(290,9335174030106943537182),(296,1026919682631073959),(297,94018043199622),(298,98416089710726),(299,124804368777350),(302,20771479608897131179524977966769889294),(303,14905419600110310195234),(304,92918531571846),(305,95117554827398),(306,99515601338502),(313,194621209395299),(319,2515308503280075497716417898545186),(320,10847144907794660253702),(321,3367551376800415145275499728778367004074852381),(322,9150427321111833264248),(324,1040428282691272873),(329,1035937327380496551),(330,1035927981128999046),(331,1035927981531652230),(335,932325396946477086),(348,13872496536165005320217),(352,10994736881380184383498),(361,76473450479738993033724076),(362,1053937981860438154),(369,34155991763780352531103776),(378,918831641232777354),(391,788223404620783751),(415,114363102478471),(416,131953275027600),(422,11289920815357093109778),(429,1085496716705276043),(430,1089971177462849682),(437,29319845686869884500394006),(440,127243722429311588778786836),(449,9335169527061367455956),(450,134700644655253),(453,8486466158589753508040),(460,136351858450599),(468,11437373169657520111641),(484,136351858475160),(485,1441182670238515217),(503,37782510941183409924735008),(505,15089999657227509891106),(507,8301994203254759858316),(509,2515266397298923014271456770277404),(530,1139543212648243401),(531,2434136767347830231678982132613144),(534,1085491218744606873),(539,123155906691105),(542,2028466291749552967052931537059858),(543,623996742093032377856596467912),(544,12027736546106405347334),(550,1040445877024571527),(559,1139543212648267957),(567,4564077006535383658608659358941318),(575,12175328519691929477130),(577,8671005660219421343883),(582,13245271208861257801798),(585,15200626076826045120544),(596,279803768576604364068803043350),(613,8671005660219488985293),(618,122407908650548009959440401),(621,111230326070529735120338992),(623,2028478670243140771177216585777168),(625,1085492868750647503),(626,41376846295523683989673003941455052936),(634,1026944424327389329),(641,8265136755452319170704),(648,12470512453668838203410),(649,581901340111485295569820836040),(661,119311374639250),(663,626468388938715869480406302854),(667,1139531666568159420),(671,1121521666105204940),(675,13577312604388260962351),(691,123314123386405014953541657),(695,129206173704365),(697,1103511113872875695),(698,1026940026482163865),(699,5132063721132041249219137762943188),(702,1121521666105114777),(703,9335065899184390094926),(713,279801047312774487000865751060),(716,1010189298781447905145468289090),(729,138553498763357),(730,123315045737123898500644930),(734,7140032177226189398194071995605024),(738,9187505493131415257245),(746,626472622208501129055070486728),(754,1585386372356341792),(759,16242262243),(761,614092012594657280801826586802),(762,1859799),(763,130307833077937),(764,4316799350066922192914),(769,16175112400),(780,128106460790951),(783,109413622153383),(787,16926990841650492131713038),(788,1349335297463611990350640413746811213680492578),(790,2271889873848535090615370251567138),(791,500915584819723041118006952914951292125218),(792,1121528814205984944),(800,1139544312226742453),(801,1080992019110232232),(802,1117020816129196200),(804,111225640025577310462435376),(808,626472924403031017717950521552),(816,564568667998220420936436490388),(817,1139539913106628796),(818,307042076882487431396084695084),(821,9150670557278186635437),(827,626471413208890032881357258924),(828,623994626140594960057253593254),(829,9298240006267967209642),(844,931039112868091513011654033446),(850,1819518576525467666),(853,29319845722928921377816598),(858,14942313105852063088706),(859,13724936101522781667380),(866,9150688575525389566132),(867,1117027414004367540),(880,124523824041332732282142752),(881,206716307021912),(887,34156139337730741036646417),(894,133056612188246),(896,131953878524016),(898,16242262202),(900,15053101673180065120314),(904,8855364996965891448886),(906,108505704541429080116363312),(916,5030631862444457987391903245279264),(917,14351864145614343323654),(918,8486466158039661658246),(919,14499438098204019736582),(920,14647012050793696149510),(921,14315123789751604543522),(922,2312442300355490579888528234397714),(923,14942159955973048975366),(924,15089733908562725388294),(925,15089887040847405711394),(926,3449143),(927,11843354693006099537967),(928,1932097572630560800),(929,3547439),(931,3285257),(932,3318025),(933,3350793),(934,3318029),(937,3481873),(938,3514641),(939,3547409),(940,3318037),(941,3449113),(942,3547417),(943,14206428078128464511811598),(944,3416349),(945,100949475365906288218857546),(949,3514655),(950,3579078225696647274521),(951,14499591230488700059682),(952,14647165183078376472610),(953,14794739135668052885538),(954,3187043),(955,3187015),(956,788217906391629963),(957,1040445877024596103),(960,125359158403281),(961,3186987),(964,918845935957803149),(965,2629935),(967,3481903),(969,34155991687194967395319822),(970,3186995),(973,3055923),(974,3219821),(975,2892087),(976,29319845682366284873023505),(979,3547447),(980,9335137998013738647697),(981,80273610948675),(987,3547457),(988,14647165200672710262850),(989,2515308503280075497729613917339700),(990,3318087),(991,711649014735487006),(992,1612416774937829414),(993,15052993570294320398402),(994,1035908187906162790),(995,1089951383434608754),(996,8412728725739174199456),(998,24181431311140196295327758),(1000,8892389116998885998797),(1001,76473229087284912872612040),(1003,1139539913106481325),(1005,11437373169657520209951),(1006,1085481323139948679),(1008,16912924726),(1010,1085492868750647441),(1011,3383643),(1012,3416411),(1014,1080944184179867760),(1018,1139547609687875765),(1019,10551893412126692425745),(1021,6899798441129268748321),(1022,1139543211440201929),(1024,34155991763778151293124625),(1025,871610736541923756916582121486),(1026,31435871654542306642878486),(1029,968361891486376071),(1030,299610809352784937852564930577),(1031,1116972981198831736),(1033,4464634540573118103584),(1034,1053922586415644778),(1036,226503153811488),(1037,1062978719843991756),(1038,1090000867430719627),(1041,1089975025887764626),(1044,122408203798455938494070850),(1046,1504311682318065678),(1047,109412615340170),(1051,100949254004974105169363023),(1052,72846488553454369890590864),(1053,62476231120297846563851675032787419202),(1054,12214296630),(1055,11806425144171730042905),(1059,1026919683100868776),(1060,12483739702),(1077,138549069094945),(1078,57128644878783260614418486),(1093,86871888756769),(1094,1441184320109936669),(1095,128655075008566),(1111,1085496717645291693),(1112,1139544862318485692),(1114,6862832853051513225232),(1128,936862535436583047),(1129,4464580488581496635424),(1131,450658537199416747288189943862),(1133,102264380407942),(1134,7896026202252887867535),(1135,927821796849270862),(1137,64684431147823790921138262),(1139,80273610948698),(1141,1008886590141939808),(1143,1053937981860438171),(1145,2213825487468602114080),(1147,73450877460084016599351430),(1149,1445717610041311280),(1151,4169450593402606714912),(1153,1135033012259750056),(1154,55011991501149145550733358),(1155,6715331001493094449206),(1157,1360181098931675150),(1159,819742553758916662),(1161,103371643597287042329468950),(1162,138550679658550),(1163,563003285641232413),(1164,8929070911221921120426),(1165,463044587274578749402435633206),(1167,136351656902713),(1168,9335169527061703000269),(1185,8265105217604838694970),(1191,12322861933837510909966),(1193,139102986346675),(1209,927840490828922958),(1211,128656685899854),(1230,1982698),(1244,1035926881885814886),(1254,720663362091032723),(1263,2064618),(1266,138554573144176),(1268,2064626),(1270,13429788191944845393964),(1271,95667176218673),(1272,12322934001327489499206),(1273,1026940026280878284),(1274,113813011112078),(1275,111227595520068409375907920),(1276,11142049619144025038865),(1277,3383655),(1278,2941249),(1279,3383583),(1280,2629919),(1281,1445673074652561430),(1282,2066251526631850197014),(1283,1616818657659502606),(1284,9150621011627119288416),(1285,9150621011629736509529),(1286,69518842983037269615321177),(1287,3088695),(1288,871584749913088801011032358944),(1289,86445058993852977741291542),(1290,6420237140058287759494),(1291,103366643605651),(1292,1058459725644046478),(1293,238048025903136),(1294,2941215),(1295,157783677075488),(1296,3449209),(1297,1445722007819452472),(1298,1445722008624889912),(1299,4464634540572849602592),(1300,1139544861982859477),(1301,73146911988722182323912850),(1302,1441214006923886609),(1303,3383599),(1304,1697874653785276430),(1305,1697910392007360544),(1306,299615645461932312132019552281),(1307,36574286124865180886564896),(1308,1585320401054597151),(1309,62871558931738411075223692),(1310,589385676195802809921743210661550512922638),(1311,279803768724178316658479456278),(1312,16644522104),(1313,12483543070),(1314,116560246309013),(1315,1896081971361808440),(1316,1085491219147604103),(1317,36573843430029008950460454),(1318,131953878499419),(1319,16107651184),(1320,15436562534),(1321,8855473062466563088465),(1322,3427974836415235819003942357270562),(1323,12214755382),(1324,4464634531776756580384),(1325,3481959),(1326,1026940026280878283),(1327,8412692695292820635790),(1328,3023183),(1329,1026937277300465809),(1330,8634008583232654786698),(1331,3547423),(1332,1058448728514674830),(1333,2515288693821595256373964144181282),(1334,11142297321521979711530),(1335,4169450606595873783822),(1336,1441214006924009504),(1337,1080949679992873053),(1338,2482463),(1339,86441553801713007995387935),(1340,1080949679992578107),(1341,85767947264059),(1342,15033909344),(1343,8670739917045080899614),(1344,15033172027),(1345,932333094467477639),(1346,1917114),(1347,1067478470241165512),(1348,65288783476248604570755208),(1349,106393368057717874364260432),(1350,1094477525801844870),(1351,932354531118497878),(1352,1013423728900579470),(1353,1013406134097330321),(1354,968374535870169230),(1355,1396182408629731366),(1356,3023207),(1357,1139544312227045589),(1358,36574175493949131160223792),(1359,76473524289237686672859340),(1360,14508844018487257410519054),(1361,16241836086),(1362,1139543212648366288),(1363,1026944424662892697),(1364,1445673074652528654),(1365,2213825479221526577166),(1366,1013424278857834649),(1367,1085491219751624864),(1368,932341340871843994),(1369,963850593868234838),(1370,1026944424863801489),(1371,10551947455322220896270),(1372,76168193357941247314985006),(1373,55314591967526261657600136),(1374,3514721),(1375,2892097),(1376,1445708812874547232),(1377,3481935),(1378,1085491219751575712),(1379,3514703),(1380,24181431311148993462222862),(1381,240188176272891670371462545434),(1382,2064570),(1383,707150362641645626),(1384,3579082725449863135264),(1385,1134987379708313724),(1386,9335079445721964486863),(1387,9335079445721628926112),(1388,1040449725382910154),(1389,9335079445721024561305),(1390,1139536065151606984),(1391,716150961873731630),(1392,5866722219609308217422),(1393,1445681871819423758),(1394,1026944424327389391),(1395,3383607),(1396,4464634531777025081376),(1397,2213861520664204541974),(1398,2029358041783033077782),(1399,26599578080273431238426646),(1400,195611453197918226425913270294),(1401,16980418780),(1402,3449175),(1403,1292580927314640918),(1404,26599578080272879938953242),(1405,3383639),(1406,3088727),(1407,10588822942266880737311),(1408,151046518514938761147261861910),(1409,1292563332980850710),(1410,819735405792378934),(1411,8892294512816187121750),(1412,1117010367546572857),(1413,9150593984536427307062),(1414,1589819052812550214),(1415,1117015865104793657),(1416,932347937941610635),(1417,68008792688825782694953014),(1418,932341891634380959),(1419,2892079),(1420,963869287847886934),(1421,14315123807345938333762),(1422,16980418748),(1423,842261101920067731),(1424,1589797059895279630),(1425,194067829227552),(1426,842260551895662682),(1427,1058448728581857446),(1428,842269348257251467),(1429,9335151509363786260680),(1430,1062978718233223343),(1431,932341340804694166),(1432,1094504467595583658),(1433,2213825487468333629454),(1434,3383631),(1435,1589814654229102662),(1436,68010231755555856700014646),(1437,8892357587952868196564),(1438,2744607),(1439,10551929453568162258970),(1440,1089957977081405470),(1441,1040432130981970062),(1442,13208413754460270542886),(1443,2066251526631850164238),(1444,932325396946477102),(1445,121508115734677),(1446,1058448728716075162),(1447,842269899086766219),(1448,14508844000472858901004302),(1449,9150670557827942449320),(1450,8892344074954157195424),(1451,72543814295617704243101838),(1452,3481969),(1453,282270278373146871828672757766),(1454,94018647244934),(1455,1080987070167130256),(1456,136351858475181),(1457,833263249520951440),(1458,1035877396009836583),(1459,1035927975893524519),(1460,103366643761203),(1461,113812742193233),(1462,7651246166),(1463,127007955238998),(1464,117655395418198),(1465,102816753819802),(1466,2028448957264014187361744988487686),(1467,2028404384168011861222355525255174),(1468,1896143544348737592),(1469,6899798441129872670736),(1470,13872496542762679066649),(1471,55616823422433217888854151),(1472,136905438937174),(1473,16711041110),(1474,136355750281302),(1475,8053997654),(1476,7651115062),(1477,2213825487468602064910),(1478,936862532081139847),(1479,36573843362457421347078166),(1480,175934544478240),(1481,8486322025257252348046),(1482,136349642858551),(1483,819740897712545809),(1484,16616688715106468934918845048620662790),(1485,13872496542762075086873),(1486,13208332681418425950255),(1487,16242229475),(1488,932333094467453063),(1489,139104060145781),(1490,129207784136843),(1491,129207784259693),(1492,129207784038539),(1493,36572072326404258522251296),(1494,11806461172968749006865),(1495,13872496541113814548536),(1496,1139543212648317098),(1497,1508768004556062768),(1498,871574470944150207277189160992),(1499,1058448728581857422),(1500,4169432578454072852497),(1501,11807055738833969020960),(1502,1139544862318485724),(1503,819708464468508697),(1504,2040035),(1505,1859767),(1506,1117027414004408500),(1507,34154183771167204275593238),(1508,2213861520664204410902),(1509,103915594293390),(1510,96218677321870),(1511,8855450584058294812829),(1512,1612416766616059942),(1513,1085481323139809415),(1514,4464634531228745654297),(1515,3514711),(1516,1085497268072218825),(1517,1080977169931051089),(1518,1855617744771940408),(1519,1085491220020134095),(1520,86441553801710807428620317),(1521,76473745596111829109014685),(1522,7416487435123968778406),(1523,131953073455153),(1524,131951059410991),(1525,13208413754460270772294),(1526,1040445877025054862),(1527,3449191),(1528,936862535503962271),(1529,1080963428250878096),(1530,74962293209726508034818248),(1531,1103507267595632840),(1532,1026944424662982860),(1533,1013430876397363357),(1534,1121521666642092236),(1535,8412710712440176369806),(1536,13872496542762007986201),(1537,102815746965555),(1538,932356186829086879),(1539,3579082729847909646365),(1540,1085492869623087313),(1541,1049464071731683532),(1542,711653962269073441),(1543,9150598488137598763160),(1544,1094477526070542490),(1545,123709823721632),(1546,139104060383445),(1547,1013397337668722827),(1548,1103503417425625244),(1549,3579082729847909646368),(1550,12987016787981636993041),(1551,34156139337732942140399648),(1552,1139540462862180509),(1553,9335137998015013961932),(1554,1013412731167121555),(1555,626472622171585122908642083016),(1556,12986944727638752886809),(1557,1657439569421598768),(1558,6715263390866586460175),(1559,6715398548333900587023),(1560,123709354016928),(1561,1053956675907190982),(1562,932341341543014539),(1563,18112759891526742782501742838389424141),(1564,10551929440923711389721),(1565,1058448728715903115),(1566,16926990841650492131688462),(1567,1441220603993653277),(1568,9298244509316563935374),(1569,1508759207657799760),(1570,1121528813870252208),(1571,29319698144468883111936022),(1572,931027632500442595834974175257),(1573,134702725243050),(1574,10552240204141474078742),(1575,114363102093451),(1576,968361341327909006),(1577,9335151511563212128460),(1578,132506990280809),(1579,9335115476168519254204),(1580,15704965174),(1581,846779546229530781),(1582,8117288055794293702795),(1583,5866771764703841624203),(1584,29319698112943136233275424),(1585,138554170064950),(1586,101250895091998261088796686),(1587,544988887400284185),(1588,1396214294534086678),(1589,26296202859679909463449626),(1590,16926990841650492131721238),(1591,1292595222710714416),(1592,15680241428789941633041),(1593,123708816728209),(1594,29319698112917294823981078),(1595,1053937981860438159),(1596,12987052816778052313120),(1597,36574175471422334782791712),(1598,557137701925101506208675774598),(1599,1445681871819456526),(1600,72846488431799447536992288),(1601,1002758937318736161087940681743),(1602,102265051635847),(1603,8929066404873044705419),(1604,65289853400927223210492040),(1605,1026944424931295389),(1606,1585381974309830688),(1607,34155069322960886986653713),(1608,9335169527061300076717),(1609,102816485294234),(1610,819754099772031030),(1611,69521130771167260804972683),(1612,70730646913614396473835720),(1613,1139544860908806301),(1614,139102986403949),(1615,12618009843415447429145),(1616,792729753094414482),(1617,931027632943218496799532056608),(1618,1020159315771765876592269000736),(1619,103674724075314193145200672),(1620,10551929440373620023313),(1621,87971601694743),(1622,10552235715936553009183),(1623,1085496718383251629),(1624,4169432579003828797472),(1625,9335115476167445512380),(1626,544759207414955676838149693580),(1627,1062978719844114637),(1628,846779546028187787),(1629,1058449279075721355),(1630,1139536064882999453),(1631,1139540463198052540),(1632,9335169527061367455961),(1633,132506990485703),(1634,132506990485680),(1635,1094504467595583690),(1636,1013430876330262673),(1637,846853145309220565352855535686),(1638,36573585126071830688751648),(1639,7627032798534148582955071864234054),(1640,136355885252787),(1641,1504313881341321230),(1642,12618099930801560543254),(1643,1441220608087490592),(1644,76473192009122789901680778),(1645,26296350438138848754270239),(1646,1103515515208163498),(1647,1085497266528657577),(1648,74962293209726508034818217),(1649,8892357587952868163744),(1650,123616354638624696635285538),(1651,1139539913106366621),(1652,9335137998014946812064),(1653,1090003616613032137),(1654,76473487400253687496032457),(1655,797232803033186448),(1656,76473450479742294387597524),(1657,1932159145617358880),(1658,132506721845329),(1659,1445708812606111776),(1660,53199119357155448965939336),(1661,1139544862318100653),(1662,13097638680886774136866),(1663,932332544577454225),(1664,8486479672687237652682),(1665,71335294353922738880110792),(1666,569517707961641409315949715604),(1667,968388282986668167),(1668,34156139337732942207516704),(1669,1139540462862295197),(1670,123160135016604),(1671,13761780040724289822754),(1672,792729753027223687),(1673,10551929453568162258958),(1674,114363102478351),(1675,1058460275534192779),(1676,1058460275534569670),(1677,9335137998015148269772),(1678,194067560792096),(1679,1094477525197996179),(1680,34155991763778153507848224),(1681,12987052816778589241376),(1682,113808983597127),(1683,1058449279075868826),(1684,1085463729074946190),(1685,932356186829086859),(1686,8486322025257252274310),(1687,15237654669660730417181),(1688,896312544523829383),(1689,1013412731167154318),(1690,936862535235526815),(1691,6899902026121131114550),(1692,1058470171071824010),(1693,1094478076094660755),(1694,76472675500278829288685715),(1695,36574175471422335722389542),(1696,1139531664621707437),(1697,139102986313901),(1698,1049465169229701254),(1699,103366643761299),(1700,1085497266528559277),(1701,1360178899908419598),(1702,1085481323207401670),(1703,1103514961828012178),(1704,911194900759269116913597939760),(1705,846779545021571226),(1706,9335169526511208620205),(1707,98416425255046),(1708,8634008580482332352650),(1710,788210208669253766),(1711,968361341193633882),(1712,83569394008097),(1713,8265082711149895884847),(1714,11142297321521979711502),(1715,968376734960574611),(1716,9335151502765642449052),(1717,6288294749438710112992674367979542),(1718,11031603344631304355874),(1719,34154183757651457591156758),(1720,1058460275534078091),(1721,1445686270402904102),(1722,6973639401789924311054),(1723,716156463526002742),(1724,8486511180284925698087),(1725,1049453076279795854),(1726,716156463526002778),(1727,1040445877024710791),(1728,1139531665762648237),(1729,76473081513331774044364999),(1730,129207784546474),(1731,711647911263723535),(1732,194075681030176),(1733,16913268832),(1734,13825450062),(1735,16913121358),(1736,12322888959833724805134),(1737,13577312602188029493265),(1738,16913399920),(1739,12617969311018801094687),(1740,792346308282311911044574208032),(1741,31131869213123432084086806),(1742,16913317990),(1743,842261101920100502),(1744,16926990832643292876972046),(1745,67707520536664406315245599),(1746,26296202859679909463449614),(1747,16912728094),(1748,12322934001327489499150),(1749,1089970077414260850),(1750,837768498281513018),(1751,788217906391597191),(1752,788217906391621767),(1753,846779545692659851),(1754,846779546095444138),(1755,810742502202261534),(1756,75263159357832243644145800),(1757,842260551761551502),(1758,36574286124867380446691360),(1759,69520872336584250657857686),(1760,8670996648620509708426),(1761,102816753819818),(1762,101716571013289),(1763,87421443252359),(1764,1860043827621675046),(1765,76473487157030168680571050),(1766,1139539913509134509),(1767,1139539913509036205),(1768,842269349196808334),(1769,1135030814645682332),(1770,8264857502583775559738),(1771,1013397337601654926),(1772,1116976276981891161),(1773,8892375604000980631728),(1774,1008908581582118970),(1775,29319845682389375690997777),(1776,1139543212648366256),(1777,12322906976431257542670),(1778,968361891486474387),(1779,7600878300365559554063),(1780,6457076578413041164321),(1781,788217356300238983),(1782,73146948904729977818398866),(1783,510085402036187522577743298694),(1784,846779544618786955),(1785,846779545021571211),(1786,1139547611231781052),(1787,7600878270131204579382),(1788,9335151511563211866284),(1789,1139513522210095274),(1790,55616491358518594042486920),(1791,8670987641421523443850),(1792,614092012926716688527107997874),(1793,138553297805468),(1794,463043982848657011876903919646),(1795,6457072074813548388382),(1796,8892141388779454971934),(1797,15704768542),(1798,1085497268139139241),(1799,100949106403997718168330257),(1800,12987016787981905813536),(1801,13577348635934797389872),(1802,13577348635934797389871),(1803,8892141388778314014750),(1804,134705611301043),(1805,16241639454),(1806,1139547610761617589),(1807,1139544860908757149),(1808,255041945181199821217651351566),(1809,794833976715789493584905240608),(1810,9150422813659485626426),(1811,9150404799260976144438),(1812,1117015867252736089),(1813,9298212923638247186507),(1814,1080981022584717456),(1815,8929233021562488823895),(1816,127004197142558),(1817,1053956125748215946),(1818,846779546430816403),(1819,12987016787981637378080),(1820,262470491963684848499740205066),(1821,3579082725449863135261),(1822,15235178663),(1823,128657693171867),(1824,9298086833846011830353),(1825,871584749912597875665628561425),(1826,108202698242195238399959087),(1827,114912791191690),(1828,16175112368),(1829,9298194954321929101383),(1830,579425459516324627911827079302),(1831,4746653364357731243776642494054534),(1832,69521130766643865874161798),(1833,8670811988390866796691),(1834,8265069165717538734161),(1835,932341339932188702),(1836,9150675058121249792105),(1837,564555066033151200969620537478),(1838,1116991675178483832),(1839,1058449279075877039),(1840,711654513434615946),(1841,1058442681200779430),(1842,7600770212331275804806),(1843,123155906789409),(1844,9335169527061702738093),(1845,846779546095444141),(1846,124806650757288),(1847,8412557571359201657000),(1848,8929151952371149840465),(1849,1121530462130217017),(1850,7490224873471770607772),(1851,9150548930945954291766),(1852,513440046414766103),(1853,13872496542763753201720),(1854,1089995916138832007),(1855,123615100178952994481725446),(1856,6789226075724801294471),(1857,1085463728873414798),(1858,8929246549407895470222),(1859,8670811983992216232071),(1860,129758144053323),(1861,85222285762590),(1862,9335169527061367193780),(1863,12618036865013211848726),(1864,846779546565165203),(1865,8670987630975357599883),(1866,9298240006267967250602),(1867,13208413754460270772262),(1868,8486430102296889712670),(1869,4464580488031405129753),(1870,8375664084311025746090),(1871,1139513522210095258),(1872,614073271218421522754194161678),(1873,1053941280395296874),(1874,846779546028318867),(1875,1026919682631098536),(1876,8486430115490425069607),(1877,8929151952371149299727),(1878,963870386419859479),(1879,1008905284121591904),(1880,47153494062834282639663137),(1881,9150422813660022513722),(1882,38219645765129442846264554911344803854),(1883,7895918111459421577231),(1884,9150620988537844391975),(1885,1094476967924981783),(1886,12322780866295170981919),(1887,100949106358957323512569887),(1888,11437373169657520111647),(1889,36574175493948579256852512),(1890,34155954703639226012262442),(1891,15705309280),(1892,16242180192),(1893,1441214007192444960),(1894,3209981193195796824089),(1895,2213857004418918203417),(1896,23878056036510077672480790),(1897,133055940870240),(1898,252227419736555537),(1899,6774904233079173723743311811403790),(1900,1080965627274182828),(1901,8302030247994227081244),(1902,1035914785915191329),(1903,1085463728873529489),(1904,14362820694),(1905,1860004240370647062),(1906,792729753027199111),(1907,10551749296938616569873),(1908,68915671611059932532818076),(1909,14362320982),(1910,16913186902),(1911,138554707198038),(1912,7895994680899423969297),(1913,14362239062),(1914,16242098262),(1915,14362173526),(1916,747805852612901954708832616486),(1917,963865985352908849),(1918,8301877102517555536017),(1919,133055269134422),(1920,932347937874485393),(1921,138554170327126),(1922,7896048723000072126550),(1923,96723216118101275501264928),(1924,788217906391629969),(1925,932341891634380939),(1926,87421711687819),(1927,8744815151213861757070),(1928,8892294512816187367510),(1929,1139539912234213546),(1930,1085496716705767594),(1931,64684172933940255078326358),(1932,1013428677307007121),(1933,8412728726285708402833),(1934,1026944420635943057),(1935,117653515804703),(1936,129204025663587),(1937,1657386792259280913),(1938,96768768655375),(1939,767579348133044891700750114838),(1940,10588940058399664103456),(1941,1094492369409720377),(1942,1396207701826396210),(1943,117570471175457090184601610),(1944,8412728726838752960665),(1945,9335137998015349260457),(1946,708166387603032785433701597201),(1947,7674777879852872949902),(1948,8597218666330316988586),(1949,299615645461932311582263738393),(1950,117581244339748101828427814),(1951,75264044999739703767072925),(1952,76473745672688417816322255),(1953,136903559888982),(1954,122406174417886809864421391),(1955,1139544311153205436),(1956,1139543212648169648),(1957,55616380669045303061651592),(1958,1085491220019667089),(1959,1085492319867273425),(1960,1085495068646301872),(1961,9335079445721628868768),(1962,14508844018487257410486286),(1963,139104060121269),(1964,963823652813062173),(1965,794833976715789493582757625873),(1966,1085463728873414795),(1967,931043344219167655751412285492),(1968,5030634340139770394386162236645518),(1969,8892380107599735521449),(1970,9187505493132220924064),(1971,65288746582760457151651976),(1972,1360130521329647633),(1973,138555110015096),(1974,842269349196734606),(1975,1441218405239021600),(1976,1116992773615460380),(1977,16913465464),(1978,1982589),(1979,1135043453593067613),(1980,4612231005115496464416),(1981,80273610948733),(1982,16912613392),(1983,1116946039942357079),(1984,138555110080632),(1985,128657893859424),(1986,932341891634348167),(1987,14508844000472858901004305),(1988,1445673074652561422),(1989,11289970354952994185234),(1990,188030850195478),(1991,129205167022126),(1992,96768164479022),(1993,792727003308638254),(1994,1441218403963764753),(1995,1441182120080048145),(1996,270241818246037521),(1997,108202661326189092844003375),(1998,65288746528713412862705809),(1999,133051511185438),(2000,842268248410013742),(2001,932341341542989959),(2002,12987052816778924843040),(2003,3210003715043029680153),(2004,8412670170694258139277),(2005,34155364385307570097881113),(2006,138554169868318),(2007,76473524262212790373720271),(2008,16912678936),(2009,10551893420373096783894),(2010,86441406191725022686732313),(2011,68915413320611903885770907),(2012,9335061411529963667552),(2013,8929070894726830407771),(2014,138552827142230),(2015,133055269003350),(2016,16617053857906804222961999335368351754),(2017,136126905203972540194504757103782497804303),(2018,128657222492246),(2019,8194885798074592952539619394846749),(2020,596758433196515690610768150560),(2021,289712426013869455805281026054),(2022,15704752156),(2023,9335137998013738590353),(2024,74962293200719307437891782),(2025,1089970077414260843),(2026,16242311280),(2027,16242032718),(2028,15705161806),(2029,2914855805465093472273),(2030,16241524752),(2031,1116992772810154000),(2032,13023946281833579413521),(2033,96723215973965194959642656),(2034,133053121650742),(2035,13023865234634687766542),(2036,8486466158036507517062),(2037,1139514620849135674),(2038,711654513434574991),(2039,34155733486838174024327200),(2040,10551893412126692392977),(2041,2515266397298923036788905084207132),(2042,1072180898969682281343115059214),(2043,16108044400),(2044,123314123386407213708361757),(2045,1441182670641168413),(2046,1916995),(2047,138548129177647),(2048,15704653840),(2049,12483428368),(2050,31435871654537908059422734),(2051,4316911943906366947368),(2052,963870381855465495),(2053,7896057746692135149654),(2055,11843201539279130247199),(2056,29319661111355401872654367),(2057,8928926755895965884507),(2058,5903611203607747166289),(2059,76472675437228434505547921),(2060,86871888846983),(2061,941364485930737802),(2062,123155504037921),(2063,84672194363526),(2064,1825580289944846965891783660290054),(2065,1876154),(2066,6863008500583537827867),(2067,76472675473257231524511897),(2068,8264983604474263158880),(2069,62870046285209169762017416),(2070,85771571437601),(2071,1917111),(2072,13872496536165609562167),(2073,15705227350),(2074,13208332681419566997542),(2075,9335137998015148032176),(2076,6973711525362110013470),(2077,564566249851307184059699069068),(2078,34155733486838174292770848),(2079,64684505060910222651138134),(2080,136345482108983),(2081,1117005969499996217),(2082,9150404814659709632569),(2083,55916988558237004380626976),(2084,702640713217318928),(2085,1008919576698273825),(2086,71635238106271946609098888),(2087,138553498271835),(2088,1396214294466838550),(2089,93698687838172068329078806),(2090,1026919682966642856),(2091,1049464069583937707),(2092,16643981419),(2093,16644915320),(2094,15705358438),(2095,8929043849485605920791),(2096,1982650),(2097,86871619936289),(2098,12483493912),(2099,16241590296),(2100,98967590600794),(2101,8855473044873370263623),(2102,9150512885652569923662),(2103,9298122867041077305433),(2104,927820694115704847),(2105,91282754745880577390796838),(2106,75264524430413293931511944),(2107,8929151952371149709393),(2108,8117288054694580748349),(2109,13825949774),(2110,111225640025575111036100625),(2111,138552827338838),(2112,932332544376094859),(2113,1067478468093370536),(2114,6899793937529641377825),(2115,648580475258617937),(2116,1053939631262097546),(2117,15680196381248863199246),(2118,74961702814824861019668632),(2119,5030631860934444735308793803636880),(2120,9150548933144977547322),(2121,10551947454772330766350),(2122,86447125038232174110588975),(2123,8892357587952867737753),(2124,100949475365900790123339790),(2125,8634040080387332194393),(2126,8670811988390934077609),(2127,8486466127797655748697),(2128,9298167937122211668057),(2129,1089970077414260795),(2130,1089973376486047912),(2131,9150666047630171045977),(2132,9150593984536695742522),(2133,1116958684795871261),(2134,68915671633582329186009230),(2135,36574175471422334178689049),(2136,1085481321395208337),(2137,837753100084658209),(2138,125904685375521),(2139,1523837),(2140,911200341589544643311241584688),(2141,842260551761551505),(2142,4612212992916010172448),(2143,788217356233130129),(2144,927825091356794911),(2145,9335151508814030446797),(2146,1008919576832491553),(2147,846779545021571229),(2148,1139513520800653469),(2149,56523849801454888566390798),(2150,6936818045460759527558),(2151,1139543759182340235),(2152,1035914782559707169),(2153,7637740263871517638790),(2154,102265185378337),(2155,9335079445721628934344),(2156,36574175493948578652749849),(2157,4169216388078565064718),(2158,1657386792527921199),(2159,4169432579003828666385),(2160,71633319433196002813009952),(2161,626469296887589799997283221660),(2162,85772108693537),(2163,968370137823649937),(2164,7600743172038122463310),(2165,56524034381555443589898378),(2166,64684246680382504472526987),(2167,6604655041749909061766),(2168,8855279415932480438384),(2169,69520134529876093897367686),(2170,1013412731167056011),(2171,8670987616130876784779),(2172,968387730009702535),(2173,76171182131347188388061326),(2174,9297807599670978142223),(2175,1053965468711075873),(2176,1008919575892967457),(2177,79171347496993),(2178,86867928891425),(2179,85767947034649),(2180,85772108251169),(2181,86871888314401),(2182,86871888822305),(2183,1917157),(2184,123155906248737),(2185,1085466478122246234),(2186,74962293182703810289180872),(2187,1013428676904296593),(2188,927828394321231905),(2189,16926990787607296603275286),(2190,1139543212648112304),(2191,8855364983771751915550),(2192,79170877267997),(2193,85768417263649),(2194,1441214007192518703),(2195,886434587192676242981432901662),(2196,11807033199947459985440),(2197,51683349887643250088689678),(2198,1134992876326101023),(2199,225319595993957697289051152398),(2200,31132053712089917333700622),(2201,8486322008206566809616),(2202,11843165506083527901201),(2203,73450656103665879947215002),(2204,1022419930287661190),(2205,1013413282802032797),(2206,842269349062525062),(2207,11806758476523107713056),(2208,1058467422225785007),(2209,1035914782559182865),(2210,8855473083357954695207),(2211,8855473083353726836775),(2212,128658296324187),(2213,36572035396880715940503566),(2214,1013428676904345745),(2216,1053928081221967905),(2217,1117015863494377505),(2218,1008906382692761633),(2219,15704719384),(2220,76473708761182573486997692),(2221,1292595219489218592),(2222,1035927981128999055),(2223,71032730677460326759514268),(2224,10551749296938616537105),(2225,71333560175304735186067596),(2226,73147797333347532121620594),(2227,2515288693821484652492157908172844),(2228,12322785372643577421855),(2229,12986944727088460570656),(2230,673473537104535523494402834440),(2231,626466576029664847147148935308),(2232,1089950282312196145),(2233,626454483561325360476605251616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568059,get4 s2568059 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568059 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c010805f0e71 0x3ecc0f883050606 0x8604f89ff145e 0x352202fc189173d) (w 0x33dc1e54d498ce6 0x6d411881fe9ab7 0x106451e8416a01b 0x4040f74a3d8f6e)) (q (w 0x1f1a080c13b02f6 0x317c6e381ff0362 0x894453822d10c2 0x232c103822b110a) (w 0x1f94079413b8432 0x453e09981d718bf 0x5fe0bf813318bd 0x172465e87e51475))) (q (q (w 0x56c78687c698bf 0x229c430813b02ae 0x89411688cb110a 0x1f1a09dc2190456) (w 0x3ca8bac15b02ae 0x3ac0f5517783be 0x45e615f865a81d7 0x3aac257830308ee)) (q (w 0x45ee4bd88610646 0x11be0ca815b08dd 0x45f62f38b4b0325 0x218261dc1bd1875) (w 0x229c2c58221222e 0x26c44e285c715ba 0x40aa8bfc9e90276 0xebc49c502b814e)))) (q (q (q (w 0x27148bf8ab4a303 0x3ea8c1c13b1362 0x63604181e5031a 0x85c46584a31969) (w 0x460c4308221114e 0x81c2f389c5154e 0x17a409d89b122fe 0x45fc09d89b1040e)) (q (w 0x45fc0da9060a2ff 0x85c11088cb114e 0x322a8bfd18310c2 0x27a28c1c5e7229a) (w 0x221410e88a70b8e 0x461609d89b122fe 0x1c8c8c3c40520c1 0x13d48c4c53513d2))) (q (q (w 0x229c8c191850bd2 0x89c10e88cb10c2 0x26c48bf88850426 0x45fe4e282070276) (w 0x25ec41d877b1cb1 0x130c26684d709a6 0x1fbc60e85dd10c2 0x259c3b389ff1442)) (q (w 0x27a28c2c9e722fe 0x197c37789e10cce 0x1c944f4518ba2fe 0x218448e831f2316) (w 0xf944d88231059a 0x462e0da913b218e 0x15548c5840513d1 0x133467b518b933a))))) (q (q (q (q (w 0x462e8c5906099ef 0x46361f286530e49 0x1fa428585a90b49 0x7c43e38765230a) (w 0x15f48c6819d036e 0x12fc44289e10112 0x2674242876d1a36 0x11dc2aa917f1342)) (q (w 0x4184202870b14ba 0x10cc232918b1196 0x267433189c52312 0x26c44c79061080a) (w 0x19444f347e993d2 0x12bc73889e11892 0x27fc5108ac30f5a 0x2447f887670ed2))) (q (q (w 0x21842aa89c512f6 0x12044ce46518282 0x1eb45dd8c00a30b 0xeec3b389ff1442) (w 0x15342d089a09777 0xeec5dd8ca71952 0x19448c28bfd13ce 0x8f443088850282)) (q (w 0x1fa44f485e9047e 0x232c2aa917f131e 0x271452e84772316 0x12fc2424651a312) (w 0x29748bf81f30112 0x271424d843308ca 0x28843d68ca28fd3 0x329252ec76713fe)))) (q (q (q (w 0x4fc5c44ca38f5a 0xeec52e87e9194b 0x462c465855522fe 0x22148c489e70a82) (w 0x2714660849b0aea 0x461c39247e98ca2 0x27143f4853f0936 0x25ea328c9e90ca2)) (q (w 0x2af456c85dd099a 0x29c485787b513a6 0x11ac44289e10776 0x271421985751a36) (w 0x14fc4d889e70aaa 0x349c48e89c517f2 0x2a9c4d845758cc6 0x20840a08547110a))) (q (q (w 0x25ec04f8a3d1eaa 0xafc392865f0972 0x23e44b389c307ca 0x263c219846508d6) (w 0x2474190917f0aea 0x198c68d89e11a4e 0x3fcc20b4575938a 0x1e3c3d683050832)) (q (w 0x7c4550876913fe 0x1c8a3f4c321013e 0x2e7c1f086cb19a2 0x1fa40978dff059a) (w 0x11ac4f0833f12f6 0x270c4e284331a36 0xf34385917f11f2 0x198c4ce8575033a)))))) (q (q (q (q (q (w 0x26742ba81b70f8e 0x462c46589e9080a 0x41848c48651038a 0x101416883e48aeb) (w 0x267483081b913d2 0x16bc4d045758aea 0x29c43da8abd0bb2 0x8d445388850776)) (q (w 0x2c48bf82030462 0x297641286b68ca3 0x149c1b784d30f75 0x17742ec862b217a) (w 0x288455e86e90dce 0x29c42c987b10f6a 0x41821b7c3210776 0x8d48ba8201037a))) (q (q (w 0x194409c836f110a 0x2c48bf89671386 0x1b6449c4651923a 0x1fe43db8a71075e) (w 0x133469085dd1cb2 0x279c8bf865112f6 0x154a328c91d0642 0x80c8b28089105a)) (q (w 0x2cd40af82351b8e 0xc848bf84cd0dc2 0x20b60588c5082bf 0x263c442815f12f6) (w 0x19442aa855d0ada 0x232a0afc91d13ce 0x270c0e281b50fd2 0x19461e6819d11f2)))) (q (q (q (w 0xafc55085a31341 0x45fc32589db0cb6 0x1c22325c65f08ee 0x7c432685a307ae) (w 0x1d0c53380210606 0x192c3418821102e 0x12bc8bf88f912ce 0x27142bc857687af)) (q (w 0x1e6c1a645718ae2 0xd9408285778d6e 0x51c7d3854d0b26 0x274c38386d91272) (w 0xeec63d8ae9194e 0x279c442917f07d6 0x160c2c28723131e 0x1464385855517f2))) (q (q (w 0x10bc68d89e10a6a 0x15e629989a1138a 0x155460d85752025 0xc8439183eb0b07) (w 0x4ec4d085350a66 0x26c42bc8c528277 0x14cc217867d0276 0x2ef44ce413b8a6a)) (q (w 0x14cc29a813b13c2 0x15e61fc8eca8277 0x192e3c78ac322f5 0x263a326c65f1d11) (w 0x15b45c347098aae 0x25ee24b901a8f37 0x267433386571902 0x2e242fa8b87172a))))) (q (q (q (q (w 0x45fc4c781750d9a 0x218411888a693b7 0x2af42ec8c1d0b5e 0xd5449c883f0f6a) (w 0x278419090612196 0x344d0917f13b6 0x5a4102808903fe 0x2e7a3cdc79b131e)) (q (w 0x206c6d589db9e66 0x32cc27883ff0806 0x199c7a4911d09ee 0xc7c190886113c2) (w 0x26744f489c50632 0x10144534ad9a0c2 0x176c65985af18a7 0x13f64e284c309fa))) (q (q (w 0x263c2ae86cb13cd 0x1b5c4c74ca98dae 0x2f046484cd18aba 0x19bc83082c90cb2) (w 0x4182744c99d13d2 0x4ec48e4ff39c3a 0x11ac2199061059a 0x14fc6809013938a)) (q (w 0x271432e86570cda 0x27e229fc6cb173e 0x38bc2a749f98646 0x355c4c78f4b1d5a) (w 0x110c2348253219a 0x24e2680c435088e 0x43344c783a50fb6 0x7b422384431a02)))) (q (q (q (w 0xc841814d01868a 0xf8c68084bf0112 0x1fbc57d87a7080a 0x1d0c4fc886109d6) (w 0xafc166891d0ff2 0x1f1c04488d09a03 0x34040ce81b703e2 0x299c4fc886109d6)) (q (w 0x247415f87f90e86 0x2b44304d01859a 0x176c26184dd097e 0x45fc16889b11a02) (w 0x2b441c5165888e 0x278433384e317a6 0x169c0db87c722ca 0x17244e28cbd0b8e))) (q (q (w 0xde41f1517b85a2 0x199c03c87211d1a 0x221411d8192a30b 0x274c13d875f027e) (w 0x45c6d5804b1952 0x45fc1f18a1706a2 0x2c6a8c3c91d080a 0x12fc39584430e12)) (q (w 0x461c04480950136 0x134c07e893910c2 0x94c86684c309ba 0x45942f285d90bb6) (w 0x45ec8c289e11a02 0x169c47c89671386 0x26c42e485cb057e 0x271465e84530b8e))))))) (q (q (q (q (q (q (w 0x247416882c9080a 0x27e2221d17f059a 0x176c43087f90e86 0x12e44f084c309d6) (w 0x2e7c32a84451a9a 0xafc2d3917f0886 0x171c4d889c5197a 0x37ea221c2cd123a)) (q (w 0x13ae4e28dab1cde 0x37fc59483a11875 0x8cc6cf47099786 0x3e8c05c82549a03) (w 0x299653284c09a9b 0xd5412a839f1f45 0x367e57e8c00873f 0xb2c6e88bcd001d))) (q (q (w 0x43362ef84be9bf7 0x315a0facaf703e9 0x309a62bc667223a 0x10bc27987d10c6a) (w 0x3d8c67844f38852 0x1f4624c84848c6b 0x396e007800b1cb5 0x34a672d82c51a51)) (q (w 0x1bcc1598f571d4d 0x1a3434584e30d7e 0x1c728468d85d6 0x30ca728c2d518ee) (w 0xf0c7534d839b06 0x6242654f63878a 0x459603c84e30866 0x32ca8bdcdc31231)))) (q (q (q (w 0x3262343c6f30d0e 0x311434a86710c72 0x35ea622cf490d26 0x38c25f4c998112) (w 0x3802661c6931986 0x2482358c6b11786 0x13d42f449218b86 0x84c7da4d7b8472)) (q (w 0x171c11f85e69c03 0x8e48a68f529f6b 0x461e534812ea30b 0x179a8c4c4052275) (w 0x1bca8c5c5c70466 0x2b147a9518d8d7e 0x28a635f8a28958b 0x3d4e56e85df19d9))) (q (q (w 0x3f4a610c6731841 0x3a9c5d888150d92 0x39b4008800f0016 0x2e7c5d887048017) (w 0x2ec47f98ea6801f 0x325c24c8d49090e 0x1a241c5871f0e42 0x180c31c863b0dd6)) (q (w 0x1b346228bc10d92 0xe2c552899c8717 0x29f21c5c6cb0d92 0x3ee476946399f72) (w 0x10248518fea8dd7 0xc647248ee88e0b 0x13b421b840b082e 0x4182205c3eb09e2))))) (q (q (q (q (w 0x1edc382840b0806 0x10dc26185db0ff2 0x1bac36484ed09e2 0x102e1c584ed0d92) (w 0x13a413786731965 0x211c75383e08dd7 0x1b248524705963a 0x138a375c6eb0e0a)) (q (w 0x1baa382c4e917c6 0x2672205c38b0816 0xacc6f086eb8d92 0x138c35f863b0de6) (w 0x102e1c5840b04d6 0x4182509ca131289 0x284a5f1c3ff0d92 0xdac0ce8b73189a))) (q (q (w 0x130c2ed87f914ce 0x31163668eac9427 0xefc6228a131d91 0x1b2438286870786) (w 0x9c4360824517c6 0x10dc274840b04da 0x9161c584f109da 0x1baa1dfc6071e81)) (q (w 0x9141df85a7177a 0xc6456842458716 0x39242d383eb045a 0x2bcc4d48b1d10b2) (w 0x18ec70686f28817 0x102c5f1800a8e0b 0x1c1426184f109da 0x3a005c71d0e36)))) (q (q (q (w 0x2c20182ed0d92 0x8040c281708017 0x3e0038fe92102 0x1b245cf8bb11339) (w 0x2c543458cb2830b 0x199c65942ed89d2 0xab430f8a648e0b 0x1a343438315001e)) (q (w 0x1b3c06086cd077e 0x3942007c4e90e0a 0x3c1df8cfb0d9a 0x13a400581850e0a) (w 0x130c27884ed0816 0x1bac1df8bbc8017 0x1b2c1c582450016 0x195c24b881a8017))) (q (q (w 0x6161978e6a801f 0x2e00586c91fad 0x91609f821315d9 0x205c20c8e730d01) (w 0x1a842a8438b8f5a 0x25479781ee8817 0x84c7674497841a 0x1a1e166913e8c3f)) (q (w 0x1a0a38dc0710fa1 0x84c61c48598656 0x3a1c1a98e7c9427 0x6ec68f8ef495a3) (w 0x2d405d8ab31dc2 0x30e632f8b2c97c7 0x11ec5ac8d511315 0x7c4647876908ee)))))) (q (q (q (q (q (w 0x31162688ee1042e 0x1f44626c7251f79 0xd0c2b782f705e6 0x12ac1668ca1179a) (w 0x6ec0de8ab30176 0x325e0678fc51dc2 0x263464b8c451175 0x1ec5354c45833a)) (q (w 0x1a0c1b483f5053a 0x29c420b830501a6 0x1d0c3ab88170af2 0x8843ea8b350f6e) (w 0x4bc6228d26992f 0x1ccc3c182c10606 0xfac1b482e5054a 0x105c20c80d301aa))) (q (q (w 0x26143db87430eae 0x134433e83cd11c2 0x11ec4c5847d1dc2 0x1f42bc89ec85cb) (w 0x97c3b8874d1022 0x1f6174841906d2 0x34a2bcd1790605 0x10643aa82a700fa)) (q (w 0x1e4451787ad082e 0x197c596890d0af2 0xb944108d930d06 0x3b8426888e1130a) (w 0x262c23e847908ee 0x402c86342e588f6 0x85c11088bb1132 0xb9677082e5040e)))) (q (q (q (w 0x262413d86d51251 0x1a0c32f8fbf1662 0xafc3a18817060a 0x12bc56487d5166a) (w 0x13c4349457989a2 0x1d3636a8f2a8cfb 0xf2c622c687025d 0x22ec75b81f09aa3)) (q (w 0x39262ed89829c1b 0xa2430b8caf1631 0x185e1668f110622 0x81c78f90c71175) (w 0x2ac02080f8995f 0x2acc7828e349cd7 0x13fc5aa8f4c9c6b 0x84c739c9831176))) (q (q (w 0x2aca73ec2070456 0x3b266e38f0d2176 0x3b24767cf1f1175 0x39f673e88771dc2) (w 0x2264112820d1ce5 0x2aca739c2071cfa 0x22ec6128dc721ea 0x3b84112820d1306)) (q (w 0x2c1c1fe8cae9cfb 0x22ea657cee11ce6 0x8ac10c88771d92 0x39f443b4e739306) (w 0x32bc44c8e7d843a 0x9ec37a8b70995f 0xfac2028ea11326 0x2acc50b8929121a))))) (q (q (q (q (w 0x2a40b78bfd0642 0x31cc8c1890d0112 0x3c746998c17201a 0x263410389871dfa) (w 0x39f444c8ee1195e 0x2dc676c819a82df 0x3b3a0b7c16f1d9d 0x2264770816f036a)) (q (w 0x39f444c8e731cfa 0x8b44c1416f9dc2 0x3b82657c16f10a6 0x56c0ff8e73836a) (w 0x85c45d4e7d840e 0x39f60b788531cfa 0x214c73e82211131 0x89c43b4e7d82de))) (q (q (w 0x39f60b788531cfa 0x3a862168c8b212d 0x317676d818318b9 0xb942bc918b1e05) (w 0x3a844c68c5d1302 0x2dc486896d063e 0x3bc40ff8ab30112 0x22ec7828b1f1a66)) (q (w 0x88410b88771132 0x32bc73e8ee1044e 0x261c103816f10a6 0x1bdc2bc898a82df) (w 0x25b4049832305ca 0x322c4c984e71302 0x24342f585e72316 0x263478e885303f6)))) (q (q (q (w 0xb964c3822f1d42 0x3b840da822f1969 0x2a9c76d85e90946 0x8bc0e2898705ca) (w 0x105c1f583e485cb 0x264a251c31f0f6e 0x7a420289810b5a 0x128c3fc44e78b4e)) (q (w 0x133c273816f0bb6 0x2dc031806b12da 0x804429815b1566 0x3b8458f8ec903fe) (w 0x260c0fd890d045e 0x2aea0fdce7305ca 0x3bb2172c04502c2 0x16b42ec44a3880a))) (q (q (w 0xc642be8f0689cf 0x7ac03280f90106 0x139c26185a71326 0x19844c18c750bb2) (w 0x26044c3819b0aaa 0xac02282670946 0x27fc3f787ad1e0a 0x7ec45d813903de)) (q (w 0x196770816f033a 0x26444c4832b1c25 0x18f431f8637131a 0x1a2c53483408af3) (w 0x15e415e84750bee 0x26322bcc65f10a6 0x453c18c84c30d06 0x197c2bc80f101e6)))))))) (q (q (q (q (q (q (q (w 0x75c7828045130e 0xc42518981189a 0x2d6478280330056 0x22ec09c81ef0ed2) (w 0x60c0ed816f033a 0x262c23d894e8af3 0x1e842d689930cda 0x12ec429896d0122)) (q (w 0x3134250849b01e6 0x179c4c185790866 0x4cc0eb81db0306 0x128c4c0898700ca) (w 0x3c14019802b008a 0x4e40f787691586 0x6740fd88bb1dc2 0x1be41fd406582de))) (q (q (w 0x10641c982e106c6 0x1eb403283a5082a 0x7bc3b389ff0e7a 0x5bc47089850272) (w 0xf340fd88bb038a 0x3b844948981033a 0x2c2451640658532 0x3a842c68853131a)) (q (w 0x155427389831e3a 0x1fbc3d6816f130e 0x214c2708f348307 0x261c78e8aa70bd2) (w 0x13860fd88bb02de 0x119465e85370b21 0x3834772812e8a6f 0x5bc45d81f10112)))) (q (q (q (w 0x14dc0eb81928af3 0xdc2bc8f1d01e2 0x5bc4c381f10112 0x7ec251819d1176) (w 0xacc7708f05008a 0x461a2fbc3c5055a 0x1c0c429898b0796 0xe94022816f01e2)) (q (w 0x27fc3d682ad0566 0x130c76b894e8c6f 0x1b4434a866712da 0xcac097898d017e) (w 0x2240b784190796 0x2434538898c8cc3 0x214c07d80ab0fca 0x1c9436386370cc2))) (q (q (w 0x75c0ed89830e46 0x15540c9917d0266 0xb841fd836d0dce 0x2b0c3d684150832) (w 0x1d9c3b489ff1442 0xaec1e289910bee 0x23844c283a50566 0xf340e2816f130e)) (q (w 0xa6413484a31302 0x264c0328f05008a 0x3ea2fbcee11dd6 0x130c31bc98d160e) (w 0x24344b68a390a8e 0x3c7405580ad1306 0x19860fd88bb130e 0x260c3388c1d1319))))) (q (q (q (q (w 0x5bc4c3858d0afa 0x2c24373468b8aaa 0x214c345c68b1322 0x28845ac87ef0cc2) (w 0x7c43b3876913fe 0x67445d816f0112 0x6642aa81d704d2 0x1c9432f87230d66)) (q (w 0x1942fb819103b6 0x3bac4c98f05008a 0x198677081fb0946 0x15543f7882b0d15) (w 0xdc37685368d17 0x27fc2bc84e10556 0x6744c388530d16 0x1c8c35987250332))) (q (q (w 0x1942fb819103b6 0x7ec2518f05008a 0x19847708eeb1326 0x3cc2358a8689c3) (w 0x76c392866109c2 0x6440cc813303ae 0x19477589930bee 0x128c7828987008a)) (q (w 0x413458c40659dc2 0xf1a270c13103ae 0x3ea2bcc6f106fe 0x2c6417b867513e6) (w 0x17de4c3813103ae 0x1d9c4c88b09148d 0x4e40c381ef0b1e 0x14d42bc85f70322)))) (q (q (q (w 0x6740b789870d66 0x2c2450d41878aaa 0x3ec2be87f90632 0x1e040ef85cb0bb2) (w 0x261c0c387230b4e 0x260c782804102de 0x260445d8fbd0aaa 0x3b8403281fb0946)) (q (w 0x64a0c3c9871e3a 0x7bc044813909c2 0x14d60ce816f03e2 0x75c2c7c02b0325) (w 0x17de02080fb01f2 0x2ac330cefb1319 0x261c09984e10fca 0xdfc78b46758082))) (q (q (w 0x1c8c33a819b03d6 0x17dc26185db0b4e 0x19d6020816f0632 0x6640cd802b09c1) (w 0x264c33a8419074a 0x27fc3d687ef0df2 0x22ec0b781870a6a 0x1940fd84a31302)) (q (w 0x260c7708f050082 0xdaa0c3c9871e3a 0x138609c802b202a 0x7c42ed80892029) (w 0x1eb43da89ff157a 0x13840cc83a50832 0x76c39289930b5a 0x26040ce816f03ae)))))) (q (q (q (q (q (w 0x281229acf050082 0x66c0c983a50272 0x1040ce816f0a6a 0x2af427345359e0a) (w 0x106439087b51326 0x15540b783a50af2 0x264c0ef87248ceb 0x27fc261818301e6)) (q (w 0x4e401581ef18ea 0x26040ce88bb02de 0x3c1402081fb0946 0x261c78e89831dc2) (w 0x31320c1c555030e 0x19d40c1819103b6 0x128c4c088bb0a6a 0x3c14020806503f6))) (q (q (w 0x261c78e89831dc2 0x1f9433041db830e 0x75c58c80fb22c6 0x1044c381330262) (w 0x3ef229ac3191e0a 0x60c0c885790e42 0x14d478280411302 0x128c032818703b6)) (q (w 0x1c944c941839dc2 0x3c41b581df0b5a 0x17dc09c802b0986 0xc6429a81830326) (w 0x22ec0b7818703b6 0x7ec2518981033a 0x3b84782804100ca 0x1964c38f1d1306)))) (q (q (q (w 0x40fa0c1ca1f03e1 0x261c78e41878802 0x128e11d806483b7 0x3e2a29ac0dd2075) (w 0xb841fd87330f2a 0x3f43d6841506c6 0x30f45a3817313fe 0xe9409c802b03e6)) (q (w 0x23844c2819b0326 0x7141e6892902de 0x22445d8ee10532 0x7c42ce89808cc3) (w 0xc847f786e113fe 0x264426187e5131a 0xacc07d896d121a 0x29c05283a5078a))) (q (q (w 0x5cc130819900fe 0x22445d816f130e 0x11c330812d0266 0x29e11d81db1306) (w 0x3ec33ac4751f51 0x5242ce90208d17 0xc0c4ff8fb303e2 0xc843708a2f1fde)) (q (w 0x1a2c26187e5131a 0xf1415982bb1322 0x24344b68199074a 0x2ac056802b005e) (w 0x198409980a7002a 0x5bc4c3895b11c2 0x8ec0e283cd1252 0x3b8402381db1306))))) (q (q (q (q (w 0x1f0a017c0891176 0x1b9c3d685270042 0x15f44c88b090832 0x169c4c68b07031a) (w 0x130c26484cd098a 0x1fe441a85dd0bb2 0x256c4708985147a 0x260c11d816f130e)) (q (w 0x1554251826903b6 0x6440998590814f 0x1a520c6c2bb08e2 0x63415e818f0a6a) (w 0x41d20c7c0470476 0xc844c6818f078a 0x24344b680a70632 0x2ac056802b005a))) (q (q (w 0x128c02381db130e 0x13dc07d418f8112 0x4cc3f245918106 0x28c2330c23b0a6a) (w 0x188c0c686e90272 0x264458486610d2a 0x5bc4c385910afa 0x128c02381db0476)) (q (w 0x22ec01785550112 0xa2416686fc831b 0x169c69e46618da2 0x42f43fc89930bb2) (w 0x19844868321147a 0x1b9c37486251312 0x5bc4ad88e1130a 0xfac2d381e68cc3)))) (q (q (q (w 0x1edc55e84150bb2 0x2c2433088351066 0x9842be812d1322 0x5bc4c380630106) (w 0x3b840ed89830476 0x63c2aa80890946 0x6344c688bb005e 0x294765890c80c7)) (q (w 0x1fe41f582610f6e 0x14d451c81e9025a 0x18c07d84c30f02 0x5bc4c3818d131a) (w 0x11c0ed89830476 0xbc0c785550946 0x4b40f240639176 0x40ac2d38261031b))) (q (q (w 0x29c3fc896d0bb2 0x36c073890d147a 0x63c03183190662 0x2614044802f0aaa) (w 0x8ec0b7895b11c2 0x128c02381db1306 0x34f44c9402f9176 0x1b9c130870d025a)) (q (w 0x1ec44c48a210ef6 0x2644584841918f6 0x25b403f80830afa 0x130c26685a701e6) (w 0x5bc4c385dd0bb2 0x11c0ed89830476 0x243418c802f1dc2 0x13944b640638662))))))) (q (q (q (q (q (q (w 0x28f4538809f1612 0x261403187f90f6e 0x5bc4c3895b11c2 0xbc45d80470476) (w 0x18e198890d0632 0xfac58486c91bd9 0x3b840b78ecb14e2 0x130c33a80f2814f)) (q (w 0x29c3da8abd0bba 0x4cc09681730066 0x2434031819b0332 0x261c19882b3056e) (w 0x76c4c1823b02de 0xbc251804704d2 0x66c09680a680c7 0x36e0b78a71074a))) (q (q (w 0xa1c01b81810579 0x10cc130846d08c6 0x2d6a073c133025a 0x16400f836d0d3a) (w 0x7cc51b8393072a 0x4e420a899118ea 0x66c0c983a5078a 0x256c06d812f01ce)) (q (w 0xf34494816f130e 0x1e9c53387b704d2 0x3b842618a390ff2 0x4cc83c841481b7) (w 0x11ac2be84331612 0x1fe43db80db0f02 0x130c03f80831472 0x261c03180f901e2)))) (q (q (q (w 0x76c4c1823b02de 0xbc45d84a3008e 0x79c5848b9080c7 0x5bc4c387810afa) (w 0x3ecc856812e81b7 0x66c0c982ad0272 0x1fe43db8a6701b6 0x13c451c813312da)) (q (w 0x164407c84c30fca 0x261c031898d160e 0x76c4c1823b02de 0x128c770804704d2) (w 0x2e62031c02f1176 0xe5400f805906c6 0x299c3d381f30726 0x169c2ed836b0ff2))) (q (q (w 0x10541f582e103ce 0x1ce42cc40db8832 0x7c02c810d035e 0x7bc1c983950bb6) (w 0x27fc5738abd03e6 0x130c06d87ad0f6a 0x264407c85690aca 0xe941e282b30272)) (q (w 0x23844c2819b0326 0xf34494816f12b6 0x76c4c1823b038a 0x128c77080470532) (w 0x18c2aa802f1176 0x10cc231803681b7 0x3c403f808304c2 0x8ec0c082b3055a))))) (q (q (q (q (w 0x39e0968133008e 0x3c415e80831815 0x1eb44ff8fb281e3 0x243453180a712da) (w 0x5cc01880f10662 0x263407381990272 0x8ec0b789870fca 0x22ec251804704d2)) (q (w 0x4cc0318555005e 0x11d2053c0db025a 0x98421980e78066 0xadc03f80830332) (w 0x29c07c80f30566 0x155406d8133025a 0x8ec4c3802f00c6 0x1bf2017c1fb008e))) (q (q (w 0x3b840c38987226e 0x3b8401781871a4e 0x662031c23b00ca 0x1e044c6896d208e) (w 0x3cc041c7e514c6 0x1d424c84330092 0x169c5598173058e 0x78c0f48133025a)) (q (w 0x260c0b789870102 0x3b8401781871d92 0x76c0318065121a 0x362407c40758476) (w 0x169c2aa87810bb2 0x78c03f8e34814f 0x8ec0328b190262 0x1d4770802f030e)))) (q (q (q (w 0x2045b98b1880eb 0x61c11d806503c6 0x29a06dcee1005e 0x36e406d8a891612) (w 0x78c25380811632 0x260c0b7898703ce 0x194770802f030e 0x1d4020823b03b6)) (q (w 0x263451f896c81b7 0x3cc0bf85a714c6 0x4c458c808103d2 0x261c09c80db0266) (w 0x3b2445d898302de 0x2434770802f030e 0x8ec0ed806300ca 0x20a06dc0750082))) (q (q (w 0x2040f480f30b4e 0x261c09981311632 0x29a041c23b02de 0x79c0c88193074a) (w 0x1d402080db0106 0x61c4c1816f130e 0x1944868ee1005e 0x18e11d81db00c6)) (q (w 0x1e54385907f0699 0xb8414d873307f6 0x106420a8393072a 0x2c641af8db91612) (w 0x78c253808101b2 0x4b439e87ad03ce 0x5cc3b389ff01fa 0x4e401581f31e0a)))))) (q (q (q (q (q (w 0x24a40b788e1130a 0x22ec11d81c5079a 0x3b8401781871d92 0xfea032c0630112) (w 0x1ba417082a30e1e 0x1edc5108419082a 0x17646de87f90fe2 0x36e42aa83a51322)) (q (w 0x2c640c9819106be 0x169c253808101b2 0x23844c281e703c6 0x8ec0e283cd02de) (w 0xbc0c381db1306 0x19603280631dc2 0x1d626184cd0c6d 0xc8407d87e51319))) (q (q (w 0x176c3fc8a3d0632 0x2b4486896d00ea 0x23844c280410156 0x2240b7898712b6) (w 0x1d46f88ab280eb 0x2c6404081e90b4e 0x194099812d0262 0x3b2445d80630946)) (q (w 0x76c4c1802f030e 0x4da017cee10476 0x9b419e40638a76 0x31dc876406584d2) (w 0x224554407585aa 0x20e1618f6d227e 0xc84538809f18fd 0x2f241a290ca814f)))) (q (q (q (w 0x80409c83eb0112 0x145206cc1ff1aa6 0xbdc72f40db8242 0x457418840f185f2) (w 0xc8412241218626 0x1d447f780a082ff 0x260406787310b5e 0x6d4123805b1132)) (q (w 0x28bc10282030602 0x1eb409c8143027a 0x21dc41f83ad15da 0x2240b7895b11c2) (w 0x50e19081ed0ba2 0x8d46e388e30401 0x1d3453841819b76 0x3efc2ed87f90f6e))) (q (q (w 0x13744c0816f0b5e 0x7ec44c818110a6 0x2434494827b0286 0x35aa0a1cee10112) (w 0xd320c3c7430f4e 0x2b9c77c839104b6 0xc8453887ad145e 0x32c42478fc0831f)) (q (w 0x3b0c2b485652236 0x26445848c7b0c4a 0x69437f898f0d92 0x5fc43b802f1132) (w 0x256c47089850642 0x3adc494827b02de 0x24340a188bb012a 0x8dc56d41439302))))) (q (q (q (q (w 0x1e1c3cc818e835f 0x1c0c0edc737031f 0xeb4576813d0dfe 0x3bb44c081af10ee) (w 0x24c045808d12da 0x256c47088531d6e 0xc841e6898702de 0x21dc09c8aec827b)) (q (w 0x5bc11c81810406 0x26445848c7a83cb 0x9042f585550b1a 0x5fc4b6887709de) (w 0x4f40f288bb013e 0x2240a189830642 0x24a413d816f1dc2 0x6847974143921a))) (q (q (w 0x238445d8eb503e2 0x7a6494816f12b6 0x2c7c6e38df31565 0xfd439981e9046a) (w 0x21dc3b5802f1132 0xeac1d3879107d6 0x436c1828b33075a 0x23844c28ee10642)) (q (w 0x24a413d860902de 0x7a60a1802f921a 0x1e4c1548461007d 0x1e443aa84dd22da) (w 0x436a0fdc323060a 0x3e5c1fa825f074e 0x5bc47089851666 0xc8c1828a2f0f5a)))) (q (q (q (w 0x256c47081a10e6e 0x1e443b58e0d020e 0x3ad40a7827b060a 0x7a442983230286) (w 0x24a40b78609121a 0x8f42e241079176 0x14c26184dd1306 0x226486d8b331612)) (q (w 0x22ec75a8ead020e 0x5bc4ad88e1130a 0x1dac3aa8609130e 0x214c19183050f22) (w 0x2434494827b03d2 0x27dc4c840538286 0x6644b6858d09a2 0x1a455980251506))) (q (q (w 0x8dc6128dd703fe 0x24340b78d9910a6 0x1d2c3e141078272 0x11840bb852103f6) (w 0x30743c985db002e 0x260c26e849322da 0x5bc4ad8985020e 0x1eb43c88abd0eaa)) (q (w 0xc8c1828a2f102e 0x5e486827b10a6 0xaa42308521186d 0x1e4c34185db01a6) (w 0x1374249916d183a 0x205c3c88abd0eaa 0x41e1918305145e 0x3bac4f686c91dfd))))))))) (q (q (q (q (q (q (q (q (w 0xba44c887711022 0x1e4c3418625092a 0x28bc40b88e1130a 0x34c152827b060a) (w 0xc143c8875501aa 0x5de0b7827b0646 0x261c0b781af1b31 0x5dc268896d1dda)) (q (w 0xe5c1b081071306 0x1eb40298017072a 0xc143c68a2f0e7a 0x50c0f488530646) (w 0x23844c28ee104f6 0x2434494816f12b6 0x26243688ef4802f 0x176a00bc01700a7))) (q (q (w 0x4f4182414389ba 0x3bd4368898904f6 0x1eb451783211252 0x243400b83a514e2) (w 0x226209ecee102de 0x50c8b984051eb2 0x214c09e898309ba 0x1ed455e83211dc2)) (q (w 0x243400b83a514e2 0x2ed4050413d82de 0x1cc41f08751080a 0x16c00e83450212) (w 0xc041ca8391057e 0x2384029827b005e 0x28bc190892912b6 0x1ed455e87ad15ce)))) (q (q (q (w 0x243400b83a514e2 0x7b409e80cf02de 0x2a40f241779dc2 0x6ec4c48ab304f6) (w 0x3bd406c86d1037a 0x24a40bb89830472 0xe9448683211dc2 0x36609e816f002e)) (q (w 0x2b740bbc58b222d 0x1c0c0c741e5956a 0x5244c08f450dfe 0x238413d802f072a) (w 0x3b841e6892912b6 0xe9453887ad15ce 0xbe0b7890d002e 0xbc4c486ff16dd))) (q (q (w 0x260409e80d91176 0x260437f8f42805f 0x24a413d8b6c81b3 0xbc4c9890d0dea) (w 0x42400e81da827b 0xc041c8839500b6 0x28bc573813d21b6 0x29c43d686f50dee)) (q (w 0xe9401789930642 0x256c470890d002e 0x3b841e6892902de 0x10541b18734802f) (w 0x17e437288350f6e 0x183a017c329064a 0x1ecc4fd8b590c92 0x189401784190f5a))))) (q (q (q (q (w 0x261408486c91322 0x262c4c7816f11c2 0x3c84709413d9312 0x27ec5ac802f0c1e) (w 0x2e1c3d687b30c4a 0x42409e82cd227e 0xf344c48391072a 0xbe4c288e102de)) (q (w 0x2b9c3d686872065 0x1b443a6816f005e 0x3b8400b8929131e 0xa447d1402f9de6) (w 0x7c45f188ba827b 0x2240b78b4d033a 0x3bd20a4c2cd14d2 0xbc13a81490d5a))) (q (q (w 0x2c2434387ad13fe 0x5c77b898b01b2 0x14a0a4cee102de 0x52432c865f1c26) (w 0x2c2434387b316b2 0xc4418c80d91322 0x9d477b898b059a 0x5bc7708017005e)) (q (w 0xffc6258720802f 0x14e1668bb0805f 0x376a06ccf571d19 0x52656e85bf0c66) (w 0x1bca0c7c2a30c59 0x14c37e41db8afa 0x7a600b898d1dc2 0x3bba0fdc23d1d41)))) (q (q (q (w 0x199c01741e983d2 0x2e7c30b82cd1dde 0x263477081e90bde 0xcec88e41e9802e) (w 0x289a123ccb30fca 0x1a4c34783190c46 0x264458482470547 0x261c0b78b190d82)) (q (w 0x1c8439285390d66 0x91e00b898d0cce 0x9a433386cb1d19 0x91a154c5ef173e) (w 0x91e7708b1907fe 0x12fa156cb790f61 0x199c47742f78162 0xbe67ab8dc316e6))) (q (q (w 0x1c84192c6672065 0x36d4166903286d7 0x3bd41b586bd1e22 0x118600b898d1dc2) (w 0x7c40f9814f1cfd 0x11ae5de9032829f 0x3922236c017131a 0x1a4c66284c31656)) (q (w 0x2af423685a70e3a 0x1b2458484150f6a 0xfac77a898702de 0x263477083ff1e22) (w 0xab420a446d802e 0x1c644c88b090d22 0x3c4423686b30d72 0x3b8423083eb07fe)))))) (q (q (q (q (q (w 0x3bd400b898d02de 0x11863a58ff8855b 0xc7c2ed8b7d0035 0x214c4c1809318f2) (w 0x28843a98abd12da 0x138c3f28c09166a 0x1ec43d987b50986 0x105444c82a30f5a)) (q (w 0x26141f584050e32 0x1acc4c3816f12b6 0x260c5608bac8037 0x130c3f28c0910a6) (w 0x5bc39282a30b4e 0x6c192846d930e 0x1ae435d89911612 0x5c4c689290d66))) (q (q (w 0xab44868ee11dea 0x13e466f401b8532 0x130c67043259656 0xc944c185db0da2) (w 0x261c0b785a70e3a 0x1ed455e846b0dbe 0x3bd41b583eb082a 0x2e1c0b78017131a)) (q (w 0x6c7958ef50d2e 0xf8200dcef51632 0x91c74f832591de 0x6c134835307fe) (w 0x6e1568ee11dea 0x11b2123c32507c5 0x1aec48689911612 0x33ec0c28df50d66)))) (q (q (q (w 0x24a400d84030ce6 0x3b8477a8017131a 0x6e29680da802f 0x372200bc0171dd9) (w 0x35b206dc7ad0bda 0x29b477c83ab0496 0x27a20c2c27b0832 0x3e9c55142ad8da2)) (q (w 0x24641f585f5002e 0x4184156864f005e 0x419c5e184b90caa 0xc9636885ef0c36) (w 0x2f40d78b251806 0x18044958d13117a 0x12fc04485f5002e 0xfac7f187ad13fe))) (q (q (w 0x1954327802f1232 0x186c15690610972 0x2f0c5e086d10bde 0xc940dd8c0286d7) (w 0x425405e81af04ae 0x1eb44ff836b0dfe 0x1b45e086011fc6 0x246420283eb097e)) (q (w 0x12e432a864f005e 0x186c15690611786 0x1532192c6d10bde 0x3ab41b5cb471682) (w 0x15545538afb123e 0xad420b84750f5a 0x180469a8b270632 0x185430e85f5002e))))) (q (q (q (q (w 0x324473684bf0112 0xe0c20285cd07d6 0x246468c842b1782 0x12e432a864f005e) (w 0x186c15690611786 0xdaa235c6d10bde 0x15543d6831915f6 0x3ab423a8415057a)) (q (w 0x794025891f0792 0x11ac09783250162 0x18742fa80170c02 0x39b425f80890c2a) (w 0x10142e683eb1922 0x34642158bc10706 0x1954327802f1232 0xab48308bc30972))) (q (q (w 0x12e36885ef0c36 0x2b6c37f910720cd 0x1734025820722fe 0xe0c0178919080a) (w 0x2f0c30082ad20c2 0x193c32a8d191782 0x1b442f7861b0972 0x156c3e1404b8856)) (q (w 0x2ebc49942ad8aae 0x20ac62443259276 0x1be435b436b8f5a 0x152c28e869b1996) (w 0x355a235c8270fb2 0x11b65348b4d0062 0x5b40b48c871609 0x1b445c944a38da6)))) (q (q (q (w 0x393a272c2cb190e 0x128c7f280c10da2 0x304272846d126a 0x1772251cd37165e) (w 0x11b462c45158abe 0x21240608b2f0a5b 0xb344244535800e 0xc47d180071ab2)) (q (w 0x141c5f845578066 0x19b4329866713ea 0x2efc1f7893d0e4a 0x74c117892d10de) (w 0x70411981d50462 0x14d400480071256 0x3e8c2ab8203040e 0x29a449183150632))) (q (q (w 0x2d7c6b441d38182 0xf8449c82ed0d4e 0x1be41f586ff127a 0x176c3fc87b7082e) (w 0x81c498892d0b5e 0x2244166892b0986 0x3bc18c8535036a 0x74c01a8d35176e)) (q (w 0xbb606085570406 0x246487d86ad07c1 0xd0c13687d71796 0x3bc17685df09da) (w 0x34d414382cd176e 0x155c10181d3006a 0x74e62c88490182 0x74e0e984a31091))))))) (q (q (q (q (q (q (w 0x17cc2a786b31b3d 0x21bc49d8e77123e 0x11b444742ed802e 0x24ac4248d37040a) (w 0x139459443ef801a 0xfbc58288491a6e 0x2124003852c87df 0x3162236c3ef040a)) (q (w 0x2400381c114d2 0x7061f7803108da 0xfba251c3331dc9 0x223a236c46d190a) (w 0x27f420d44e5976e 0xf8421d83eb0c26 0x17d471e891f002e 0x223c6ff85ed1782))) (q (q (w 0x24cc27283190612 0x1c49382750522 0x223a148c92b040e 0x11b4495829114d2) (w 0xfbc0e082031bae 0x243c58241c183a6 0xa460e080bb016a 0xc2638186ff1235)) (q (w 0x20f449183ef9256 0x2d405d8b050522 0x2ec6ab41c18382 0x34cc5a6877903fe) (w 0x277a148c233036a 0x212489d8291080a 0x310c41b41c18382 0x4e408e82ec8523)))) (q (q (q (w 0xa444828dbb040a 0xb3449a892b10da 0x6ec68f83591a76 0x1b24585892d05fa) (w 0x24cc21d81c10da6 0x74c49389390da2 0x21a08eca571712 0x191407a900d0852)) (q (w 0x2c1414380270062 0xcd416583150d2a 0x212c49b8f6d1dbe 0x130c48284cf099a) (w 0x24b40e9892705fa 0x24e436486d10382 0x37fa148c11d14ae 0x16bc49a86290bda))) (q (q (w 0x6d4630889108f6 0x24bc1018205040e 0x24ec49688d5124a 0x70436986c91616) (w 0x24e436889330876 0x295c5c481d3124e 0x2c1405d892b0522 0x431c448411d823a)) (q (w 0x311c2d7886d040e 0x2ca408e42ed8d56 0x24b449582ed0272 0x70436986c91616) (w 0x24e436889330876 0x295c5c481d3124e 0x45ba08ec8490522 0x2cb20e0c04901d2))))) (q (q (q (q (w 0x8644d741d38cce 0xbb650184148523 0xe7418b806921d5 0x106e24089de873b) (w 0x2a9a236c3af12a9 0x106e56d8f190836 0x2b6c2658cc713d1 0x12942bd84ef0836)) (q (w 0x106e55a8f19154e 0x277a23dc20d1151 0x344a20dcadb0836 0x129649c88cb22fe) (w 0x6b64cf81ad12a1 0x24e44f383af14e1 0x30ec1688a2a89cb 0x14b660187da8a0f))) (q (q (w 0x2d4a29acf831369 0x4ba2abc2670ce6 0xc84180455b8242 0x164619982888af7) (w 0x8a2cccd1b0015 0x9cc66889d31cb2 0x2c6c3bb87750aba 0x11644e189670aca)) (q (w 0x8e4f384cd09a6 0x153c2a8851b0a21 0x146e33491648a23 0x177e8bf8cd10bb1) (w 0xafc59a8cd30cb5 0x3b2c2f7cfdb0f5a 0x33a22f9c72507d6 0x185e4e28add1ea6)))) (q (q (q (w 0x7c2316cf89082d 0x18ce04784dd18de 0x13340f88b3d07ad 0x418231bd17f013e) (w 0x2f3c2804649a19e 0x3d2415b8aa48a03 0x19d611e8c128cc3 0x3f72345c2331825)) (q (w 0x22404982010462 0x151c41087430606 0xafc693812f0642 0x197c0da840507ca) (w 0x41844ce86671faa 0x20fc367892a8a8f 0x20848338dd90f6e 0x1bbc6a98683045e))) (q (q (w 0x21544cf910309ba 0x199c5f3812f0cbe 0x6d4202899d1a4e 0x1e6c87c87c68d23) (w 0x8bc4428e2f131e 0x21844f08d530dde 0x2f9c34886ff22fe 0x199c0978fd719fe)) (q (w 0x197c2e8899d1a4e 0x151c83081b5080a 0x1a463678d4e8a8f 0x3bd41818b171851) (w 0x1e4366808917ce 0x2450b8def040a 0x4bc15f8cbd0d22 0x1c9436285a71a4e)))))) (q (q (q (q (q (w 0x181c1f2899d06f2 0x8bc8338231040e 0x10140da83e30a8e 0x151c6a9872120c2) (w 0x1e68308405036a 0x151e6d586ff20d1 0x1a4637f876d1949 0x1bfc7eb90771005)) (q (w 0x1b648c082a28d37 0x1c848ac89e70d66 0xcdc6d583ff1c3a 0x13f43308ced1e92) (w 0x28f43ea87f90d36 0x259c47c906115b2 0x3f5c04f86ff1386 0x13f64f4899d0cce))) (q (q (w 0x2cd40f885a31b51 0x38443fc87ef14ce 0x27c37f84fd13c2 0x6fc1f244fd9fae) (w 0x4ac41f89391d22 0x1542d281cd0a3e 0xb04028800300c2 0x1ccc12f87830eb2)) (q (w 0xfac1f882db053a 0x1d843d684170832 0xc143b289ff0fd6 0x41841e68ab7147a) (w 0x259c47c899d0c8e 0x7b456c82bf1386 0x1bfc453820d034a 0x196438e8e908007)))) (q (q (q (w 0x9143e38b9f1272 0x35c48338447088a 0x3f5c27a81e5097e 0x23c04f82ff10c2) (w 0xafc4ce90610112 0x27144f48add0b7e 0x29d4001412b95b2 0x169c4f0812b156e)) (q (w 0x27a42e388a7041a 0x33ac5d840038dfe 0x271456e85bf19e2 0x1c745b483908257) (w 0x2e7c4e9865904f6 0x7364ce89e920c2 0x1f1c32c871d1a8d 0x27a40e68d7f0096))) (q (q (w 0x274a0e6d061133a 0xc0c536808917da 0x2246a586208d37 0x297c25c86dd0c9e) (w 0x162423285711982 0x27a468b81cd0bc6 0x10ac572869b057e 0x193e49c899d138a)) (q (w 0x4fc0bf82ff03e5 0x2b9434d864f1c36 0x28bc4ff83ad15b2 0x24e441f87ad15ce) (w 0x10ac4e28cf113c2 0xbd217fc9e9133a 0x3e410080f3037a 0x453411c8d3308e6))))) (q (q (q (q (w 0x22404f8eab1196 0x131c35a44738852 0x142c28784af0d4a 0x30042b1854d0b3e) (w 0x1b2c0a389e7178e 0x288413d89d316da 0x1ec486d8b3515f6 0x419c41f83ad0f5a)) (q (w 0x45fc4e18967155a 0x3682285c4530dfe 0x168c550469b875a 0x178c7388003095e) (w 0x1a6c4428aa702ee 0x142c70d8a3d0faa 0x10a467689e108e6 0x259c47c899d20c2))) (q (q (w 0x2b644f489c51386 0x142e37f917f1fae 0x175433686ed0e3d 0x2b742f1813b0866) (w 0x27a44e2899d0a16 0xfac331450b8dfe 0x2b6409d84170866 0x198e4e2899d13d2)) (q (w 0x27846bd8e710c95 0x419c70086611196 0x1fd42c689ff0a8e 0x17543d687b30cda) (w 0x263c09d86630866 0x2b743eb85e30ae2 0x27a44e2899d20c2 0x2472325d17f1fae)))) (q (q (q (w 0x1a0c738864f1a6a 0x1ecc72c8b590db2 0x21841958419153a 0x2b9c10488cb1af6) (w 0x2eec453865f145e 0x27142ba83831946 0x1554215917f1342 0x15c44c7846508e2)) (q (w 0x27a44ce842513c2 0x279c2c590670776 0xbfc28543838b12 0x42bc4e986d91272) (w 0x11c42aa917f1342 0x162c833858913ce 0x27a44ce842513c2 0x494094857688e3))) (q (q (w 0x51c1c9817b06ce 0x232c69a87091272 0x28843ad82090dce 0x1eb43d889ff15ce) (w 0x229c238891d0d0e 0x263c1dd83830b8e 0x11942b889e720ce 0x3dd42aa85890b16)) (q (w 0x268483083cd133a 0x15da094d17f13d2 0x15341b381050a52 0x2db40a3839302f6) (w 0x188c67889e10c4a 0x27a47ba86e90dce 0x271483083cd133a 0x397c38e85e2820b)))))))) (q (w 0x384c33f83190986 0x19644f0865f1cb2 0x2db436b85f500a6 0x1b7c082856303d2) (w 0x267483082cd22fe 0x82c93913d2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,599235522865331109519539134495),(2,14794586003383372562438),(5,1139547611097399374),(7,1062978719844016334),(8,1026919682631073939),(9,657604719695413264),(11,14362787926),(12,1188999232510689289),(13,121510397894811),(16,8377647825138995449960361045000223),(17,7261716729511002013688375292928081),(23,1139540460647653546),(37,1040456322452676809),(41,9335137998015013806255),(46,562165413741641321675455296180960576946210),(47,9187568552324171063504),(49,995394484165582994),(50,131953543487662),(58,4746613740603850056077746822660248),(59,16616688715103144019930474951534026758),(60,9335142459828568408161),(62,239462751331143693280736537123091560457824019691970570),(65,463042471580566865076612751382),(83,34155069241904340769439775),(100,927837191354318991),(101,1026942225639661710),(107,370271081356612996638333846223948859146246),(108,9335169527061367193785),(109,1445780281935847462),(115,70125667467947568205463687),(117,544756790596415182150296567953),(120,1067482316853862573),(123,594274089419844137426158207116),(128,708186330525489717430808944659),(130,2305148694997850676985476979906795201502697941810408783897),(131,153824247165768652291024141555170449432590),(133,4103505916690493054526937070523963172245274690),(137,534854176828936409132123234440),(142,100067303481398),(144,8486322025807343861928),(145,9150620989088540336225),(147,3166841946425577600608726120151796729356886022),(148,8929237560902553247858),(149,626470808782878217314353102962),(151,1425454),(157,9335142491718163513391),(158,1040445325121503367),(161,12987016787981905428497),(162,9335174022963675136160),(164,76473450461725696653500592),(167,8296213649545309759541139105619982),(172,76473450479738993235148974),(175,614091405917818391128955560033),(178,6752197464743073595478),(179,824252750724522122),(183,14362001441),(184,963870386017198219),(187,123708548259985),(191,4169211884478937686041),(192,64684431147822691342467158),(193,2066251526631850197006),(194,3568530310478500476254429429015154315518902304),(195,1072112596985051201050039861270),(196,1121528814205984976),(197,8965964399368870273158),(198,66496823744058005826723980),(199,2271889873848535090615370587144226),(209,85765866643483),(211,711654509138894875),(214,1080966172666748955),(215,9335079445721024553113),(217,9150666050926625734753),(224,42041460221606552703925741808837075081),(230,28319292914299442730553020207010146335020829564975),(233,9335137998013403193519),(237,75264635327079107953885337),(242,1139536065151049873),(250,26297162157915291007500302),(253,1085492869622636697),(263,3579078221848289452046),(264,711652313672663073),(271,8855139800492855271457),(276,702645114417979425),(290,247724370334834713),(291,8633923006042299809964),(296,1026919682631073959),(297,94018043199622),(298,98416089710726),(299,124804368777350),(302,20771479608897131179524977966769889294),(303,14905419600110310195234),(304,92918531571846),(305,95117554827398),(306,99515601338502),(313,194621209395299),(319,2515308503280075497716417898545186),(320,10847144907794660253702),(321,3367551376800415145275499728778367004074852381),(322,9150427321111833264248),(324,1040428282691272873),(328,1080987063387693087),(329,1035937327380496551),(330,1035927981128999046),(331,1035927981531652230),(335,932325396946477086),(337,72846488431799449416040480),(340,9335142504913243177129),(342,123314123386405015691821122),(348,13872496536165005320217),(352,10994736881380184383498),(361,76473450479738993033724076),(362,1053937981860438154),(369,34155991763780352531103776),(370,6752269527285920596103),(374,2213861508018545573910),(378,918831641232777354),(379,936862535235395729),(380,76473450263543670596026540),(383,40213852948657339348875535538914066457),(388,56523997470041351245226038),(391,788223404620783751),(402,931005871429744064899861381174),(415,114363102478471),(416,131953275027600),(422,11289920815357093109778),(429,1085496716705276043),(430,1089971177462849682),(437,124528251687765581851000857),(439,164715609380834053907656073083750474522646),(440,127243722429311588778786836),(450,134700644655253),(453,1020137857006408304802432155680),(460,136351858450599),(462,56524034381555443589931159),(463,62568811071597777008279690),(468,11437373169657520111641),(479,9335174032310597722319),(484,136351858475160),(485,1441182670238515217),(491,454657453868547356229094253940381680132110),(503,6899902034917157134390),(505,15089999657227509891106),(507,8301994203254759858316),(509,2515266397298923014271456770277404),(517,12618090908207934758934),(525,8412728721337906045073),(530,1139543212648243401),(531,2434136767347830231678982132613144),(534,1085491218744606873),(539,123155906691105),(542,2028466291749552967052931537059858),(543,623996742093032377856596467912),(544,12027736546106405347334),(545,42041744291720667438282244645521866783),(550,1040445877024571527),(559,1139543212648267957),(560,80095025335184220712615965),(565,123323051700608133906350132),(566,1116994966062047287),(567,4564077006535383658611958229401744),(569,40213710929699850220047252904575623183),(573,1116978477548183583),(575,12175328519691929477130),(577,8671005660219421343883),(582,13245271208861257801798),(585,15200626076826045120544),(587,64639512227612888347525847018241212431),(593,1085463728806281351),(594,86447125146319662665621518),(596,279803768576604364068803043350),(613,8671005660219488985293),(618,122407908650548009959440401),(621,111230326070529735120338992),(623,2028478670243140771177216585777168),(624,217805806949117113752611850760954694590490),(625,1085492868750647503),(626,792356587472503332431622168608),(627,12987070831177367224352),(629,626470806790395641032617558130),(633,626472622171607640907651326121),(634,1026944424327389329),(638,599225242272916937949978034207),(640,594276508710496062912792690845),(641,8265136755452319170704),(643,599234010305928438636254216331),(648,846853145309220564801958363154),(649,581901340111485295569820836040),(650,12986944724889504055321),(653,616566986015747811328042590413),(661,119311374639250),(662,767579347911589341587751493663),(663,626468388938715869480406302854),(666,138554170409056),(667,5132063716900395002652669618127005),(671,626472924439956026663842168946),(675,133052987965608),(683,9335169526511208628397),(685,8486322025807008301102),(691,123314123386405014953541657),(695,129206173704365),(697,1103511113872875695),(698,1089992070666625138),(699,307044495029234019142147137554),(700,1103501218134016168),(701,1360149213027319846),(702,1121521666105114777),(703,9335065899184390094926),(705,4908887883289421818557824592379936),(711,65287897906425678936473735),(712,1085494515534741673),(713,279801047312774487000865751060),(716,76473745654670720771915854),(729,138553498763357),(730,123315045737123898500644930),(734,7140032177226189398194071995605024),(738,9187505493131415257245),(746,626472622208501129055070486728),(751,106394401390617084824395868),(754,1585386372356341792),(759,53340060561392211089862137095557095438),(761,344404972316776364673720120953066313883662),(762,1859799),(763,4381515510643743258064598974210183),(764,4316799350066922192914),(769,16175112400),(779,626470808782878217314353397874),(780,128106460790951),(783,270246216292581401),(787,16926990841650492131713038),(788,1349335297463611990350640413746811213680492578),(790,2213825479221526609934),(791,500915584819723041118006952914951292125218),(792,1121528814205984944),(793,2292179709579346624818027962777617),(794,626470506330030859574549512361),(795,40211662173569042652967710045474381850),(796,1139533863711998048),(800,1139544312226742453),(801,1080992019110232232),(802,1117020816129196200),(804,139104462545035),(805,73148314058380219981381679),(806,129204025663563),(808,40212940071849610804134917673513771040),(816,1139543212648169641),(818,307042076882487431396084695084),(821,9150670557278186635437),(826,1013430875927584921),(827,626471413208890032881357258924),(828,623994626140594960057253593254),(829,9298240006267967209642),(830,1085497266461343889),(835,11806974655902626807840),(837,1013430875927601309),(838,5132066196709630056607006040924331),(840,3579078195460010352663),(844,931039112868091513011654033446),(845,2029358038484431085582),(850,1819518576525467666),(853,29319845722928921377816598),(856,74962403921718345767469234),(858,14942313105852063088706),(859,13724936101522781667380),(867,1117027414004367540),(880,124523824041332732282142752),(881,206716307021912),(885,2040042),(887,34156139337730741036646417),(896,131953878524016),(898,76473450479740094089068732),(904,8855364996965891448886),(906,108505704541429080116363312),(909,121509860958363),(916,5030631862444457987391903245279264),(917,14351864145614343323654),(918,8486466158039661658246),(919,14499438098204019736582),(920,14647012050793696149510),(921,14315123789751604543522),(922,2312442300355490579888528234397714),(923,14942159955973048975366),(924,15089733908562725388294),(925,15089887040847405711394),(926,3449143),(927,11843354693006099537967),(928,1932097572630560800),(929,3547439),(931,3285257),(932,3318025),(933,3350793),(937,3481873),(938,3514641),(939,3547409),(941,3449113),(942,3547417),(943,14206428078128464511811598),(944,3416349),(945,100949475365906288218857546),(949,3514655),(950,3579078225696647274521),(951,14499591230488700059682),(952,14647165183078376472610),(953,14794739135668052885538),(956,788217906391629963),(960,125359158403281),(961,3186987),(964,918845935957803149),(965,2629935),(967,3481903),(970,3186995),(974,3219821),(975,2892087),(979,3547447),(980,9335137998013738647697),(981,80273610948675),(987,3547457),(988,14647165200672710262850),(989,2515308503280075497729613917339700),(990,3318087),(991,711649014735487006),(992,1612416774937829414),(993,15052993570294320398402),(994,1035908187906162790),(995,1089951383434608754),(996,8412728725739174199456),(998,24181431311140196295327758),(1000,121509860958346),(1001,76473229087284912872612040),(1003,1139539913106481325),(1005,11437373169657520209951),(1006,1085481323139948679),(1008,16912924726),(1010,1085492868750647441),(1011,3383643),(1012,168798831366662512237071235534076011315226),(1014,1080944184179867760),(1018,1139547609687875765),(1019,10551893412126692425745),(1021,6899798441129268748321),(1022,1139543211440201929),(1024,34155991763778151293124625),(1026,31435871654542306642878486),(1029,968361891486376071),(1030,299610809352784937852564930577),(1031,1116972981198831736),(1033,4464634540573118103584),(1034,1053922586415644778),(1036,226503153811488),(1037,1062978719843991756),(1038,1090000867430719627),(1041,1089975025887764626),(1044,122408203798455938494070850),(1046,968387730009694353),(1047,109412615340170),(1052,72846488553454369890590864),(1053,62476231120297846563851675032787419202),(1055,11806425144171730042905),(1059,1026919683100868776),(1060,12483739702),(1068,1657386792527724561),(1077,138549069094945),(1078,57128644878783260614418486),(1093,86871888756769),(1094,1441184320109936669),(1111,1085496717645291693),(1112,1139544862318485692),(1114,6862832853051513225232),(1128,936862535436583047),(1129,4464580488581496635424),(1131,450658537199416747288189943862),(1133,102264380407942),(1134,7896026202252887867535),(1135,927821796849270862),(1139,80273610948698),(1141,1008886590141939808),(1145,2213825487468602114080),(1147,73450877460084016599351430),(1149,1445717610041311280),(1151,4169450593402606714912),(1153,1135033012259750056),(1155,6715331001493094449206),(1157,1360181098931675150),(1161,103371643597287042329468950),(1162,138550679658550),(1163,563003285641232413),(1164,8929070911221921120426),(1167,136351656902713),(1168,9335169527061703041229),(1185,8265105217604838694970),(1193,139102986346675),(1209,927840490828922958),(1211,128656685899854),(1213,114912589373578),(1230,1982698),(1244,1035926881885814886),(1254,720663362091032723),(1261,76473487400253688770855081),(1263,2064618),(1266,138554573144176),(1268,2064626),(1270,13429788191944845393964),(1271,95667176218673),(1272,12322934001327489499206),(1276,11142342353119804121105),(1277,3383655),(1278,2941249),(1279,3383583),(1280,2629919),(1283,1616818657659502606),(1284,9150621011627119288416),(1285,9150621011629736509529),(1286,69518842983037269615321177),(1287,3088695),(1288,871584749913088801011032358944),(1289,1288077324264357913),(1290,6420237140058287759494),(1291,103366643605651),(1292,1058459725644046478),(1293,238048025903136),(1294,2941215),(1296,3449209),(1297,1445722007819452472),(1298,1445722008624889912),(1300,1139547610761928917),(1303,3383599),(1305,1697910392007360544),(1306,299615645461932312132019552281),(1307,36574286124865180886564896),(1309,62871558931738411075223692),(1310,8782530966338077492384473463119886),(1312,16644522104),(1313,12483543070),(1314,116560246309013),(1316,1085491219147604103),(1317,36573843430029008950460454),(1318,131953878499419),(1319,16107651184),(1320,15436562534),(1321,8855473062466563088465),(1322,3427974836415235819003942357270562),(1324,4464634531776756580384),(1325,3481959),(1326,14905527722240192970804),(1327,8412692695292820635790),(1328,3023183),(1329,1026937277300465809),(1330,1053956125546889354),(1331,3547423),(1332,1058448728514674830),(1333,2515288693821595256373964144181282),(1334,11142297321521979711530),(1335,4169450606595873783822),(1336,1441214006924009504),(1337,1080949679992873053),(1338,2482463),(1339,86441553801713007995387935),(1340,1080949679992578107),(1341,85767947264059),(1342,15033909344),(1343,8670739917045080899614),(1344,15033172027),(1345,932333094467477639),(1346,1917114),(1348,65288783476248604570755208),(1349,106393368057717874364260432),(1350,1094477525801844870),(1351,932354531118497878),(1352,1013423728900579470),(1353,1013406134097330321),(1354,968374535870169230),(1355,1396182408629731366),(1356,3023207),(1357,1139544312227045589),(1358,36574175493949131160223792),(1359,76473524289237686672859340),(1360,14508844018487257410519054),(1362,1139543212648366288),(1363,1026944424662892697),(1365,2213825479221526577166),(1366,1013424278857834649),(1367,1085491219751624864),(1368,932341340871843994),(1370,1026944424863801489),(1371,10551947455322220896270),(1372,76168193357941247314985006),(1374,3514721),(1375,2892097),(1377,3481935),(1378,9335137994166656237728),(1379,3514703),(1380,24181431311148993462222862),(1381,240188176272891670371462545434),(1382,2064570),(1383,707150362641645626),(1384,581900431904289392926215250055),(1385,1134987379708313724),(1386,9335079445721964486863),(1387,9335079445721628926112),(1388,133048557772847),(1389,9335079445721024561305),(1390,1139536065151606984),(1391,716150961873731630),(1392,5866722219609308217422),(1393,1445681871819423758),(1394,1026944424327389391),(1395,3383607),(1396,4464634531777025081376),(1397,2213861520664204541974),(1398,2029358041783033077782),(1399,26599578080273431238426646),(1400,195611453197918226425913270294),(1401,16980418780),(1402,3449175),(1403,1292580927314640918),(1404,26599578080272879938953242),(1405,3383639),(1406,3088727),(1407,10588822942266880737311),(1408,151046518514938761147261861910),(1409,1292563332980850710),(1410,819735405792378934),(1413,9150593984536427307062),(1414,1589819052812550214),(1415,1117015865104793657),(1416,932347937941610635),(1417,68008792688825782694953014),(1418,932341891634380959),(1420,963869287847886934),(1421,14315123807345938333762),(1422,16980418748),(1423,842261101920067731),(1424,1589797059895279630),(1425,194067829227552),(1426,842260551895662682),(1428,842269348257251467),(1430,1062978718233223343),(1431,932341340804694166),(1432,1094504467595583658),(1433,2213825487468333629454),(1434,3383631),(1435,1589814654229102662),(1436,68010231755555856700014646),(1437,8892357587952868196564),(1439,10551929453568162258970),(1441,1040432130981970062),(1442,13208413754460270542886),(1443,2066251526631850164238),(1444,932325396946477102),(1445,121508115734677),(1446,1058448728716075162),(1447,842269899086766219),(1448,14508844000472858901004302),(1449,9150670557827942449320),(1450,8892344074954157195424),(1451,72543814295617704243101838),(1452,3481969),(1453,282270278373146871828672757766),(1454,94018647244934),(1456,136351858475181),(1457,833263249520951440),(1458,1035877396009836583),(1459,1035927975893524519),(1460,103366643761203),(1461,113812742193233),(1464,4868313148474759945618195741835400),(1466,2028448957264014187361744988487686),(1467,2028404384168011861222355525255174),(1469,6899798441129872670736),(1471,55616823422433217888854151),(1472,136905438937174),(1473,16711041110),(1474,136355750281302),(1475,8053997654),(1476,7651115062),(1477,2213825487468602064910),(1478,936862532081139847),(1479,36573843362457421347078166),(1481,8486322025257252348046),(1482,136349642858551),(1483,819740897712545809),(1485,13872496542762075086873),(1486,13208332681418425950255),(1487,16242229475),(1488,932333094467453063),(1489,139104060145781),(1490,129207784136843),(1491,129207784259693),(1492,129207784038539),(1493,36572072326404258522251296),(1494,11806461172968749006865),(1496,1139543212648317098),(1497,1508768004556062768),(1499,1058448728581857422),(1500,4169432578454072852497),(1501,86749762600709384632008729),(1502,1139544862318485724),(1504,2040035),(1505,1859767),(1506,1117027414004408500),(1507,34154183771167204275593238),(1508,2213861520664204410902),(1509,103915594293390),(1510,96218677321870),(1512,1612416766616059942),(1513,1085481323139809415),(1514,4464634531228745654297),(1515,3514711),(1516,1085497268072218825),(1517,1080977169931051089),(1518,1855617744771940408),(1519,1085491220020134095),(1520,86441553801710807428620317),(1522,7416487435123968778406),(1523,131953073455153),(1524,131951059410991),(1525,13208413754460270772294),(1527,3449191),(1529,1080963428250878096),(1530,74962293209726508034818248),(1531,1103507267595632840),(1532,1026944424662982860),(1533,1013430876397363357),(1534,1121521666642092236),(1535,8412710712440176369806),(1536,13872496542762007986201),(1538,932356186829086879),(1539,3579082729847909646365),(1540,1085492869623087313),(1542,711653962269073441),(1543,9150598488137598763160),(1544,1094477526070542490),(1545,123709823721632),(1546,139104060383445),(1547,1013397337668722827),(1548,1103503417425625244),(1549,3579082729847909646368),(1550,12987016787981636993041),(1551,34156139337732942140399648),(1552,1139543211641249949),(1553,9335137998015013961932),(1554,1013412731167121555),(1555,626472622171585122908642083016),(1556,12986944727638752886809),(1557,1657439569421598768),(1558,6715263390866586460175),(1559,6715398548333900587023),(1560,123709354016928),(1561,1053956675907190982),(1562,932341341543014539),(1564,1058456975657263213),(1565,1058448728715944075),(1566,16926990841650492131688462),(1567,1441220603993653277),(1568,9298244509316563935374),(1570,11806974655894640771104),(1571,29319698144468883111936022),(1573,134702725243050),(1575,114363102093451),(1576,968361341327909006),(1577,9335142476323255894044),(1578,132506990280809),(1579,76473450479740095162712240),(1580,15704965174),(1581,846779546229530781),(1583,42041723991979901502487436035754147980),(1585,138554170064950),(1586,101250895091998261088796686),(1587,544988887400284185),(1588,1396214294534086678),(1589,26296202859679909463449626),(1590,16926990841650492131721238),(1591,1292595222710714416),(1592,15680241428789941633041),(1593,123708816728209),(1594,29319698112917294823981078),(1595,1053937981860438159),(1596,12987052816778052313120),(1597,36574175471422334782791712),(1598,557137701925101506208675774598),(1600,72846488431799447536992288),(1601,1002758937318736161087940681743),(1602,102265051635847),(1603,8929066404873044705419),(1604,65289853400927223210492040),(1605,1026944424931295389),(1606,1585381974309830688),(1607,34155069322960886986653713),(1608,9335169527061300076717),(1609,102816485294234),(1610,819754099772031030),(1611,455997149169681033152848372638220065841166),(1612,1049453076279795727),(1613,1139544860908806301),(1614,139102986403949),(1615,12618009843415447429145),(1616,792729753094414482),(1617,124528694463666546408882208),(1619,103674724075314193145200672),(1620,1089998111067873369),(1621,87971601694743),(1622,10552235715936553009183),(1624,4169432579003828797472),(1625,9335115476167445512380),(1627,1062978719844114637),(1628,846779546028187787),(1629,1058449279075721355),(1630,1139536064882999453),(1631,1139540463198052540),(1633,72846488431846734121148561),(1634,132506990485680),(1636,1013430876330262673),(1638,36573585126071830688751648),(1639,7627032798534148582955071864234054),(1640,8929264529717450252377),(1642,12618099930801560543254),(1643,1441220608087490592),(1644,76473192009122789901680778),(1645,26296350438138848754270239),(1646,1103515515208163498),(1649,8892357587952868163744),(1650,123616354638624696635285538),(1651,1139539913106366621),(1652,9335137998014946812064),(1654,76473487400253687496032457),(1655,797232803033186448),(1656,76473450479742294387597524),(1657,1932159145617358880),(1658,132506721845329),(1659,11843318655411645177888),(1660,53199119357155448965939336),(1661,1139544862318100653),(1662,13097638680886774136866),(1664,1013412731167154326),(1665,71335294353922738880110792),(1666,569517707961641409315949715604),(1667,968388282986668167),(1668,34156139337732942207516704),(1669,1139540462862295197),(1670,123160135016604),(1671,13761780040724289822754),(1672,792729753027223687),(1673,10551929453568162258958),(1674,114363102478351),(1675,1058460275534192779),(1677,9335137998015148269772),(1678,194067560792096),(1679,1094477525197996179),(1680,34155991763778153507848224),(1681,12987052816778589241376),(1682,113808983597127),(1683,1058449279075868826),(1684,72846451628415734097707150),(1685,932356186829086859),(1686,8486322025257252274310),(1687,15237654669660730417181),(1688,896312544523829383),(1689,1013412731167154318),(1690,936862535235526815),(1692,1058470171071824010),(1693,1094478076094660755),(1694,76472675500278829288685715),(1695,36574175471422335722389542),(1696,1139531664621707437),(1697,139102986313901),(1698,1049465169229701254),(1699,103366643761299),(1700,1139543210836074669),(1702,62568515887658852229988495),(1703,1103514961828012178),(1704,11806974655894640656401),(1706,9335169526511208620205),(1707,98416425255046),(1708,8634008580482332352650),(1709,29319698112930490037305361),(1710,788210208669253766),(1711,968361341193633882),(1712,83569394008097),(1713,8265082711149895884847),(1714,11142297321521979711502),(1715,968376734960574611),(1716,9335151502765642449052),(1718,11031603344631304355874),(1719,34154183757651457591156758),(1720,1058460275534078091),(1721,1445686270402904102),(1722,6973639401789924311054),(1723,716156463526002742),(1724,8486511180284925698087),(1726,716156463526002778),(1727,1040445877024710791),(1728,1139531665762648237),(1729,5132029055486136986701179913887948),(1730,129207784546474),(1731,711647911263723535),(1733,16913268832),(1734,13825450062),(1735,16913121358),(1736,12322888959833724805134),(1737,13577312602188029493265),(1738,16913399920),(1739,12617969311018801094687),(1741,31131869213123432084086806),(1742,16913317990),(1745,67707520536664406315245599),(1746,26296202859679909463449614),(1747,16912728094),(1748,12322934001327489499150),(1749,1089970077414260850),(1750,837768498281513018),(1751,788217906391597191),(1752,788217906391621767),(1753,846779545692659851),(1755,810742502202261534),(1757,842260551761551502),(1758,36574286124867380446691360),(1759,69520872336584250657857686),(1760,8670996648620509708426),(1761,102816753819818),(1762,101716571013289),(1763,87421443252359),(1765,76473487157030168680571050),(1766,1139539913509134509),(1767,1139539913509036205),(1768,842269349196808334),(1769,1135030814645682332),(1770,8264857502583775559738),(1771,1013397337601654926),(1774,1008908581582118970),(1775,29319845682389375690997777),(1776,1139543212648366256),(1777,12322906976431257542670),(1778,968361891486474387),(1779,7600878300365559554063),(1780,6457076578413041164321),(1781,788217356300238983),(1783,510085402036187522577743298694),(1785,846779545021571211),(1786,1139547611231781052),(1787,7600878270131204579382),(1788,9335151511563211866284),(1789,68915671611061580860604555),(1790,55616491358518594042486920),(1791,8670987641421523443850),(1793,138553297805468),(1794,463043982848657011876903919646),(1795,6457072074813548388382),(1796,8892141388779454971934),(1797,15704768542),(1799,100949106403997718168330257),(1800,12987016787981905813536),(1801,13577348635934797389872),(1802,13577348635934797389871),(1803,8892141388778314014750),(1804,134705611301043),(1805,16241639454),(1806,1139547610761617589),(1807,1139544860908757149),(1808,255041945181199821217651351566),(1809,794833976715789493584905240608),(1810,9150422813659485626426),(1811,9150404799260976144438),(1812,1117015867252736089),(1813,9298212923638247186507),(1814,1080981022584717456),(1815,8929233021562488823895),(1816,127004197142558),(1817,1053956125748215946),(1819,12987016787981637378080),(1820,262470491963684848499740205066),(1821,3579082725449863135261),(1822,15235178663),(1823,128657693171867),(1824,9298086833846011830353),(1825,871584749912597875665628561425),(1826,108202698242195238399959087),(1827,114912791191690),(1829,9298194954321929101383),(1830,579425459516324627911827079302),(1832,70730646913613844503167147),(1833,8670811988390866796691),(1834,8265069165717538734161),(1835,932341339932188702),(1836,9150675058121249792105),(1837,8412526041763293757582),(1838,1116991675178483832),(1839,1058449279075877039),(1840,711654513434615946),(1841,1058442681200779430),(1842,7600770212331275804806),(1843,123155906789409),(1844,9335169527061702738093),(1845,62870636662092568835793031),(1846,124806650757288),(1847,8412557571359201657000),(1848,8929151952371149840465),(1850,7490224873471770607772),(1851,9150548930945954291766),(1852,513440046414766103),(1853,13872496542763753201720),(1855,123615100178952994481725446),(1856,6789226075724801294471),(1857,1085463728873414798),(1858,8929246549407895470222),(1859,8670811983992216232071),(1860,1982637),(1861,85222285762590),(1862,9335169527061367193780),(1863,12618036865013211848726),(1864,846779546565165203),(1865,8670987630975357599883),(1866,9298240006267967250602),(1867,13208413754460270772262),(1868,8486430102296889712670),(1869,4464580488031405129753),(1870,8375664084311025746090),(1871,1139513522210095258),(1873,1053941280395296874),(1874,846779546028318867),(1875,1026919682631098536),(1876,8486430115490425069607),(1877,8929151952371149299727),(1878,963870386419859479),(1879,1008905284121591904),(1880,47153494062834282639663137),(1881,9150422813660022513722),(1884,9150620988537844391975),(1885,1094476967924981783),(1886,12322780866295170981919),(1887,100949106358957323512569887),(1888,11437373169657520111647),(1889,36574175493948579256852512),(1890,34155954703639226012262442),(1891,15705309280),(1893,1441214007192444960),(1894,3209981193195796824089),(1896,23878056036510077672480790),(1898,252227419736555537),(1900,1080965627274182828),(1902,1035914785915191329),(1903,1085463728873529489),(1904,14362820694),(1905,1860004240370647062),(1906,792729753027199111),(1907,10551749296938616569873),(1908,68915671611059932532818076),(1914,16242098262),(1916,747805852612901954708832616486),(1920,932347937874485393),(1924,788217906391629969),(1925,932341891634380939),(1926,87421711687819),(1927,8744815151213861757070),(1929,1139539912234213546),(1930,1085496716705767594),(1932,1013428677307007121),(1933,8412728726285708402833),(1934,1026944420635943057),(1937,1657386792259280913),(1938,96768768655375),(1939,767579348133044891700750114838),(1940,10588940058399664103456),(1942,1396207701826396210),(1943,117570471175457090184601610),(1944,8412728726838752960665),(1945,9335137998015349260457),(1947,7674777879852872949902),(1948,8597218666330316988586),(1949,299615645461932311582263738393),(1950,117581244339748101828427814),(1951,75264044999739703767072925),(1954,122406174417886809864421391),(1955,1139544311153205436),(1956,1139543212648169648),(1957,55616380669045303061651592),(1959,1085492319867273425),(1960,1085495068646301872),(1962,14508844018487257410486286),(1963,139104060121269),(1965,794833976715789493582757625873),(1966,1085463728873414795),(1967,931043344219167655751412285492),(1968,5030634340139770394386162236645518),(1969,9187505471138766872729),(1970,9187505493132220924064),(1971,65288746582760457151651976),(1972,1360130521329647633),(1973,138555110015096),(1974,842269349196734606),(1975,1441218405239021600),(1976,1116992773615460380),(1977,16913465464),(1978,1982589),(1979,1135043453593067613),(1980,4612231005115496464416),(1981,80273610948733),(1982,16912613392),(1983,1116946039942357079),(1984,138555110080632),(1986,932341891634348167),(1987,14508844000472858901004305),(1990,188030850195478),(1991,129205167022126),(1992,96768164479022),(1993,792727003308638254),(1994,1441218403963764753),(1995,1441182120080048145),(1996,270241818246037521),(1997,108202661326189092844003375),(1998,65288746528713412862705809),(1999,133051511185438),(2000,842268248410013742),(2001,932341341542989959),(2002,12987052816778924843040),(2003,3210003715043029680153),(2005,34155364385307570097881113),(2006,138554169868318),(2007,76473524262212790373720271),(2008,16912678936),(2009,10551893420373096783894),(2010,1139534415279661201),(2011,68915413320611903885770907),(2013,8929070894726830407771),(2017,136126905203972540194504757103782497804303),(2019,8194885798074592952539619394846749),(2020,596758433196515690610768150560),(2021,289712426013869455805281026054),(2022,15704752156),(2023,9335137998013738590353),(2024,74962293200719307437891782),(2027,16242032718),(2028,15705161806),(2029,2914855805465093472273),(2031,1116992772810154000),(2032,13023946281833579413521),(2033,96723215973965194959642656),(2035,13023865234634687766542),(2036,8486466158036507517062),(2037,1139514620849135674),(2038,711654513434574991),(2040,10551893412126692392977),(2042,1072180898969682281343115059214),(2043,16108044400),(2044,123314123386407213708361757),(2045,1441182670641168413),(2046,1916995),(2047,138548129177647),(2048,15704653840),(2049,12483428368),(2050,31435871654537908059422734),(2051,4316911943906366947368),(2052,963870381855465495),(2054,842260552030011537),(2055,11843201539279130247199),(2056,29319661111355401872654367),(2057,626470808561436214839311949938),(2059,76472675437228434505547921),(2060,86871888846983),(2061,941364485930737802),(2062,123155504037921),(2063,84672194363526),(2065,1876154),(2066,6863008500583537827867),(2067,76472675473257231524511897),(2068,8264983604474263158880),(2070,85771571437601),(2071,1917111),(2072,13872496536165609562167),(2074,13208332681419566997542),(2075,9335137998015148032176),(2076,6973711525362110013470),(2078,34155733486838174292770848),(2080,136345482108983),(2081,1117005969499996217),(2082,9150404814659709632569),(2084,702640713217318928),(2085,1008919576698273825),(2087,138553498271835),(2088,1396214294466838550),(2089,93698687838172068329078806),(2090,1026919682966642856),(2091,1049464069583937707),(2092,16643981419),(2093,16644915320),(2094,15705358438),(2095,8929043849485605920791),(2096,1982650),(2097,86871619936289),(2098,12483493912),(2099,16241590296),(2100,98967590600794),(2101,8855473044873370263623),(2102,9150512885652569923662),(2103,9298122867041077305433),(2104,927820694115704847),(2105,91282754745880577390796838),(2109,13825949774),(2110,111225640025575111036100625),(2113,1067478468093370536),(2114,6899793937529641377825),(2115,648580475258617937),(2116,1053939631262097546),(2117,15680196381248863199246),(2118,74961702814824861019668632),(2119,5030631860934444735308793803636880),(2120,9150548933144977547322),(2121,10551947454772330766350),(2122,86447125038232174110588975),(2124,100949475365900790123339790),(2125,8634040080387332194393),(2126,8670811988390934077609),(2127,8486466127797655748697),(2128,9298167937122211668057),(2131,9150666047630171045977),(2132,9150593984536695742522),(2133,1116958684795871261),(2135,36574175471422334178689049),(2136,1085481321395208337),(2137,837753100084658209),(2138,125904685375521),(2139,1523837),(2140,911200341589544643311241584688),(2141,842260551761551505),(2143,788217356233130129),(2144,927825091356794911),(2145,9335151508814030446797),(2146,1008919576832491553),(2147,846779545021571229),(2148,1139513520800653469),(2149,56523849801454888566390798),(2150,8302030242499689455758),(2152,1035914782559707169),(2153,7637740263871517638790),(2154,102265185378337),(2155,9335079445721628934344),(2156,36574175493948578652749849),(2157,4169216388078565064718),(2158,1657386792527921199),(2159,4169432579003828666385),(2160,71633319433196002813009952),(2161,626469296887589799997283221660),(2162,85772108693537),(2163,968370137823649937),(2164,7600743172038122463310),(2167,6604655041749909061766),(2168,8855279415932480438384),(2169,69520134529876093897367686),(2171,8670987616130876784779),(2174,9297807599670978142223),(2175,1053965468711075873),(2176,1008919575892967457),(2178,86867928891425),(2180,85772108251169),(2181,86871888314401),(2182,86871888822305),(2183,1917157),(2184,123155906248737),(2185,1085466478122246234),(2186,74962293182703810289180872),(2188,927828394321231905),(2189,16926990787607296603275286),(2190,1139543212648112304),(2191,8855364983771751915550),(2192,79170877267997),(2193,85768417263649),(2194,1441214007192518703),(2195,886434587192676242981432901662),(2196,11807033199947459985440),(2197,51683349887643250088689678),(2198,1134992876326101023),(2199,225319595993957697289051152398),(2200,31132053712089917333700622),(2201,8486322008206566809616),(2202,11843165506083527901201),(2203,73450656103665879947215002),(2204,1022419930287661190),(2205,1013413282802032797),(2206,842269349062525062),(2207,11806758476523107713056),(2208,1058467422225785007),(2209,1035914782559182865),(2210,8855473083357954695207),(2211,8855473083353726836775),(2212,128658296324187),(2213,36572035396880715940503566),(2216,1053928081221967905),(2217,1117015863494377505),(2218,1008906382692761633),(2219,15704719384),(2220,76473708761182573486997692),(2221,1292595219489218592),(2223,71032730677460326759514268),(2224,10551749296938616537105),(2227,2515288693821484652492157908172844),(2228,12322785372643577421855),(2229,12986944727088460570656),(2232,1089950282312196145),(2233,626454483561325360476605251616),(2234,8928940288138948984946),(2235,547232367410423296172934414472),(2237,8929070911222122463402),(2238,557138306314228841378277933192),(2239,16241279009),(2242,9335079445721628532881),(2243,1058448727910498350),(2244,1139534413333520541),(2245,1139534415279677597),(2246,9335174025162094452920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568059 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22424280c10949 0xe5413a8a691d26 0x2e1c5e081470cba 0x1d6c5ac810513ce) (w 0x27fc5738afb1442 0x1a1c3d687b10f66 0x10a48bf8939075a 0x267483082cd0856)) (q (w 0x396418c8a9c820b 0x13ac4f0865f213a 0x14c32c85630776 0x2f0c5c489e71922) (w 0x4141c486d90d9e 0x27a44ce9061059a 0x8f487185e2820b 0x6bc572865d0cb2))) (q (q (w 0x44bc45341e995b6 0x171c70d8be90413 0x26842f18aad19da 0x10a44e28aa722fe) (w 0xb340978eab057e 0x27a40bb9061133a 0x1a0c152807c8707 0x205c06980d50832)) (q (w 0x11e423e87550f5a 0x2b247ed8791145e 0x13e44f089ef0606 0x3f5c75583830986) (w 0x26844e188f90c8e 0xafc0bb886122fe 0x41844ce82cd025e 0xe0e0478aa0854b)))) (q (q (q (w 0x386c56c88a7034a 0xa9456d81af047a 0x418415f82cd025e 0x45fc4d089c5133a) (w 0xa964f4817710c2 0x1a0c23c847d00f9 0x23e47388ac901a6 0x1d544308fdb1386)) (q (w 0x28bc40b87ad0f22 0x12ba232ceab0606 0x270c47c8eab192e 0x321a238ce7110c2) (w 0x11c448e86591786 0x196c23b848500e2 0x3f5c4ce864720c2 0x232c11b811288e3))) (q (q (w 0xd0c3fb8269009a 0x41846938e5f033a 0x2714553842b133a 0x662252c8610852) (w 0x8dc6f9803922ea 0x4bc755909501aa 0x1d5c20c83a5094a 0x1a0c41087b714ce)) (q (w 0x11c432f866f0e3a 0x2a9c8bf899d20c2 0x229c4308429138a 0x27847388fd70b8e) (w 0xe0a252c9e902ee 0x12c5cf43838006 0xe0c48e82cd03d2 0x178c19588a7034a))))) (q (q (q (q (w 0x6bc572823d1c36 0x26844ce906115b6 0x2714553842b22fe 0x27a40bb88610852) (w 0x11dc61c404b93c2 0x323c285c68303d3 0x2674830832b1ce2 0x2adc3b48b59034a)) (q (w 0x21847eb80911342 0x2e7c30a8aa48ae3 0x8f42f4458980a6 0x2a9c86b464f8b8e) (w 0x229c2b88f130096 0x45fc4e281e50c9e 0x26742c489e1059a 0x14fa025d06113d2))) (q (q (w 0x192c21985d50902 0x26744f481290276 0xc550453f938a 0xedc40c4003834a) (w 0xede1818465145e 0x1edc41f8dc11271 0x1a0c1f28821037a 0xafc238865f0e3a)) (q (w 0x232c11c8e71076e 0x4a456c85eb0006 0x3f5c30b847313c2 0x26844ce864720c2) (w 0x2b742e188a722fe 0x279a232c9c513d2 0x11ce1dd89390d9e 0x45fc2c4ca71107e)))) (q (q (q (w 0x198e2b190ae8c97 0x1b3c5c489d313ce 0x1ae68bf83890db2 0x24e41d6890b0399) (w 0x1eb45178ae70d72 0x267468b8ad90c96 0x19846778f48839b 0x326417f46c58256)) (q (w 0x1b144f086b9039a 0x267417e917f0472 0x14fc2f18add0bd6 0xbfa0e6c9c513d2) (w 0x12fc83384670d72 0x27c4308fd703ca 0x69400183830112 0x278456c917f1342))) (q (q (w 0x171c45389c515ba 0xe4f4853f0bc6 0x2ab483381cd08c9 0x171c56e80031196) (w 0x27a44e2853f0bc6 0x20843db85888007 0xafc238865f0d06 0x26844ce8647076e)) (q (w 0x3aac7eb8ad922fe 0x221415284a4839b 0x229c27a8ae5039a 0x171c2e185bf15ba) (w 0x278456c89e9138a 0x4252152c0030986 0x179c33a8a67046e 0x1a0c55384331042)))))) (q (q (q (q (q (w 0x3aac2f9865f0cda 0x26740f288611c5a 0x2b648bf89e9138a 0xbfe7eb84c313c2) (w 0x229c202865107c9 0x3aac1db81cd057e 0x3dd4830842909f6 0x27a44d0899d0c8e)) (q (w 0x3f5c2618ad922fe 0x141433685f2839b 0x26744f488611d56 0xe0e7eb84c313c2) (w 0x27c51e87d507ad 0x45fc4e1896711f2 0x4ec8c288ca876f 0x7341c184f5076e))) (q (q (w 0x3dd47eb82ff20ce 0x2b648bf89e9138a 0x3bd20e6c4c313c2 0x396435986d71802) (w 0x197c514871f13ce 0x28845ac8cb10d06 0x24e43d887b3075a 0x8dc83386b90c96)) (q (w 0x2b5c2618ad922fe 0x27a44e28ae50276 0x3e6482f8ef48277 0x39641f586d70db2) (w 0x1a0c32f8a29197e 0x23c51e88210d0a 0x13bc430813b1c36 0x130c15281cd15ca)))) (q (q (q (w 0x259c47c89e10006 0x45fc4f489c51386 0x17bc20b400395b2 0x3f5c4308eab07d6) (w 0x13e427684ff0e0a 0x199c56c89c50986 0x1b1209dc9e9133a 0x17ac56e86171986)) (q (w 0x199c09d853f0bc6 0x27a44e2899d0006 0x34aa001c2fd22fe 0x39d42b88b9f0c36) (w 0x45fc70d915f037e 0x26741668d471a4e 0xd0a09dc8a720c2 0x29a45e68e3d1b9e))) (q (q (w 0x14120e6c2cd03ee 0x178c33682871f46 0x3eec1a19067020a 0x339c11e85751a16) (w 0x27840e6813b0b8e 0xf8469389e91342 0x26741668d471cbe 0x7368308003123a)) (q (w 0xa96333812b0e49 0x457c534861d173d 0x73411c823f01c6 0x24741668e5f054a) (w 0x27a44ce90610006 0x69430f8938839b 0xcc48338e1b213a 0x26844e281e50472))))) (q (q (q (q (w 0xfac4ce8003123a 0x100c6d58405114e 0x41844f481cd07fe 0x19745d4901a854b) (w 0x2edc1448b9f1b0a 0x34bc3d642ff859a 0xc64155841714d2 0x386c121804b05fe)) (q (w 0xc48e917f1342 0x101445383eb133a 0x7341ff84031b56 0x12e152906113d2) (w 0x17d41a28fa7131d 0x370469c8b4d0612 0x2ec06081f704c2 0x8dc5e69067016a))) (q (q (w 0xffc2018dab0096 0x26844e281cd07d6 0xc48e82cd22fe 0x12e83089e9133a) (w 0x9840dd90ef1699 0x11ca0e6c0b50176 0x4fc73c42a5875a 0x2240e68e1b03e6)) (q (w 0x7368bf899d20c2 0xb3418982ab14d1 0x734500868685ff 0x267417f917f054a) (w 0x16342ea41cda0c2 0xf82184c9c50b0a 0x151c1c1c3ff12a6 0x179c1849067039a)))) (q (q (q (w 0x247416687d71826 0x41844f4899d0006 0x1e0409441cd8096 0x27144f481cd15ba) (w 0x13ec8b884a48253 0x4142f58ad7110a 0x2b7409589e10252 0x2474166804b039a)) (q (w 0x27144ce90610006 0x1bcc011400393d2 0x27842ec85e50e32 0x37845f787ef0cb2) (w 0xac43b389ff173e 0x83c55b8dc50512 0x100c4538ee90b5e 0x27a472f8311080a))) (q (q (w 0x26c44d089c50c8e 0x41844ce82cd0006 0x2e7c69c404b83da 0x24643e386d9017e) (w 0x229c20286491a8e 0x278443084dd041e 0x36ac17f83330662 0xc4d889a113d2)) (q (w 0x416830899d059a 0x12c08284031a81 0x26c410c906113d2 0xebc0c1404b8006) (w 0x24e40ce8319020b 0x13ac1f28e5f13ce 0x9a413683ff0fea 0x267416689e90096))))))) (q (q (q (q (q (q (w 0xc4d8821920c2 0x4a61d78baa8097 0xf844f38939068a 0x9b41ff87f509d6) (w 0xc4d8821913d2 0xb34189831905fe 0x12c0448a6904ea 0x372a095d061133a)) (q (w 0x4ac72d8dcf1d0a 0x27a4025808905fe 0x41844ce82cd138a 0xc642d7903c8097) (w 0x164414488a713c2 0x351c5cf83eb080a 0x9847eb8dff045a 0x2d405d80c110c2))) (q (q (w 0x26844f482ff015e 0x267416680031362 0x1f5c2a3412ba0c2 0xe0c4ce89e920c2) (w 0xb3402588cb0256 0x12e4ce89e920c2 0x736830838313d1 0x2eb47ca907d0505)) (q (w 0x1fcc3db8b59082e 0x229c2d781430ff2 0x13743708a2f00f2 0x270c47c8861045a) (w 0xb440af82839196 0x27844f381cd057e 0x41841af845f0fea 0x26c44d0899d13d2)))) (q (q (q (w 0x12c0978ad90006 0x57c4d841cd9196 0xab2184c04b0006 0xfc41fa85d90e76) (w 0x28bc4798abd0926 0x24e4536827b0f22 0x274c2d786cf1706 0x45fc03c86cb114e)) (q (w 0x270c4b388f913d2 0x2b6400189b11342 0x176a156c04b025e 0x2d6455e868322ce) (w 0x32c43d987b50c56 0x137412d83b514e2 0xc244308283045a 0x27a47ba82ad13ce))) (q (q (w 0x26c44d089670c8e 0x12c0978ad90006 0xa6416882bf1196 0x418416481cd1d4e) (w 0x38ea141c9c5133a 0x101445382ad8b5e 0x198439284c307d6 0x3a9c14189e10cce)) (q (w 0x26744f490610592 0xc4d889a1138a 0x734025812f15b2 0x229c26182ac8507) (w 0x36ac1f584050cc2 0x418433387d70e4a 0x26c44d0899d13d2 0x12c0978ad90006))))) (q (q (q (q (w 0x27a464e8682855b 0x218436783088707 0xfac48c838309ba 0x1fcc3db8b59082e) (w 0x2b6400189b10ff2 0x4184465804b025e 0x73415689e10506 0x3dc11a8e2e8707)) (q (w 0x16bc0438b830bb2 0xc2403c88a70fae 0x21846b88f130162 0x130c26684dd1fae) (w 0x26c44d0899d13d2 0x4184465804b0006 0x73415689e10506 0x6d41f240878706))) (q (q (w 0x21c2ed40f7880a 0x229c2d782250706 0x4184465828301ee 0xc4d889a113d2) (w 0x73634189e0810f 0x6fc32d835b0cbe 0x41841f28d471cea 0x199c0e64283933a)) (q (w 0xfac14141cd8cbe 0x21843db8b59082e 0x176c04787f90fe6 0x7140f68ad9041e) (w 0x12c09785af09fa 0x26c404382191342 0x3fc5ba420f8006 0x25404d84910a4a)))) (q (q (q (w 0x2adc0f781d1039e 0x1ebc22c89ff0ec2 0x86420b8c1b0f5a 0x1f1a07fc1a50b5e) (w 0xf946a39019189e 0x83c26180ff07d6 0x41840e285af09fa 0x26844e1896711f2)) (q (w 0x7b4025812f15b2 0xc4d880870432 0x12fc225898e841f 0x7bc2d280890a8a) (w 0x11dc4ff87e703e2 0x8ec0cc4283867e 0xa44c78e2f0613 0x12fc430844b0066))) (q (q (w 0xc121adc089011e 0x1da41fd878f053a 0xd6c55081f105b6 0x1eb420c83a506d2) (w 0x41841e68f750506 0x229c56c89c311f2 0x26c44d0821909fa 0xa418442838006)) (q (w 0x1a4425f8861110a 0x22404783a50272 0x299c51e841903de 0xa0c2ec87f90f6e) (w 0xf946a3819d0f8e 0x2b644e1896711f2 0x86427e9061080a 0x192400189b11342)))))) (q (q (q (q (q (w 0x15d426189e9114e 0x229c043804b025e 0x7344f44283841e 0x2d6439281cd933a) (w 0x2b6414185db0fe6 0x21c10c804b025e 0x229c20280031362 0xa0e83089e9041e)) (q (w 0x65402381310a8d 0x5e4442823b0332 0x21840f785dd0272 0x299c55e8575074a) (w 0x208440f91730c66 0x197c33381cd13c2 0x2b644ce87d70e4a 0x21c10c804b025e))) (q (q (w 0x229c20280031362 0x5e683089e9041e 0x18fc024844708e9 0x1b1c2198dab0f8e) (w 0x27140998131025a 0x17dc0748b70825b 0x34f40f381eb0f8e 0x3a6202823b025a)) (q (w 0x40404a809b0e55 0x1ec44ff875b03e2 0x419c152864b0f5a 0x3f5c4308b1b01d2) (w 0x137426b86490aea 0x19b433389e10c6e 0x3dd43eb87250e46 0x270c4b388f9133a)))) (q (q (q (w 0x864025812f15b2 0x101400189b1010e 0x4b6261906113d2 0x16ac2d481790ba6) (w 0xc4d889a10b3a 0x2e020bcc20f114e 0x8c43080e91c5e 0x1c8c33389e109ba)) (q (w 0x176c26187d70e4a 0x1eb43da89fb157a 0x105c2c18c1b0c92 0x5e427e82831e26) (w 0x418410788a7080a 0x26844ce864713d2 0x864025812f15b2 0x5e600189b1010e))) (q (q (w 0x44c14b80e317c9 0xcfc25e84b90866 0x19b432980e90d7e 0x3d8c02387250e46) (w 0x5fc479888507d6 0x24e465489d304f6 0x27a43fa86cf1b56 0xafc0978ad9138a)) (q (w 0x41840bc82c905a2 0x864025899d13c2 0x155400189b1010e 0x341c0d984e481d3) (w 0x3344404898f0f6e 0x3a44f380230aba 0x2184261812f0c8e 0x13347eb899d09ba))))) (q (q (q (q (w 0x21c10c804b13c2 0x3c3a074c0031362 0xfac51e87250112 0x8642ec8c1b0ff2) (w 0x16bc09688a68227 0x3a4089859d0b52 0x278426984cd1fae 0x259c47c899d13d2)) (q (w 0x4bc56c89a11386 0xc4d880870096 0xab2074c4c302f2 0x44e4ce89e908be) (w 0x314c39240e981d2 0x20842ed81cd0b5e 0x26844f490610ff2 0x864025812f15b2))) (q (q (w 0x3a400189b1010e 0x15740b08164825b 0x36ac4f384e51f3a 0x1b0c35f853d0bba) (w 0x22148098a63157a 0x73432584bd103e 0x1c94391866d0ca6 0x27c1f588611fae)) (q (w 0x28f420b89f90112 0x3a409687b70e86 0xb44164811313c2 0x21c10c8179057e) (w 0x4184025812f15b2 0x259c47c899d13d2 0xc4d889c51386 0x19641448b9e8097)))) (q (q (q (w 0xffc201871d1b56 0x4ba043c2cd1cbe 0x418418c808715b2 0x3a6025899d13d2) (w 0x176c3f98b590399 0x12c2d380031362 0x110c104411381d2 0x12f404480b11c36)) (q (w 0x44c26184dd10c2 0x194c4f08c1f1fae 0x27a4830865f0cce 0xc4d889a1133a) (w 0x4bc074804b0b4e 0x3454550412d857e 0x17340d28cb30932 0x13f422188a71a1a))) (q (q (w 0x26844e2899d20c2 0x3a42d380031362 0x1c8429c82bf025e 0x340a0b2c04b13d2) (w 0x27a403c8d0d1782 0xc4d889c5133a 0x1b2c5cf40798096 0x232c03c87d10cae)) (q (w 0x3a344ce82d102ca 0x1c8429c826920c2 0x1e602589e9025a 0x41844f4804b010e) (w 0x39643424179933a 0x1fcc2728b590db2 0x26c44f485db1c46 0x3a402585a70006)))))))) (q (q (q (q (q (q (q (w 0x5940af88ca839b 0x26c40e684dd10c2 0x736096812f0006 0x27847a4911d1965) (w 0x21c0968e1d039a 0x5e475389e90096 0x27144ce90610592 0x8148ba8e2e825b)) (q (w 0x278401186df170e 0x130c07f8f491196 0x1ed44fd8abd0bb6 0x105c60d80890f5a) (w 0xf741ec88a72196 0xb4409683eb080a 0x270c4b388f90c8e 0x169c00189b11342))) (q (q (w 0x12c043812f01d2 0x3fe83089e9133a 0x27840118bc10cb1 0x2af42ed84c31e92) (w 0x306c3d687b513f6 0x27a41f5871d082e 0xc4d8899d0c8e 0x3fc074804b0b4e)) (q (w 0x5e63678918825b 0x8c2ec41cda0c2 0x1eb43da89fb157a 0x77c05680f48047) (w 0xf9402387c7037e 0x192c27288851d22 0x35c40e6815f0046 0x137426688611fae)))) (q (q (q (w 0x3d2474489e11b56 0xc4d886470986 0x12c043812f0b4e 0x3fc83089e9133a) (w 0xa9c1fd41e7825a 0x2784341868505ce 0x10cc1b481c5223a 0x14e420b84190b9a)) (q (w 0x1c843db8b590932 0x44c3fc87f30cb6 0x3dd409681e70bb6 0x41841e6899d13d2) (w 0x26c44e289c311f2 0x3a402585a70006 0x44c017412d81fe 0x79e83089e901fe))) (q (q (w 0x7ae136826909d5 0x274c53682db0309 0x15f41c58a2f0d96 0x1394442865f0e2e) (w 0xf3420b864b005e 0x3a44e289c30c8e 0x7ac49c835f025e 0x3c4c830804b010e)) (q (w 0x4b40f384cd1fae 0x26744f480031362 0x45ec379408781fe 0x179432f86810c46) (w 0x2d6455e86c11c3a 0x21c3d987b50046 0x26c44ce864703ce 0x3a402585a70006))))) (q (q (q (q (w 0x3fc09681eb07fe 0x2782043d06113d2 0x4b41ff8087206e 0x27144ce89e920c2) (w 0x94c6e38884810f 0x279c15181bb0776 0xde436087e507c6 0xcec75386b30a72)) (q (w 0x12c4e280790e42 0xb444f48667010e 0x198207fd061133a 0x105c75387b519e6) (w 0x232a096c3eb07fe 0x4184096816501fe 0x169c00189b1138a 0x267433380e90096))) (q (q (w 0x2c8c2ef40ff93d2 0x1b2c15489e707d6 0x2ec45cf802f1cda 0xc4d8906101fe) (w 0x199c074804b0b4e 0x377a07fc9e9133a 0x15bc430859908ee 0x100c19b8e69115e)) (q (w 0x26744f4906101fe 0x169c00189b1138a 0x3fe09780870096 0xcf403c80650399) (w 0x4b604380ff1d12 0x306460d85550de5 0x418409683eb080a 0x169c00189b113d2)))) (q (q (q (w 0xadc76c80e90096 0x21c07f8e89067a 0x1ed40118740825b 0x406411d82e48047) (w 0x2d2c36c815f0366 0xeec03c888507ca 0x105c20c84e507d6 0xcf409689e70046)) (q (w 0x278403283411d12 0x191c830812f01fe 0x169c00189b1133a 0x1e604380e90096) (w 0xcc409d81d50321 0xe745a5812b056a 0x24e4442834f09d6 0x10641d283af0776))) (q (q (w 0xc4d886470046 0x21c074804b0b4e 0x349c4f48c9113ce 0x267403c82cd07c2) (w 0xbc74640ffa0c2 0x27a407f89e10cce 0x41844ce8079059a 0x8c19989e081ff)) (q (w 0xfac1ff84171b56 0x27a48308c9101fe 0xc4d8899d0c8e 0x21c074804b0b4e) (w 0x13ac79b402380f2 0x3db419880ff94d2 0x50c7eb88610166 0xb3404389e91c22)))))) (q (q (q (q (q (w 0x130c830899d00f2 0x105c3da8abd0bb6 0x169c00189b101d2 0x199c02f412b8096) (w 0x130c09589e100a6 0x105c3da8abd0bb6 0x26c44ce89e920c2 0x3a402585a70006)) (q (w 0x151a011c02300f2 0x199c199832f005e 0x41844ce82cd13d2 0x1f4409e87c680a7) (w 0x1964596881d173e 0x2d2407f405f859a 0x13344308fd70662 0x19bc08984c309ba))) (q (q (w 0x351c02989e100be 0xb3401183eb1a4e 0x27a4830807905fa 0x12c00189b1133a) (w 0x226a001d17f010e 0x85c11088bd01ee 0x371c5928f088047 0x17e0f289948097)) (q (w 0x8c42a804b220a 0xc37f899913d2 0x81c830899d059a 0x14e40e285cc8097) (w 0xb9c153872107f6 0x2d6434186850cbe 0x169c8a081430fe6 0xda426e85d1079a)))) (q (q (q (w 0x1a41cf8dc080f3 0x1c8c1a18d4f05fe 0x105c03c80878fae 0x3dd426e8e2322e6) (w 0x12c47289971332 0x351c1f08d2713d2 0x14c4cf8319059a 0x1bfc830899d1cbe)) (q (w 0x397a03cc0cf0006 0x351c1f08d27010e 0x1b3c3634087859a 0x351c1f08c4b1a9e) (w 0xe740cb40e9859a 0x9a46e282b51232 0x3a4390866f0686 0x170c2df8aa7148a))) (q (q (w 0x1e44ca80870b8e 0x349c4f48999019e 0x397c02982cd07c2 0x418400186ff133a) (w 0x2a9c024819a80f3 0x386a043c24115ba 0x2b3c0ef819109c2 0x343402480f70476)) (q (w 0x67483083cd13d2 0xc37f89950b4e 0x29a471e915e81d3 0x32f40cd80e3046a) (w 0x21c07484330a66 0x12c6938dc306ee 0x151c4a991411332 0x1e442a8331065a))))) (q (q (q (q (w 0x27a400186ff1cbe 0x41844ce82cd07c2 0xa5436b817281ff 0x1045348195164a) (w 0x14cc07f80e101da 0x450404380e90866 0x39bc4a98dc306ee 0x2154198832d0a8e)) (q (w 0x349c1f08d4700f2 0x12c16689991cbe 0x27a44ce80030dfe 0x2e7c6ff4079a0c2) (w 0xcc405980a50512 0x136a043c2ff059a 0x1ecc8048b590d9a 0xcac70d84171556))) (q (q (w 0x37fc4cf865f162a 0x266c6f086591752 0x427414482b1173e 0xfac02582cd0622) (w 0x21c42a82ff0112 0x1e41ff84030a8e 0x1bfc830899d13d2 0x76c26d40e18006)) (q (w 0x3a632c865f0e32 0x26645cf899b1b0a 0x1b5c80440ed859a 0x30470d8aab0db2) (w 0x2d6407682ff0112 0x12c1f584170f66 0x38418c8053056e 0xffc20185471b8a)))) (q (q (q (w 0xc37f8079059a 0x3b683089e9133a 0x3fe268850b095d 0x2cd45ac80ed1fae) (w 0x105c4cf87ad0f66 0x2154070831900a6 0x151c17f8089010e 0x1e41f583ff0806)) (q (w 0x267400186ff0096 0x151a025d06113d2 0x27a483083ff0806 0x2154195899e80a7) (w 0x14c15880871bc2 0x27a418c8e5f0622 0x267416680030dfe 0x3042424079a0c2))) (q (q (w 0x361432e8ba9117a 0x9d44958b9f048a 0x1bfc188909d0512 0x12c83382cd0006) (w 0x41844ce82ff00f2 0x1eb459a80fe81c3 0x24aa076c7b316b2 0x7c434d819d1ca6)) (q (w 0x2e405f8e1b11ce 0x1e417e8fd715be 0x215411382ff0112 0x1bfc830899d010e) (w 0x27fc02590670006 0x22403c87ad01da 0x2674043885505fe 0x384199899f20c2))))))) (q (q (q (q (q (q (w 0x268a070c0030dfe 0x10641f583bb02f2 0x215411380e1082e 0xc37f8269010e) (w 0x419c830899d059a 0x24aa043c0790096 0x37fc34d8b9f0db2 0x3a1c05f8e1b0422)) (q (w 0xc3403488e70176 0x1e402590670112 0x349c00186ff1cbe 0xb3404380531a8e) (w 0x373a070d061133a 0x3b6737828f173e 0x1eb444d821d0831 0xe4445e8ae701ee))) (q (q (w 0x3b449583ad048a 0xd140708a6904ea 0x27a4043805307c2 0xb3400186ff1332) (w 0x12c8339061133a 0x47c7f6404b80f2 0x151c16483e480f3 0x21e4ce906100a6)) (q (w 0x266a070c2130c4d 0x9ec80480ed8dae 0x24ac86d8c3d01ff 0x44142bf89948227) (w 0x12ac8338113040e 0x27a470d80cd01c2 0x24ac044804b025e 0x7fa095c0030dfe)))) (q (q (q (w 0x1b2c1e4412d840e 0x26548438a8a8277 0x268c0ff86d72176 0x266c09d83c5184a) (w 0x436c3da827b157a 0x224830812d0832 0x4ac09783211256 0xacc15d8de1133e)) (q (w 0x27a4025811f010e 0x46c00186ff133a 0xdcc1ae8009001a 0x32c2043c345074a) (w 0x37844cf412b8c4a 0x21e1cd80868277 0xb243378bc30cb1 0x41844ce89e90a8e))) (q (q (w 0x368c319899482bf 0x21541a089ef0c9e 0x12dc4cf80850cbe 0x361432e8659015a) (w 0x945e18dc11762 0x674034807911ce 0x216133812f1332 0x267c32f873f1d95)) (q (w 0x2ec432c89a31336 0x442c5e186cf0db2 0x2141f283eb080a 0xc37f899d13d2) (w 0xd540af804b025e 0x21670d9061069e 0x199c4cf862514dd 0x266c4d18e8d0cbe))))) (q (q (q (q (w 0xafc1ec86d90d9e 0x267a056c34f0112 0x268c4c0899b0cc6 0x1b3c36d86d91762) (w 0x419c109815f9786 0x4bc0568e1b010a 0x267400186ff0096 0x1eca042d06113d2)) (q (w 0x199c20b899f18e2 0xfac011831f0cbe 0x1b41f288550cb6 0x239c5708b250146) (w 0x1bfc4ce89e920c2 0x596025812f0006 0x59400380bd1b81 0x41841aa80ad010a))) (q (q (w 0x1bfc4cc899d13d2 0x216025812f0006 0x17d45e381471301 0x6444cf8d3920ce) (w 0x199c05e80250046 0x2c940fb8b7b03f2 0xf941bb802f00d2 0x27a4830882306ba)) (q (w 0xd14025812f133a 0x1bfc042892b010e 0x185415e40238006 0x37c0718b9f1c7a) (w 0x267a056cdef1a72 0x307431184c3154a 0x26542ae90311516 0x268c7d39067184a)))) (q (q (q (w 0x2af436b86cb1302 0x1ec43da899b1442 0xc7c599841704f6 0x14c05680b110aa) (w 0x351c0ff812d07d6 0x24006811f0236 0x26744f490610046 0xd14044804b025e)) (q (w 0x1bfc042892b010e 0xe3459940238006 0x24ac19081131556 0x2b47e7899e815b) (w 0xfac20280532216 0x346a380c3019a 0x26744f490610012 0x12c09780030dfe))) (q (q (w 0x386c04283450112 0x1a6c83340c38046 0x9488283210322 0x239c4ca899f0056) (w 0x1e40ea85c70cce 0xddc4a9802f00d2 0x30c411835d07ca 0x27a483080231c36)) (q (w 0x224025812f133a 0x1bfc042892b010e 0x64483340238006 0x38203cc2070426) (w 0x37c0ca40c3875a 0x15c03e40df832e 0x34c7cb8683092a 0x28bc3aa87ad102e)))))) (q (q (q (q (q (w 0xc0c2688ac90f22 0x2fa47eb812d1716 0x2f4015899f10aa 0x353c12988b10152) (w 0x23944cb864713d2 0x24ac044804b025e 0xafc00186ff010a 0xf7c1ec899d05a2)) (q (w 0x41a02bd0610046 0x265442a86cb16ca 0xe9c61290bb1346 0x20fc5389067075e) (w 0xc841818a2f0f5a 0x4bc472895d132e 0xafc042892b0112 0xf7c02b811b025a))) (q (q (w 0x1bfc02590610046 0xefc007407d8006 0xaa433088b11d1a 0x4403e899f0cce) (w 0x26644f4805706a2 0x267416480030dfe 0x15e830802307b2 0x2a843fc81c70bb1)) (q (w 0x267c19080ad147a 0x3941208661132a 0x1e47a581911136 0x285406f80470aaa) (w 0xd4408d81170022 0x265c4cc89e90012 0x12c09788e512ba 0x8c16482bf010e)))) (q (q (q (w 0x30c833899d20c2 0x21449580571c36 0x2241a280030dfe 0x16048208a7080fb) (w 0x3d5451790090f5a 0x1e40cb83210606 0x22c40158025133e 0xd746a7825306ee)) (q (w 0x386c061906700fa 0xafc16883d900ae 0x21c042892b0046 0x26744f49061068a) (w 0x12c09780030dfe 0x17c42a40238112 0x85c882906700af 0x17e4cc89e90426))) (q (q (w 0x1f670d80030dfe 0x432c1f0819d2255 0x8c0449061010b 0x12c09783211c36) (w 0x674865408780fa 0x3b2c3d689ff03e2 0xc8403e808707d6 0x224025812f20c2)) (q (w 0x25ea043ce1b0046 0xc6479940ad80da 0x195c15f8b9f1716 0x14c33080ad0cb6) (w 0x224025812f07d6 0x37e4f4899d0cce 0x3263f284e30191 0x3247a483190109))))) (q (q (q (q (w 0x37c39288b10a72 0x12c097899920c2 0x199c70d80230112 0xc37f8087133e) (w 0x1f603e89e9133a 0x6741f5915b03e1 0x21e19090cb010a 0x432a064cadb1329)) (q (w 0x42ec0968855063e 0x35a2070c12f0376 0x268c02983850b0e 0xebc5bf81910332) (w 0x239c01289e9074a 0x12c0448d7d01c2 0x8c61d80030dfe 0x1f40da81f7133a))) (q (q (w 0x118400c40e3a0c2 0x3542ed85dd08ae 0x1d4c55e83050962 0x1ecc3da8a2f166a) (w 0x24aa00cc4cf0f5a 0xe9407180e58746 0x265c4ca80190832 0x3f5c016817512ba)) (q (w 0x432c0da889b017a 0x239c0548855063e 0x267461d8d7d01c2 0x8c044804b025e) (w 0xc37f906100fa 0x2a9c2e1872281c7 0x6440cc8053070a 0xc37f899916fe)))) (q (q (q (w 0x41e4f49061036a 0x44e2c2858b0ba9 0x370c029917d078a 0x28bc18182bf07c2) (w 0x41c1d283cb0f5a 0x27a486581f701c6 0x215418f80251332 0x35f407088e70152)) (q (w 0x26740118c3b0112 0xc37f807d20c2 0x226a071c04b025e 0x38c0968221036a) (w 0x38447380a910aa 0x12c00186ff1afa 0x1f40118c3b0112 0x226a070d061133a))) (q (q (w 0x358410e89952312 0x41e2028c5a81c7 0x10641d283ad01c9 0xc7c1818a2f0f5a) (w 0x2dec0fc82bf005a 0x2241f183e1164a 0x12bc326868281cb 0x2d6405e8fd709a2)) (q (w 0x2c945bd83dd166a 0x3b2c86587ad0f66 0xfac06f899f0642 0x38483380e301ca) (w 0x4184044802300fa 0xc37f899d13d2 0x38e2011c04b025e 0x34c030848b05ba))))))))) (q (q (q (q (q (q (q (w 0x19844cf407d895e 0x1f426184d101bf 0x1b3c26d407d8c8e 0x196413d865f1256) (w 0x19846bf8b9f1336 0xecc1a4837081c3 0x1ee439887710a4e 0x1ec0e482c10f0a)) (q (w 0x34c01d805505ba 0x3f5c07084c301aa 0x2d643a9812700fa 0x1ec43d98b350ec2) (w 0x105c5c587ad0f5e 0x191c1e6831f1666 0x23944ae8997133a 0x226c1f5804b025e))) (q (q (w 0x6740298299080a 0x38c592801507ba 0x27a400186ff20ce 0x15ac332403ba0c2) (w 0x1a0c2ee85db05be 0x13bc28c899f132a 0x3842618a6309e2 0x26743238f751fae)) (q (w 0x12c097895d1332 0x2d641ee8b2500a6 0x105c3da8abd0f66 0x1bfc83380e307d6) (w 0x1ee4f490610006 0x197c3338683133d 0x27a425784770cb6 0x1f600186ff133a)))) (q (q (q (w 0x3cc2f484a705e9 0x13344ca823901f2 0x1f42618661133e 0x1ecc59a8b5900f6) (w 0x2ccc20b8b8b0f5a 0x8c025812f133a 0x38c1ee840507d6 0x215402189e920ce)) (q (w 0x1bfc59280530076 0x2ec201dd0610006 0xc64190899f13b6 0x38a42ee899480f7) (w 0x391c36586d709da 0x198432d8b9f0986 0x26744f486671762 0x3e9a03ec0030dfe))) (q (q (w 0x247c4c08c010d3a 0x2f0c36b89a31256 0x1ec451086ff0d96 0x12c097807b082e) (w 0x419c07183eb133a 0x1bfc02983dd13d2 0xbd2069d0610006 0x1b5c07c80f3181e)) (q (w 0x10c4ca8239028a 0x35fc7eb9071099a 0xc37f89990986 0x1014011804b025e) (w 0x10e029906113d2 0x10c34180d3174d 0x1ecc5ac803b164a 0x1ed455e807d133e))))) (q (q (q (q (w 0x12c097807b082e 0x419c07183eb133a 0x418402983dd13d2 0x1a0a01dc0030dfe) (w 0x267c3d98b59174e 0x105c3da8abd00fa 0x2674025812f00f6 0x27a483380e307d6)) (q (w 0x2e7c830805307ba 0x10e00186ff0076 0x2602069c6591339 0x1b3c225892b1d9a) (w 0x197424284bf01c2 0x34c32f866d09b6 0x2e7c4cd80430986 0x2d6455e807d0076))) (q (q (w 0x38c20b87b30f6a 0x2c941f5802320ce 0x14c83083dd00f6 0xc37f804b025e) (w 0x37a01dc9e9133a 0xda021c4c309ba 0x2e7c72384b50c3a 0x199c5d886610cb6)) (q (w 0xba43a580d6806f 0x1a1422e86651ff2 0x148401b899f0d06 0x2af402185dd0bb6) (w 0x1ecc3da8b590ea6 0x371c1038855082e 0x375c0228203132a 0x1ec01d81751afa)))) (q (q (q (w 0x3dd459283dd002a 0x25744cb899d0c8e 0xfac011804b025e 0xc37f84051136) (w 0x14c14c89e920c2 0xde6be8204802b 0x300401dc6cb1345 0xeb413d869d1336)) (q (w 0x59c4c0892b1f4e 0x23cc37f82051abe 0x105c3d88a21057e 0x1b7203ec3210087) (w 0xc647998de10c76 0x8140218d5f02ce 0x419c071807d133e 0x30ec00a83e9006e))) (q (q (w 0x4bc00186ff133a 0x14c1f580230096 0x268a00ac9e920c2 0x3f5c48985630d9e) (w 0x2604011899d0906 0x3002021c0030dfe 0x268c1dd856319aa 0x239c4c080430d96)) (q (w 0x46c411816b152a 0xf6c01182050272 0x1ec451087ad15f6 0xfac83380e3082e) (w 0x14c00a83d900f6 0xc37f804b025e 0x10e4f49061133a 0x36ec102815d0a0d)))))) (q (q (q (q (q (w 0x541ed8043006e 0x8c00186ff133a 0xb446d94015a0c2 0x267c32f86ee8087) (w 0x27a45e18bb10cb2 0xc7c6eb8995040e 0x21540978d7d0406 0x267402188e71b8e)) (q (w 0x1bfc02580231b76 0x1ee83080150006 0x268c2ae86db1301 0x375c4ca807b0d9e) (w 0x267400a80431afa 0xc37f90610046 0x169c32f8d0880f7 0x267c26e8953005e))) (q (q (w 0x1ec1ae8d4f1162 0x265410389e907c2 0x35f4101831f1bae 0x239c6e38855025e) (w 0x36ec4ce80150086 0x1bfc02590610046 0x15744c0407b8006 0xa428b89a30aa6)) (q (w 0xe1c0cb86c30d82 0x4d46b440298aaa 0xa64ca8029070a 0x65c1c280630e45) (w 0x27a40148547008a 0xa62aa80030dfe 0xf2c3338f5b133d 0x27a41d28f6301b2)))) (q (q (q (w 0xc7c00186ff1332 0x4184164804b025e 0x130c226407d933a 0x29b42ee90711336) (w 0x1ed45178abd0606 0x13647fc40d38f5a 0x1e4455e85d90bba 0x1cec365899b030a)) (q (w 0x3e5c1d383f51346 0x34c20c8417175a 0x23944ae89970c8e 0xa206bc855063e) (w 0x226c1e680d700fa 0x375c4ca8207036a 0x21540978d7d0406 0xafc6dd88e71b8e))) (q (q (w 0xdc03d83df0592 0x41844ce80150086 0xc37f804b0046 0xf041de906880fb) (w 0x17745b58fd681af 0x1e445638abd1c1e 0xa4c4cd80290602 0xe8c36c82750516)) (q (w 0x24ac36d898101ae 0xafc16483df00fa 0x81c4ca831f00f6 0x371c1018dd710aa) (w 0xdc4738d7d036a 0x4bc00186ff1b76 0x5402180230096 0x391a014d061133a))))) (q (q (q (q (w 0x456432b8c8109d2 0x158c857899f0cce 0x26044d1821d0776 0x41c36d86cf1136) (w 0x12c09789e91cde 0x266c5cf802920ce 0xb2400a80430db2 0x1bfc4cc9061133a)) (q (w 0xa2c59240378006 0x81203dc3e30746 0x59c01b807b07be 0x10c01180030dfe) (w 0xde830899d002a 0x267c32f820721b1 0x2ec432c82031346 0x1b645cf899b0d9e))) (q (q (w 0x419c011804b025e 0x3a44473816b0052 0xc37f89e9006e 0x41844ce80150086) (w 0xeb46b9883e806f 0x3b44c0407b81c6 0x2f1c03d814704f6 0x353c458899f01c6)) (q (w 0x27a41f08d47068a 0x4184025812f133a 0x24ac0149067002a 0x1ee00186ff006e) (w 0x1f634e86a117a9 0x267c5738bdd1161 0x158c03e8bc70726 0x1b5c1d88981028e)))) (q (q (q (w 0x80c36582071346 0x12c097899d13d2 0xa483380150046 0xc37f80371256) (w 0x20fc3c5857a81bf 0x1f443ee8d0281c3 0x1c9445886570a72 0x80a076c0430cce)) (q (w 0x3b44cf80e1040e 0x37c5cf899b04f6 0x12c097899913d2 0x24ac01490670046) (w 0x239c03d82bf006e 0x5402180030dfe 0x327a06fd061133a 0x2f1c3d686a115f6))) (q (q (w 0x12c097899f107e 0xdc495802920ce 0x37c6af89810272 0x41844ce80150086) (w 0x2a9208dc0030dfe 0x41c68686151966 0x22c40768d4f173e 0x265408d86670e4a)) (q (w 0x239c01b899913d2 0x5402180030dfe 0x33c208dd061133a 0x3b465f8b9f0c2a) (w 0xec4cd41278cce 0x3845e3827b00fa 0x46c093899f0dfe 0x12c097899913d2))))))) (q (q (q (q (q (q (w 0xdc495802920ce 0x4e4473807b057e 0x10c06f8d5f1302 0x1bfc830899d002a) (w 0x38c83040378006 0x419c00186ff13d2 0x285c102407b8052 0x1ec01b807d8376)) (q (w 0xde00a90610046 0x41a42558e470add 0xaa400581890c62 0x3d5c06c86f1173e) (w 0x266433388b101da 0x384c4cd400b8086 0xf2406c86d90cbe 0xafc53640d99346))) (q (q (w 0x266c367892b22f6 0x28bc5ac80d90d96 0xc8453887ad0f66 0x1f4473800b133e) (w 0xc37f89e900f6 0x10c011804b025e 0xa4830899d002a 0x2012005c037074a)) (q (w 0x22c403240158c4a 0x351c48c8d4f0053 0xa41ae403787c2 0x4fc5e340299a9e) (w 0x9042998d6880f7 0x419c0cb8f4b0322 0x1c8c4cf834100f6 0x1bfc4ce89e91162)))) (q (q (q (w 0x1e4025812f0006 0x3f5a03ec00b1c36 0x26548048a190952 0x2f1412086cd0afa) (w 0x419c0cb81910aaa 0x26744cf834100f6 0x8c025812f1332 0x1e400186ff1256)) (q (w 0x1a3203cc00b1c36 0xaa4746800f0f02 0x1e433387250cc2 0x45c82a82b500fa) (w 0xd140148a1706a2 0xc37f892b1332 0x27a44ce804b006e 0xebc1514029a0c2))) (q (q (w 0x13c470e89a300f7 0x27c42a8fd72226 0x1bfc8308085011e 0x386c025812f0006) (w 0x1acc33383190016 0x3664f4899d1162 0x442c88285c71329 0x199c39280d901bf)) (q (w 0xc37f899d13d2 0x7548bb40d98016 0x38e50c85cc81c3 0x2b7430f817720cd) (w 0xd1c12f80e307ea 0x398407e80791e8a 0x298c070889b037e 0x37c042809f1fae))))) (q (q (q (q (w 0x1c8439285391696 0x23944ae89971332 0x2c70d8023025e 0xf8c0ce82d10632) (w 0xad414c834100ca 0x24ac01480d9067a 0xdc16480030dfe 0x267483089e90096)) (q (w 0x1eb41c78ee281c7 0x97c1fa841711e6 0x1f4076cf45068e 0x226c0df8e6101fa) (w 0x1bfc472895d132e 0x386c025812f0006 0xb4415f83190016 0x1f60ce899d20c2))) (q (q (w 0x1f42e48a6301c1 0x37c042809f1fae 0x26644f487171696 0x8c09780030dfe) (w 0xf8c18c800b1c36 0xad414c834100ca 0xb2402580d9067a 0x3aa03ec99d20c2)) (q (w 0x12f4531853d01de 0x3c744ca40e19332 0x1fa4109910520ce 0x3dd40e280e11fae) (w 0x265c4cc9061079a 0x8c025812f11ca 0xc37f800b1c36 0x3864f48723033a)))) (q (q (q (w 0x21407e80ed00f1 0x442c0df8e61070a 0x1f439180e11136 0xa6415a80e30ca6) (w 0x267c0328341067a 0xa41f1819d01b2 0x4bc472895d132e 0x1bfc495800b1c36)) (q (w 0xb4415f83190006 0x27a402580370592 0x444a014c99d20c2 0xa476c8b6305f2) (w 0xdc16480030dfe 0x267483089e90096 0x1f2c030847e8053 0x8475e84c7014e))) (q (q (w 0x3ecc07f8b328043 0x386c025812f013e 0x105c3d689ff1256 0x41844f484052216) (w 0xc6400580030dfe 0x402201bc02907d6 0xe5c26d80618d9a 0x2ec432c869f0cbe)) (q (w 0x29b45cf8613057e 0x12c097860904f6 0x2b9c517892b1c36 0x1ecc5ac87ad13f6) (w 0x27a4202910b082e 0x2c00186ff20c2 0x267401483eb0632 0xee1d7803a80cb)))))) (q (q (q (w 0x54c2a886a10fb6 0x10d4032899b151e 0x2bec573892b1c36 0x101488584170f5a) (w 0xc37f906113d2 0xa41f583190016 0x14b2032c0371fae 0x195459f83af033a)) (q (w 0x1b2c26089811346 0x3a203cc6210dae 0xafc8338f131762 0x266c13d8a6d048a) (w 0x3f5c0328079173e 0x28bc5738b59006e 0x105c3d687b313fe 0x442c15982b70556))) (q (q (w 0xa41f5840500a6 0x26744f490610632 0x8c025812f1332 0x1bfc495800b1c36) (w 0x3e1c42a40298006 0xaf436680472012 0x32c3794037878a 0xb5c83486c10fea)) (q (w 0xeac1a58f4504be 0x3b045a88397074e 0x266436689812012 0x24ac472895d132e) (w 0xf0c3fa80df0dfe 0x32c6ff20d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1982578),(2,14794586003383372562438),(5,1982623),(7,1062978719844016334),(8,1026919682631073939),(9,657604719695413264),(10,299615645461810701747874029590),(11,14362787926),(12,3579405733429425312275255603168833065829146638),(13,121510397894811),(16,2531932572305482452714361574907068804944183169539855613983),(17,1982607),(20,16241836209),(23,1139540460647653546),(27,22747206365160015779317998257915657958792385265695),(29,126999633272887),(33,1058449279075737739),(37,1982639),(41,16241893544),(43,9335079406131156303888),(46,562165413741641321675455296180960576946210),(47,1089957977282322463),(48,1121496368813432855),(49,995394484165582994),(50,127539309572845071532052932581900827706397456676848168178511298591),(58,4746613740603850056077746822660248),(59,16616688715103144019930474951534026758),(61,72846488431799449416032288),(65,463042471580566865076612751382),(67,56523849616806753081745422),(86,14027415695),(97,247725469376651278),(100,76472970738256000920059994),(105,3579465630604046765437759105263534749780361248),(107,833266547921461338),(109,1445780281935847462),(111,1139532212363542561),(114,3813556048864272453455561317679129),(115,70125667467947568205463687),(120,1067482316853862573),(123,1139513521471742109),(128,708186330525489717430808944659),(130,36572035401381016965955598),(131,1139513522008613021),(133,4103505916690493054526937070523963172245274690),(137,626472622208501129055070527641),(142,100067303481398),(144,8486322025807343861928),(145,9150620989088540336225),(148,4464359791308229099552),(149,36574175471417936736288800),(151,1425454),(157,9335110974764626083930),(158,1040445325121503367),(161,12987016787981905428497),(164,76473450461725696653500592),(167,8296213649545309759541139105619982),(172,76473450479738993235148974),(175,626468691022578770958497349657),(183,14362001441),(184,963870386017198219),(191,4169211884478937686041),(192,64684431147822691342467158),(193,2066251526631850197006),(195,1072112596985051201050039861270),(197,8965964399368870273158),(198,66496823744058005826723980),(199,2271889873848535090615370587144226),(209,85765866643483),(211,711654509138894875),(214,1080966172666748955),(215,9335079445721024553113),(224,42041460221606552703925741808837075081),(233,9335137998013403193519),(237,75264635327079107953885337),(242,1139536065151049873),(244,1058448728514207819),(250,26297162157915291007500302),(253,1085492869622636697),(271,8855139800492855271457),(276,702645114417979425),(290,247724370334834713),(291,8633923006042299809964),(296,1026919682631073959),(297,94018043199622),(298,98416089710726),(299,124804368777350),(302,20771479608897131179524977966769889294),(303,14905419600110310195234),(304,92918531571846),(305,95117554827398),(306,99515601338502),(313,194621209395299),(319,2515308503280075497716417898545186),(320,10847144907794660253702),(322,9150427321111833264248),(324,1040428282691272873),(328,1080987063387693087),(330,1035927981128999046),(331,1035927981531652230),(335,932325396946477086),(337,72846488431799449416040480),(348,13872496536165005320217),(352,10994736881380184383498),(361,76473450479738993033724076),(362,1053937981860438154),(369,34155991763780352531103776),(374,2213861508018545573910),(379,936862535235395729),(383,1058448728514699406),(391,788223404620783751),(402,931005871429744064899861381174),(422,11289920815357093109778),(437,124528251687765581851000857),(439,164715609380834053907656073083750474522646),(450,134700644655253),(460,136351858450599),(468,11437373169657520111641),(485,1441182670238515217),(503,6899902034917157134390),(505,15089999657227509891106),(507,8301994203254759858316),(509,2515266397298923014271456770277404),(517,12618090908207934758934),(525,8412728721337906045073),(530,1139543212648243401),(531,2434136767347830231678982132613144),(534,1085491218744606873),(539,123155906691105),(542,2028466291749552967052931537059858),(543,623996742093032377856596467912),(544,12027736546106405347334),(559,1139543212648267957),(565,123323051700608133906350132),(566,1116994966062047287),(567,4564077006535383658611958229401744),(573,1116978477548183583),(577,8671005660219421343883),(582,13245271208861257801798),(585,15200626076826045120544),(587,64639512227612888347525847018241212431),(593,1085463728806281351),(613,8671005660219488985293),(618,122407908650548009959440401),(623,2028478670243140771177216585777168),(625,1085492868750647503),(627,12987070831177367224352),(633,626472622171607640907651326121),(634,1026944424327389329),(640,594276508710496062912792690845),(641,8265136755452319170704),(648,846853145309220564801958363154),(649,581901340111485295569820836040),(650,12986944724889504055321),(653,616566986015747811328042590413),(661,119311374639250),(663,626468388938715869480406302854),(666,138554170409056),(667,5132063716900395002652669618127005),(675,133052987965608),(683,9335169526511208628397),(685,8486322025807008301102),(691,123314123386405014953541657),(695,129206173704365),(697,1103511113872875695),(699,307044495029234019142147137554),(700,1103501218134016168),(701,1360149213027319846),(702,1121521666105114777),(711,65287897906425678936473735),(713,279801047312774487000865751060),(716,76473745654670720771915854),(729,138553498763357),(730,123315045737123898500644930),(734,7140032177226189398194071995605024),(738,9187505493131415257245),(762,1859799),(764,4316799350066922192914),(769,16175112400),(780,128106460790951),(788,1349335297463611990350640413746811213680492578),(790,2213825479221526609934),(791,500915584819723041118006952914951292125218),(794,626470506330030859574549512361),(796,1139533863711998048),(800,1139544312226742453),(801,1080992019110232232),(802,1117020816129196200),(807,1139534414742790297),(816,1139543212648169641),(817,36574175471421784422875161),(818,307042076882487431396084695084),(821,9150670557278186635437),(827,626471413208890032881357258924),(828,623994626140594960057253593254),(829,9298240006267967209642),(830,1085497266461343889),(835,11806974655902626807840),(837,1013430875927601309),(844,931039112868091513011654033446),(850,1819518576525467666),(853,29319845722928921377816598),(856,74962403921718345767469234),(858,14942313105852063088706),(859,13724936101522781667380),(880,124523824041332732282142752),(881,206716307021912),(885,2040042),(896,131953878524016),(904,8855364996965891448886),(906,108505704541429080116363312),(909,121509860958363),(916,5030631862444457987391903245279264),(917,14351864145614343323654),(918,8486466158039661658246),(919,14499438098204019736582),(920,14647012050793696149510),(921,14315123789751604543522),(922,2312442300355490579888528234397714),(923,14942159955973048975366),(924,15089733908562725388294),(925,15089887040847405711394),(926,3449143),(929,3547439),(931,3285257),(932,3318025),(937,3481873),(941,3449113),(942,3547417),(943,14206428078128464511811598),(944,3416349),(945,100949475365906288218857546),(949,3514655),(950,3579078225696647274521),(951,14499591230488700059682),(953,14794739135668052885538),(956,788217906391629963),(961,3186987),(964,918845935957803149),(967,3481903),(970,3186995),(974,3219821),(975,2892087),(979,3547447),(980,9335137998013738647697),(981,80273610948675),(987,3547457),(989,2515308503280075497729613917339700),(990,3318087),(991,711649014735487006),(992,1612416774937829414),(993,15052993570294320398402),(994,1035908187906162790),(996,8412728725739174199456),(998,24181431311140196295327758),(1000,121509860958346),(1001,76473229087284912872612040),(1003,1139539913106481325),(1005,11437373169657520209951),(1008,16912924726),(1010,1085492868750647441),(1014,1080944184179867760),(1019,10551893412126692425745),(1021,6899798441129268748321),(1022,1139543211440201929),(1024,34155991763778151293124625),(1026,31435871654542306642878486),(1029,968361891486376071),(1030,299610809352784937852564930577),(1031,1116972981198831736),(1033,4464634540573118103584),(1034,1053922586415644778),(1037,1062978719843991756),(1044,122408203798455938494070850),(1046,968387730009694353),(1047,109412615340170),(1052,72846488553454369890590864),(1053,62476231120297846563851675032787419202),(1055,11806425144171730042905),(1059,1026919683100868776),(1060,12483739702),(1068,1657386792527724561),(1077,138549069094945),(1078,57128644878783260614418486),(1093,86871888756769),(1094,1441184320109936669),(1111,1085496717645291693),(1112,1139544862318485692),(1114,6862832853051513225232),(1128,936862535436583047),(1129,4464580488581496635424),(1131,450658537199416747288189943862),(1133,102264380407942),(1134,7896026202252887867535),(1135,927821796849270862),(1141,1008886590141939808),(1145,2213825487468602114080),(1147,73450877460084016599351430),(1149,1445717610041311280),(1151,4169450593402606714912),(1153,1135033012259750056),(1155,6715331001493094449206),(1162,138550679658550),(1163,563003285641232413),(1167,136351656902713),(1168,9335169527061703041229),(1185,8265105217604838694970),(1209,927840490828922958),(1211,128656685899854),(1230,1982698),(1244,1035926881885814886),(1254,720663362091032723),(1263,2064618),(1266,138554573144176),(1268,2064626),(1270,13429788191944845393964),(1272,12322934001327489499206),(1277,3383655),(1278,2941249),(1279,3383583),(1280,2629919),(1283,1616818657659502606),(1284,9150621011627119288416),(1285,9150621011629736509529),(1286,69518842983037269615321177),(1287,3088695),(1288,871584749913088801011032358944),(1289,1288077324264357913),(1292,1058459725644046478),(1293,238048025903136),(1294,2941215),(1296,3449209),(1297,1445722007819452472),(1298,1445722008624889912),(1303,3383599),(1305,1697910392007360544),(1306,299615645461932312132019552281),(1307,36574286124865180886564896),(1309,62871558931738411075223692),(1310,8782530966338077492384473463119886),(1312,16644522104),(1313,12483543070),(1314,116560246309013),(1316,1085491219147604103),(1317,36573843430029008950460454),(1318,131953878499419),(1319,16107651184),(1320,15436562534),(1321,8855473062466563088465),(1322,3427974836415235819003942357270562),(1324,4464634531776756580384),(1325,3481959),(1326,14905527722240192970804),(1327,8412692695292820635790),(1328,3023183),(1329,1026937277300465809),(1330,1053956125546889354),(1331,3547423),(1332,1058448728514674830),(1333,2515288693821595256373964144181282),(1334,11142297321521979711530),(1336,1441214006924009504),(1337,1080949679992873053),(1338,2482463),(1339,86441553801713007995387935),(1340,1080949679992578107),(1341,85767947264059),(1342,15033909344),(1343,8670739917045080899614),(1344,15033172027),(1345,932333094467477639),(1346,1917114),(1348,65288783476248604570755208),(1349,106393368057717874364260432),(1350,1094477525801844870),(1351,932354531118497878),(1352,1013423728900579470),(1353,1013406134097330321),(1355,1396182408629731366),(1356,3023207),(1357,1139544312227045589),(1359,76473524289237686672859340),(1360,14508844018487257410519054),(1362,1139543212648366288),(1363,1026944424662892697),(1365,2213825479221526577166),(1366,1013424278857834649),(1367,1085491219751624864),(1368,932341340871843994),(1370,1026944424863801489),(1371,10551947455322220896270),(1372,76168193357941247314985006),(1374,3514721),(1375,2892097),(1377,3481935),(1378,9335137994166656237728),(1379,3514703),(1381,240188176272891670371462545434),(1382,2064570),(1383,707150362641645626),(1384,581900431904289392926215250055),(1385,1134987379708313724),(1386,9335079445721964486863),(1387,9335079445721628926112),(1389,9335079445721024561305),(1390,1139536065151606984),(1393,1445681871819423758),(1394,1026944424327389391),(1395,3383607),(1396,4464634531777025081376),(1397,2213861520664204541974),(1398,2029358041783033077782),(1399,26599578080273431238426646),(1400,195611453197918226425913270294),(1401,16980418780),(1402,3449175),(1403,1292580927314640918),(1404,26599578080272879938953242),(1405,3383639),(1406,3088727),(1407,10588822942266880737311),(1408,151046518514938761147261861910),(1409,1292563332980850710),(1410,819735405792378934),(1413,9150593984536427307062),(1414,1589819052812550214),(1415,1117015865104793657),(1416,932347937941610635),(1417,68008792688825782694953014),(1420,963869287847886934),(1421,14315123807345938333762),(1422,16980418748),(1423,842261101920067731),(1424,1589797059895279630),(1426,842260551895662682),(1428,842269348257251467),(1430,1062978718233223343),(1431,932341340804694166),(1432,1094504467595583658),(1433,2213825487468333629454),(1434,3383631),(1435,1589814654229102662),(1436,68010231755555856700014646),(1437,8892357587952868196564),(1439,10551929453568162258970),(1441,1040432130981970062),(1442,13208413754460270542886),(1443,2066251526631850164238),(1445,121508115734677),(1446,1058448728716075162),(1447,842269899086766219),(1448,14508844000472858901004302),(1449,9150670557827942449320),(1450,8892344074954157195424),(1451,72543814295617704243101838),(1452,3481969),(1453,282270278373146871828672757766),(1454,94018647244934),(1456,136351858475181),(1457,833263249520951440),(1458,1035877396009836583),(1459,1035927975893524519),(1460,103366643761203),(1467,2028404384168011861222355525255174),(1474,136355750281302),(1475,8053997654),(1476,7651115062),(1478,936862532081139847),(1479,36573843362457421347078166),(1481,8486322025257252348046),(1482,136349642858551),(1483,819740897712545809),(1485,13872496542762075086873),(1486,13208332681418425950255),(1487,16242229475),(1488,932333094467453063),(1489,139104060145781),(1490,129207784136843),(1492,129207784038539),(1494,11806461172968749006865),(1496,1139543212648317098),(1497,1508768004556062768),(1499,1058448728581857422),(1500,4169432578454072852497),(1501,86749762600709384632008729),(1502,1139544862318485724),(1505,1859767),(1507,34154183771167204275593238),(1508,2213861520664204410902),(1509,103915594293390),(1510,96218677321870),(1512,1612416766616059942),(1513,1085481323139809415),(1515,3514711),(1516,1085497268072218825),(1517,1080977169931051089),(1519,1085491220020134095),(1520,86441553801710807428620317),(1523,131953073455153),(1524,131951059410991),(1525,13208413754460270772294),(1527,3449191),(1529,1080963428250878096),(1530,74962293209726508034818248),(1531,1103507267595632840),(1532,1026944424662982860),(1533,1013430876397363357),(1534,1121521666642092236),(1535,8412710712440176369806),(1536,13872496542762007986201),(1538,932356186829086879),(1539,3579082729847909646365),(1540,1085492869623087313),(1542,711653962269073441),(1544,1094477526070542490),(1545,123709823721632),(1546,139104060383445),(1547,1013397337668722827),(1549,3579082729847909646368),(1550,12987016787981636993041),(1552,1139543211641249949),(1553,9335137998015013961932),(1554,1013412731167121555),(1555,626472622171585122908642083016),(1556,12986944727638752886809),(1557,1657439569421598768),(1558,6715263390866586460175),(1559,6715398548333900587023),(1560,123709354016928),(1561,1053956675907190982),(1562,932341341543014539),(1565,1058448728715944075),(1566,16926990841650492131688462),(1567,1441220603993653277),(1568,9298244509316563935374),(1570,11806974655894640771104),(1571,29319698144468883111936022),(1576,968361341327909006),(1578,132506990280809),(1579,76473450479740095162712240),(1580,15704965174),(1583,42041723991979901502487436035754147980),(1585,138554170064950),(1586,101250895091998261088796686),(1587,544988887400284185),(1588,1396214294534086678),(1589,26296202859679909463449626),(1590,16926990841650492131721238),(1591,1292595222710714416),(1593,123708816728209),(1594,29319698112917294823981078),(1595,1053937981860438159),(1596,12987052816778052313120),(1597,36574175471422334782791712),(1598,557137701925101506208675774598),(1600,72846488431799447536992288),(1601,1002758937318736161087940681743),(1602,102265051635847),(1604,65289853400927223210492040),(1605,1026944424931295389),(1606,1585381974309830688),(1607,34155069322960886986653713),(1608,9335169527061300076717),(1609,102816485294234),(1610,819754099772031030),(1611,455997149169681033152848372638220065841166),(1613,1139544860908806301),(1616,792729753094414482),(1617,124528694463666546408882208),(1619,103674724075314193145200672),(1621,87971601694743),(1622,10552235715936553009183),(1624,4169432579003828797472),(1625,9335115476167445512380),(1627,1062978719844114637),(1628,846779546028187787),(1629,1058449279075721355),(1630,1139536064882999453),(1633,72846488431846734121148561),(1634,132506990485680),(1636,1013430876330262673),(1638,36573585126071830688751648),(1639,7627032798534148582955071864234054),(1643,1441220608087490592),(1644,76473192009122789901680778),(1645,26296350438138848754270239),(1646,1103515515208163498),(1649,8892357587952868163744),(1650,123616354638624696635285538),(1652,9335137998014946812064),(1655,797232803033186448),(1656,76473450479742294387597524),(1658,132506721845329),(1659,11843318655411645177888),(1660,53199119357155448965939336),(1661,1139544862318100653),(1662,13097638680886774136866),(1664,1013412731167154326),(1666,569517707961641409315949715604),(1670,123160135016604),(1671,13761780040724289822754),(1672,792729753027223687),(1673,10551929453568162258958),(1677,9335137998015148269772),(1678,194067560792096),(1679,1094477525197996179),(1680,34155991763778153507848224),(1681,12987052816778589241376),(1682,113808983597127),(1684,72846451628415734097707150),(1686,8486322025257252274310),(1688,896312544523829383),(1689,1013412731167154318),(1690,936862535235526815),(1692,1058470171071824010),(1693,1094478076094660755),(1695,36574175471422335722389542),(1697,139102986313901),(1698,1049465169229701254),(1699,103366643761299),(1700,1139543210836074669),(1702,62568515887658852229988495),(1703,1103514961828012178),(1704,11806974655894640656401),(1706,9335169526511208620205),(1707,98416425255046),(1708,8634008580482332352650),(1709,29319698112930490037305361),(1710,788210208669253766),(1713,8265082711149895884847),(1714,11142297321521979711502),(1715,968376734960574611),(1718,11031603344631304355874),(1719,34154183757651457591156758),(1721,1445686270402904102),(1722,6973639401789924311054),(1723,716156463526002742),(1724,8486511180284925698087),(1726,716156463526002778),(1728,1139531665762648237),(1729,5132029055486136986701179913887948),(1730,129207784546474),(1731,711647911263723535),(1733,16913268832),(1734,13825450062),(1735,16913121358),(1736,12322888959833724805134),(1737,13577312602188029493265),(1738,16913399920),(1739,12617969311018801094687),(1741,31131869213123432084086806),(1742,16913317990),(1745,67707520536664406315245599),(1746,26296202859679909463449614),(1747,16912728094),(1748,12322934001327489499150),(1750,837768498281513018),(1751,788217906391597191),(1752,788217906391621767),(1755,810742502202261534),(1757,842260551761551502),(1758,36574286124867380446691360),(1759,69520872336584250657857686),(1761,102816753819818),(1762,101716571013289),(1763,87421443252359),(1766,1139539913509134509),(1767,1139539913509036205),(1768,842269349196808334),(1769,1135030814645682332),(1770,8264857502583775559738),(1771,1013397337601654926),(1774,1008908581582118970),(1775,29319845682389375690997777),(1776,1139543212648366256),(1777,12322906976431257542670),(1778,968361891486474387),(1779,7600878300365559554063),(1780,6457076578413041164321),(1781,788217356300238983),(1786,1139547611231781052),(1787,7600878270131204579382),(1788,9335151511563211866284),(1789,68915671611061580860604555),(1790,55616491358518594042486920),(1791,8670987641421523443850),(1793,138553297805468),(1794,463043982848657011876903919646),(1795,6457072074813548388382),(1796,8892141388779454971934),(1797,15704768542),(1800,12987016787981905813536),(1801,13577348635934797389872),(1802,13577348635934797389871),(1803,8892141388778314014750),(1804,134705611301043),(1805,16241639454),(1806,1139547610761617589),(1807,1139544860908757149),(1808,255041945181199821217651351566),(1810,9150422813659485626426),(1811,9150404799260976144438),(1812,1117015867252736089),(1813,9298212923638247186507),(1816,127004197142558),(1817,1053956125748215946),(1819,12987016787981637378080),(1822,15235178663),(1823,128657693171867),(1824,9298086833846011830353),(1825,871584749912597875665628561425),(1826,108202698242195238399959087),(1827,114912791191690),(1829,9298194954321929101383),(1830,579425459516324627911827079302),(1832,70730646913613844503167147),(1834,8265069165717538734161),(1835,932341339932188702),(1837,8412526041763293757582),(1838,1116991675178483832),(1839,1058449279075877039),(1840,711654513434615946),(1841,1058442681200779430),(1842,7600770212331275804806),(1843,123155906789409),(1845,62870636662092568835793031),(1846,124806650757288),(1847,8412557571359201657000),(1851,9150548930945954291766),(1853,13872496542763753201720),(1855,123615100178952994481725446),(1856,6789226075724801294471),(1857,1085463728873414798),(1859,8670811983992216232071),(1861,85222285762590),(1862,9335169527061367193780),(1863,12618036865013211848726),(1866,9298240006267967250602),(1867,13208413754460270772262),(1868,8486430102296889712670),(1869,4464580488031405129753),(1870,8375664084311025746090),(1871,1139513522210095258),(1873,1053941280395296874),(1874,846779546028318867),(1875,1026919682631098536),(1876,8486430115490425069607),(1878,963870386419859479),(1879,1008905284121591904),(1880,47153494062834282639663137),(1881,9150422813660022513722),(1884,9150620988537844391975),(1885,1094476967924981783),(1887,100949106358957323512569887),(1888,11437373169657520111647),(1889,36574175493948579256852512),(1890,34155954703639226012262442),(1891,15705309280),(1893,1441214007192444960),(1894,3209981193195796824089),(1896,23878056036510077672480790),(1898,252227419736555537),(1902,1035914785915191329),(1903,1085463728873529489),(1904,14362820694),(1906,792729753027199111),(1907,10551749296938616569873),(1908,68915671611059932532818076),(1916,747805852612901954708832616486),(1920,932347937874485393),(1924,788217906391629969),(1925,932341891634380939),(1926,87421711687819),(1929,1139539912234213546),(1930,1085496716705767594),(1932,1013428677307007121),(1933,8412728726285708402833),(1934,1026944420635943057),(1937,1657386792259280913),(1938,96768768655375),(1939,767579348133044891700750114838),(1940,10588940058399664103456),(1942,1396207701826396210),(1943,117570471175457090184601610),(1944,8412728726838752960665),(1945,9335137998015349260457),(1948,8597218666330316988586),(1949,299615645461932311582263738393),(1950,117581244339748101828427814),(1951,75264044999739703767072925),(1954,122406174417886809864421391),(1955,1139544311153205436),(1956,1139543212648169648),(1959,1085492319867273425),(1960,1085495068646301872),(1962,14508844018487257410486286),(1963,139104060121269),(1966,1085463728873414795),(1967,931043344219167655751412285492),(1968,5030634340139770394386162236645518),(1970,9187505493132220924064),(1971,65288746582760457151651976),(1972,1360130521329647633),(1973,138555110015096),(1975,1441218405239021600),(1976,1116992773615460380),(1977,16913465464),(1979,1135043453593067613),(1980,4612231005115496464416),(1981,80273610948733),(1982,16912613392),(1983,1116946039942357079),(1984,138555110080632),(1986,932341891634348167),(1987,14508844000472858901004305),(1990,188030850195478),(1991,129205167022126),(1992,96768164479022),(1993,792727003308638254),(1994,1441218403963764753),(1995,1441182120080048145),(1997,108202661326189092844003375),(1999,133051511185438),(2000,842268248410013742),(2001,932341341542989959),(2002,12987052816778924843040),(2003,3210003715043029680153),(2005,34155364385307570097881113),(2006,138554169868318),(2007,76473524262212790373720271),(2008,16912678936),(2009,10551893420373096783894),(2010,1139534415279661201),(2011,68915413320611903885770907),(2017,136126905203972540194504757103782497804303),(2019,8194885798074592952539619394846749),(2020,596758433196515690610768150560),(2021,289712426013869455805281026054),(2022,15704752156),(2024,74962293200719307437891782),(2027,16242032718),(2028,15705161806),(2031,1116992772810154000),(2032,13023946281833579413521),(2033,96723215973965194959642656),(2035,13023865234634687766542),(2036,8486466158036507517062),(2037,1139514620849135674),(2040,10551893412126692392977),(2042,1072180898969682281343115059214),(2043,16108044400),(2044,123314123386407213708361757),(2045,1441182670641168413),(2046,1916995),(2047,138548129177647),(2048,15704653840),(2049,12483428368),(2050,31435871654537908059422734),(2051,4316911943906366947368),(2052,963870381855465495),(2054,842260552030011537),(2055,11843201539279130247199),(2056,29319661111355401872654367),(2059,76472675437228434505547921),(2060,86871888846983),(2062,123155504037921),(2063,84672194363526),(2065,1876154),(2066,6863008500583537827867),(2067,76472675473257231524511897),(2068,8264983604474263158880),(2070,85771571437601),(2071,1917111),(2072,13872496536165609562167),(2074,13208332681419566997542),(2075,9335137998015148032176),(2076,6973711525362110013470),(2081,1117005969499996217),(2082,9150404814659709632569),(2084,702640713217318928),(2085,1008919576698273825),(2087,138553498271835),(2088,1396214294466838550),(2089,93698687838172068329078806),(2090,1026919682966642856),(2091,1049464069583937707),(2092,16643981419),(2093,16644915320),(2094,15705358438),(2096,1982650),(2097,86871619936289),(2098,12483493912),(2099,16241590296),(2100,98967590600794),(2101,8855473044873370263623),(2102,9150512885652569923662),(2103,9298122867041077305433),(2104,927820694115704847),(2105,91282754745880577390796838),(2109,13825949774),(2113,1067478468093370536),(2114,6899793937529641377825),(2116,1053939631262097546),(2117,15680196381248863199246),(2118,74961702814824861019668632),(2119,5030631860934444735308793803636880),(2120,9150548933144977547322),(2121,10551947454772330766350),(2124,100949475365900790123339790),(2125,8634040080387332194393),(2126,8670811988390934077609),(2127,8486466127797655748697),(2128,9298167937122211668057),(2131,9150666047630171045977),(2132,9150593984536695742522),(2133,1116958684795871261),(2135,36574175471422334178689049),(2136,1085481321395208337),(2137,837753100084658209),(2138,125904685375521),(2139,1523837),(2140,911200341589544643311241584688),(2141,842260551761551505),(2143,788217356233130129),(2144,927825091356794911),(2145,9335151508814030446797),(2146,1008919576832491553),(2147,846779545021571229),(2148,1139513520800653469),(2149,56523849801454888566390798),(2150,8302030242499689455758),(2152,1035914782559707169),(2153,7637740263871517638790),(2154,102265185378337),(2157,4169216388078565064718),(2158,1657386792527921199),(2159,4169432579003828666385),(2160,71633319433196002813009952),(2162,85772108693537),(2163,968370137823649937),(2164,7600743172038122463310),(2168,8855279415932480438384),(2169,69520134529876093897367686),(2171,8670987616130876784779),(2174,9297807599670978142223),(2175,1053965468711075873),(2176,1008919575892967457),(2178,86867928891425),(2180,85772108251169),(2181,86871888314401),(2182,86871888822305),(2183,1917157),(2184,123155906248737),(2185,1085466478122246234),(2186,74962293182703810289180872),(2188,927828394321231905),(2189,16926990787607296603275286),(2190,1139543212648112304),(2191,8855364983771751915550),(2192,79170877267997),(2193,85768417263649),(2194,1441214007192518703),(2195,886434587192676242981432901662),(2196,11807033199947459985440),(2198,1134992876326101023),(2200,31132053712089917333700622),(2201,8486322008206566809616),(2202,11843165506083527901201),(2203,73450656103665879947215002),(2204,1022419930287661190),(2205,1013413282802032797),(2206,842269349062525062),(2207,11806758476523107713056),(2208,1058467422225785007),(2209,1035914782559182865),(2210,8855473083357954695207),(2211,8855473083353726836775),(2212,128658296324187),(2213,36572035396880715940503566),(2216,1053928081221967905),(2217,1117015863494377505),(2218,1008906382692761633),(2219,15704719384),(2220,76473708761182573486997692),(2224,10551749296938616537105),(2228,12322785372643577421855),(2229,12986944727088460570656),(2233,626454483561325360476605251616),(2238,557138306314228841378277933192),(2242,9335079445721628532881),(2243,1058448727910498350),(2245,1139534415279677597),(2246,9335174025162094452920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568059 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf410b804710a9 0x19203cc3c5006e 0x19c3e840659b9a 0x19bc3eb82fb0cb6) (w 0x19b40ed40678592 0x1f61e18e1d0d82 0x14c03280670a8d 0xc843048b9f0046)) (q (w 0x267c0bf906700fa 0x2c70d80291bc2 0x24ac025812f04f6 0x267400186ff1332) (w 0x3e6a032d06113d2 0x19e13d809f140e 0x266410391050191 0x298c2be918c810b))) (q (q (w 0x2154053c4bf1432 0x3f5c0428b51011e 0x40241cb869f00ce 0x1941e286cd1302) (w 0x267c190817f20ce 0x8c4cc899d1bc2 0x9ec014800b1c36 0x1bfc495804b025e)) (q (w 0x61a032c9e90006 0x26048048a67195a 0xc8434286cd1042 0x12042618599133e) (w 0x9ec4cc84c1097e 0x21425586231256 0xeb41ca4067825e 0x7ca065c13f0193)))) (q (q (q (w 0x1d0c53383050822 0xe5434f860f1012 0x27c030827b072e 0x32c83380671fae) (w 0x27a483080650c46 0x2c70d8023133a 0x24ac025812f04f6 0x386a032c0030dfe)) (q (w 0xc37f800b00c2 0x29c1e2906880c3 0x19c42a8dcd00fa 0x3ecc0f98fd7011e) (w 0x27a48308995220a 0xc37f8999133a 0x386c011804b025e 0x1dac3048b9f0016))) (q (q (w 0x19e03080650f4a 0x19a065c21722c1 0x21544f4899903ca 0x1e943b580610196) (w 0x4bc0058e1b00ca 0x19e00186ff0096 0x3664cf87a91fad 0x419c109817f1f66)) (q (w 0x184065885500ce 0x27a403287a50ed6 0xa40058e1b133a 0x24ac025812f04f6) (w 0x362030c0030dfe 0x26744f48fb314e2 0x12c0978ed510aa 0xc37f800b1c36))))) (q (q (q (q (w 0x197c70a899e80cb 0x10144ca872518ae 0x194885910501be 0x2b9c5ac876b0f5a) (w 0x41841ca87a30f4a 0x2c4cc899d13d2 0x12c097827b0052 0xc37f892b075e)) (q (w 0x85c882805680cb 0x2b8c6a840579332 0x79442a831f011e 0x2b8c1e540679332) (w 0x4ea065c31f011e 0x206a06cc6230c4a 0x199c7a484f70cfa 0x15942478fc281c3))) (q (q (w 0x3b0c86d8cb10ad2 0x3844cf832118f6 0x25744cb8067132a 0xebc065885511ca) (w 0x419c02b80d904f6 0x1844d18065027e 0x27a48308609173e 0x386c025812f133a)) (q (w 0xc37f892b0016 0x39fc24b40618052 0x53c2dd809b1636 0x11744ff889b1ff2) (w 0x45cc65887ad080a 0x23944ae899714e2 0x418401d85210642 0x386c025812f13d2)))) (q (q (q (w 0xc37f800b220a 0xeac22e862e80cb 0x3b2c34283a7075e 0x1fcc3db8b590832) (w 0x239403285db0ff2 0x12c09783211336 0xc37f800b220a 0x19e25f8fd680cb)) (q (w 0x32e01184c3099a 0x21547eb80a71345 0x27c1d283af20ce 0x28f420c883f011e) (w 0x34843fc86230f6e 0x441406580650bba 0x265c4cc899d13d2 0x386c01188e512ba))) (q (q (w 0x12c09783210016 0xc37f892b00c2 0x19e011806680cb 0x37c8338ab510a9) (w 0x26644f48213042e 0x1944ca800b1c36 0x19a053c0030dfe 0x27c42a8fd709de)) (q (w 0x4bc00186ff011e 0x19e0058e1b0096 0x386c804803b168d 0xc84053892b0016) (w 0x2654033804b025e 0x1bfc030899b00ca 0x1844cd86d70006 0x32ca032c0030dfe)))))) (q (q (q (q (q (w 0x3d2488e8f3300a6 0x266c032899f0cce 0x26644ce89e900c2 0x18601480030dfe) (w 0x2e7c00784b50cad 0x447465980531e66 0x26744f486671e92 0xa400186ff1332)) (q (w 0xf14379406580c2 0x268c2be84330d7e 0x18445a28f130c46 0x27c15f89fb1fae) (w 0x3b2c59988f30f5a 0xfac20280532216 0x26644ce89e920c2 0x419c1908061086a))) (q (q (w 0x12c097827b02fe 0x1944cf800b1c36 0x19e00186ff1256 0x1c8c366853b1a09) (w 0x4382053c6bf078a 0x32e4d18e8d075e 0x32c3e98587014d 0x2e7c4cf8999010a)) (q (w 0x2f42042c2691336 0x28f406580791012 0x113c04f8057006a 0x27a413480851fae) (w 0x23944ae8997133a 0xc8403084350052 0x4bc13d817f20ce 0x267c0058e1b0096)))) (q (q (q (w 0x266c033892b00ca 0x41a2033c0030dfe 0x15c50d40799b9a 0x27a41d78b451012) (w 0x419c1908061086a 0x12c097827b02fe 0x1944cf800b1c36 0x15e00186ff1256)) (q (w 0x266c02b86cd1345 0x1e2042c0030dfe 0x111c03e8297006e 0x26744f4906108ce) (w 0x2e7c03080291332 0x15c4d1817f20ce 0x2148048ed11fae 0xc84495899b04f6))) (q (q (w 0xc37f8065133e 0x2c70d804b025e 0x190c03e8078806f 0x26744f4906100ce) (w 0x5fc8338b9f1332 0x386c025812f04f6 0x24ac032899f0016 0x1bfc4cd80571346)) (q (w 0x3e442a40578006 0x11a401b8207042e 0xc37f805708c6 0xa40058e1b0046) (w 0x848b4402980c2 0xc8420c87ad166a 0x402420587da8043 0x847eb8449151e))))) (q (q (q (q (w 0x10643d68ae715f6 0x23944ae899d0c8e 0x10d4495800b1c36 0x1944cf832100c2) (w 0x12c09780030dfe 0x386a010c0290c12 0xc37f800b00be 0x15e0f28854806f)) (q (w 0x24ac01b803b0041 0x8601480030dfe 0x208434240298d9e 0x133401dca3d006f) (w 0x8202fc321013e 0x1b6401040619786 0x13b4120883880cb 0x199c4908c23155e))) (q (q (w 0x14c1ec8e8080cf 0x1f42029d0610042 0x14c8ac872517a6 0x8c4ca812302c2) (w 0xa464880d71346 0x195c00186ff0042 0x1845d882d10cce 0x1944ce906113d2)) (q (w 0x2484553806680a7 0x27a4830806100a6 0xc37f8999133a 0x23c01d40538052) (w 0x178c42a82070986 0x265c4cc81e50bce 0x189419088e512ba 0x1b644cd403b933e)))) (q (q (q (w 0x12c0978add0076 0x844d1800b1c36 0x2664014811300a6 0x27a44ce80030dfe) (w 0x1341d0819680c3 0x171c0438a451cde 0x215401d8217011e 0x10ac36c81e51336)) (q (w 0x386c4cc811300c2 0x324406b89a30016 0x41844ce89e90052 0x1bfc029899f0042) (w 0xee025812f0006 0x1364c0855d1a41 0x297c25f85530986 0x1862158999088e))) (q (q (w 0x3f5c36d84cd0099 0x8c215851700c2 0x12c09783210042 0x266c312800b220a) (w 0x13600480030dfe 0x1863f18835199d 0x226c29b8133032d 0x1edc7658fc707d6)) (q (w 0x12fc35a843500c2 0x130c26b84d30082 0x15744008d2110aa 0x1f4c28c86db1302) (w 0x584026805f1fae 0x1b644cd87290c4a 0x266401d8995220a 0x8c472895d132e))))))) (q (q (q (q (q (q (w 0x35c4d1800b1c36 0x26744f480291922 0x267c190802120c2 0x4bc00186ff00a6) (w 0x1b645cf40298096 0x2602014c0210052 0x1b6c4d1899b0cc6 0xc37f86cf0db2)) (q (w 0x84c010804b025e 0x2c70d802920ce 0x1ba418c80d88077 0x266c7aa83bb0ac6) (w 0x1b3c36c82bf1346 0x7cc3b38a2102be 0xc37f899d13d2 0x84c010804b025e))) (q (q (w 0x2c70d802920ce 0x387436c8f60809b 0x19f42789113154a 0x23c04f88551fae) (w 0x12c097899920c2 0x840058e1b0046 0x1bfc01d899f0cce 0x8e4f4899d0006)) (q (w 0x132010c6db0041 0x8c01089810282 0xc37f802920ce 0x1a62001c00b1c36) (w 0x344a005c809106a 0x211a010c15315ee 0x34343924023865e 0x21ec10988be8053)))) (q (q (q (w 0x8fc7b2403ba0c6 0x1e22025cc8b18e6 0x100c6c0404d893a 0x17845ab40538b86) (w 0x42d44d4405f897e 0x2f6c72a89ae80c3 0x19e166865880cb 0x153a03cc4d10961)) (q (w 0x2162af807d828e 0x30455881190405 0x2b944688512810f 0x1bc5a18fe8814f) (w 0x17a43fe8adc8197 0x35e276860315ae 0x25fa070c4ed0c05 0x430445c40e392ee))) (q (q (w 0x3ae5128a7081d3 0x3e92076cd7314e1 0xcd434a40fd8b4e 0x44e04f8a3c81ff) (w 0x45e18f808f2261 0x98208cc3af0255 0x46e1028dbb02b6 0x49e0bd81cb0829)) (q (w 0x4ae1958c6f0fed 0x4b64c5909b0a99 0x4ce45e910b05d9 0x448a09ac43b1689) (w 0x1c0c87f413ba2a2 0x4ec0839105027f 0x21720a0ca850ba2 0x85c0a2c88103ca))))) (q (q (q (q (w 0x2a1408388c70426 0x8840a2414f937a 0x26f40a788a3043a 0x455a0a2c1411d8e) (w 0x226c10e822100ae 0xcc4735414f9332 0x455c42a84f5048e 0x1aec56782f12106)) (q (w 0xf8410982170d7a 0x1c9445e872307c6 0x53c20281070b8e 0x3b1c0a287031332) (w 0xf34103899d0282 0x2a7a0a0c9df150a 0x171c5fd4145885e 0x57621890c2829f))) (q (q (w 0x6020afc2410835 0x3c4033416198a2 0x5963018bf481e3 0x44520b3cb1d1965) (w 0x9ac31a416b8852 0x5e621884f282ef 0x32a0bfc5fb031d 0x85c08b40cb80d2)) (q (w 0x60610a876c822f 0x37ea0c2c4f11985 0x10ac2804187837a 0x4ae268812a8313) (w 0x49a0c7c23b18bd 0x24c00c4127843a 0x6562b6836e8033 0x5aa091c6df0245)))) (q (q (q (w 0x1c065416b8862 0x61e05a81868197 0x4aa0c4c42f0311 0x8dc237412b842e) (w 0x6611180188337 0x6ce047831f0c59 0x71e2a690070dcd 0x142460086b30d61)) (q (w 0x15044ce812d1102 0x7c7e541c993ba 0x16476087db0dce 0x10ec04880208397) (w 0x75605f8ee4839b 0x10520edc15b1bd5 0x77e2a687e30f6e 0x79e35886b315d1))) (q (q (w 0x416c2b181df0a12 0xfac2a0814122ae 0x40bc4ce86c9123e 0x77e102813907c6) (w 0x14242a6814707dd 0x1504817899d0d62 0x2bec129905b0ac6 0x105457487ad0d66)) (q (w 0x5048ab905b0ac6 0x247c1f482cb07d6 0x77c05d83e3205e 0x15da0efc99d0d92) (w 0xe4c1b385290206 0x51c1d88b9b02f6 0x1f8c3d3875d0ac6 0x273a0f5cafb1056)))))) (q (q (q (q (q (w 0x266a104c99d0da2 0x824381820f8da2 0x10d46ac8fd90876 0x416c2b181eb0a9e) (w 0x1c2c0a086970d92 0x26740de83cd13be 0x8268178c59028e 0x455a108c7031029)) (q (w 0x7220efc1df0412 0x1ec457d8a210d92 0xfac1d684150f5a 0x51c0a0899d07c2) (w 0x8268ab902f18b2 0x3b1c604823901f5 0x30a47fb885d0072 0x1aec41f8bad02fa))) (q (q (w 0x1ac43db875d157a 0x14242cb88351066 0xec40f5812d0392 0xbc46fa905b0ac6) (w 0xf7484482d505de 0x1a5c38189bd0412 0x277c3858141133a 0x77c09783cd0a82)) (q (w 0x455c8178c59028e 0x302407a412d837a 0x3fdc42a8039132a 0x2eb40be81271852) (w 0x1edc3ae8abd107e 0x1aec37388351066 0x142407286b10d66 0x158c1d881eb0a9a)))) (q (q (q (w 0xbbc1788df520b6 0x1a5c1ee908905aa 0x15043858141133a 0x51c0ef812f079a) (w 0x6f48ab902f18b2 0x277c083889b1332 0x9ec1074039825a 0x10543d68ae7072a)) (q (w 0xe41f083eb075a 0x4bc0a0899d025a 0x40bc62c814703be 0xb1c03a4039a2ae) (w 0x40bc01c8cd907d2 0xe60ef854113be 0x188c261869517b5 0x288455e90311516))) (q (q (w 0xebc20a87b10f6a 0xfac11b830b1d8e 0xf8c0ff8205165e 0x40bc62c85410282) (w 0x42fc4ce86c920b6 0x84459240758072 0x6c39140e58376 0x36f4359801b8d62)) (q (w 0x267438188a30b5e 0x31641d789df0282 0x267207ad05b205e 0x295200dc9df0036) (w 0xfc42db85bb09b2 0x36f451b8ea707ea 0x6c35986bd15d2 0x25744cb889b10aa))))) (q (q (q (q (w 0xebc07a899911ca 0x2ec6eb8ec70aba 0x42fc03a83dd01ca 0xe408385410282) (w 0x1b2482d902f18b2 0x26744ef82c30596 0x35f40ad82108037 0xe4165801b02ae)) (q (w 0x3a8c38190688037 0x100c1ff80bb179a 0xfa41f081bd01ca 0x33d47fb407593be) (w 0x40c471b85dd0c46 0x1ec43da8a21157a 0x49e1d7855d082a 0x3f6200dc01b00e9))) (q (q (w 0x2eb40698019017a 0x265c44d8855063e 0x5042ae80f512ba 0x5d44ef81070a82) (w 0x371c097902f18b2 0x6c1f181bd01ca 0x66a00cd05b0072 0x14c3928aa71696)) (q (w 0x40bc5b080191d8e 0x3946e3824704ce 0xe400d83e3037a 0xbc44ef899d1bea) (w 0x6c4ef8247163a 0x49c7634019857e 0x1c0068c7d1fb2 0xf7416a8c771ca2)))) (q (q (q (w 0x416c00c83eb0806 0x5044ce86d10d92 0x40bc62c854113be 0x9ec8a440198036) (w 0x432c479872d20e2 0x8041f582350da2 0x1bc0358073048e 0xc6484482eb000e)) (q (w 0x31642a08141133a 0xe400d812f205e 0xffc1234053857e 0x62037c9df04da) (w 0x6600d806f00a6 0x12f438f849b090d 0x17647ec86b30b4e 0x157409384c315d2))) (q (q (w 0x375c1018ec71516 0x79a029c3af0a82 0x45f403ac5550a56 0x947ec81271d8e) (w 0x2af402981f7017a 0x416c7f183af0f6a 0x15040a0899d0d92 0x1bc097902f18b2)) (q (w 0xf841f589df0376 0x6f40728dc702b6 0xe400d801907d2 0x50403a899c80a7) (w 0x14c43584075a0b6 0x1d40cb8137070a 0x2d8c19d83af008a 0x371c364805320b6)))))))) (q (q (q (q (q (q (q (w 0x3941f5840302b6 0xfa41f081bd0376 0x316400d806f0032 0x40bc4ce81070072) (w 0x153200cc54113be 0x64542401b994e 0xe63128e9a8033 0x39b2022c55d1b79)) (q (w 0x416a029c40307fe 0xebc459406f8dd6 0x11741b1817e80eb 0x1eb437286e7082a) (w 0x92418d83211442 0x2d1c6d2876713fe 0x54c04f8fb315e2 0x34e0a98e8e817b))) (q (q (w 0x15443bf843b0501 0x2bec39b82591d82 0x9340868b5b15ce 0xfac20a8bc90f5a) (w 0x16404e819d07c6 0xf347d98d13167e 0x182c22040f582a6 0x4340888550821b)) (q (w 0x16400f8b5a824f 0x2cfc76087db07e2 0x299c3d384151a26 0x4093412d8f6e) (w 0x209c3ca8f5f069a 0x97c39d87330f7a 0x106414d836307ea 0x1eb476087db082a)))) (q (q (q (w 0x54c3b389ff0e7a 0xa6c0e34127875e 0x10642b083f5026f 0x20d43d68127082a) (w 0x31ac88d89ff0fc6 0xebc0d28be1025a 0xa6c1fd417f82a6 0x105420c836305c2)) (q (w 0x446c59f89ff0f5a 0xf8a0cdc15318d6 0x66e202819b033a 0x1a5c0bf81c99146) (w 0x277c3858141133a 0x31641d78a85079a 0x64705806f205e 0x1c0c4b189bb11e2))) (q (q (w 0x1c2c0a081c882ff 0xebc54283cd13be 0x316400c8e0b00de 0x1c0c4dd88f1205e) (w 0x11e428785a48393 0x1e5c414834d0b62 0xa6c3b9825f038e 0x105420c83f107ea)) (q (w 0x1f8c3f588350f5a 0x4b4635911b13fe 0x5fc0e481a517c2 0x1c0c47889bb12c6) (w 0xf340a0899d0d2e 0x54c03783af150a 0x40bc62c80191c16 0x10ec05e828082ff))))) (q (q (q (q (w 0xd3400081110aa2 0x1e5c3be85590d6e 0x1dcc3b781c7104e 0x1eb420c829b0e76) (w 0x2cfc1f883f513fe 0x54c0998c6b2236 0x1f8c0e2899711ca 0xebc4ae812d106a)) (q (w 0x27fc7f880568003 0x1cd41f884150f5a 0x30042ae88791d8e 0x26640a985f9038e) (w 0x20d43f1899711ca 0xf341d7895d025a 0x2dda02bc99d0d2e 0x30f45e4809d07e2))) (q (q (w 0x23940a983af00ae 0x3ba202bc99712ba 0x215409780831d3e 0x50414c8327063a) (w 0x1bc1d78a8513be 0x316400c8e0b02a6 0x20e0bf8999205e 0x2d6c4ff809d1a25)) (q (w 0xfd420a8bc90f5a 0x2f60d0815304b6 0x72c07a85430a21 0x39fc4ff8ae70fb2) (w 0x2d1c20c809d0f5a 0x4b441a87e302a6 0x2760cf83cd075e 0x2f404e808300ad)))) (q (q (q (w 0x40ce819f0342 0x5044ce8697038a 0x2a141e689df0e16 0x1bc8178c59075e) (w 0x257447280191c16 0x66c44d400182fe 0x1c2c0a0800100af 0xebc54283cd13be)) (q (w 0x316400c8e0b00de 0x5fc4cb88e5205e 0x1c2c0a080568003 0xebc54283cd13be) (w 0x316400c8e0b00de 0x5fc4cb88e5205e 0x13bc6918ec680af 0x1cc66c409d8986))) (q (q (w 0x27425d89df07d2 0x39fc3ec8511086a 0xbf476a809b10aa 0x47ec88e502a6) (w 0x257409687f90fc6 0x316403783af02fe 0x50454283cd205e 0x67c0ce899d0d2e)) (q (w 0x22400c8e0b00ae 0x514719843280e7 0x1f0c76383330912 0x15742b083151cfe) (w 0x72c13a801f0ab2 0x10543d68ae71d82 0x37441f590690596 0x4bc1f18e9f07d2)))))) (q (q (q (q (q (w 0x26644ef808900e6 0x47ec899711ca 0x257402b812d106a 0x316403783af02fe) (w 0xf3400c8e0b205e 0x267434b8141150a 0xfd40e3401f833a 0x20c3d68561082a)) (q (w 0x2d1c6d289ff024e 0x1c2c0ce801f1a26 0x265c472815313be 0x20d43f181c50002) (w 0x5fc4ae8057025a 0x40bc62c806f075e 0x2a141e680191c16 0x7e4ce86970282))) (q (q (w 0x1eb42b081370831 0x2cfc1fa89ff024e 0x7c0998c6b2236 0x71409687e3106a) (w 0x25744cb800100ae 0x382c0a9817f11ca 0xf340378c59075e 0x1a5c8178019150a)) (q (w 0x277c3858141133a 0x6618c8f248003 0x40bc00086d3002d 0x43f4467401f933a) (w 0x1be859894680af 0x1ce6ff8ba905fd 0x1a3a041d0d11355 0x19a4007869320ae)))) (q (q (q (w 0x10140c5400f9b0a 0x2f61628120813b 0x31207ac0690385 0x2692093c009001a) (w 0xa44464412d9c56 0x4de03a88cc8267 0x278a0a0c46d1245 0x308a0bfc937075e)) (q (w 0xeec51a400f801e 0x12bc6d48e548317 0x25f483690ae8337 0x67e4ba897910ea) (w 0x686464809f12f1 0x367413d891516cd 0x72635e8e1e8387 0xa011c3330045))) (q (q (w 0x4e45e441cb8da6 0x9ec8a48b6683bf 0x8648638e0a83cf 0x101454282070276) (w 0x4ee4ef8a850276 0x31620fbcd4d062d 0xc00f835703ce 0x2b9c65141e7950a)) (q (w 0x20ba104ca97075e 0x25e2107ca690376 0x54c4624215a0d6 0xa1c09742239266) (w 0x227411088568477 0x2c342eb4247a05a 0x986266895084b3 0xa0602082350325))))) (q (q (q (q (w 0x41941158a8100dd 0xa2e36480028507 0xa3e4bc8e2113a1 0x152c6cb8df70445) (w 0x88e2a58e990a9a 0x13344ba8e1312f9 0xa2c52042918d06 0x384c54c8bea8527)) (q (w 0x177426485b4852f 0x19c4392429b8bb2 0x36da14eccbd0866 0x4432152c32d0662) (w 0x397c70542a9880a 0x369c158c2a9055b 0x3a2c6fe42b7854a 0x371470280031a3e))) (q (q (w 0x81c17e8bb714fe 0x11c52183cd054a 0xade52182b71c16 0x369a15dc4050559) (w 0x9a415b42bd8552 0x171427d804a856f 0xac61588fac8097 0xac415283531339)) (q (w 0xd4c00142b1803e 0x397c15283e1058b 0xf3417e82b114fe 0x100c6d342b1857a) (w 0xffc6d342bd9b6e 0xab615682bd058f 0x29fc1f083531f3d 0xf3417e88cf1f5a)))) (q (q (q (w 0xaf446181e4857b 0xab415282c7054a 0xab615b82b11cce 0xf843df8ad11d29) (w 0x32ec6a38335054a 0xf3417e8a7f1cbe 0xadc15690391f5a 0x6440188e86857b)) (q (w 0x29fc6a38dc30f7e 0x70470583cd05fa 0x4c481c8cb91186 0x10467c41c18576) (w 0x36dc75287bf0156 0xaf465c81c1054a 0xac415b82ad2072 0x13fc0c441c1840e))) (q (q (w 0x304c5fb418989ea 0x622156c5c71f6a 0x31cc3e48bf909de 0xac62c68f188313) (w 0xade3128bb31b21 0x836461820d113d 0xaee21d81531009 0x212c42d8e2110a1)) (q (w 0xb1e73b8324857b 0xb2604983231c41 0xa165c00714c9 0x79c09442d19bea) (w 0xb561a28c5920b6 0x6660cc837d0325 0x25140d281a71125 0xd1400f41a38346))))))) (q (q (q (q (q (q (w 0xb7634b8002834f 0x5da170c56306d5 0x284a0bbc6671536 0xb9600d8bbb0b42) (w 0x24aa174c2171095 0x167c01042efa04a 0xbfc09742f18966 0x233474c912685eb)) (q (w 0x134442c42f99192 0x23342b1886885f7 0x218c0f289b28613 0x8741108225110e) (w 0xd4c00f430b9392 0x10bc28d4325933a 0xcfe2e48f46867b 0xd06433822510f5))) (q (q (w 0x1da21a3c21d1139 0x3fc426780912116 0x34b401a82ca8693 0x2d72165c0c1062e) (w 0x3c2476f8db102ae 0x198419d434ba17e 0x168c0fa434f9e92 0xd465468b4c83eb)) (q (w 0xd563338cb71845 0xd5e42f82171191 0xa174c2e91165 0x23c51e435b8daa) (w 0xfe4450435d863e 0x348c4d5435f93ae 0xa1b5c98913aa 0x84c466436f8da2)))) (q (q (q (w 0xac5c64371910e 0xdf61908d2086f3 0xeec2b18a2314e1 0x1c05c90f28707) (w 0xe1e37c910a870b 0xa521c5c26917e5 0x48e01382af0246 0xe363fc87b719ad)) (q (w 0x19ea1c7ccf714e1 0x3cc42f340f181e2 0x29846c9439b8bd2 0x21ec74d89b2873b) (w 0x2e4407439f925a 0x62611f81888743 0xab41fb80810ced 0x171c2f48c7309ea))) (q (q (w 0x3c616680f0855b 0x50a105c20b1dcd 0x1c921d1c3231642 0x356a1d2c4030ce6) (w 0xeb611583bb0ada 0x3421dbcb550bd1 0x15742a740d1807e 0xbcc39243bd8876)) (q (w 0xd3e3338f49069e 0x29a21dfc48f14d5 0xe521e0c0310056 0x158c03e43c38762) (w 0xf165ff85ea80fb 0x1a5418a8619097d 0x153c69285dc862b 0x1d9c4ff8af50fde))))) (q (q (q (q (w 0x1e61ce80788793 0xe7644486f71101 0x1e341f4873d20a1 0x171c2f343d7860a) (w 0x109460a859487bb 0x16ac58d43ef8cce 0x2cdc2eb43f78b52 0xa0c8648fb087f3)) (q (w 0xd0443d9063040e 0x212c04889268683 0x218c048897c8817 0x26bc16489708823) (w 0x24444d5892d10ae 0x18941cf441b80ca 0x26cc6bc89ab135e 0x10ec2678c46873f))) (q (q (w 0x307482485d88857 0x47c3538d4e885f 0x3b0415083048883 0x1e3c3b3873d04ee) (w 0x24c14742a18ed2 0xa3e255893710be 0x446a221c1cb1d59 0x13b425e4447834a)) (q (w 0x1a4c66281668893 0x112e849889082cf 0x25e2105ca750415 0x1a8c001428f851e) (w 0x113e66e871e889b 0xb2222bc0912131 0x35146f042c989a2 0xc64195831113c6)))) (q (q (q (w 0x218c5c381531556 0x34b41f580890166 0xd6c6a389eb1276 0x2400f86f90dfe) (w 0x233423d811f1346 0x116630481b70376 0x116622c836f13a9 0x143408883f50e69)) (q (w 0x154420b83ab074e 0x1cf457a87ad072e 0x2cfc88d876713fe 0x24ec13a843502a6) (w 0x268c45483170982 0x1c4065899108f6 0x1b5c46681b90172 0x271c09e8285101e))) (q (q (w 0xc641e6819d11fa 0xd6c1c240cb9942 0x1cf47f5905288c3 0x6fc37c876713d6) (w 0x6740f68153167e 0x24ec4d18bcd079a 0x72c4c8827506b6 0x11844078fa3017e)) (q (w 0x16cc64644618196 0xffc25f89b3157a 0x411401a82370f6a 0x6d418b8db1082e) (w 0x395c18c82f3050a 0x11640f78ca1119a 0x118e48f83eb033a 0x22406081f31199)))))) (q (q (q (q (q (w 0xe5423183e888cb 0xdd43d689ff15ce 0xc6413a8e5d082e 0xfac18983171796) (w 0xc6479343139276 0x1d9c22c8aab0e7a 0x2fc232880f119a 0xc4c04480b90182)) (q (w 0x2e61ad83eb1276 0x18c0cb431387ca 0x17c70c91290e4e 0x34a46e7866f0732) (w 0x1be41a989eb1cba 0xe5c57387ad0006 0xf844d180ef068a 0x12fc46681b51742))) (q (q (w 0x2e44e4846114ca 0x9d418c835b1276 0x1c22c8ca1061a 0xc4c01a80270062) (w 0xc340658d2d027a 0xc4c22c8ca106b6 0x3e8c1d0831680bf 0x17e189845900be)) (q (w 0x1164031cd1f0005 0x30d405f880f0173 0x2fc13140cb979a 0x39741798bcb1e16) (w 0x2e40658c9307ca 0xff423d8460861b 0x328406582f31cba 0x2e423043138172)))) (q (q (q (w 0x9c0c8837086eb 0x11ec65c880f0062 0xdcc1bb8375040e 0x7dc0f680cb1cba) (w 0x2e4186831307c2 0x218c10b83748627 0xc346508313065a 0x3cf439943138172)) (q (w 0x27ec1f883f51f2e 0x1fe43f78c1b0f6e 0x176c28685490a8a 0x375c4d985af1596) (w 0x218c02f8147110e 0x11dc26180ef040e 0x26445d0893b0c8e 0x12fc4d1827513aa))) (q (q (w 0xa344548a650982 0x4f40e58031006a 0xa140de81b5062e 0xc6418988cd1cae) (w 0x271c186819d1942 0xc605c80cb11fa 0x23fc32f8b2d20b5 0x218c4f1821709a2)) (q (w 0x29403683190046 0xc44be83170622 0x23341f283eb07d2 0x17e4e48c93030e) (w 0x2e12036cb031fe1 0x25f410b806d02a6 0x61c46683e9068a 0x9d449d89c91926))))) (q (q (q (q (w 0xa541558b4f10c6 0xc402f8c11000e 0x2edc2018f6a80bf 0xc44143802d1cba) (w 0x268a016c3e51926 0x7c426884af0b46 0x27fc59a841110c6 0x278c72e87ad061e)) (q (w 0xc6401182f3082e 0xc44be89c9005a 0xf941f488cd07d6 0xc3c72e402d9926) (w 0x11ec10b840110c6 0x23341f28c93005a 0x1b605d8bca805b 0x2ec0368bcd1cb9))) (q (q (w 0xf9402f8a8d005a 0xb600183e91926 0xcb419882c51cb9 0x41644ee8e5f07c2) (w 0x2b0c21d82f080bf 0x7c436987691322 0x27545cf89a31276 0xbfc144909d0112)) (q (w 0x17c7b980530662 0x674166803112fa 0xb202fc8cd08f6 0x3e02036c2cd06de) (w 0x8c2b983531162 0x1b41ed8e5f1392 0x323c0f4812a814b 0x67405289e3042e)))) (q (q (q (w 0x218c466806d12fa 0x2ec05582cd0062 0x1b4034811f101e 0xc6410b862c814b) (w 0x22446681271942 0xfac036819d0062 0x218c16680a507c2 0x2e605d8284814b)) (q (w 0x203c0db805f1bfd 0xc403480a50156 0x416c03680b9059a 0x7c546899c80bf) (w 0x360a036c00d0012 0xe1c89640a58b86 0x222c886820d03ca 0x7946d340b99cce))) (q (q (w 0x399c445910d041a 0x2d3409740b98172 0x3be10c82a48197 0x47e42282131081) (w 0x47c113821710d1 0x49e36a8016823f 0x398a095c43d095d 0x2cc4001413d865e)) (q (w 0x7a635988b0830f 0xa106c6bd0005 0x2a3400142858be2 0xa263548002850f) (w 0xa146c6ad0005 0x1abc00142a58d76 0xbc635380028557 0xa186c3590005))))))))) (q (q (q (q (q (q (q (q (w 0x514001430f9536 0xc4e69d8002828b 0xa18bcebb0005 0x23dc0014353a26e) (w 0xdc6358800286b3 0xa04ec09d0005 0x724001417782ee 0xcfe19f80028393)) (q (w 0xa1a8c3510005 0x190400143759f5e 0xe1e227800286ef 0xa4a001c1270005) (w 0x29b2093c849075e 0x29e44a8439985be 0x6c60d882468743 0x81c10181ff0162))) (q (q (w 0x10f685589b28823 0x113e189913d07c9 0x1c05a82cf1a59 0x7a61f581e8800f) (w 0xd02167cf7f1329 0x7e45ff44598456 0x11866c8893283f3 0x112a231c1e51095)) (q (w 0x13c465e884b185e 0xb8a225c93109d2 0xdbc49986250642 0x1fe4533844b126e) (w 0x169c17e84c30bb6 0x3fd2225c6f9127a 0x1fe43f789271bce 0x24ac10c85db0896)))) (q (q (q (w 0x169c45984c31276 0xdbc230444b8516 0x13d4448884b192e 0x2ce42df85c70642) (w 0x72c00b844b125a 0x235449789271bce 0x24f438184c31262 0x24b2230c92b0df2)) (q (w 0x24f42308ad50896 0x112e498892b0df2 0x171c230c21d1121 0x1196437822b125a) (w 0x89411084631259 0x119623284639262 0x7f4079807f1aed 0x11b6864884888d3))) (q (q (w 0x119444885c722aa 0x7948aa4465840e 0x634582446f9262 0x37405180a9120e) (w 0x371c48340dd8402 0xacc2bc40dd81ba 0x35dc14081910e46 0x1fc48381d703ba)) (q (w 0x37407c80f308d2 0x35dc48381fe81bb 0x37606e80a30152 0x241c80b90271929) (w 0x11bc06e8041008e 0x2242020c465040e 0x21ba020c04108c6 0x11b2023c04108c2))))) (q (q (q (q (w 0x22ca023c047040e 0x10443780470426 0x81c23682e90083 0x1f84020884b172e) (w 0x11e1bd83c68083 0xb9206ec23f1e35 0x1be449e85c7123e 0x24ec02088b31d5a)) (q (w 0x3ce73b801710de 0x212411990c91229 0x2452079c92b01e6 0x72c079418d8b8e) (w 0x193c250872481e7 0x2a9c48a81d7880a 0x2124498892b0bce 0x3ca0c6c92b031a))) (q (q (w 0x3ca0c6c18d0516 0x3ce145818d047a 0x38820c6c07b20b5 0xdbc2ab41dd863e) (w 0xace18588a88503 0xb9653e822d2005 0x99c136905501ee 0x19cc0b342e984de)) (q (w 0x10dc174828082cf 0xcdc0b342e9848e 0x170c219416785d2 0x3f3410e915685d3) (w 0xba4674842d0617 0x1c8415281670b8e 0x81c339826f0e4a 0xa06179828082cf)))) (q (q (q (w 0xb420b3c28b02ce 0x112174c4090ce6 0x72c7638017075e 0x169c0b3837b8712) (w 0x1c8435987250b8e 0xba482d86730812 0x1c41f38a7c878f 0x138c7238abd0bb6)) (q (w 0x106415187b50986 0xe9c1fd43e7875e 0x3f8c7cb84190e0e 0x188c30788090f6e) (w 0x377c4be84e30d1e 0x27544d988631d72 0xf9c4e388fd1346 0x2ec40c385ed0512))) (q (q (w 0xcbc82a8477025e 0x40dc2b78319066e 0x9b41c4870b078e 0x59c16b826f04ce) (w 0x169c19f82e9038a 0x1c8435987250b8e 0x4820c3c6730812 0x204a090c2670586)) (q (w 0x378431182e9875e 0xf340b38293150a 0x17344578a84878f 0xbcc39287210a72) (w 0x61c33983cd078e 0xf9e1bd905a878f 0x25541798c5505d1 0x59c33983a50e4a)))))) (q (q (q (q (q (w 0x173424f818c85d3 0x2a1420187210a72 0xba40c381670ce6 0xa044584409878e) (w 0x102445785cd054a 0xa2c1e3818705d2 0x1acc1408cfa85d3 0x2a12140c28b05d2)) (q (w 0xa2c13781490cd6 0xa8a0a4c3cd0502 0x59c1c48293024e 0xbcc39086b3079a) (w 0x9bc60486730292 0x5261408673061e 0x1c941798c090d25 0x19cc187826f0292))) (q (q (w 0x155457441498502 0x25540a086b31676 0xc3c13783a50e3e 0xa8a174c28b0ce6) (w 0x25540a08d491746 0x1acc03d43a58ce6 0x30241d284030e42 0xa2c0a4826f061e)) (q (w 0x19cc1c481670502 0x3f7c08b813680f7 0xe245ca81e5155a 0x37343e08aa4822f) (w 0x10543d6905b13f6 0x1ec4ea8eb9022e 0x2f646aa812f074a 0xc3c1378add1812)))) (q (q (q (w 0x524174828b0ce6 0x1ee1c481670502 0x3ae420c80db1761 0xc6482a862313aa) (w 0x9b43358aa50546 0x634339826f04ce 0x355409786b302ce 0x14e46048add17b2)) (q (w 0xb4413787250e42 0xe24339807b07d6 0xc140d2820a81b7 0x103c7b889a31d72) (w 0x4dc0478389075e 0x2e540f28aad1fbe 0x2f646aa812f01b6 0x9bc1c48add1812))) (q (q (w 0x1c8429c82d1030e 0x19cc03d83eb0e4a 0x173445783e681b7 0x169c359853901b6) (w 0xfac392872105a2 0x19cc0b3818700f6 0x36e203837680f7 0x37c06d8667027d)) (q (w 0xcdc04080fa81b7 0xce431e86948103 0x12406d80810022 0x18401d8cbd0fca) (w 0x399c2e48207086e 0xdcc458801e8023 0x58c47540db86fe 0x37e0f0807f0326))))) (q (q (q (q (w 0x78c0b1902901e9 0x3abc20381310332 0x37c6d1818f0672 0x81c01d80490102) (w 0x10cc21b87e50432 0x399c2e485cb0022 0x5cc34480e681bf 0x3d9c0cc8a891eae)) (q (w 0x20400883391d5e 0x2061038e670092 0x1fc0c9802b11d5 0x2046d180f903c2) (w 0xec024820701be 0x10cc21b87e50432 0x399c2e485cb0022 0x2042128ec68103))) (q (q (w 0x172c2e484330432 0x109470540819cce 0x399c2e485cb0866 0x163c06640df8102) (w 0x78403f829f1c0e 0x2a2203fc0fb01f2 0x1fc70b840701b6 0xec3f2804901be)) (q (w 0x10cc0088207086e 0x399c2e485cb0102 0x8ac1a3401180c2 0x37a447540498682) (w 0x23aa030c0b50176 0x240a009c013045a 0x1fe138826f04d6 0x19c09790451d89)))) (q (q (q (w 0x38438389c11296 0x180432c881b057e 0x1c841f5828b0862 0x1fc4cc86050c0e) (w 0x9ac137836f1372 0x443c1ad893104e2 0x2c64666893080cf 0xa2c0e5835b1392)) (q (w 0x89457985a707d6 0x181c3908405113e 0x408c03389a90c0a 0x240c137827104d6) (w 0x19e138826f04d6 0x19fa03fc2df0581 0x10ec69f40818986 0x4e454940b584f6))) (q (q (w 0x36e03381e4819b 0x105a06fcafd0dd1 0x42844f540e197ce 0x3d67c2812e81cf) (w 0x5a07dc6f915a5 0x3c0414141178396 0x2b6a098d01d0092 0x19c56b413f80ce)) (q (w 0x58e0338adc8293 0x30220b3c06715c9 0x19c5fe417380ce 0x6360338aa6830f) (w 0x33c20c7c0671a35 0x19c671419380ce 0x78603388468333 0x2cea0f1c06709e9))))))) (q (q (q (q (q (q (w 0x19c27141e580ce 0x9ae0338f3e8417 0x3c72136c0670b89 0x19c7db426f80ce) (w 0xa060338ea684e3 0xd4a14fc067184d 0x19c64542a380ce 0xba603387e485a3)) (q (w 0x3ba21a3c0671cb5 0x19c8c2435380ce 0xdfe0338ac486e7 0x6ba0fdc06703f5) (w 0x19c2cc41af80ce 0x9460338250874b 0xa72053c067014d 0x19c025429d80ce))) (q (q (w 0x8e03380228097 0x62219ec0670679 0x19c007418980ce 0xf1603383c4801f) (w 0xe6a0afc06702bd 0x19c156439b80ce 0xdd60338374855b 0x2921e3c067206d)) (q (w 0x19c0fc40a580ce 0x19e03380dc83f3 0x105206ec1470785 0x4ac25843c387e6) (w 0x256c0a98f8c8257 0xfce383895c87cf 0x10264b586f912b9 0x24fa1f9c3f3127d)))) (q (q (q (w 0xfac1e344258df6 0x10647b784318632 0x29dc4ae4433875e 0x13b480e4461927e) (w 0x1eac541837909e2 0x30410380870406 0x158c623895e88c7 0xde443984c309da)) (q (w 0x80c3d581391506 0x118c060841d010e 0x1a5418c841886f3 0x177437484c30c46) (w 0x2bec3db87ef1056 0x10742ae854b0fc6 0x2bec17044658842 0x8dc276887300fa))) (q (q (w 0x118c1bc846512be 0x1074003828b12d2 0x11821bcc36f0712 0x1074010808914d2) (w 0x29a41f940218842 0x2cc10b884e88c3 0x3b0413a802108c2 0x3e343f18a670f4e)) (q (w 0x256c1bc88b702a6 0x188c07f884e8043 0x12b430680910986 0x1f7c5618a5b0966) (w 0x107c20e81531f1a 0xdbc4b0895b0846 0x24fc37d896a8123 0x130c3118a69154a))))) (q (q (q (q (w 0x3fe30682750112 0x296c1ca84b3095a 0x1f8c3ef87a71586 0x108c20f841d1f1a) (w 0x184a1bcc36f12c2 0x296c25984ad01fe 0x107c20e87df1586 0xa2c4b440ff8846)) (q (w 0x375c4af855d08c3 0x188c552840888c7 0x12cc3e78bef0c1a 0x108c20f84630112) (w 0x107421080ff0a96 0x25ac33c842481ff 0x7ec4af44099bc2 0x1064110822d112a))) (q (q (w 0x102418c8335109e 0x183413a8623027a 0x1f3c3db8bef0c26 0x3fc26184ad0faa) (w 0xde409c814710e6 0x844ac8091116e 0x108c20f841d12b6 0x860e5836f12c2)) (q (w 0x213c45b8f011129 0x257c1168219044a 0x25a42198207155e 0x12ac78a83a5031e) (w 0x257437c896b0f6e 0x108c309880907e6 0x84484827b083a 0xf82048c36f12c2)))) (q (q (q (w 0x12b4261866100a6 0x107c5d8809112b2 0xfcc1a28807158e 0x25ac40487a70722) (w 0x9ec309895d0df2 0x84484841d0846 0x213a048c36f12c2 0x12b44ac831f0cfa)) (q (w 0xc0418c8f490986 0x25ac3338091057e 0x1d0c563895d0df2 0x9ec3098809100e) (w 0x107c20e80211212 0x861b789610846 0x3ff401083af08c1 0x25845f589688043))) (q (q (w 0x108c20e836f0516 0xafc5b48a968123 0x1e9c8928a6d07d6 0x2fac40487b70e86) (w 0xc84211841d04f6 0x3fe1d7802112ca 0x25a407f836f12c1 0x3fe1f989090516)) (q (w 0x1a14145862512d1 0x34d44fd84c3102e 0xc6413a80350c26 0xb345db8a691a5a) (w 0x1c1c49f870312c6 0xe24211841d12ba 0x304010896512c2 0x296c048413d81fe)))))) (q (q (q (q (q (w 0x4f445b83e70fbe 0x24601089650396 0xf9c7c680cd116d 0x257c268884f01fe) (w 0x2b1c5eb89f1095a 0x844b2841f083a 0x860e5809112b2 0x2ec3d581bb06a1)) (q (w 0x2bd41f388b7000e 0x29a404484b30f9e 0x256407f8389083e 0x9d40e583f30122) (w 0x108c01088070c26 0xdbc7fe8961083a 0x24605285e28043 0x86010835b1249))) (q (q (w 0x299c20c801903e5 0x7ec28240198f6e 0x36c09f81d70bd2 0x7c2052c5c71826) (w 0x1a4a04bc0970356 0x3ec56740cd85d2 0x3ee0dc81b7079a 0x3fe0b6816915a5)) (q (w 0x4bc53482ff0529 0x37446498346827b 0x2f20b4c2cd05fe 0x8ac4da40bd84ce) (w 0x6ae198812e831f 0x3ec40e183a91279 0x7ac03e41d78df2 0x8964f588891c96)))) (q (q (q (w 0x50e1168d1d0285 0x1eea133c55d002d 0xa5601085ab0b52 0x3194259859f03e9) (w 0x87445541f5813e 0x3fc0518f7c85d3 0x6d40ff8201044e 0x233a17fcacd040e)) (q (w 0xba417f83018426 0xfac18c841285d3 0x4bc16683e10622 0xe4c0eb8275068a) (w 0x1f8c3db87a701ba 0x264c725807d028e 0x269456689df05d2 0x27ac1d881750712))) (q (q (w 0x22ac7be804b1e02 0x81c1b7821d044e 0x63e180818f159a 0x840f98c8303dd) (w 0xb361aa845e83af 0x924127903511d9 0x3e166800e85d3 0x2cfc044819d02d1)) (q (w 0xe8407042cd9a26 0x1b9a17fc235045e 0x8644644301941e 0x29cc1458e428663) (w 0x81c11789af10be 0x293c58f8c252176 0xb462c582d086ab 0x27621aac3551319))))) (q (q (q (q (w 0x29321bcc9791bc6 0x224032837906a2 0x42fc0ff8205046e 0x267c0068009165e) (w 0x36ea1bccb3502ae 0x2452790bb018e 0xfac070400d801a 0x55c61283130822)) (q (w 0x3863db80b1149e 0x36ec0fe820705fd 0x55c1bc800d01c2 0xd543fc87b70fde) (w 0x43c4527400d8396 0x36004800d01c3 0x7f6539821f0bb1 0x344a10fc27b01b9))) (q (q (w 0xe6a17fcf6f1402 0x17040b342d185a2 0x8f416885eb0bce 0x139c1b3829485a3) (w 0x28843f786e70bb2 0x31ac3b389ff08aa 0x54c59f8af918ea 0x24dc4df817f0432)) (q (w 0x116c14a431393c6 0x1ba42ec84e706ce 0x27fc51087ef0dce 0x7bc63a8c6d0ece) (w 0xd560108628852b 0x121bcc0210e61 0x8439c40058042 0x42e010810a8723)))) (q (q (q (w 0x2c6a1cdc0210d69 0x8439543a18042 0xf9e010872e8753 0x1da1f9c0211075) (w 0x847a240778042 0x10460108f2e8813 0x2d6a20ec0210cc9 0x8402e441f8042)) (q (w 0x108601084d480bb 0x159a211c0211479 0x840ca44258042 0x115601084de832b) (w 0x44a213c021084d 0x8414d41138042 0xd76010835c8537 0x68a010c02107ed))) (q (q (w 0x1fec84241a383da 0x110e0f6844287ef 0x5a20cdc4ab0335 0x1bdc12e420f841e) (w 0x10541958fde84bb 0xea61d483a088b7 0xf34444821b0449 0x452a10dc35b127a)) (q (w 0x9ec14589eb0442 0x2ec054812f10ca 0x22ac1ad893d0112 0x6ec0de8ad3036a) (w 0x167c1fc40a993ae 0x16cc0738e4104b2 0x26940ad8dd7136a 0x6f40dd80a915a6)))))))) (q (q (q (q (q (q (w 0x22ac10d8e4b12fe 0x21940e589930516 0x26d4073842a8153 0x8141008139046e) (w 0xc7c1eb42259326 0x2b4c55c806b04f6 0x22409c81570056 0x39047f385bc84b3)) (q (w 0x9640ff8237136a 0x24f405482250112 0x86c1ad89d712fe 0x8840e589930516) (w 0x1cd2054c8ab10ca 0x4441fa83f1064e 0x73417f8b471b4a 0x2a4467805702a6))) (q (q (w 0x24044e58221075e 0x25fc1ad893d079a 0x27ac0e5899313ae 0x15e45588650516) (w 0x51c4c9906f0855 0x772054c9931112 0xa2c07341118126 0x174459a87ef0bba)) (q (w 0x2b4c003812c839b 0x4bc6d8820302ae 0xe2430484cf0222 0x7346c884ad0112) (w 0x2a44c9843b099e 0x1bfc02b8acc8223 0x182406784ab134a 0x15e0548111045e)))) (q (q (q (w 0x15c46781530691 0xd6c49e40579326 0x8cc101405780ae 0x31e420880208153) (w 0x272c3b58abd012e 0xe82010c5ad1202 0x2d9c83941118aca 0x216c11689aa825b)) (q (w 0x77686a8a7c839b 0x4ba10dd0b1025d 0x3d7409742258166 0x3be077812e84b3) (w 0x3dea17fc335025d 0x94c07b80ff1ace 0x40340b682311ace 0x3c3446d40f79e1a))) (q (q (w 0x3dc118880b1bca 0x3fe0858e1081ef 0x1acc3d38c6906e1 0x42e2ec80450ff2) (w 0x226c4d289171329 0xb0e161812e82db 0x3202193c5a7194d 0x1c3c02243358986)) (q (w 0xd261dd8f7918ce 0x4ba142c285001d 0x44fc0974371859a 0x1a1c50082cc8743) (w 0x5a409742cd825e 0x486197812082d3 0xc1e1258249060d 0xa560a983af0529))))) (q (q (q (q (w 0x2f2197c2a50415 0x101c458432d865a 0x116c20b420d841a 0xf5e57f8d128777) (w 0xe4613983910ffd 0x7d21fcc2171ef9 0x7246d641f58876 0x412442b41c99842)) (q (w 0x26d414a893c880f 0x39e4f589cb01ce 0x176a14ac5c71991 0xa6a215c4c50b72) (w 0xecc39d829b884a 0x15ec47a43b38856 0x332408f42498492 0x50a212c20705a2))) (q (q (w 0x15c43241438656 0x65e0c6819680af 0x384c34282e7077d 0x18941da83b9081e) (w 0x103e11e83dc877f 0xab2040c65f0101 0x2042f142ad847e 0x1ba435985550e3e)) (q (w 0x1ecc5108b591cf6 0x20631284150f62 0x42320bbc17902ed 0x62411f81e31826) (w 0x248a0bcc5c701b6 0x1fe43db843306b6 0x2a140e58ee11f4a 0x7220f1c293159a)))) (q (q (q (w 0x78c4a385c702ee 0x248a0e4cacd150a 0x1fbc57d835b1b2e 0x72c77090a91f4a) (w 0x16742d082930ba2 0x2d6485c41e3928a 0x106404087b307d6 0x213419586db0282)) (q (w 0xdbc52882930312 0x38920c4cacd0b8e 0x54c00d8555081e 0x3b841ad89230282) (w 0x78c4a385c70312 0x16742d081c9035a 0xa4c0d18acd128a 0x40240938bc88037))) (q (q (w 0xf440e5835b05de 0x6e00d870707aa 0x1d8a0c4c7ef1f49 0xc5c0f741a39586) (w 0x248c21987ad13fe 0x2d6455e80fe835b 0x1ecc3da85650ad2 0x13343128f6f11a6)) (q (w 0x72626e90de81ff 0xd8c7af8d0f0831 0x27fc1768a210f5a 0x2cfc63581530ece) (w 0x254431281cb1dc2 0xd6c4918141035a 0x25544ab894d150a 0xb741b7894911b2)))))) (q (q (q (q (w 0x119c0b241ad8036 0x40220f1c667154a 0x2c0417642ef8396 0xd6c424812705de) (w 0x6e00d81ad0e0e 0x1122055c0ab025d 0x6b62768c41087e 0x77200dd0b70035)) (q (w 0x255a0eec01b03da 0xbbe426887101b6 0x9be801826f20c9 0x85c0f680b903ba) (w 0x106200dc01b0426 0x9844a041dd8652 0x7761d581dc83db 0x2ec416982eb078d))) (q (q (w 0x43a44be415982b2 0x4ee09d89ac842f 0x9862608d311a59 0xc52127c24f0721) (w 0x107a059c4f10166 0x26c1cb839506c2 0x7cc02cc05904f6 0xb4e53387a703de)) (q (w 0xec4175c0df00f9 0x3b844aa88712122 0x2841f3874e862b 0x21c00390d28143) (w 0xc5e2618514810f 0x3592194cba521ed 0x210c45080930646 0x2552191c897114a)))) (q (q (q (w 0x2ac215cc8710572 0x8021b0c087190a 0xcc10143638112 0x2fe05f812e8723) (w 0x31a05dc0bb025d 0xc4409740c785fa 0xcce199812e8623 0x4ba19dc2fd0675)) (q (w 0x30409740af815e 0xeae5c9812e8183 0x4ba1e3cc05025d 0x2f3409743d19796) (w 0xf9e596812e87ab 0x4ba207cd59025d 0x36c4097441f9aba 0x1126704812e887f))) (q (w 0x4ba22dcdc5025d 0x395c097445f9bfe 0x118e597812e88c3 0x4ba232ce83025d) (w 0x4679a6a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704932439),(1,1753174),(2,1805962143481282566),(3,8671005642625087955083),(5,130568453148416927244681254),(6,1080951332012187760),(7,1139543212648317134),(8,9335137991967364071457),(9,8264798949741574537249),(10,299615645461810701747874029590),(11,14362787926),(12,130872677081337733121826838),(13,16644522015),(15,1917106),(16,583966414772609378673503750622413647503383),(17,1085466478256726191),(20,9335115473967885287580),(22,74961887160650264221007992),(23,1139540460647653546),(24,9150517408498885935224),(27,1945617168411000880),(28,36574175471421784959795225),(29,123155906756641),(32,12214255649),(33,1058449279075737739),(34,36574286124867380379582496),(35,1116996623853338792),(36,123155772538913),(37,1121520013012082833),(38,111611974221965),(41,1139535512979595432),(43,623986462644401837423509233696),(44,51509897286393485911977136659542229007),(46,68623707732133950399835851584589914146),(47,1116995523670302840),(48,8264929562377642434593),(49,102815746965651),(50,1080987069696835665),(51,123709554925713),(54,15705006227),(55,1008908581313396769),(57,8670987641421523443881),(58,819742001720664094),(59,2028369718219765427300904573444102),(60,34155991682703462462791694),(61,139104395567159),(62,12618117929805699014681),(63,10994750418568285085706),(64,5132006769236935738216188270280736),(65,1035951070201561121),(66,12618009843414642122777),(67,581901339336528368246075940998),(72,76473192207307014848250063),(75,10551947481160811274251),(78,1139513521807270022),(80,193128923104871765245213884422),(82,9335065914028267380889),(83,581901340000755290431814746247),(84,1013397337870090382),(85,79724190687278),(86,14027415695),(87,87420906364974),(89,8892262988718240293009),(90,2454451367623817491130020786528303),(92,10604478497),(93,87420772081710),(94,8671005642625155195053),(95,113809051148334),(96,113810124955694),(97,247725469376651278),(99,7600707155339020124207),(100,1396146123604959254),(101,1058448728715903022),(102,1085497266796888209),(104,370271081194294296269087961412092477669382),(105,103366957998188231465033759),(107,1139543211977072800),(108,76473228853040000707387482),(109,139103321661585),(110,11437526309087280939033),(111,1544801199621603384),(112,1080951332146298992),(113,138554170261582),(114,8633918487047965851782),(115,2810231492345568855069737275295586033913290778),(116,927828394858102817),(117,36574286196931569406828576),(118,34154220687175000105730080),(119,54408192741708868270538785),(120,9298240006267967332527),(121,123707273224246),(122,932341891030114350),(123,118208171581585),(125,1135009920971923590),(126,12987503189936136970272),(127,1382810917751983999917329405348278542191222816),(128,708186330525489717430808944659),(130,36572035401381016965955598),(131,1139513522008613021),(133,22655884857133824088689103570467030568238435270678),(134,98531328466168114862940166),(136,117270269065098162682298440),(137,1072086300081431446061037387807),(139,1491030),(140,36574175471417936669179936),(141,56523517782637841162027146),(142,100067303481398),(143,86871620321313),(144,8892366574258851537069),(145,1035919732711039073),(147,12483739705),(148,4464359791308229099552),(149,55497297290311987246705503494408912910),(150,747788327763976679284408008751),(151,1425454),(152,1008920126656020513),(153,1080987066475348001),(154,108203325476538537428508710),(155,1116992773749678110),(157,128657893703713),(158,71032878246906565814698030),(159,1139534414675706009),(160,1116994974383554617),(161,508960090381287441),(162,1139542662825386197),(164,1139534415280070816),(167,1139534414742806685),(172,9335137998015013798062),(174,1139544861915750605),(175,123708950913169),(176,6899798440030495686742),(177,139103322218696),(178,9150670557827942711496),(179,123709286916303),(180,1058448727105191982),(181,1117025214175879373),(182,9298167905234092490800),(183,14362001441),(184,963870386017198219),(185,132506252378321),(187,9335169526511544574121),(188,9335169517713907490961),(191,1117024661197946937),(192,436899197472727065),(193,2066251526631850197006),(194,8892393606853006991505),(195,136904298930380),(196,15200662105624071036960),(197,36574175471427284195606553),(198,123709622419609),(199,1134975279509544985),(201,9335137998015416770772),(202,2454453846526653377803315027582998),(203,68009604453651418717520008),(204,1085491220020101280),(205,100953570727747032017616910),(207,5030631862445306618670890688569376),(208,8855364983772758269967),(209,128452537762139101943423050),(211,1916979),(213,97318121644078),(214,623996742093032377857737351310),(215,1139534414675697817),(216,8264857502584648368161),(217,2213820975621899239441),(224,6899870500373311791134),(225,1135033562148757543),(227,511841506800300719987525046715560516452374),(228,4169432588349677502481),(229,215),(230,1035951069262037025),(233,9335137998013403193519),(234,932341891634372743),(235,1002817873374779577945752330262),(237,788217356300263559),(238,1441214006856851488),(239,5571186957027943792672),(240,98968060395688),(241,76473708761182573487063239),(242,1085491220020134100),(243,128658295873575),(244,1139543212647424061),(245,6957173539756478022558477596229657),(246,8855364999164914704442),(250,31133197554354717831979030),(251,7637758287067730985106),(252,66801158357498784466034839),(253,132506251927705),(254,106394327265887860229415000),(260,626464155262989636548411310112),(261,132505379938511),(262,1139543212647948445),(263,71031734548770148672716938),(264,1053922586415644763),(266,8855473096552094556231),(267,9150512885652033036366),(269,1085481321059459118),(271,93696215596118192817561625),(273,846820507706706249576388157522),(274,113809185431598),(276,702645114417979425),(285,92919940833326),(290,247724370334834713),(291,123155772473377),(292,1360219032015683619),(295,4206335084793312657414),(296,98967590600871),(297,94018043199622),(298,98416089710726),(299,124804368777350),(300,1085460978416574510),(302,2535581004225035443403865492676622),(303,14905419600110310195234),(304,69520872489714885332385934),(305,95117554827398),(306,99515601338502),(307,963870383936381017),(309,9187491980133442781341),(310,1121520016233332893),(311,1013412181276033040),(312,6641602578040927518875),(313,194621209395299),(319,2515308503280075497716417898545186),(320,98967590625448),(321,123157785804833),(322,1139543212648358094),(323,102816350814342),(324,16443531443),(325,249),(326,1859763),(327,39881505337842623694847602782835703855),(328,911198830801286066893874798640),(329,1523832),(330,9335065925023383658641),(331,36574175493948582075613232),(333,8276094665860160089348510792810521),(334,9335137985368885264541),(335,76473708761179823500034248),(336,86743637538542289527496718),(337,846779546028277914),(338,16980549845),(340,9334903784441547784225),(341,1728691),(342,76473413581746696365514897),(344,9187491972433707212945),(345,1139547055636545569),(347,299615645461887276137289482254),(348,931005869806295473476797415479),(349,257522661221303457866307723295),(350,38219483505848382429570116017480400910),(352,10994736881380184383498),(353,102815948431406),(354,12550840499),(355,7626800098753644282063944331755574),(356,34155954825249060334985233),(357,70730646882074903283318943),(358,581888338956181413760757661727),(359,1117015858930720855),(360,123708950945945),(361,8782565639842110285384908540207126),(362,614088990132318099604773396512),(366,115),(368,124528251687765581783891993),(369,34155991763780352531103776),(370,123157785739297),(372,1612415116274950179),(373,299612924825390815511258259481),(374,2213861508018545573910),(375,8301872570873602572304),(376,2007219),(378,1058448728111824942),(379,936862535235395729),(380,7261716728910819167369514036420638),(381,1657386792527716369),(383,132503030603822),(384,1400686012351053880),(387,166029410197518),(388,9150296712869919252510),(389,128653330677793),(390,12550824083),(391,139104060448981),(392,96768433111086),(393,337599988517125335278917836081066196328474),(394,614082943879771398753428652087),(395,12987449133545797451801),(401,6125881981042496839604277747245084),(402,15705006261),(403,103674723629442436872732704),(404,1058470167984726155),(406,8671005642625088069777),(407,1139545412074086607),(408,1080950779504500769),(409,132503030800430),(410,72846488039968137544138784),(413,797231703320035375),(414,9187564045424532250829),(415,139102516641949),(416,123155503128600),(419,810744151738220686),(420,37783396411920547626352665),(421,8892118861434395500689),(422,11289920815357093109778),(423,76473450479735695975235728),(424,8670811983991410868358),(425,6899893026069574566044),(426,164713781428663573040849659881202540732450),(427,1080950781652107297),(428,8633918495294235951238),(429,183),(430,130869909533786226404089873),(431,1135033560404377661),(432,4766935771844987998157887581184156),(433,87971601793039),(437,871584749544235018415329902624),(439,231),(440,708172733762614003680923615263),(441,1139534415279677585),(442,1139539363686392015),(443,139104060145845),(444,1787947744971800582),(445,70730425133800161360142368),(446,34155991763778153507840032),(447,1139543211977146528),(449,36574175475925384050245657),(450,8486434621845811880075),(451,1139540463869198506),(453,131953543487632),(454,1589839395790716960),(455,34155733468823775514845216),(456,896304297448423559),(460,91277921235013572783104045),(461,1824012830304206920),(462,138554169819160),(463,5030631862445970836595770831593519),(464,11806758473766678151200),(465,279803768724034196522601160718),(466,9335174030111171772494),(468,247613398103517339262421909510),(469,8486322022507198136366),(470,4464548958985185861649),(473,479138343840596640478122039811007288967193),(475,1085491219214500000),(477,96723215973965198516518944),(478,103367622153040725921095702),(479,61147003124512628533347503399548428322),(480,1058448728514551943),(481,1012731670813146644380595273760),(482,8302030243050049241230),(483,932356186828955694),(484,710640149700285549333606301718),(485,1441182670238515217),(488,103915459821614),(490,93469830922286),(491,26296202859673312393682958),(494,1139534415279685789),(499,1062978718233223214),(503,76473708761182572614697112),(505,7626493056676983223126425174900808),(507,842258351462817825),(508,138548129046559),(509,2515266397298923014271456770277404),(515,1008892088102395920),(516,14942074387581001416719),(517,7600878292668978028559),(519,8634008580481258438702),(520,14351814606019314769930),(525,4868347825001918953402195382108247),(526,37480722275694266527842348),(527,657603620183785518),(528,14942371661443848871953),(529,1072086298937728802744458010638),(530,8302025738897377697825),(531,297135835857889432578000748568),(533,12987070831176561827872),(534,1085491218744606873),(535,106391228158818840012849184),(536,1139543212646965297),(537,96723400707168341942788128),(539,123155906691105),(542,1117015860944019485),(543,720663361822449710),(544,134702389682331),(545,100065758928919),(547,225322014140726817328243908630),(548,8892141388778313203742),(549,8154402232967904018479),(550,2007267),(551,846779546028163206),(554,247617025176164644919093821456),(555,100949475365900790123454481),(556,123155503652897),(557,101716235460654),(559,8670987641421523140654),(560,932325396811464734),(561,932332544376094766),(562,1085460978416599086),(563,936862535235395630),(565,123323051700608133906350132),(577,8671005660219421343883),(582,13245271208861257801798),(585,15200626076826045120544),(593,1085463728806281351),(613,8671005660219488985293),(641,8265136755452319170704),(663,626468388938715869480406302854),(666,138554170409056),(685,8486322025807008301102),(695,129206173704365),(701,1360149213027319846),(713,279801047312774487000865751060),(729,138553498763357),(762,1859799),(796,1139533863711998048),(802,1117020816129196200),(816,1139543212648169641),(821,9150670557278186635437),(830,1085497266461343889),(837,1013430875927601309),(850,1819518576525467666),(853,29319845722928921377816598),(859,13724936101522781667380),(880,124523824041332732282142752),(881,206716307021912),(896,131953878524016),(904,8855364996965891448886),(906,108505704541429080116363312),(909,121509860958363),(918,8486466158039661658246),(921,14315123789751604543522),(926,3449143),(929,3547439),(931,3285257),(932,3318025),(937,3481873),(941,3449113),(943,14206428078128464511811598),(944,3416349),(949,3514655),(956,788217906391629963),(961,3186987),(967,3481903),(974,3219821),(975,2892087),(979,3547447),(987,3547457),(990,3318087),(994,1035908187906162790),(998,24181431311140196295327758),(1000,121509860958346),(1003,1139539913106481325),(1005,11437373169657520209951),(1008,16912924726),(1014,1080944184179867760),(1026,31435871654542306642878486),(1030,299610809352784937852564930577),(1031,1116972981198831736),(1046,968387730009694353),(1060,12483739702),(1077,138549069094945),(1078,57128644878783260614418486),(1093,86871888756769),(1094,1441184320109936669),(1112,1139544862318485692),(1114,6862832853051513225232),(1129,4464580488581496635424),(1131,450658537199416747288189943862),(1133,102264380407942),(1134,7896026202252887867535),(1135,927821796849270862),(1141,1008886590141939808),(1149,1445717610041311280),(1162,138550679658550),(1167,136351656902713),(1185,8265105217604838694970),(1209,927840490828922958),(1254,720663362091032723),(1263,2064618),(1266,138554573144176),(1270,13429788191944845393964),(1277,3383655),(1278,2941249),(1279,3383583),(1284,9150621011627119288416),(1285,9150621011629736509529),(1286,69518842983037269615321177),(1288,871584749913088801011032358944),(1294,2941215),(1296,3449209),(1303,3383599),(1305,1697910392007360544),(1309,62871558931738411075223692),(1313,12483543070),(1316,1085491219147604103),(1317,36573843430029008950460454),(1319,16107651184),(1320,15436562534),(1321,8855473062466563088465),(1324,4464634531776756580384),(1326,14905527722240192970804),(1330,1053956125546889354),(1334,11142297321521979711530),(1336,1441214006924009504),(1341,85767947264059),(1342,15033909344),(1345,932333094467477639),(1346,1917114),(1349,106393368057717874364260432),(1352,1013423728900579470),(1355,1396182408629731366),(1360,14508844018487257410519054),(1365,2213825479221526577166),(1366,1013424278857834649),(1371,10551947455322220896270),(1374,3514721),(1375,2892097),(1377,3481935),(1382,2064570),(1395,3383607),(1397,2213861520664204541974),(1398,2029358041783033077782),(1399,26599578080273431238426646),(1400,195611453197918226425913270294),(1402,3449175),(1405,3383639),(1410,819735405792378934),(1413,9150593984536427307062),(1415,1117015865104793657),(1416,932347937941610635),(1417,68008792688825782694953014),(1423,842261101920067731),(1426,842260551895662682),(1428,842269348257251467),(1434,3383631),(1439,10551929453568162258970),(1443,2066251526631850164238),(1448,14508844000472858901004302),(1449,9150670557827942449320),(1452,3481969),(1458,1035877396009836583),(1459,1035927975893524519),(1476,7651115062),(1479,36573843362457421347078166),(1486,13208332681418425950255),(1490,129207784136843),(1492,129207784038539),(1494,11806461172968749006865),(1496,1139543212648317098),(1499,1058448728581857422),(1500,4169432578454072852497),(1502,1139544862318485724),(1507,34154183771167204275593238),(1513,1085481323139809415),(1515,3514711),(1519,1085491220020134095),(1524,131951059410991),(1527,3449191),(1536,13872496542762007986201),(1539,3579082729847909646365),(1542,711653962269073441),(1546,139104060383445),(1547,1013397337668722827),(1549,3579082729847909646368),(1554,1013412731167121555),(1556,12986944727638752886809),(1557,1657439569421598768),(1558,6715263390866586460175),(1560,123709354016928),(1561,1053956675907190982),(1565,1058448728715944075),(1567,1441220603993653277),(1570,11806974655894640771104),(1580,15704965174),(1585,138554170064950),(1589,26296202859679909463449626),(1593,123708816728209),(1595,1053937981860438159),(1596,12987052816778052313120),(1597,36574175471422334782791712),(1600,72846488431799447536992288),(1604,65289853400927223210492040),(1609,102816485294234),(1610,819754099772031030),(1613,1139544860908806301),(1617,124528694463666546408882208),(1619,103674724075314193145200672),(1621,87971601694743),(1624,4169432579003828797472),(1636,1013430876330262673),(1638,36573585126071830688751648),(1645,26296350438138848754270239),(1650,123616354638624696635285538),(1652,9335137998014946812064),(1655,797232803033186448),(1662,13097638680886774136866),(1664,1013412731167154326),(1670,123160135016604),(1672,792729753027223687),(1673,10551929453568162258958),(1680,34155991763778153507848224),(1681,12987052816778589241376),(1686,8486322025257252274310),(1689,1013412731167154318),(1692,1058470171071824010),(1697,139102986313901),(1699,103366643761299),(1707,98416425255046),(1713,8265082711149895884847),(1718,11031603344631304355874),(1719,34154183757651457591156758),(1722,6973639401789924311054),(1724,8486511180284925698087),(1726,716156463526002778),(1731,711647911263723535),(1733,16913268832),(1734,13825450062),(1735,16913121358),(1738,16913399920),(1739,12617969311018801094687),(1741,31131869213123432084086806),(1742,16913317990),(1746,26296202859679909463449614),(1747,16912728094),(1751,788217906391597191),(1759,69520872336584250657857686),(1761,102816753819818),(1763,87421443252359),(1766,1139539913509134509),(1769,1135030814645682332),(1770,8264857502583775559738),(1771,1013397337601654926),(1774,1008908581582118970),(1776,1139543212648366256),(1779,7600878300365559554063),(1788,9335151511563211866284),(1793,138553297805468),(1797,15704768542),(1800,12987016787981905813536),(1802,13577348635934797389871),(1808,255041945181199821217651351566),(1811,9150404799260976144438),(1812,1117015867252736089),(1816,127004197142558),(1822,15235178663),(1823,128657693171867),(1826,108202698242195238399959087),(1829,9298194954321929101383),(1830,579425459516324627911827079302),(1832,70730646913613844503167147),(1839,1058449279075877039),(1840,711654513434615946),(1842,7600770212331275804806),(1843,123155906789409),(1846,124806650757288),(1851,9150548930945954291766),(1853,13872496542763753201720),(1867,13208413754460270772262),(1868,8486430102296889712670),(1869,4464580488031405129753),(1870,8375664084311025746090),(1871,1139513522210095258),(1876,8486430115490425069607),(1878,963870386419859479),(1879,1008905284121591904),(1880,47153494062834282639663137),(1881,9150422813660022513722),(1884,9150620988537844391975),(1887,100949106358957323512569887),(1888,11437373169657520111647),(1889,36574175493948579256852512),(1891,15705309280),(1893,1441214007192444960),(1894,3209981193195796824089),(1896,23878056036510077672480790),(1898,252227419736555537),(1902,1035914785915191329),(1916,747805852612901954708832616486),(1920,932347937874485393),(1924,788217906391629969),(1929,1139539912234213546),(1930,1085496716705767594),(1932,1013428677307007121),(1937,1657386792259280913),(1940,10588940058399664103456),(1942,1396207701826396210),(1948,8597218666330316988586),(1949,299615645461932311582263738393),(1956,1139543212648169648),(1959,1085492319867273425),(1960,1085495068646301872),(1972,1360130521329647633),(1973,138555110015096),(1975,1441218405239021600),(1977,16913465464),(1979,1135043453593067613),(1980,4612231005115496464416),(1982,16912613392),(1987,14508844000472858901004305),(1991,129205167022126),(1992,96768164479022),(1993,792727003308638254),(1994,1441218403963764753),(1997,108202661326189092844003375),(2000,842268248410013742),(2001,932341341542989959),(2002,12987052816778924843040),(2003,3210003715043029680153),(2005,34155364385307570097881113),(2008,16912678936),(2009,10551893420373096783894),(2020,596758433196515690610768150560),(2022,15704752156),(2024,74962293200719307437891782),(2028,15705161806),(2031,1116992772810154000),(2032,13023946281833579413521),(2033,96723215973965194959642656),(2043,16108044400),(2045,1441182670641168413),(2047,138548129177647),(2048,15704653840),(2049,12483428368),(2050,31435871654537908059422734),(2055,11843201539279130247199),(2056,29319661111355401872654367),(2060,86871888846983),(2062,123155504037921),(2063,84672194363526),(2068,8264983604474263158880),(2070,85771571437601),(2071,1917111),(2072,13872496536165609562167),(2081,1117005969499996217),(2082,9150404814659709632569),(2084,702640713217318928),(2085,1008919576698273825),(2087,138553498271835),(2093,16644915320),(2094,15705358438),(2098,12483493912),(2104,927820694115704847),(2109,13825949774),(2118,74961702814824861019668632),(2119,5030631860934444735308793803636880),(2120,9150548933144977547322),(2121,10551947454772330766350),(2127,8486466127797655748697),(2131,9150666047630171045977),(2132,9150593984536695742522),(2135,36574175471422334178689049),(2141,842260551761551505),(2143,788217356233130129),(2146,1008919576832491553),(2148,1139513520800653469),(2150,8302030242499689455758),(2158,1657386792527921199),(2162,85772108693537),(2163,968370137823649937),(2176,1008919575892967457),(2180,85772108251169),(2182,86871888822305),(2184,123155906248737),(2185,1085466478122246234),(2188,927828394321231905),(2189,16926990787607296603275286),(2191,8855364983771751915550),(2192,79170877267997),(2194,1441214007192518703),(2196,11807033199947459985440),(2201,8486322008206566809616),(2202,11843165506083527901201),(2204,1022419930287661190),(2205,1013413282802032797),(2206,842269349062525062),(2208,1058467422225785007),(2209,1035914782559182865),(2210,8855473083357954695207),(2211,8855473083353726836775),(2217,1117015863494377505),(2219,15704719384),(2220,76473708761182573486997692),(2229,12986944727088460570656),(2243,1058448727910498350),(2245,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568059 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ba234ce9d025d 0xbf463b446d9f46 0x11c63bc812e88df 0x562239c2fd0a5d) (w 0x2ca4097415985fa 0xa8e151812e88eb 0xd6223bd141025d 0xbf4677435985fa)) (q (w 0x11fe79c812e88f7 0x3942243cf09025d 0xd1c097448985fa 0x47608e812e868f) (w 0x4ba245ce5f025d 0x439c09741d383a6 0x1256251812e8923 0x4ba24bcbb7025d))) (q (q (w 0x76c0974499a17e 0x7560ea812e83b7 0x4ba0e0c1c1025d 0x7dc097407380e6) (w 0x8e011812e83ef 0x4ba24dcd11025d 0xbf41a7420f841e 0xb2e165812e869f)) (q (w 0x4ba1a5c34b025d 0xe14097435186a2 0x3c6078812e870b 0x106a1e0c3c1025d) (w 0xb409742fd85fa 0x17e02f812e805b 0x4ba018c031025d 0x44f4097409d813a)))) (q (q (q (w 0x1276696812e8837 0x4ba090c121025d 0x1c097444f889e 0x186030812e800f) (w 0x4ba00cc019025d 0x36bc09740bd817a 0x2ce059812e893f 0x4ba043c087025d)) (q (w 0xcb4097426184c2 0x4be1b0812e865b 0x120a0b7c1cb02dd 0xe483240b7816e) (w 0x10fc7584039949e 0x802114c2070452 0x72c10381ff11ba 0x120e00d8a4286c3))) (q (q (w 0x37747598a330571 0x3de4a380f70922 0x3e44118812301f1 0x348c18c8ddd0986) (w 0x1edc55e84190bb2 0x250c81888351066 0x72442680f7002e 0x18941c48141128e)) (q (w 0x120c060894d12aa 0x1bc21f808681ef 0x120c1c480f7040e 0x31ec0e590a880df) (w 0x3de4aa83890282 0x10d45ac8c2b097d 0x22d407cca4b1062 0x5bc11689432062))))) (q (q (q (q (w 0x9ec19080f70396 0x25540a0862500de 0xe244a3894d12a2 0xe4a00dc4ab0036) (w 0x226c3d382311956 0xfb41e79003106a 0x189446981c92062 0x267c2ae8707075e)) (q (w 0x1c1c0e5801714a2 0x120c06083890036 0x10fc141406f94fa 0xe240378207010e) (w 0x31ec528406f8906 0xe240e580170aba 0x29f40378a4f075e 0x2c407c86e88247))) (q (q (w 0x2d9c52882e50c4a 0x293c1d783890642 0x29f40b7855d0e0e 0x6c241806f0246) (w 0x55c20f401b8526 0x213405784991b8e 0x18940c581c910e2 0x400a037c94d03da)) (q (w 0x41940e48d7d0932 0x41ec5288f3b0c4a 0x1c1d7806f0e0e 0x1be241801b0712) (w 0x260c43d8e2905d5 0x293c0378a7c81f3 0x48e030841e80df 0x48c0ab849905c9)))) (q (q (q (w 0x81c1158341087e 0x7fc24c81b08283 0x3e421f88eb02ae 0x26bc4b88a090876) (w 0x5bc1d781411356 0x6c03782070396 0xa4c2418389000e 0x29b41e980ec80df)) (q (w 0x28bc190827b01ee 0x1bc5288a710f5a 0x2a5a07bc3af149e 0x1e9c4a09125079e) (w 0x292c41a843b0f6e 0xebc312827b2062 0x5bc5288a4f0aba 0x3e600d806f01ee))) (q (q (w 0x12342ac85610751 0x292c0a681550132 0x10ec40290051c8a 0x35e44b88a090642) (w 0x23a44d389ab135e 0x3dc0b783af01f2 0xa4c037801b0712 0x157419a8d228037)) (q (w 0x1ed455e8a7d00df 0x5c33383af0866 0x2661c4801b0396 0x10fc81689cd0245) (w 0x81c11583410696 0x6c003809914fa 0x3de14983890906 0xa4a07ccf9b12e1)))))) (q (q (q (q (q (w 0x78c25f40998132 0x50627880b10247 0x6c04c848305ca 0x83419c89728317) (w 0x1b9a0d8d04b2202 0x1edc415841303d2 0x6c47cd880913f6 0xebc0b7807b0632)) (q (w 0x41ec21d8a4a8363 0x9ec0d88de10c46 0x5bc1d7855d14a2 0x62c53e81590bda) (w 0xa4c04c801b01ee 0x2734123401b959a 0x81c1ee80b88133 0x305432983c681ef))) (q (q (w 0x2a40b380330756 0x21c060918b029e 0xf142f440a98466 0x30c40b585ce82b3) (w 0x9ba0b3c4ed0bd2 0x329c03e8cb10656 0x49c00b843b0c4a 0x72c83d8a4f14a2)) (q (w 0x171c05485550986 0x53e1c4918b029e 0x37e03e856301bd 0x288437481cb2121) (w 0x189419584190f62 0x5ae4a68951109a 0x4194312856311a5 0x29443838a7b149e)))) (q (q (q (w 0x8e40b581cb002e 0x53c1c481af025e 0x5ae1d7801b0906 0xc540ba8bb905dd) (w 0x18940e580170876 0xe244a689511282 0x400a0c5c3af0e16 0x15545ac83731e46)) (q (w 0xfb444688d30f66 0x41ec527889b0c4a 0x62c38383af029e 0x2944241801b02d6) (w 0x25441278e96829f 0xf4c00e805b0212 0x29b40948305072a 0x27ec5738a2f04f6))) (q (q (w 0x761d784190f5a 0x189453887b70015 0xc84527400b8e02 0x191c13d800b003a) (w 0x2e0a78a51075e 0x2ab48328563022d 0xc3c0b9829f1902 0xe240058667024e)) (q (w 0x37a005c4830036 0x2c566401d8876 0xc3c32281928017 0x37e333817719d2) (w 0x80a054c0a9025d 0xcac0ab80790112 0x36c21f900311b6 0x189421d801d20ca))))) (q (q (q (q (w 0x293c83d8a51075e 0x81c054800702de 0xe2400d84830016 0x6c005820701be) (w 0x9ec0d7803880f3 0x400c2aa83728073 0x189421d82c91496 0xebc13d803920f6)) (q (w 0x1e40b78a51149e 0x37c00d84830016 0x2b3400582070036 0x2c427781588017) (w 0xedc27f885a8037 0xa4a01cc319063e 0x13fc1db400b8016 0x2a611b843e80f3))) (q (q (w 0x61c08f8c732219 0x18206fc0f70b1a 0x8fc02540f782ae 0x81c1358424824f) (w 0x2ce17f80b2825f 0x1ba005c28b0015 0x1ba0a7c433157e 0x8844324159957a)) (q (w 0x448444d416b9156 0x61e27882f682e7 0x2a0b8c23502e1 0xe6c412400b86de) (w 0x7fc07b901c8317 0xa5207bc4870402 0x26480e4193847e 0x186057820700c2)))) (q (q (q (w 0x1a2a005c00b1509 0x81c872908f0b8e 0x87445240998396 0x10d40c341b19106) (w 0x13fc17f83b683c7 0x7b60fd888a83d3 0x2122115ce4d14c9 0x64c886400b8016)) (q (w 0x4fe103813f023e 0x64e255833d0749 0x5ca116c38f033d 0x10ac14d41738df2) (w 0x2e1ad800a8467 0x2a02bc05713ad 0xb344c6426b879a 0x24dc0e588c902fe))) (q (q (w 0xb14005426f8016 0xa4e1ff800a8507 0x2a14ac3fd0015 0xa1c005429b9f1e) (w 0x6f60de800a850f 0x2a14fc3df0015 0x6e400542b987b6 0x6d60da800a8373)) (q (w 0x2a0ddc1bb0015 0xf8400541b7836e 0xb961f2800a858b 0x2a175c3e30015) (w 0xfa400542ef880a 0xb0613582c085ef 0x2a18ac26b0699 0xc3400542c38586))))))) (q (q (q (q (q (q (w 0xcae1ec800a861b 0x2a19ac4030015 0x2c7c00543398802 0xd06592800a867b) (w 0x2a1a5c26b11ad 0x1f5c005434d984a 0xe6e1f3800a8713 0x2a1d2cd330015)) (q (w 0x18c00543a990da 0xeae6a3800a80c7 0x2a1e2c26b1ba9 0x461c00543c788be) (w 0xf3e7d0800a879b 0x3be21e9cdc30015 0x3a7c00543d984d6 0xf76234800a87b7))) (q (q (w 0x2a1efc26b07f5 0x11cc00543e1a052 0xf9685d800a87c7 0x2a1f3c4750015) (w 0x44ec00543e9a272 0xe861d0800a87db 0x2a151c2a30015 0xd6400543fb88ee)) (q (w 0xd4e1a9800a86b3 0x2a1fecc3b0015 0xbc00540cb8196 0x5860b0800a805f) (w 0x2a1ffc48b0015 0xbd400541d383a6 0x1006622800a85eb 0x2a0e3c26b038d)))) (q (q (q (w 0x14c00540438086 0x100e6e6800a80a7 0x2a202c4970015 0x46c0054107820e) (w 0x7ae13581ea8237 0x2a072c0e50015 0x1cc00541c18382 0xc96192800a80e7)) (q (w 0x2a154c2a90015 0x326c005420f841e 0xd461a8800a8827 0x2a1c2c3850015) (w 0xf0400540f181e2 0x1b6036800a8783 0x2a016c02d0015 0x17c005441f9926))) (q (q (w 0xc6018800a80bf 0x2a215d0c90015 0x27400543f787ee 0x106e20d800a813b) (w 0x2a03fc26b00fd 0x113c00541218242 0x117e780800a889f 0x2a234cb110015)) (q (w 0x29400544739a02 0x3ee07d800a814b 0x2a09ec13d0015 0xdc4005416982d2) (w 0x2e166800a86e3 0xb4a02cc26b00b1 0xf541a3426b84d6 0x126a169c3cf059b))))) (q (q (q (q (w 0xccc0ea43cf8356 0x2754069897c83ab 0x88c585855d119a 0x9a420640d3802e) (w 0x325404481048447 0xccc18c82cd0892 0x26d402b897e820b 0x112601a8a6484d3)) (q (w 0x20d207ac0bf01ea 0x8ec0a990310032 0xa041d780030c4a 0x382c0e5905d0836) (w 0x1b41928ff718b2 0xa6c82d829b0586 0xbbc1e782a28033 0xf3e7338437013a))) (q (q (w 0xf3c14d80191d8d 0xcd411d82508033 0xb9417b825503ee 0xe1400c8063083e) (w 0x4ec38191108477 0x94614680728277 0x72c1d78cdb0005 0x944001cc591c16)) (q (w 0xfac016823b04a3 0xd4c73382f7068a 0xb9419a841f05de 0xa6c4ef40198032) (w 0x2fc169423b8032 0x18c20f82f704aa 0xb4e14680f084ab 0x8ec17b801913be)))) (q (q (q (w 0x8ee14f801e8033 0x112214fc0190536 0xeac14381f7017e 0xa3420143cf858a) (w 0xbbc162828303c2 0x22409e82f52032 0x99a201c19d03e2 0xb34112842f0396)) (q (w 0xb141778293066a 0x12fc26186e084cf 0x3e4c05f80350632 0x99c186828703ee) (w 0xc41c289ff0fde 0xc3614182cc806b 0x2af4112832d04ce 0x10040e487b5108a))) (q (q (w 0x100c46281370c4a 0x1f8201ac031006a 0x15741f588d3075e 0x18941468017058a) (w 0xd40788d9d0396 0x6414f803104de 0xf3c15c801e806b 0xa7c1c28019006a)) (q (w 0xcb418682c4806b 0x399c21b82ef044a 0xa5407780f48393 0xf3c7338437181a) (w 0x3bc0e4886a81df 0x641c2829f006a 0x3be5d283c6806b 0x45a07acf771c21)))))) (q (q (q (q (q (w 0xfac7b741c986e2 0x1c41fd848484cf 0xa4432f839b0e4e 0xffc16283190512) (w 0x27fc5ac87ad04ce 0x3bc14d81c90ed2 0x325414182c480e3 0x102c17a832d00a6)) (q (w 0x3ca2133c29b0112 0x99c3e681f10b36 0x1c4388892b124e 0xffa038c0ef033a) (w 0x3fc65883eb0632 0x231488f81370c4a 0x1c445988c11172 0x1c6137870b0c8e))) (q (q (w 0x54c22e85a9084d 0xe5c30785db0bba 0x1cf45f787ef068a 0x27fc12282c50926) (w 0x9d402983190ece 0xbd420281c9099a 0x24ec4be89a3079a 0x271c466805f13aa)) (q (w 0x17b414d826f00e2 0x1fbc07a407181de 0x2c4ff9043075e 0x1f840e58017167e) (w 0x6740388d951b4e 0x5a038c0350032 0x72c1a283af18d6 0x416c00f8c591c16)))) (q (q (q (w 0x640ce807101eb 0x1f7c2cd81a280e3 0x7040a983bd0d56 0x10dc2ae84cd0876) (w 0x20c8888331218a 0x1c4020816f22a6 0x2c00b4035806a 0x24b476381cb161e)) (q (w 0x3fe2fa80f080e3 0xbd416282831d5d 0x2ac763829b065a 0x399c21b83e105de) (w 0x22fc4ca8071209e 0x661458019006a 0xd673083c107d1 0x7cc0ce808902d1))) (q (q (w 0x2b4330407183de 0x74c0178e6d059a 0x2b614d8bb10cce 0x2e1d7800b022d) (w 0x39c00b41a39256 0x68c0ce86f90396 0x2b41c282dd04aa 0xa6c01880190242)) (q (w 0x6409080ad1b4e 0x86c21b40e78516 0x39e14d801901ce 0xa341c3871b0195) (w 0xa6c5d8866703a6 0x104408885d88347 0x25c63c916b0042 0x1ed44ff8abd00e2))))) (q (q (q (q (w 0x27ac1d784010f5a 0x24044d289cb12fe 0x2c4d14021927a 0x369c01086f91256) (w 0x362c00c80e70346 0x64073828b0346 0x2ac1f483508017 0x10dc12c8465078e)) (q (w 0xa6c073800b1cce 0x2f4c14e400b8032 0xbbc04e833f017e 0xa1c0ea83528043) (w 0xe1400f83250042 0x6600c800b0242 0xd140fb8ae71e59 0xe8416283ab0f5a))) (q (q (w 0x644ef4021875e 0xc9c08540198016 0x54c2ae83af077a 0x3f6482e905b0556) (w 0x72c00b801f18b2 0x277c00580191c16 0xa2c0058ec70016 0x2e1ad800b0276)) (q (w 0xe1420783910455 0x5a200cc1cb0182 0x25e00383510176 0x1fe43db83af0801) (w 0xc408e81cb1516 0xf041ea846d1b7e 0x119c261829b093a 0x2c00380c1041e)))) (q (q (q (w 0x413c31c8020813b 0xc41ea809d132a 0xa6c005811d0182 0x15bc3e887268043) (w 0xa0c1448e6d0cde 0xe8204ec053058a 0x3e943fc83af0f6e 0x16cc6c5829b1ee6)) (q (w 0x95c05d82f5013a 0x6ec7c9802101de 0xa6c0038097036a 0x2c0e58017023a) (w 0xcc11d84628043 0xe1420782cb0456 0x8400581cb0182 0x39e0f5807c8157))) (q (q (w 0xa1c1f581df07cd 0x4461a281db089e 0x2a5c23582e919c9 0x1e9c57d89fb0832) (w 0xfd41f885ff0f6e 0x33341bd87f90fde 0xebc00f83451f4a 0x7062ae905d0876)) (q (w 0x239402e87ef1515 0x41242d785b7099e 0x3f346e3843f0382 0x4440da81bd01ca) (w 0x10ec2ae80e722ae 0x3f6482e905b075e 0x72c00b801f18b2 0x1c2c01080ab05ba)))))))) (q (q (q (q (q (q (q (w 0x277c0108ec70016 0xfdc1e240218042 0x124100843f00bb 0x186103842b00c2) (w 0x2c010820701ed 0x641e080868157 0x277c1e0813c8033 0x6ec11480af0406)) (q (w 0x81c05581b5037a 0x21e005802100c2 0x6606080190405 0x8403080871b15) (w 0x8aa005c35b0016 0x118c0b4840f0066 0x860e580c1070a 0x3d42005c28b0015))) (q (q (w 0xa0c1ed403388fe 0x1acc4158e7a80c3 0xebc3ed8df915ce 0x316400b83450656) (w 0x416c00f905d1fee 0xb0c14d81cb1c16 0x1252043c29b13be 0x106c1a28da50112)) (q (w 0x1b400f8c59075e 0x72c00b829b20b6 0xa6c03082811c16 0xa6c4ef80870586) (w 0x1cc5d4825480c3 0x107c19a81e1051a 0xb4c0b482e505ee 0x952036c06105ee)))) (q (q (q (w 0x1b40014073870a 0xfac17b8345005a 0x156a001c06105ca 0x1cc001802304a2) (w 0xbdc172834507d6 0xe030802d083e 0xb3404481f108c1 0xad41578310805b)) (q (w 0xb3411283ba80c3 0xa6c1f58293066a 0x104a036c9ff0f5a 0xb140df84410b8e) (w 0xc2446940878756 0x231403a81970c4a 0x100c22d8061022a 0x1b4138802d1cc2))) (q (q (w 0xfac14982ef066a 0x3c4c1378017010e 0xc0ce800b0396 0xb614d8031070a) (w 0x11c240818d1911 0x3ab401380a7068e 0xf5413083cd07a2 0x7c404480ff027a)) (q (w 0xa6c0ce800b00e2 0xc01680f1006a 0xe2c2064035870a 0x11b411282f301f6) (w 0x183c13a83cd0622 0x2fbc6ce8d950c4a 0xc400180350ece 0xb407885ed0536))))) (q (q (q (q (w 0xd414682c4806b 0x369c01680f10536 0x380c027402d805a 0x90c0c6819717be) (w 0xe0480c81671cc2 0xa0c1e982c5052a 0x2cc01981050666 0xb409080ad1e2a)) (q (w 0x674005829b0062 0x3d2016c3850006 0xb60168003033a 0xc6756891f05d9) (w 0xce19681ab03c1 0x1d446786250e29 0xd646288cd05f2 0x1c7401880811189))) (q (q (w 0x121406d839b123e 0xbd402f8069018a 0xfac17780532032 0xa3422682c502ba) (w 0x67400581cb04de 0xb400180ef0536 0x156c0db82228063 0xa6c05e83ff1f26)) (q (w 0x3df422b9042808f 0xd14141803318d6 0x367420b83eb058a 0x1da44ff8ac30f5a) (w 0x9bc00b829b06e2 0x11c3f08da70632 0xc0ce80310396 0x9c1e64031805a)))) (q (q (q (w 0x399409e4025804a 0xccc73682952032 0xa3402382c505fe 0xc409080ef0346) (w 0x3d401680030536 0xf1a001c003033a 0x32c039828d1752 0x47a013c29b02d2)) (q (w 0x81c059816705a2 0xb60058003027e 0x2fc05385c10849 0xb407880b907d2) (w 0xc0e5800b027e 0x6ac08f402d804e 0x81c04e80a50063 0xc2023c0b90536))) (q (q (w 0xce41ee8e6d0322 0xc6103829503b2 0x5bc1ab83f90069 0xcc01180ef0bda) (w 0x11c01882c50506 0xf040128f930632 0x2e41f481b70372 0xa6c013802d01de)) (q (w 0x47a011c0030016 0x9610381e903da 0x29417782ad023d 0x2e401289df040e) (w 0xa2c01180030016 0x3c471e82c48007 0x13b41a1838907a2 0xbd42028467219a)))))) (q (q (q (q (q (w 0x30414d820f079a 0x8ec16540238472 0xe1400c80210046 0x3ec2010c0030016) (w 0x375c13a809d1d9a 0xf0418c83cd05ea 0x6ec12b8f930176 0x1c08e8097078e)) (q (w 0x72c00b800b0536 0x24da003c0210006 0x748ab4023858e 0x31641d786250222) (w 0x7c82e8fd91fee 0xc0e5801720b6 0x1252012c021000e 0x113c15180278176))) (q (q (w 0x3e9c0889156805b 0x416c00f8345075e 0x9408e802d07d6 0x1c00181cb002e) (w 0x10fc1088340804b 0x6ec0de800b046e 0x2a48ab402d8006 0x31641d78625003a)) (q (w 0x41747ec80e51fee 0x72c00b800b20b6 0x940de80070042 0x9c0f0400b8006) (w 0x48400f80e5064a 0x1c01281bd0016 0x32c00f40078006 0x7fc10080bb1aae)))) (q (q (q (w 0x1c103800308e2 0x95c1e0849e8017 0x6ec0168021878e 0x81c0058019037a) (w 0x841858003000e 0x6d40de81bb0032 0xc00382070016 0xe1b7835b0516)) (q (w 0x5b2003d00f0829 0xebc1eb400b859e 0x199c0178e6c8033 0x20841df40219762) (w 0xb6c6b683d8804b 0xb7c6b6807e804f 0x15ec0138eca805b 0x23ea013c32103ba))) (q (q (w 0xc842bd8027005a 0xc61258248805f 0xce5a384310829 0x3742b183b10601) (w 0x11e1da8ffa806b 0xc6c18e83b30785 0x1eb43f7804f8466 0x17f486e89be80bf)) (q (w 0x155403340618bf6 0x4434158888a80cf 0x31a034c207025e 0x1b610081ff0056) (w 0xc10080a307c5 0x1ce118842a80e3 0x28c10281710401 0x3aa4064887480eb))))) (q (q (q (q (w 0x35e46b1830480ff 0xcf2040c4c30bb6 0x91c80e8013045e 0x7fc100802b0162) (w 0x802009c20708d2 0x6a015c2390162 0x45141eb401b8472 0xe3c46481a1126e)) (q (w 0xec48f839f033e 0x72c00b8e2906de 0xca043c28b0006 0x3ecc04f89ff0f5a) (w 0x25bc0c089708067 0x21204bc03310ea 0x22cc74c88cd03d6 0x25c3858869117e))) (q (q (w 0x72c00b8ead050a 0xb74001803b010e 0x2d1a042c28b123e 0x389c04f8af1228e) (w 0x1fa043c309042e 0x2d1c5738de7013e 0x1fe53883210f5a 0x278c49b91450031)) (q (w 0x233204bc07f0342 0x25c46488c518f6 0x5e2043c91f010e 0x2e408f82a9067e) (w 0x39b419b8242812f 0xdfc0f283770b8e 0xfbc187805316a6 0x21c3338177001e)))) (q (q (q (w 0x72c00b8ead012e 0xa2c001808506de 0x13c4eb408586b6 0x35e413d887f136e) (w 0x1eb404f8b4715e2 0x21e7d989ff0fde 0x24b4437804f1279 0x1fbc1838087125e)) (q (w 0x1da44ff878f0f5a 0x13e04f8b471f66 0x2bb41ca8ae700bd 0x1fe43898c2880bf) (w 0x25d44bf826b000e 0x25c443a89271d52 0x13e00182dd009e 0x2314467827b00bd))) (q (q (w 0x21a445c88bf1166 0xc02788ad1182 0x17e145891e809f 0x72c00b8ead009e) (w 0x13e1b780850076 0x24f40798c3f1121 0xd7c11f8038810f 0x2bc48a2827b2266)) (q (w 0x27fc3d68415010e 0x3ecc03f8ed5168e 0x363c0018443013e 0x369c1b7804f010a) (w 0x153a01cc05f010a 0xe543d28bd700ce 0x247c76e827b0876 0x47c0748ead0096))))))) (q (q (q (q (q (q (w 0x72c0b780b90082 0xdbc0278039040e 0x84c7d840398006 0xe61ad8038809f) (w 0x30a02fc1a7178d 0xc8ab809f034e 0x382c01c8fd918b2 0xe601c902f0072)) (q (w 0x1d41b0800906b1 0xc024901d036a 0xbdc0448d748013 0x19e001820505d6) (w 0x283420e83991275 0x32c4505852108ba 0x2844266838f0522 0x2d643d68a2f0642))) (q (q (w 0x29c43da8abd0f66 0x85407389e280ff 0x1fc49b8883010b 0xc1cf82dd033e) (w 0x220c1a489e280ff 0xe7c22c807f045a 0x72c00b8e2906de 0xc323828b123e)) (q (w 0x21e0a3805e80ff 0x249a04ec87b125a 0x2741c78875010e 0x5c0048e291fee) (w 0x1fc145891f0396 0xdaa03fc0390006 0x27ec55e85d901f2 0x19843d687b50986)))) (q (q (q (w 0xfac02985a7082a 0x41c4588bbd0092 0x3c2f6828d089a 0x12671480390006) (w 0x153c725843b1b19 0x51c1ca87a517ae 0x1240e18d9d1f62 0x38a400b891f0006)) (q (w 0x1fc14581cb06de 0x22c41d483548093 0x32042f6844d0986 0xd2449e8667001e) (w 0x24b4499893b1256 0x2354497892710de 0x5c48f80490082 0xa2c0e5836f1c52))) (q (q (w 0x10ec073404980fe 0x417482d8fd922ae 0xb74385836f00a7 0x1240048c5913be) (w 0xe414581cb002e 0x3ec41908ecc8013 0x226a024cd950386 0x89c37c8f7d024e)) (q (w 0x1fe7d8818f043a 0x5f43cb87470079 0x164c1b28103062a 0xb7406783730aaa) (w 0xc53887b10eb6 0x24c092812a807b 0x22840bd852909a2 0x44cc08385630dc6))))) (q (q (q (q (w 0xe0c600862b007a 0x9ec59a8a210eb6 0x9e475c8b6704ee 0x1ec412683451d52) (w 0x29c45e38aed0f5a 0xb740a380850642 0x391201ec70b0006 0x21fc3128a7113fa)) (q (w 0xf443a88871106 0x11ea01ec0030092 0x1ec0108b5306e6 0xc333817707de) (w 0x3df411c80788043 0x70c5768319063e 0x847d881470006 0xdbc0e58017007a))) (q (q (w 0xa2c01c891f0012 0x225c21d8014807b 0x5bc10e81471142 0x21d405a887e80f3) (w 0x6c4159855500f2 0xe404c842b06e6 0x1e6001816f040e 0x25bc4d186250039)) (q (w 0x63c6ca8d9d0df2 0x2403c8fb102de 0xa54889401d923e 0x13fc88483b707da) (w 0x81c0c78f7d0df2 0xe40048079844e 0x740108fb1003a 0xe401e81cb06de)))) (q (q (q (w 0x39da00ec28b0012 0x10400190af0396 0x320201ec93b10de 0x199c007830f1e9e) (w 0x24dc5c48e27122a 0xdbc499892b007a 0x247c00e80411276 0x7600482dd0516)) (q (w 0x3fdc8ab83451f55 0x5c62c803d8002 0x21600e80030396 0x7401c842b0615) (w 0x277c0428087840e 0x14c62c4085803a 0x7438581cb002e 0x277c14582dd06de))) (q (q (w 0x21e0438053803a 0x43946e984ff2119 0x18a04cc1cb040e 0xfb419c836108de) (w 0x21c04c81b5074a 0x74145808500a6 0xd6c01c80030012 0xe542cb8b648013)) (q (w 0x2af42a680230bb2 0x1ed45738afb1442 0x7600b87ad0f62 0x45140c080d91d35) (w 0x24dc44189e313a2 0x44a453883191192 0x3ab400b839f003a 0xc145891f1c52)))))) (q (q (q (q (q (w 0xe60e5836f06b6 0x2d1c08084090d49 0x231443f854d0a3a 0x3ae413d909f14b2) (w 0xc40118393072a 0x2b9c57d8a210eb6 0x1eb43d889ff145e 0x247c756832114e2)) (q (w 0x2245484023802e 0x39c00c885f086a 0x220c4f191451daa 0x247c01188c9126e) (w 0x5c75680390516 0xb741ad80030396 0xe6004836f0e16 0xc6449d8eb90489))) (q (q (w 0x14e3338f491902 0x22cc45f814f1199 0x60442a40638cce 0x14e02984f110ae) (w 0x14c4438fc91081 0x199c71480631daa 0x14e48f8ead002e 0x5940c285c70485)) (q (w 0x14c27680d717be 0x199c0e5819307de 0xd6c001836f0072 0x65449d40398012) (w 0x24bc4378937125a 0x5c01e82dd0006 0xa2c01c80031d5a 0x30ca01ec35b0396)))) (q (q (q (w 0x2442ca8429088a 0xa2c01e8375028a 0xf60e580390012 0x365c28e836d04fd) (w 0x7ac01a831b063a 0x451412280070ac6 0x220c4df88f513c6 0x247c01188c9126e)) (q (w 0x1c2c001803d0516 0xb741ad81cb002e 0x24ac0c0892c800f 0x1fe407e402390de) (w 0x3b1c1a2826b0412 0x482e81e720b6 0x382c011800305ba 0xe475680171c52))) (q (q (w 0xd6c14581cb06de 0x455c073905a8047 0x3f4421a8c5905ba 0xdbc145802306ea) (w 0xe40e58017000e 0x1e385800906b6 0x1c01d80df012d 0xc02f89e4800f)) (q (w 0x70c1224023873a 0x1f840018fb10642 0x22cc6cd88c4806b 0x3654190803510d2) (w 0x71a01ac0031d5a 0xc6c5108af50ac6 0x2d1c3b382a11d72 0xe66898da507ae))))) (q (q (q (q (w 0x15445ce810f049d 0x1f8c40484bf086a 0x13c4044809b012a 0x3df401c826b2236) (w 0xd6c7d88d9d0386 0x1f840018ed505ba 0xdbc0038647006a 0x247c0e58ead002e)) (q (w 0xd6004835b0516 0x14d455e8317097d 0x2bbc0d687a5086a 0x158c1a280890fb6) (w 0x3dac1ce80010072 0x318c1ad80030046 0x72c00b8ead006a 0xa2c1b7891f000e))) (q (q (w 0x1c6d3800906b6 0x4003804e8003 0x7f2000c0071b4e 0x278c039821f0f3e) (w 0x44a45388be913a2 0x448f8147003a 0xa2c1b7839f1c52 0xd6c0e580170006)) (q (w 0x220c63d887e800f 0xc7148007110e 0xd6c145891f06de 0x35bc4f140078396) (w 0x1ef4086401d9d72 0x40c28f86a504f2 0x2f1c5768a590c56 0x51c19083830b26)))) (q (q (q (w 0x6c5f440238ac6 0x1534011914515da 0x742b180e703d6 0x247c0008003028e) (w 0x12ac1ad836f0516 0x62a00dc2dd0012 0x3ac1b386b7091e 0x4a42b085591962)) (q (w 0x9ec7618c7b0c4a 0x221c441887f0642 0x5c003801b10fa 0x247c1b780030396) (w 0x1c2c16e835b0516 0x218c18f8aec800f 0x87c1b5401b9d72 0x1ed42618ae7157a))) (q (q (w 0x6c2198c810f5a 0x6e00b8667028e 0x6c443814f10f5 0x8433380171c52) (w 0x400181cb0282 0xd6c1b7828b123e 0x24b200dc0070012 0x320426184ed075a)) (q (w 0x24dc0a086671096 0x24ec0e58e7718f6 0xc00d886f1266 0xdbc145891f0002) (w 0x358a00dc00906b6 0x158c576810b1492 0x6f471f80e505c2 0x2b9c82d81e70b4e))))))))) (q (q (q (q (q (q (q (w 0xfac1c9872305ca 0xd6c00b8fa7028e 0x72c001807b0912 0x7c17882ab068a) (w 0xa2c48f800122ae 0xdbc00d800906b6 0xd6c62c4007800e 0x45a003c01b000e)) (q (w 0xd6c1b780030092 0x389c63d401b800e 0x367400d8b891276 0xa2c48f80031b2a) (w 0x1c16e835b06de 0x3df40f1807c8037 0x2bb43d2831f17ae 0x70c7b98147043e))) (q (q (w 0x72c00b8d9d1f62 0xdbc14580010006 0x6c003800906b6 0x1e003835b0fc2) (w 0x332427781f90405 0x52487280b10056 0x1c09882070856 0x10200dc0090002)) (q (w 0x1c098835b00fe 0x7600d80090002 0x1e474d86251b29 0x3dcc6ce8fb10386) (w 0xd6c020816f0006 0x2400080070262 0x600e801b06de 0x2e72003c0930745)))) (q (q (q (w 0x8544e88d13143a 0x33f2004c8c90342 0x2bc413982d9074e 0x344c150875f1da2) (w 0x45144df800902a6 0x23240d088f512f2 0x9a004c00305ba 0x31ea00dc7ad074e)) (q (w 0x2324466801d8aba 0x8609b88bf118a 0xc6418f80cd1095 0xe3402240238006) (w 0xae2ae8f790bb2 0x2b9c01ac059167d 0x54c16e800313fe 0x1cf43b580348073))) (q (q (w 0xb74001878d0f22 0xc4013403582a6 0xe9c01c87ad006a 0x20848088b5100c2) (w 0x36746ca826b0642 0xc16e8d8b0386 0x3b444be402782a6 0x3aa41ca403b9d72)) (q (w 0x2d1c3d6809f15ce 0xc8401d83af14e2 0xe401a801a8077 0x3ae44d98b512022) (w 0xc844e389d511fa 0x3e9200dc1530006 0x26ac4cd80358b3a 0x27fc01c8abd167e))))) (q (q (q (q (w 0x29c45a387ad0f6a 0x5c0a9801b075e 0xa2c1b786470396 0xda00dc0030642) (w 0xc8449387110226 0x2aaa01bc92f11aa 0xc842118b47004a 0xf61738296804b)) (q (w 0x97c21a8c1b049e 0x75c25f859d0352 0xee41da84c303de 0x2c2c63d837d0792) (w 0x26c04a81cb002e 0x191c16e80250112 0x235400183210e16 0x24ec312892d125e))) (q (q (w 0x3e942d483f2804b 0xf2022c7f9106a 0x12fc127825f086a 0x3b2c04480950812) (w 0x134c02287b70846 0xee41da84c309ae 0x52c0a88c7b06fa 0x940e580171616)) (q (w 0x24cc49d8625006e 0x2354497892d1256 0x191c16e83210036 0x1c2c145836f0006) (w 0x6c01081168037 0x6e001836f0516 0xf5c2ce80390311 0x27448a280170626)))) (q (q (q (w 0x429c4cf89af02fe 0x23240e5893713c6 0x5a010c00305ba 0x369c3f081cb004e) (w 0xa2c1b780210036 0x7d200dc35b0c8e 0x27544d1897d02a6 0x72c00b80031276)) (q (w 0x25c2010c36f0516 0x10cc01987b502b2 0x963338153075e 0x3d24152844b1779) (w 0x199c00183190046 0x3afc2cf80d28047 0x8c21187d50fc6 0x235414581cb002e))) (q (q (w 0x249c499892d125e 0x9449580031bce 0xc0e580170042 0x19f4431402186de) (w 0x48a011c319063e 0x2d44431808909e2 0x3ae40a980231f0e 0x35e2011c6671276)) (q (w 0x2b9c55e8ec100de 0xebc21987ad0f6a 0xb5c1ef40258cce 0x306c1dc83b5208a) (w 0x82c2d38c810cc2 0x834177833f0e4a 0xa2c333870b1122 0x4562013c92f11aa)))))) (q (q (q (q (q (w 0x16bc60383eb0052 0xdbc3338027038a 0x72c585892b125a 0x19f442540278516) (w 0x940138319063e 0x840e580170046 0xa2c1b786670006 0x18c08b40218036)) (q (w 0x6c1458021026e 0x1fe401a89a48037 0xebc135911b0056 0x1f8416e800302a6) (w 0x362c0e18f731b3a 0xdbc0e580170006 0x6c6d3828b0036 0xcec5a9401b86b6))) (q (q (w 0x36c001866702ee 0x22010c36f0002 0x260a980030076 0x82011c4d1056d) (w 0x72c00b800900f6 0xa2c00d836f0c8e 0x363c04f80188013 0x72c00b81c31ee6)) (q (w 0xa2c1b780030012 0x196c02887d08013 0x1e0c33382c10e4a 0xafc1df8733126e) (w 0xfd47b483cb1f2a 0x3f8c023884b07d6 0x2d643c787ad01b6 0x1be43b489ff127a)))) (q (q (q (w 0x379c4938891156e 0x24ac49d80f31266 0xc00488d5125e 0x6c1b786470002) (w 0xebc75c40098516 0x210a00ccb4716a2 0x21548998fdf088e 0x23c18f8018804b)) (q (w 0x5c0a98025804a 0xc06d82d10396 0x3c62013c36f0002 0x90427784cb031a) (w 0x3df2014c36f0002 0xa45f48019011e 0x24013836f0006 0x5c0a9801b0516))) (q (q (w 0x57c01240198396 0x5c0a9801903f6 0xa2c00080030396 0x26004801b06de) (w 0xb04229805501a1 0x1d243c1915904fa 0x97c3998937060a 0xee41df87530f1e)) (q (w 0x1da41f583f507e2 0x6cc0c18aa11042 0x30b418f835d2126 0x5d438580db1096) (w 0x24bc46a86470002 0x69400189331276 0x24ac3f080f31122 0x6c145836f0012))))) (q (q (q (q (w 0xc5412d82c08013 0x141bc87970f0a 0xe54046808b0212 0x28bc573830514da) (w 0x23341e581290f5a 0x211418f828b026e 0x6c323800101b6 0x38c4462827b115a)) (q (w 0xc00488b305ba 0x161ad80091b4e 0x2633380110e49 0x3854342848f08a9) (w 0x10e43d1855916b2 0x20141ca8b8f0576 0xdbc0418d791412 0x8641d78321134e))) (q (q (w 0x10421b80cf02a6 0x4cc145915302de 0x1405c82ef0012 0x16c05040118006) (w 0x10ec3a1830514da 0x292c41a8155029a 0x9ec3129031171e 0x231409b83210aba)) (q (w 0x444568e31117e 0xa2c8a980090266 0xb7405c800305de 0x5bc0208437019e) (w 0x8646c58009800a 0x260048da7000a 0x130c15e8e212285 0x9b488c8d8717d2)))) (q (q (q (w 0xc034836f0096 0x7ec020816f040e 0x2e4000835b0012 0xdbc6ce4011800a) (w 0x240008207014a 0x6600280b906b6 0x3dcc6ca83af0029 0x363c0b781530876)) (q (w 0x29400880030032 0x2400081fb040e 0x1405c835b0082 0x4416880008023) (w 0x1405c835b0012 0xd6c00480a51b4e 0x400282070172 0x2af407e8ca2800b))) (q (q (w 0x1f6c2ae87a515ce 0x3b1c1d78017068a 0x2682d81cb003e 0x22008c3af1ed5) (w 0x1462c828b000a 0x14705800513be 0x24002902e8013 0x24002813a8013)) (q (w 0x69476a88548013 0x3f3400b83af02a6 0x72c82d80f518b2 0x406d80050006) (w 0x29200cc0090516 0x6400dc001047a 0x382c00289df0012 0x144ef4019800a))))))) (q (q (q (q (q (q (w 0x2410380b9014a 0x1481780190002 0x38403a87ec800b 0x172004c00d1b8e) (w 0x3610380131506 0xd2c04484cd1c41 0x1d410087c511be 0xf946e382350006)) (q (w 0x34e2009c0170002 0x660de825304ae 0x4e03a801311d5 0x72c00483210032) (w 0x40018dc707ca 0x66a012c36f000a 0xa9c1b4802d08fa 0x4b418182912086))) (q (q (w 0x2d6420b8a710062 0x17ec3db8743166a 0x34843fc87ef0fe6 0x9e0328be9085e) (w 0x268c43185af000d 0x1e75c897d1152 0x16bc55e8e1112e9 0x32c419187b50c4a)) (q (w 0x1b8451783af14e2 0x348483886251266 0x191c003855d004e 0x5c17e806517d2) (w 0x94001828b0396 0x8bc215400786de 0x1c14740278002 0x2fa403281cb002e)))) (q (q (q (w 0x9c1b78003004a 0x15745c74007800a 0x4e413d8625075e 0x2c1440781610012) (w 0x80423483c50f8a 0xf94058882d0406 0x400182351b8e 0x94a012c36f000a)) (q (w 0x403382f702ae 0x1d0c0174029850e 0x22c3fc82a7074e 0xe8c2ed814305c6) (w 0x3ae44548863087a 0xb649d89c711fa 0x1edc4998bad10b5 0x348c69087f90c4a))) (q (q (w 0x72016c02d0aba 0x294c26e88631fbe 0x297200ecbe9005a 0x32c429183670842) (w 0x35e40758c7b01da 0x2c3c50488571356 0x744d3892d1366 0x5c323870b05ba)) (q (w 0x945f480270396 0x1c1b780030516 0x16bc406402d800a 0x429c42f89e3114a) (w 0xb44cf8937135e 0xc00380250396 0x1e00280270516 0xf9403881bd01c9))))) (q (q (q (q (w 0x1400082351b8e 0x7e16a801e805b 0xa2c003802d17d2 0x22003c36f0006) (w 0x462004c0010396 0x36747b987e1099a 0x241908d8b1b1e 0x1c0018005004a)) (q (w 0x9744b7402586de 0xa3c37c82cf20e2 0x72c00b826905fa 0x2fa41b7800700ca) (w 0xbe001828b004a 0x6d41178a830051 0x746ca40298002 0x5c05b80291b16))) (q (q (w 0x945f4802f0396 0xc00286470516 0x277a00ec00706de 0x4a003c01d000e) (w 0xc8402e80011b8e 0xdbc0018dc70012 0x81c19e800d0396 0x260028001000e)) (q (w 0x19471081b506c5 0x7345f482472202 0x5bc020800d0012 0x40018007040e) (w 0x407a003c36f000a 0x371c0e5801900ea 0x277a004c00107ca 0x4e0028009005a)))) (q (q (q (w 0x1144131804d1475 0x61c27884690e5a 0x4c058882d08be 0x411a8dc707ca) (w 0x4e003836f000a 0x2ef4686850302c9 0x9c333800f089a 0x2eb2007c0050516)) (q (w 0x3dcc6c781c3226a 0x2a00ecf7d063e 0x2e7be831f0df2 0x1b4194828d07f9) (w 0x9a400581b5045e 0xa2c00781cb002e 0x4c00380050002 0x702005c36f0006))) (q (q (w 0x3b1c7e6831f080e 0x416c7ec8c59003e 0x5c00280270016 0xdbc009828b0396) (w 0xac00b400f8006 0x72c631801100ae 0x3c7b580e30a6a 0x4c1b7800b0516)) (q (w 0x2ef4197834e8017 0xd9403b400f8006 0x5340ce81cf03a2 0x4a41ca82990236) (w 0x35e431c8089011a 0x2c3c44e88571ac6 0x269c474892d1366 0x1d8455e85db0102)))))) (q (q (q (q (q (w 0x1ebc3da8a2f15ce 0x40018fe30f5a 0x169c0e580b7002e 0x594261915907d6) (w 0x9c009800f1a1a 0x199c00580050516 0x4002003c36f000e 0x1c007c01f063e)) (q (w 0x4c1b780030516 0x3e947f0893c800f 0xa40b685b30df2 0x3dcc6c5831f0aba) (w 0xa2c00980031efa 0x1c0e580b7002e 0x277c002800b06de 0x3ffc1824007800e))) (q (q (w 0xd141cb87a30f1e 0x4e4044806b05ee 0x9ec0ff806d0402 0x10400681b50856) (w 0x1c0e68247040e 0x4001836f0026 0x27f43084007800a 0x216c3128a710876)) (q (w 0x217c7ef913310a2 0xb244be400b90c6 0x62006c9d513c6 0xd346eb820102b6) (w 0x1d12008c001046e 0x11e401f89ed0f3a 0x18ac16f84af01aa 0x9dc79182fb09a2)))) (q (q (q (w 0xc0c8a28ea904f2 0x2d643a9812d060a 0x1eb43d98a2f166a 0x5d4001800d175a) (w 0x8c49940138002 0x4c58989371276 0x36c3858be90016 0xdbc323828b0006)) (q (w 0x72c0088089002e 0x1c00081af046e 0x350c335400b800a 0x2c216802102c6) (w 0x4145823706de 0x662005c005000e 0x10b41bf81630b0a 0x2c1b7800e8027))) (q (q (w 0x1c00180db0516 0x743f0400b8002 0xc1b7828b0012 0x2c4ef800b000a) (w 0xb140da840c8013 0x94c131826505ee 0x3e5418469050e 0x8dc1a6800b0012)) (q (w 0x260008005000e 0xfac1a2813915d5 0x6402183fd03fe 0x216a005c003018e) (w 0x217c8998851026a 0x22841648896802f 0x760b78221114a 0xc1409c80891bad))))) (q (q (q (w 0x10ec4048743002a 0x44cc428885b002e 0x5bc5f4801d10be 0xdbc1d7800101b6) (w 0x6c15980410006 0x2400280070516 0x1400382370026 0x305c80f40138002)) (q (w 0xd346e389df0032 0x5cc0b540158002 0x3f7c1d7800c802f 0x5c239815b0016) (w 0x8dc1a680110516 0xdbc000804102de 0x24009801517d2 0x277c0018005000e))) (q (q (w 0x5400b40038026 0x40fd80090026 0xe00280070006 0x8dc00181af001d) (w 0x140008007069a 0x6b6 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h32 h59 h61 h96 h97 h109 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568059 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z774 u95 95) u111 111),Z1534,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z287,Z3935,Z287,Z287⟩,Z940,Z1881,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4015,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1151 u31 31) u55 55),Z2058,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z594,(R Z4114 u109 109),Z594,Z594⟩,(R u82 Z1331 82),Z2259,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z791 32),(R u34 (R u1 Z1668 1) 34),(R Z2643 u119 119)⟩,⟨⟨Z322,Z3955,Z322,Z322⟩,(R u18 Z981 18),(R u98 Z1943 98),(R u61 Z2931 61)⟩,⟨⟨(R u65 Z450 65),Z4033,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1191 32),(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z620,(R Z4130 u109 109),Z620,Z620⟩,(R u123 Z1383 123),(R u61 Z2295 61),Z3575⟩⟩,⟨⟨⟨Z172,Z3895,Z172,Z172⟩,Z821,Z1769,Z2694⟩,⟨⟨Z346,Z3973,Z346,Z346⟩,Z1048,(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,(R Z1233 u96 96),Z2170,Z3337⟩,⟨⟨(R Z669 u109 109),Z4146,(R Z669 u109 109),(R Z669 u109 109)⟩,Z1428,Z2368,Z3639⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3915,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z901 82),(R u34 Z1815 34),Z2767⟩,⟨⟨Z385,Z3995,Z385,Z385⟩,(R u18 Z1087 18),Z2039,Z3091⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,(R u18 Z1290 18),Z2231,Z3452⟩,⟨⟨Z715,Z4162,Z715,Z715⟩,(R (R Z1495 u95 95) u125 125),Z2479,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z778,Z1546,Z2594⟩,⟨⟨Z300,Z3939,Z300,Z300⟩,Z950,Z1905,Z2898⟩,⟨⟨(R u1 Z420 1),Z4020,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1156,Z2064,(R u61 Z3149 61)⟩,⟨⟨Z602,Z4118,Z602,Z602⟩,Z1341,Z2266,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,Z795,(R u98 Z1735 98),Z2655⟩,⟨⟨Z331,Z3959,Z331,Z331⟩,(R u18 Z986 18),(R u98 Z1950 98),Z2947⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,(R u32 Z1200 32),(R u34 Z2137 34),(R Z3229 u128 128)⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,Z1398,Z2330,Z3602⟩⟩,⟨⟨⟨Z185,Z3900,Z185,Z185⟩,(R u18 (R u1 Z833 1) 18),Z1789,(R u61 Z2705 61)⟩,⟨⟨Z350,Z3977,Z350,Z350⟩,Z1058,Z2016,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z524,Z4057,Z524,Z524⟩,Z1245,Z2185,Z3357⟩,⟨⟨Z689,Z4150,Z689,Z689⟩,(R Z1443 u96 96),Z2374,Z3665⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3919,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z907 82),(R u98 Z1829 98),Z2782⟩,⟨⟨Z391,Z3999,Z391,Z391⟩,(R u18 Z1095 18),Z2043,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,(R u18 Z1299 18),Z2240,Z3464⟩,⟨⟨Z721,Z4166,Z721,Z721⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,Z782,(R u32 Z1623 32),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z309,Z3944,Z309,Z309⟩,Z962,(R u34 Z1918 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4025,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1177 u95 95) u119 119),Z2089,(R u61 Z3185 61)⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,(R (R Z1363 u31 31) u59 59),Z2270,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,Z805,(R u98 Z1740 98),Z2678⟩,⟨⟨Z335,Z3963,Z335,Z335⟩,(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),(R Z2963 u125 125)⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,Z1214,(R u98 Z2152 98),Z3321⟩,⟨⟨Z645,Z4138,Z645,Z645⟩,Z1404,Z2338,Z3616⟩⟩,⟨⟨⟨Z194,Z3906,Z194,Z194⟩,(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),Z2733⟩,⟨⟨Z374,Z3981,Z374,Z374⟩,Z1069,Z2021,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z530,Z4061,Z530,Z530⟩,Z1267,(R (R Z2196 u47 47) u59 59),Z3385⟩,⟨⟨Z695,Z4154,Z695,Z695⟩,(R u61 Z1457 61),Z2435,Z3684⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3924,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z914 82),(R u98 Z1839 98),Z2793⟩,⟨⟨Z400,Z4007,Z400,Z400⟩,(R u82 Z1109 82),Z2047,Z3113⟩,⟨⟨Z562,Z4105,Z562,Z562⟩,Z1311,Z2250,Z3489⟩,⟨(R (R Z748 u31 31) u47 47),(R u32 Z1512 32),Z2525,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z787 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2630⟩,⟨⟨Z316,Z3950,Z316,Z316⟩,Z970,(R u98 Z1936 98),(R u61 Z2917 61)⟩,⟨⟨(R u65 Z443 65),Z4029,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,Z2117,Z3221⟩,⟨⟨Z616,(R Z4126 u109 109),Z616,Z616⟩,Z1369,Z2283,Z3560⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z812,Z1754,Z2690⟩,⟨⟨Z342,Z3969,Z342,Z342⟩,(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),Z2992⟩,⟨⟨Z512,Z4047,Z512,Z512⟩,Z1227,(R u98 Z2160 98),Z3327⟩,⟨⟨Z652,Z4142,Z652,Z652⟩,(R u32 Z1412 32),Z2343,Z3620⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3911,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z891 18),(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z380,Z3985,Z380,Z380⟩,(R u18 Z1077 18),Z2029,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,Z1280,Z2226,Z3418⟩,⟨⟨Z703,Z4158,Z703,Z703⟩,Z1478,(R (R Z2458 u47 47) u64 64),Z3706⟩⟩,⟨⟨⟨Z261,(R Z3930 u109 109),Z261,Z261⟩,Z934,Z1854,Z2804⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,(R u82 Z1120 82),Z2054,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z575,Z4110,Z575,Z575⟩,(R u82 Z1323 82),Z2255,Z3496⟩,⟨Z761,(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z775 u95 95) u111 111),Z1535,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z288,Z3936,Z288,Z288⟩,Z941,Z1894,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4016,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1153 u31 31) u55 55),Z2059,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z595,Z4115,Z595,Z595⟩,(R u82 Z1332 82),Z2261,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,Z792,(R u34 (R u1 Z1669 1) 34),Z2647⟩,⟨⟨Z328,Z3956,Z328,Z328⟩,(R u18 Z983 18),(R u98 Z1944 98),(R u123 Z2940 123)⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,Z1192,(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z621,(R Z4131 u109 109),Z621,Z621⟩,(R Z1388 u95 95),(R u61 Z2296 61),Z3577⟩⟩,⟨⟨⟨Z173,Z3896,Z173,Z173⟩,(R Z824 u96 96),Z1777,Z2696⟩,⟨⟨Z347,Z3974,Z347,Z347⟩,Z1051,Z2011,Z3010⟩,⟨⟨Z520,Z4054,Z520,Z520⟩,(R Z1234 u96 96),Z2172,Z3339⟩,⟨⟨(R Z670 u109 109),Z4147,(R Z670 u109 109),(R Z670 u109 109)⟩,Z1436,Z2369,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3916,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z902 82),(R u98 Z1826 98),Z2768⟩,⟨⟨Z387,Z3996,Z387,Z387⟩,(R u18 Z1089 18),Z2040,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z547,Z4093,Z547,Z547⟩,(R u18 Z1293 18),Z2233,Z3460⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,Z779,(R Z1547 u96 96),Z2604⟩,⟨⟨Z303,Z3940,Z303,Z303⟩,Z951,(R u34 Z1910 34),Z2901⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1158,Z2065,Z3177⟩,⟨⟨Z603,Z4119,Z603,Z603⟩,Z1343,Z2267,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z796 32),(R u98 Z1736 98),Z2664⟩,⟨⟨Z332,Z3960,Z332,Z332⟩,(R u82 Z997 82),Z1958,(R u123 Z2952 123)⟩,⟨⟨(R Z483 u2 2),(R Z4040 u109 109),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1202 32),(R u98 Z2145 98),Z3317⟩,⟨⟨Z633,Z4135,Z633,Z633⟩,(R u32 Z1399 32),Z2331,Z3613⟩⟩,⟨⟨⟨Z186,Z3901,Z186,Z186⟩,(R u18 (R u1 Z836 1) 18),Z1790,(R u61 Z2708 61)⟩,⟨⟨Z351,Z3978,Z351,Z351⟩,Z1063,Z2017,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,Z1251,(R (R Z2191 u47 47) u59 59),Z3359⟩,⟨⟨Z690,Z4151,Z690,Z690⟩,(R Z1445 u96 96),Z2375,Z3670⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3921,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z909 82),(R u98 Z1836 98),Z2783⟩,⟨⟨Z395,Z4000,Z395,Z395⟩,(R u82 Z1103 82),Z2044,(R u123 Z3099 123)⟩,⟨⟨Z555,Z4101,Z555,Z555⟩,(R u18 Z1303 18),Z2241,Z3465⟩,⟨⟨Z723,Z4167,Z723,Z723⟩,Z1500,(R (R Z2486 u111 111) u128 128),Z3741⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3817,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z783 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z310,Z3945,Z310,Z310⟩,Z966,(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1179 u95 95) u119 119),Z2100,(R u61 Z3187 61)⟩,⟨⟨Z613,Z4123,Z613,Z613⟩,(R (R Z1364 u31 31) u59 59),Z2271,Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,Z807,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679⟩,⟨⟨Z336,Z3964,Z336,Z336⟩,(R u82 Z1007 82),(R (R Z1984 u47 47) u55 55),Z2965⟩,⟨⟨Z498,Z4044,Z498,Z498⟩,Z1215,(R u98 Z2154 98),Z3323⟩,⟨⟨Z646,Z4139,Z646,Z646⟩,(R u32 Z1406 32),Z2339,Z3617⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3907,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 (R u65 Z862 65) 82),Z1799,Z2736⟩,⟨⟨Z377,Z3982,Z377,Z377⟩,Z1070,Z2025,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z531,Z4062,Z531,Z531⟩,Z1268,(R Z2218 u111 111),Z3395⟩,⟨⟨Z700,Z4155,Z700,Z700⟩,(R u61 Z1465 61),Z2446,Z3686⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3926,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2794⟩,⟨⟨Z401,Z4008,Z401,Z401⟩,(R u82 Z1113 82),Z2051,(R Z3123 u128 128)⟩,⟨⟨Z564,Z4107,Z564,Z564⟩,(R u82 Z1316 82),Z2252,Z3491⟩,⟨(R (R Z749 u31 31) u47 47),(R u32 Z1513 32),(R Z2537 u97 97),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,Z788,(R (R u32 Z1632 32) u64 64),(R u123 Z2634 123)⟩,⟨⟨Z317,(R Z3951 u109 109),Z317,Z317⟩,(R u18 Z971 18),(R u98 Z1937 98),(R u61 Z2918 61)⟩,⟨⟨(R u65 Z446 65),Z4030,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1184 32),(R u34 Z2119 34),Z3222⟩,⟨⟨Z617,(R Z4127 u109 109),Z617,Z617⟩,(R u123 Z1371 123),(R u61 Z2284 61),Z3561⟩⟩,⟨⟨⟨Z159,Z3872,Z159,Z159⟩,Z814,Z1763,Z2691⟩,⟨⟨Z343,Z3970,Z343,Z343⟩,(R u82 Z1011 82),(R Z2006 u111 111),Z2997⟩,⟨⟨Z513,Z4048,Z513,Z513⟩,(R Z1229 u96 96),(R u98 Z2161 98),Z3328⟩,⟨⟨Z656,Z4143,Z656,Z656⟩,(R u32 Z1413 32),Z2344,Z3632⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3912,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z894 18),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z382,Z3986,Z382,Z382⟩,(R u18 Z1081 18),Z2030,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z543,Z4081,Z543,Z543⟩,Z1282,Z2228,Z3434⟩,⟨⟨Z704,Z4159,Z704,Z704⟩,Z1479,(R (R Z2459 u47 47) u64 64),Z3716⟩⟩,⟨⟨⟨Z262,Z3931,Z262,Z262⟩,Z935,Z1866,Z2805⟩,⟨⟨Z405,Z4012,Z405,Z405⟩,Z1126,Z2055,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z588,Z4111,Z588,Z588⟩,(R u82 Z1325 82),Z2256,Z3498⟩,⟨(R Z771 u95 95),Z1525,(R u34 (R u18 Z2557 18) 34),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3789,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z776 u95 95) u111 111),Z1536,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R Z296 u66 66),Z3937,(R Z296 u66 66),(R Z296 u66 66)⟩,Z948,(R (R Z1900 u97 97) u109 109),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4017,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1154 u31 31) u55 55),Z2060,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z597,Z4116,Z597,Z597⟩,(R u82 Z1334 82),Z2262,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z793 32),(R u34 Z1723 34),Z2652⟩,⟨⟨Z329,Z3957,Z329,Z329⟩,(R u18 Z984 18),(R u98 Z1948 98),(R u123 Z2941 123)⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,(R u32 Z1197 32),(R u34 Z2132 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z622,(R Z4132 u109 109),Z622,Z622⟩,Z1394,(R Z2298 u47 47),Z3578⟩⟩,⟨⟨⟨Z175,Z3897,Z175,Z175⟩,(R Z827 u96 96),Z1778,Z2697⟩,⟨⟨Z348,Z3975,Z348,Z348⟩,Z1053,Z2013,Z3013⟩,⟨⟨Z521,(R Z4055 u109 109),Z521,Z521⟩,Z1235,Z2174,Z3352⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,Z1440,Z2370,Z3642⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3917,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z903 82),(R u98 Z1827 98),Z2778⟩,⟨⟨Z388,(R Z3997 u109 109),Z388,Z388⟩,(R u18 Z1093 18),Z2041,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z548,Z4095,Z548,Z548⟩,(R u18 Z1296 18),Z2235,Z3462⟩,⟨⟨Z719,Z4164,Z719,Z719⟩,(R (R Z1497 u95 95) u125 125),(R Z2483 u111 111),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z780 32),(R Z1552 u96 96),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z306,Z3942,Z306,Z306⟩,Z960,(R u34 Z1911 34),Z2904⟩,⟨⟨(R u1 Z423 1),Z4023,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1161,Z2076,(R u61 Z3183 61)⟩,⟨⟨Z606,Z4120,Z606,Z606⟩,Z1349,Z2268,Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z797 32),(R u98 Z1737 98),Z2670⟩,⟨⟨Z333,Z3961,Z333,Z333⟩,(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),(R u123 Z2953 123)⟩,⟨⟨Z486,Z4041,Z486,Z486⟩,Z1211,(R u98 Z2148 98),Z3318⟩,⟨⟨Z634,Z4136,Z634,Z634⟩,(R u32 Z1400 32),Z2332,Z3614⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,(R u18 (R u1 Z838 1) 18),Z1791,(R u61 Z2720 61)⟩,⟨⟨Z352,Z3979,Z352,Z352⟩,Z1064,Z2019,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z528,Z4059,Z528,Z528⟩,Z1260,(R (R Z2193 u47 47) u59 59),Z3378⟩,⟨⟨Z693,Z4152,Z693,Z693⟩,Z1447,(R Z2377 u109 109),Z3680⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3922,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z910 82),(R u98 Z1837 98),Z2787⟩,⟨⟨Z396,Z4005,Z396,Z396⟩,(R u82 Z1107 82),Z2045,(R u123 Z3100 123)⟩,⟨⟨Z556,Z4103,Z556,Z556⟩,(R u18 Z1306 18),Z2242,Z3467⟩,⟨Z724,(R u32 Z1503 32),Z2488,Z3756⟩⟩⟩,⟨⟨⟨⟨Z88,Z3823,Z88,Z88⟩,Z784,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u123 Z2622 123)⟩,⟨⟨Z314,Z3947,Z314,Z314⟩,Z967,(R u34 Z1924 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),Z3195⟩,⟨⟨Z614,(R Z4124 u109 109),Z614,Z614⟩,(R (R Z1366 u31 31) u59 59),Z2273,Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,Z808,Z1746,Z2680⟩,⟨⟨Z340,Z3965,Z340,Z340⟩,(R u82 Z1008 82),Z1985,Z2977⟩,⟨⟨Z501,Z4045,Z501,Z501⟩,Z1218,(R u98 Z2157 98),Z3324⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,(R u32 Z1407 32),Z2341,Z3618⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3908 u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),Z2745⟩,⟨⟨Z378,Z3983,Z378,Z378⟩,Z1072,Z2027,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z532,Z4063,Z532,Z532⟩,Z1273,Z2223,Z3397⟩,⟨⟨Z701,Z4156,Z701,Z701⟩,(R u61 Z1466 61),Z2448,Z3688⟩⟩,⟨⟨⟨Z244,Z3928,Z244,Z244⟩,Z917,Z1850,Z2799⟩,⟨⟨Z402,Z4009,Z402,Z402⟩,(R u82 Z1114 82),Z2052,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,(R u82 Z1319 82),Z2253,Z3493⟩,⟨(R (R Z750 u31 31) u47 47),(R u32 Z1514 32),(R Z2538 u97 97),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z789 32),(R u34 (R u1 Z1663 1) 34),(R u123 Z2635 123)⟩,⟨⟨Z318,Z3952,Z318,Z318⟩,(R u18 Z972 18),(R u98 Z1938 98),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z447 65),Z4031,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1187 32),(R u34 Z2125 34),Z3223⟩,⟨⟨Z618,(R Z4128 u109 109),Z618,Z618⟩,Z1381,(R u61 Z2286 61),Z3566⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3875,(R Z164 u2 2),(R Z164 u2 2)⟩,Z816,Z1764,Z2692⟩,⟨⟨Z344,(R Z3971 u109 109),Z344,Z344⟩,Z1021,(R (R Z2008 u111 111) u119 119),Z2998⟩,⟨⟨Z515,Z4049,Z515,Z515⟩,(R Z1230 u96 96),(R u98 Z2163 98),Z3333⟩,⟨⟨Z658,Z4144,Z658,Z658⟩,Z1423,Z2345,Z3633⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3913,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z896 18),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z383,Z3991,Z383,Z383⟩,(R u18 Z1082 18),Z2031,(R u123 Z3068 123)⟩,⟨⟨Z544,(R Z4083 u109 109),Z544,Z544⟩,Z1285,Z2229,Z3439⟩,⟨⟨Z705,Z4160,Z705,Z705⟩,Z1481,(R (R Z2460 u47 47) u64 64),Z3719⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3932,(R Z272 u2 2),(R Z272 u2 2)⟩,Z936,Z1867,Z2859⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,Z1129,Z2056,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z590,Z4112,Z590,Z590⟩,(R u82 Z1328 82),Z2257,Z3500⟩,⟨(R Z772 u111 111),Z1532,(R u34 (R u18 Z2560 18) 34),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3791,(R u65 Z24 65),(R u65 Z24 65)⟩,Z777,Z1545,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R Z298 u66 66),Z3938,(R Z298 u66 66),(R Z298 u66 66)⟩,Z949,(R (R Z1903 u97 97) u109 109),Z2897⟩,⟨⟨(R u1 Z417 1),Z4018,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1155 u31 31) u55 55),Z2063,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z598,Z4117,Z598,Z598⟩,Z1337,Z2265,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z794 32),(R u34 (R Z1729 u2 2) 34),Z2653⟩,⟨⟨Z330,Z3958,Z330,Z330⟩,(R u18 Z985 18),(R u98 Z1949 98),(R u123 Z2942 123)⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,(R u32 Z1199 32),(R u34 Z2134 34),(R Z3228 u125 125)⟩,⟨⟨Z628,Z4133,Z628,Z628⟩,(R u32 Z1395 32),Z2329,Z3579⟩⟩,⟨⟨⟨Z184,Z3899,Z184,Z184⟩,(R Z829 u96 96),Z1779,Z2700⟩,⟨⟨Z349,Z3976,Z349,Z349⟩,Z1057,Z2014,Z3015⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,Z1239,Z2179,Z3355⟩,⟨⟨Z681,Z4149,Z681,Z681⟩,(R Z1442 u96 96),Z2371,Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3918,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z906 82),(R u98 Z1828 98),Z2781⟩,⟨⟨Z389,(R Z3998 u109 109),Z389,Z389⟩,(R u18 Z1094 18),Z2042,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z550,Z4097,Z550,Z550⟩,(R u18 Z1297 18),Z2236,Z3463⟩,⟨⟨Z720,Z4165,Z720,Z720⟩,(R Z1498 u125 125),(R (R Z2484 u111 111) u128 128),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,Z781,(R u32 Z1617 32),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z308,Z3943,Z308,Z308⟩,Z961,(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4024 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1176 u95 95),Z2077,(R u61 Z3184 61)⟩,⟨⟨Z607,Z4121,Z607,Z607⟩,Z1355,Z2269,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,Z804,(R u98 Z1739 98),Z2671⟩,⟨⟨Z334,Z3962,Z334,Z334⟩,(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),(R u123 Z2954 123)⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,Z1212,(R u98 Z2151 98),Z3319⟩,⟨⟨Z643,Z4137,Z643,Z643⟩,(R u32 Z1401 32),Z2333,Z3615⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3904,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z2732⟩,⟨⟨Z353,Z3980,Z353,Z353⟩,Z1065,Z2020,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z529,Z4060,Z529,Z529⟩,Z1262,(R (R Z2195 u47 47) u59 59),Z3384⟩,⟨⟨Z694,Z4153,Z694,Z694⟩,(R u61 Z1454 61),(R Z2380 u109 109),Z3683⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3923,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z912 82),(R u98 Z1838 98),Z2788⟩,⟨⟨Z399,Z4006,Z399,Z399⟩,(R u82 Z1108 82),Z2046,Z3111⟩,⟨⟨Z557,(R Z4104 u109 109),Z557,Z557⟩,(R u18 Z1308 18),Z2247,Z3488⟩,⟨(R (R Z747 u31 31) u47 47),(R u32 Z1504 32),Z2513,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z785 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2624⟩,⟨⟨Z315,Z3949,Z315,Z315⟩,Z969,(R u98 Z1932 98),Z2912⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2115 u97 97) u109 109),Z3220⟩,⟨⟨Z615,(R Z4125 u109 109),Z615,Z615⟩,(R (R Z1367 u31 31) u59 59),(R u61 Z2282 61),Z3559⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,Z810,Z1751,Z2683⟩,⟨⟨Z341,Z3967,Z341,Z341⟩,(R u82 Z1009 82),Z1988,Z2990⟩,⟨⟨(R Z510 u66 66),Z4046,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1224,(R u98 Z2158 98),Z3325⟩,⟨⟨Z650,Z4141,Z650,Z650⟩,(R u32 Z1411 32),Z2342,Z3619⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3909,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1803 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z379,Z3984,Z379,Z379⟩,Z1076,Z2028,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,Z1274,Z2224,Z3399⟩,⟨⟨Z702,Z4157,Z702,Z702⟩,(R u61 Z1467 61),(R (R Z2456 u47 47) u64 64),Z3691⟩⟩,⟨⟨⟨Z249,Z3929,Z249,Z249⟩,Z922,Z1852,Z2802⟩,⟨⟨Z403,Z4010,Z403,Z403⟩,(R u82 Z1115 82),Z2053,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z574,Z4109,Z574,Z574⟩,(R u82 Z1322 82),Z2254,Z3495⟩,⟨Z752,(R u32 Z1515 32),(R Z2539 u97 97),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,Z790,(R u34 (R u1 Z1666 1) 34),(R u123 Z2640 123)⟩,⟨⟨Z320,Z3954,Z320,Z320⟩,(R u18 Z973 18),(R u98 Z1942 98),(R u61 Z2930 61)⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1190 32),(R u34 Z2126 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z619,(R Z4129 u109 109),Z619,Z619⟩,(R u123 Z1382 123),(R u61 Z2293 61),Z3572⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3881,(R Z165 u2 2),(R Z165 u2 2)⟩,Z818,Z1768,Z2693⟩,⟨⟨Z345,Z3972,Z345,Z345⟩,Z1023,(R (R Z2009 u111 111) u119 119),Z3003⟩,⟨⟨Z518,Z4051,Z518,Z518⟩,(R Z1232 u96 96),Z2166,Z3335⟩,⟨⟨(R Z666 u109 109),Z4145,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1424,Z2367,Z3635⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3914,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1814 34),Z2753⟩,⟨⟨Z384,Z3994,Z384,Z384⟩,(R u18 Z1083 18),Z2033,Z3071⟩,⟨⟨Z545,Z4085,Z545,Z545⟩,Z1288,Z2230,Z3445⟩,⟨⟨Z706,Z4161,Z706,Z706⟩,Z1490,Z2476,Z3721⟩⟩,⟨⟨⟨Z275,Z3934,Z275,Z275⟩,Z938,Z1877,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1141,Z2057,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z593,Z4113,Z593,Z593⟩,(R u82 Z1329 82),Z2258,Z3505⟩,⟨(R (R Z773 u95 95) u111 111),Z1533,(R u34 (R u18 Z2561 18) 34),Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
